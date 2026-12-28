// Additional certificate search. Only the produced tableau tapes are used
// in the proof. All guesses below may be discarded by the Lean checker.
#include <algorithm>
#include <iostream>
#include <fstream>
#include <string>
#include <tuple>
#include <vector>
#include <array>
#include <numeric>
#include <cstdint>
#include "replay.hpp"
using namespace std;
using namespace cert;
using Env=array<int,6>;
struct Goal {int b;Env vs;int cut;};
struct State {
    World w;
    vector<Goal> bans;
    vector<pair<int,Env>> used;
    Word arbitrary=0,small=0;
    int initial=0;
};
struct Literal {
    int u=-1,v=-1;
    bool eq=false;
    int known(const World& w)const {
        if((eq?w.same:w.member)[u]&one(v))return 1;
        if((eq?w.different:w.outside)[u]&one(v))return -1;
        return 0;
    }
    void set(World& w,bool pos)const{
        if(eq){
            if(pos)w.identify(u,v);else w.different_points(u,v);
        }else if(pos)w.member[u]|=one(v);else w.outside[u]|=one(v);
    }
    bool same(Literal a)const {return eq==a.eq&&((u==a.u&&v==a.v)||(eq&&v==a.u&&u==a.v));}
};
struct Plan {
    int score=0,idx=-1;
    Env names{};
    Literal split{};
};
struct Chase {
    vector<Block> g;
    string code;
    int steps=0,budget=0,maxdepth=0;
    int boost=0,mode=0,phase=0;
    bool trace=false;
    void emit(int i) {
        if(i<0||i>=93)throw logic_error("field too large");
        code.push_back(char(i+33));
    }
    void word(Word w){
        if(w<93){emit(w);return;}
        code.push_back('~');
        for(int j=5;j>=0;--j)emit((uint64_t(w)>>(6*j))&63);
    }
    int marker(World& w) {
        emit(10);int i=w.create();
        for(int j=0;j<i;j++){
            w.different_points(j,i);w.outside[i]|=one(j);w.outside[j]|=one(i);
        }
        return i;
    }
    int build(World& w,Word xs,bool tagged=false) {
        if(tagged)xs|=one(marker(w));
        emit(11);word(xs);int i=w.create();w.definition(i,xs);
        if(tagged)for(int j=0;j<i;++j){
            w.different_points(i,j);w.outside[i]|=one(j);
        }
        return i;
    }
    void fire(int idx,int b,const Env& a){
        emit(1);emit(idx);const Block& node=g[b];
        emit(node.end-node.begin);
        for(int i=node.begin;i<node.end;i++)emit(a[i]);
    }
    void affirm(State& s,int b,Env a) {
        auto& w=s.w;const auto& node=g[b];
        for(int i=node.begin;i<node.end;i++){
            int v=w.create();a[i]=v;s.arbitrary|=one(v);
        }
        for(auto e:node.atoms) Literal{a[e.left],a[e.right],e.eq}.set(w,true);
        for(auto it=node.children.rbegin();it!=node.children.rend();++it){
            auto& c=g[*it];
            s.bans.insert(s.bans.begin(),Goal{*it,a,w.n});
            if(c.children.empty()&&c.atoms.size()==1&&c.end-c.begin==1){
                auto e=c.atoms[0];
                if(!e.eq&&e.left==c.begin&&e.right<c.begin)w.identify(0,a[e.right]);
            }
        }
    }
    // Evaluate the part of a potential witness already fixed by its parameters.
    int status(int b,const Env& a,const World& w,int through=100)const{
        auto& c=g[b];
        int m=min(c.begin,through);
        bool sure=true;
        for(auto e:c.atoms){
            if(e.left>=m||e.right>=m){sure=false;continue;}
            int val=Literal{a[e.left],a[e.right],e.eq}.known(w);
            if(val<0)return -1;
            if(val==0)sure=false;
        }
        for(int j:c.children){
            int st=status(j,a,w,m);
            if(st>0)return -1;
            if(st==0)sure=false;
        }
        return sure?1:0;
    }
    bool consumed(int b,const Env& a,const State& s)const{
        for(auto it=s.used.rbegin();it!=s.used.rend();++it){
            if(it->first!=b)continue;
            bool yes=true;
            for(int i=0;i<g[b].end;i++)if(!(s.w.same[a[i]]&one(it->second[i]))){yes=false;break;}
            if(yes)return true;
        }
        return false;
    }
    void consider(const State& s,int idx,Env a,int v,Plan& best,Literal& option,int& value){
        auto& w=s.w;auto& ban=s.bans[idx];auto& c=g[ban.b];
        if(v<c.end){
            int limit=min(w.n,max(ban.cut,s.initial)+boost);
            for(int i=0;i<limit;i++)if(least(w.same[i])==i){
                a[v]=i;consider(s,idx,a,v+1,best,option,value);
                if(best.score>=10000)return;
            }
            return;
        }
        int unknown=0;Literal split;
        for(auto e:c.atoms){
            Literal l{a[e.left],a[e.right],e.eq};
            int z=l.known(w);
            if(z<0)return;
            if(!z&&(!unknown||!split.same(l))){unknown++;split=l;}
        }
        if(unknown==0&&c.children.empty()){best={10000,idx,a,{}};return;}
        if(consumed(ban.b,a,s))return;
        int open=0,demand=0;
        for(int kid:c.children) {
            int val=status(kid,a,w);
            if(val==1)return;
            if(val==0){open++;demand+=g[kid].end-g[kid].begin;}
        }
        int score=(open==0?9000:open==1?7200:4900)-demand*300;
        if(unknown){
            if(unknown==1&&open==0)score=8450;
            else score=3000-100*unknown-100*open;
            if(score>value){value=score;option=split;}
        }else{
            if(c.begin<c.end){
                score-=100;
                if(demand>0){
                    for(auto &z:s.used)if(z.first==ban.b)score-=1200;
                }
            }
            if(score>best.score)best={score,idx,a,{}};
        }
    }

    bool go(State s,int depth){
        auto& w=s.w;
        if(++steps>budget||w.n>=Capacity-2||s.bans.size()>80||s.used.size()>64)return false;
        w.normalize();
        if(w.absurd){emit(0);return true;}
        Plan plan;Literal option;int value=0;
        for(int j=0;j<(int)s.bans.size();j++){
            auto& g0=s.bans[j];
            consider(s,j,g0.vs,g[g0.b].begin,plan,option,value);
            if(plan.score>=10000)break;
        }
        if(plan.score>0 && (plan.score>=value||value<8000)){
            int b=s.bans[plan.idx].b;
            if(plan.score<4500&&depth<=0)return false;
            s.used.emplace_back(b,plan.names);
            fire(plan.idx,b,plan.names);
            // All alternatives for a violated prohibition have to close.
            for(int j:g[b].children) {
                State next=s;
                if(next.w.n+g[j].end-g[j].begin>=Capacity)return false;
                affirm(next,j,plan.names);
                if(!go(std::move(next),depth-(plan.score<5200)))return false;
            }
            return true;
        }
        if(value>=8000)return split(s,depth,option);
        if(depth<=0)return false;
        if(mode&1){
            for(Word t=s.arbitrary&~s.small;t;t&=t-1){
                int i=least(t);if(w.same[i]&3)continue;
                if(!(w.different[i]&3)&&!(mode&2))continue;
                s.small|=one(i);
                emit(5);emit(i);
                for(int x=0;x<2;x++){
                    State c=s;c.w.identify(i,x);
                    if(!go(std::move(c),depth-1))return false;
                }
                int a=w.create(),b=w.create();
                w.member[a]|=one(i);w.member[b]|=one(a);
                s.initial=max(s.initial,w.n);
                return go(std::move(s),depth-1);
            }
        }
        if(value>0)return split(s,depth-1,option);
        return false;
    }
    bool split(const State& s,int d,Literal l){
        emit(l.eq?2:3);emit(l.u);emit(l.v);
        for(bool v:{true,false}){
            State x=s;l.set(x.w,v);
            if(!go(std::move(x),d))return false;
        }
        return true;
    }
    void extras(State& s,int type){
        World& w=s.w;
        int cut=w.n;
        if(type==1){marker(w);emit(9);w.upper_point();}
        if(type==2){
            for(int i=0;i<cut&&w.n<20;i++)build(w,one(i));
        }
        if(type==3){
            emit(8);w.limit_point();
            for(int i=0;i<cut&&w.n<20;i++)build(w,one(i));
        }
        if(type==4){
            w.normalize();
            for(int i=2;i<cut&&w.n<22;i++)if(w.members(i)){emit(7);emit(i);w.minimum(i);}
            emit(8);w.limit_point();
        }
        if(type==5) {
            int src=cut-1;
            for(int i=0;i<cut-1&&w.n<20;i++)
                build(w,one(src)|one(i),true);
        }
        if(type==6){emit(8);w.limit_point();emit(8);w.limit_point();}
        s.initial=w.n;
    }
    bool attempt(int basis,int n,int x,int extension,int md,int dep,int cap,bool want){
        code.clear();steps=0;budget=cap;mode=md;boost=0;
        State s;
        if(!basis){
            emit(want?2:1);s.w.generic();x=2;
        }else{
            emit(5);emit(1);emit(n);emit(x);
            s.w.finite(Hereditary,n);
        }
        Env a{};a[0]=x;
        if(want)s.bans.push_back({0,a,s.w.n});
        else affirm(s,0,a);
        extras(s,extension);
        bool ok=go(std::move(s),dep);
        return ok;
    }
    bool solve(int stage,string flags){
        int tries=stage==0?1:stage==1?3:stage==2?5:7;
        vector<int> types={0,1,2,3,4,5,6};
        bool none=flags.find('T')==string::npos;
        for(int z=0;z<tries;z++){
            int t=types[z];
            for(int md:stage<2?vector<int>{0,3}:vector<int>{0,3,1}){
                int depth=(stage==0?2:stage==1?4:stage==2?6:8);
                int cap=stage==0?100:stage==1?400:stage==2?1500:5000;
                if(none){
                    if(attempt(0,0,0,t,md,depth,cap,false))return true;
                }else{
                    if(t==0&&attempt(0,0,0,t,md,depth,cap,true))return true;
                    int count=0;
                    for(int x=0;x<=15;x++)if(x!=3&&x!=11&&flags[x]=='T'){
                        if(++count>(stage<=1?2:5))break;
                        int sz=max(x+1,stage==0?4:6);
                        if(attempt(1,sz,x,t,md,depth,cap,true))return true;
                        if(t==0&&stage>=1&&attempt(1,12+int(x>=12)*4,x,0,md,depth,cap,true))return true;
                    }
                }
            }
        }
        return false;
    }
};
#ifndef RAYO_CHASE_LIBRARY
int main(int argc,char**argv){
    if(argc<4)return 1;
    int stage=stoi(argv[1]),count=0,pass=0;size_t length=0;
    ifstream in(argv[2]);string name=argv[3],pre,kind,flags,s;
    ofstream proved(name+".yes",ios::binary),todo(name+".left");
    int id;
    while(in>>id>>pre>>kind>>flags>>s){
        Chase c;c.g=read_tree(s);++count;
        if(c.solve(stage,flags)){
            proved<<id<<" "<<c.code<<"\n";++pass;length+=c.code.size();
        }else todo<<id<<"\t"<<pre<<"\t"<<kind<<"\t"<<flags<<"\t"<<s<<"\n";
        if(count%1000==0){cerr<<count<<" "<<pass<<endl;proved.flush();todo.flush();}
    }
    cout<<name<<" checked "<<count<<" passed "<<pass<<" left "<<count-pass<<" bytes "<<length<<endl;
}
#endif
