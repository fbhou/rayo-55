// Focused proof search for the remaining alternations. Try one witness tuple
// at a time. Use ground disjunctions to direct binary proof-tree splits.
#define RAYO_CHASE_LIBRARY
#include "chase.cpp"
struct Focus : Chase {
    int totalQ[16]{};
    int tried=0,limit=0;
    bool alternatives=false;
    void setup(const string& s) {
        g=read_tree(s);
        for(int i=int(g.size())-1;i>=0;i--){
            totalQ[i]=g[i].end-g[i].begin;
            for(int j:g[i].children)totalQ[i]+=totalQ[j];
        }
    }
    int ground(int b,const Env& e,const World& w,Literal& option) const{
        auto& c=g[b];
        bool maybe=false;
        for(auto t:c.atoms){
            Literal a{e[t.left],e[t.right],t.eq};
            int st=a.known(w);
            if(st<0)return -1;
            if(!st){option=a;maybe=true;}
        }
        for(auto j:c.children){
            Literal o;
            int st=ground(j,e,w,o);
            if(st>0)return -1;
            if(!st){if(!maybe)option=o;maybe=true;}
        }
        return maybe?0:1;
    }
    // Enumerate syntactically eligible tuples. Check easy contradictions
    // using an instance from among the already named values first.
    template<class F>bool tuples(int b,const World& w,Env a,int v,int n,F& f)const{
        auto& c=g[b];
        if(v>=c.end)return f(a);
        for(int i=0;i<n;i++){
            if((w.same[i]&(one(i)-1))!=0)continue;
            a[v]=i;
            bool ok=true;
            for(auto r:c.atoms)if(r.left<=v&&r.right<=v){
                if(!Literal{a[r.left],a[r.right],r.eq}.known(w)||
                     Literal{a[r.left],a[r.right],r.eq}.known(w)<0){ok=false;break;}
            }
            if(ok&&tuples(b,w,a,v+1,n,f))return true;
        }
        return false;
    }
    bool possible(const World& w,int b,const Env& e,int n)const{
        auto& c=g[b];
        for(auto t:c.atoms)if(Literal{e[t.left],e[t.right],t.eq}.known(w)!=1)return false;
        for(int j:c.children){
            auto& d=g[j];
            if(totalQ[j]==d.end-d.begin){
                auto ok=[&](const Env& a){
                    Literal dummy;
                    return ground(j,a,w,dummy)==1;
                };
                if(tuples(j,w,e,d.begin,n,ok))return false;
            }else if(status(j,e,w)>0)return false;
        }
        return true;
    }
    bool branch(const State& s,int depth,Literal l) {
        emit(l.eq?2:3);emit(l.u);emit(l.v);
        for(bool b:{true,false}){
            State c=s;
            l.set(c.w,b);
            if(!search(std::move(c),depth))return false;
        }
        return true;
    }
    bool assumeSmall(State s,int depth,int i){
        s.small|=one(i);
        emit(5);emit(i);
        for(int j=0;j<2;j++){
            auto u=s;u.w.identify(i,j);
            if(!search(std::move(u),depth))return false;
        }
        int a=s.w.create();int b=s.w.create();
        s.w.member[a]|=one(i);s.w.member[b]|=one(a);
        return search(std::move(s),depth);
    }
    bool finite(State& s,int depth){
        auto& w=s.w;
        for(int i=0;i<w.n;i++)if((w.listed&one(i))&&__builtin_popcount(w.entries[i])<=4){
            for(Word z=w.members(i);z;z&=z-1){
                int j=least(z);
                if(w.same[j]&w.entries[i])continue;
                emit(6);emit(i);emit(j);emit(__builtin_popcount(w.entries[i]));
                for(Word a=w.entries[i];a;a&=a-1)emit(least(a));
                for(Word a=w.entries[i];a;a&=a-1){
                    auto u=s;u.w.identify(j,least(a));
                    if(!search(std::move(u),depth))return false;
                }
                return true;
            }
        }
        return false;
    }
    bool fireThen(const State& s,int ix,const Env& e,int depth) {
        auto& goal=s.bans[ix];
        const Block& p=g[goal.b];
        size_t pc=code.size();
        fire(ix,goal.b,e);
        for(int kid:p.children){
            State child;
            child.w=s.w;child.arbitrary=s.arbitrary;child.small=s.small;
            if(child.w.n+(g[kid].end-g[kid].begin)>=Capacity){code.resize(pc);return false;}
            if(alternatives)child.used=s.used;
            affirm(child,kid,e);
            if(!search(std::move(child),depth)){code.resize(pc);return false;}
        }
        return true;
    }
    bool tryTuple(const State& s,int ix,int depth) {
        const Goal& goal=s.bans[ix];auto& w=s.w;
        int b=goal.b;
        auto see=[&](const Env& e){
            if(++tried>limit)return true;
            if(!possible(w,b,e,w.n))return false;
            return fireThen(s,ix,e,depth);
        };
        return tuples(b,w,goal.vs,g[b].begin,w.n,see)&&tried<=limit;
    }
    bool search(State s,int depth){
        auto& w=s.w;
        if(++steps>budget||tried>limit||w.n>=Capacity-2)return false;
        w.normalize();
        if(w.absurd){emit(0);return true;}
        if(s.bans.empty())return false;
        Literal needed;
        vector<int> active;
        for(int j=0;j<(int)s.bans.size();j++){
            const auto& p=s.bans[j];
            if(totalQ[p.b]==0){
                Literal l;
                int k=ground(p.b,p.vs,w,l);
                if(k>0)return fireThen(s,j,p.vs,depth);
                if(!k)needed=l;
            }else if(status(p.b,p.vs,w)>=0)active.push_back(j);
        }
        if(needed.u>=0)return branch(s,depth,needed);
        if(active.empty())return false;
        size_t pc=code.size();
        // Equality with a member of a precise list is an exhaustive split.
        if(finite(s,depth))return true;
        code.resize(pc);
        for(int j:active)if(tryTuple(s,j,depth))return true;
        if(steps>=budget||tried>=limit)return false;
        Word relevant=0;
        for(int j:active){
            const auto& p=s.bans[j];
            for(int v=0;v<g[p.b].begin;v++)relevant|=one(p.vs[v]);
        }
        Word points=relevant | s.arbitrary;
        for(int kind=0;kind<mode;kind++){
            State m=s;
            auto& a=m.w;
            if(w.n>20)break;
            if(kind==0){
                for(Word u=points;u&&a.n<21;u&=u-1){
                    int v=least(u);if(v!=0)build(a,one(v));
                }
                marker(a);
            }else if(kind==1){
                for(Word u=points;u&&a.n<21;u&=u-1){
                    int v=least(u);build(a,one(build(a,one(v))));
                }
                if(a.n<23)build(a,points);
            }else if(kind==2){
                for(Word u=points|3;u&&a.n<21;u&=u-1)
                    for(Word v=u&(u-1);v&&a.n<21;v&=v-1)
                        build(a,one(least(u))|one(least(v)));
            }else if(kind==3){
                emit(8);a.limit_point();emit(9);a.upper_point();
                for(Word t=points;t&&a.n<22;t&=t-1)if(a.members(least(t))){
                    emit(7);emit(least(t));a.minimum(least(t));
                }
            }else if(kind==4){
                for(Word u=points;u&&a.n<21;u&=u-1)build(a,one(least(u)),true);
                if(a.n<22)build(a,points,true);
            }else if(kind==5){
                for(Word u=points;u&&a.n<21;u&=u-1){
                    int v=least(u);build(a,one(v)|one(build(a,one(v))));
                }
            }else if(kind==6){
                for(Word t=points;t&&a.n<21;t&=t-1){
                    int i=least(t);
                    emit(12);word(0);word(one(i));int v=a.create();a.subset[i]|=one(v);
                }
            }
            a.normalize();
            if(!a.absurd)for(int j:active)if(tryTuple(m,j,depth))return true;
            code.resize(pc);
            if(steps>=budget||tried>=limit)return false;
        }
        if(depth<=0)return false;
        for(Word u=s.arbitrary&~s.small;u;u&=u-1){
            int v=least(u);
            if(!(w.same[v]&3)&&((w.different[v]&3)||depth>=3)){
                if(assumeSmall(s,depth-1,v))return true;
                code.resize(pc);
            }
        }
        for(int z=0;z<3;z++)for(Word u=points;u;u&=u-1){
            int i=least(u);
            for(Word t=points|3;t;t&=t-1){
                int j=least(t);
                Literal l{z==1?j:i,z==1?i:j,z==0};
                if(i==j||l.known(w))continue;
                if(branch(s,depth-1,l))return true;
                code.resize(pc);
                if(steps>=budget||tried>=limit)return false;
            }
        }
        return false;
    }
    bool solveFocus(int stage,const string& flags){
        bool want=flags.find('T')!=string::npos;
        int count=0;
        for(int x=0;x<16;x++){
            if(!want&&x>0)break;
            if(want&&(x==3||x==11||flags[x]!='T'))continue;
            if(++count>(stage<=1?2:5))break;
            for(int sz=0;sz<=(want?1:0);sz++){
                code.clear();steps=0;tried=0;mode=stage==0?3:stage<=2?6:7;
                limit=stage==0?800:stage==1?5000:stage==2?50000:150000;
                budget=stage==0?150:stage==1?1000:stage==2?3000:12000;
                int dep=stage==0?0:stage==1?1:stage==2?2:4;
                State s;Env e{};
                if(want){
                    int n=max(x+1,sz?12:4);
                    if(sz&&x>=11)continue;
                    s.w.finite(Hereditary,n);e[0]=x;
                    s.bans.push_back({0,e,s.w.n});
                    emit(5);emit(1);emit(n);emit(x);
                }else{
                    s.w.generic();e[0]=2;emit(1);
                    affirm(s,0,e);
                }
                if(search(std::move(s),dep))return true;
            }
        }
        return false;
    }
};
#ifndef RAYO_FOCUS_LIBRARY
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int stage=stoi(argv[1]),count=0,pass=0;size_t length=0;
    ifstream in(argv[2]);string name=argv[3],pre,kind,flags,s;
    ofstream proved(name+".yes",ios::binary),todo(name+".left");
    int id;
    while(in>>id>>pre>>kind>>flags>>s){
        Focus c;c.setup(s);++count;
        if(c.solveFocus(stage,flags)){proved<<id<<" "<<c.code<<"\n";++pass;length+=c.code.size();}
        else todo<<id<<"\t"<<pre<<"\t"<<kind<<"\t"<<flags<<"\t"<<s<<"\n";
        if(count%250==0){cerr<<count<<" "<<pass<<endl;proved.flush();todo.flush();}
    }
    cout<<name<<" checked "<<count<<" passed "<<pass<<" left "<<count-pass<<" bytes "<<length<<endl;
}
#endif
