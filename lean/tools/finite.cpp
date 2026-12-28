// Search for a small alternative input, and verify its universal moves
// symbolically. The finite evaluation here only ranks candidate witnesses.
#define RAYO_TERMS_LIBRARY
#include "terms.cpp"
using namespace std;
struct Finite : Terms {
    bool ex[10]{};
    int firstA=0,last=0,level=0;
    Env chosen{};
    int visits=0;
    void parse4(const string& text){
        setup(text);bool pos[20]{};pos[0]=true;
        for(int i=0;i<(int)g.size();++i){
            auto& u=g[i];
            for(int j=u.begin;j<u.end;j++)ex[j]=pos[i];
            last=max(last,u.end-1);
            for(int j:u.children)pos[j]=!pos[i];
        }
        firstA=1;while(firstA<=last&&ex[firstA])++firstA;
    }
    bool eval(int b,const Env& a)const{
        const auto& c=g[b];
        for(auto l:c.atoms){
            const int i=a[l.left],j=a[l.right];
            if(!(l.eq ? i==j : i<16&&((j>>i)&1)))return false;
        }
        for(int i:c.children)if(eval(i,a))return false;
        return true;
    }
    bool sample(int v,Env& a,int n)const{
        if(v>last)return eval(0,a);
        for(int i=0;i<n;i++){
            a[v]=i;
            if(sample(v+1,a,n)==ex[v])return ex[v];
        }
        return !ex[v];
    }
    bool force(State& s,int idx,const Env& a,int depth);
    bool splitAt(const State& s,Literal l,int depth){
        emit(l.eq?2:3);emit(l.u);emit(l.v);
        for(bool p:{true,false}){
            State sc=s;l.set(sc.w,p);
            if(!derive(std::move(sc),depth))return false;
        }
        return true;
    }
    bool finiteStep(State& s,int i,int j,int depth){
        auto& w=s.w;
        emit(6);emit(i);emit(j);emit(__builtin_popcount(w.entries[i]));
        for(Word a=w.entries[i];a;a&=a-1)emit(least(a));
        for(Word a=w.entries[i];a;a&=a-1){
            State ns=s;ns.w.identify(j,least(a));
            if(!derive(std::move(ns),depth))return false;
        }
        return true;
    }
    bool newMember(State& s,int i,int depth){
        emit(4);emit(i);
        auto lo=s;lo.w.identify(i,0);
        if(!derive(std::move(lo),depth))return false;
        auto hi=s;
        hi.w.different_points(i,0);
        hi.w.member[hi.w.create()]|=one(i);
        hi.small|=one(i);
        return derive(std::move(hi),depth);
    }
    struct Decision {
        int weight=1000000;Literal opt;
        void see(Literal l,int w){if(w<weight){opt=l;weight=w;}}
    };

    template<class F>
    bool instantiate(const State& s,int b,Env a,int v,F& f){
        if(v>=g[b].end)return f(a);
        if(v<firstA&&chosen[v]>=0){a[v]=chosen[v];return instantiate(s,b,a,v+1,f);}
        for(int i=0;i<s.w.n;i++){
            if((s.w.same[i]&(one(i)-1))!=0)continue;
            a[v]=i;
            bool ok=true;
            for(auto e:g[b].atoms)if(e.left<=v&&e.right<=v&&
                    Literal{a[e.left],a[e.right],e.eq}.known(s.w)<0){ok=false;break;}
            if(ok&&instantiate(s,b,a,v+1,f))return true;
        }
        return false;
    }
    bool derive(State s,int depth){
        World& w=s.w;
        if(++steps>budget||w.n>Capacity-4||++visits>50000)return false;
        w.normalize();
        if(w.absurd){emit(0);return true;}
        if(s.bans.empty())return false;
        size_t pc=code.size();
        for(int i=0;i<w.n;i++)if(w.listed&one(i)){
            for(Word z=w.members(i);z;z&=z-1){
                int j=least(z);
                if(w.same[j]&w.entries[i])continue;
                return finiteStep(s,i,j,depth);
            }
        }
        Literal turn;
        vector<int> act;
        for(int ix=0;ix<(int)s.bans.size();ix++){
            auto& p=s.bans[ix];int b=p.b;
            if(!totalQ[b]){
                Literal l;
                int st=ground(b,p.vs,w,l);
                if(st>0)return force(s,ix,p.vs,depth);
                if(!st)turn=l;
            }else act.push_back(ix);
        }
        if(turn.u>=0)return splitAt(s,turn,depth);
        Decision dec;
        for(int ix:act){
            const auto& p=s.bans[ix];int b=p.b;
            auto tryIt=[&](const Env& a){
                const auto& z=g[b];
                bool assigned=(totalQ[b]==z.end-z.begin);
                int weight=0;
                Literal lit;
                for(auto l:z.atoms){
                    Literal t{a[l.left],a[l.right],l.eq};
                    int st=t.known(w);
                    if(st<0)return false;
                    if(st==0){++weight;lit=t;}
                }
                for(int kid:z.children)if(!totalQ[kid]){
                    Literal opt;int st=ground(kid,a,w,opt);
                    if(st>0)return false;
                    if(!st){++weight;lit=opt;}
                }
                if(weight>0){
                    int extra=(lit.eq?0:1)+int(lit.u>=s.initial&&lit.v>=s.initial)*5;
                    dec.see(lit,100*weight+extra);
                    return false;
                }
                if(!assigned && !possible(w,b,a,w.n))return false;
                if(force(s,ix,a,depth))return true;
                code.resize(pc);
                return false;
            };
            if(instantiate(s,b,p.vs,g[b].begin,tryIt))return true;
        }
        if(steps>budget||visits>50000||depth<=0)return false;
        // Whenever the member type is unknown, try a new member in the
        // nonempty branch. Do not assume that all members have names.
        if(depth>=2){
            for(Word u=s.arbitrary&~s.small;u;u&=u-1){
                int j=least(u);
                if((w.same[j]&w.listed)||w.members(j))continue;
                if(newMember(s,j,depth-1))return true;
                code.resize(pc);
            }
        }
        if(dec.opt.u>=0){
            if(splitAt(s,dec.opt,depth-1))return true;
            code.resize(pc);
        }
        if(depth>=2&&level>0){
            for(Word u=s.arbitrary;u;u&=u-1){
                int j=least(u);
                if(w.same[j]&w.listed)continue;
                auto ns=s;
                int a=sing(ns.w,j);pair(ns.w,x,a);
                ns.arbitrary&=~one(j);
                if(derive(std::move(ns),depth-2))return true;
                code.resize(pc);
            }
        }
        return false;
    }
    bool find(Env a,int v,int n){
        if(visits>50000)return false;
        if(v==firstA){
            if(!sample(v,a,n))return false;
            State s;
            start(s,a[0],n,true);
            if(s.w.n>=Capacity-3)return false;
            chosen=a;
            steps=0;budget=level==0?220:800;
            return derive(std::move(s),level==0?3:5);
        }
        for(int i=0;i<n;i++){
            a[v]=i;
            if(find(a,v+1,n))return true;
        }
        return false;
    }
    bool solveFinite(int stage){
        level=stage;
        for(int n:{4,8,12,16})for(int x0:{0,1,3,2,4,5,6,7,8,9,10,12,13,14,15}){
            if(x0>=n||visits>50000)continue;
            Env a{};a[0]=x0;
            if(find(a,1,n))return true;
        }
        return false;
    }
};
bool Finite::force(State& s,int idx,const Env& e,int depth){
    auto& p=s.bans[idx];int b=p.b;
    fire(idx,b,e);
    for(int kid:g[b].children){
        State u;u.w=s.w;u.initial=s.initial;u.arbitrary=s.arbitrary;u.small=s.small;
        if(u.w.n+g[kid].end-g[kid].begin>=Capacity)return false;
        affirm(u,kid,e);
        if(!derive(std::move(u),depth))return false;
    }
    return true;
}
#ifndef RAYO_FINITE_LIBRARY
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int stage=stoi(argv[1]),count=0,pass=0;size_t length=0;
    ifstream in(argv[2]);string name=argv[3],s;
    ofstream proved(name+".yes",ios::binary),todo(name+".left");
    int id;
    while(in>>id>>s){
        Finite c;c.parse4(s);++count;
        if(c.solveFinite(stage)){proved<<id<<" "<<c.code<<"\n";++pass;length+=c.code.size();}
        else todo<<id<<" "<<s<<"\n";
        if(count%100==0){cerr<<count<<" "<<pass<<endl;proved.flush();todo.flush();}
    }
    cout<<name<<" checked "<<count<<" passed "<<pass<<" left "<<count-pass<<" bytes "<<length<<endl;
}
#endif
