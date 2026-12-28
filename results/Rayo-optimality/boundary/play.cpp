// Optional one-sided game. A successful search supplies a winning
// truth (or falsity) strategy on the *unbounded* universe.
#include "../src/replay.hpp"
#include <vector>
#include <fstream>
#include <chrono>
#include <iostream>
using namespace std;
using namespace cert;
using V=uint16_t;
struct Position{
    int n=0;
    int val[6]{};
    V el[16]{},down[16]{},cover[16]{},minimalIn[16]{};
    unsigned exact=0;
    void make(int j,V direct){
        n=j+1;el[j]=direct;down[j]=direct;
        for(int i=0;i<j;i++)if(direct>>i&1)down[j]|=down[i];
    }
};
struct Game{
    struct Edge {int u,v,eq;};
    vector<Block> t;
    vector<Edge> atoms;
    int start[8],depth[8],q,core,m,k,budget,lim;
    bool augment=false,helpers=false,minimize=false;
    bool choose[6]{};
    int partial[6][64];
    int known[6]{};
    bool value(int b,int code){
        for(int j=0;j<int(t[b].atoms.size());j++)if(!(code>>(j+start[b])&1))return false;
        for(int d:t[b].children)if(value(d,code))return false;
        return true;
    }
    void parse(const string &s,bool positive,int move=0){
        t=read_tree(s);
        atoms.clear();
        q=0;
        for(size_t i=0;i<t.size();i++){
            start[i]=int(atoms.size());
            depth[i]=i?1+depth[t[i].parent]:0;
            for(auto e:t[i].atoms)atoms.push_back({e.left,e.right,e.eq});
            for(int j=t[i].begin;j<t[i].end;j++){
                q=j;choose[j]=((depth[i]%2)==0)==positive;
            }
        }
        k=int(atoms.size());
        if(k>6||q>4)throw logic_error("size");
        for(int i=1;i<q;i++)if((move>>(i-1)&1)&&choose[i]==choose[i+1]){
            for(auto &a:atoms){
                if(a.u==i||a.u==i+1)a.u=2*i+1-a.u;
                if(a.v==i||a.v==i+1)a.v=2*i+1-a.v;
            }
        }
        for(int i=0;i<=q;i++){
            known[i]=0;
            for(int j=0;j<k;j++)
                if(atoms[j].u<=i&&atoms[j].v<=i)known[i]|=1<<j;
            fill_n(partial[i],1<<k,0);
            for(int z=0;z<(1<<k);z++){
                partial[i][z&known[i]]|=(value(0,z)==positive)?1:2;
            }
        }
    }
    bool follow(int v,Position &p,int number,int mask){
        if(--budget<0)return false;
        p.val[v]=number;
        for(unsigned w=known[v]^known[v-1];w;w&=w-1){
            int j=least(w);
            auto [u,r,eq]=atoms[j];
            int a=p.val[u],b=p.val[r];
            if(eq?a==b:bool(p.el[b]>>a&1))mask|=1<<j;
        }
        int res=partial[v][mask];
        if(res!=3)return res==1;
        if(helpers && !choose[v] && choose[v+1] && p.n<=10){
            // An exact singleton whose relation to all old points
            // is known. The roots used in this option have no V-limit.
            Position t=p;
            int i=t.n;
            if(can_form(t,1u<<number)){
                t.make(i,1u<<number);
                t.exact|=1u<<i;
                return play(v+1,t,mask);
            }
        }
        return play(v+1,p,mask);
    }
    bool can_form(const Position &p,unsigned below){
        unsigned rest=(1u<<p.n)-1;
        rest &= ~p.exact;
        if(lim>=0)return false;
        if(m>=0&&below&&!(below&1))rest&=~(1u<<m);
        for(unsigned z=below;z;z&=z-1)rest&=~(p.down[least(z)]|z);
        if(rest)return false;
        for(unsigned z=p.exact;z;z&=z-1)if(below==p.el[least(z)])return false;
        return true;
    }
    bool consistent(Position &p,V toAdd){
        int id=p.n-1;
        V lower=p.down[id];
        if(toAdd&lower)return false;
        for(int j=0;j<id;j++){
            if((toAdd>>j&1)||(p.down[j]&toAdd)){
                p.down[j]|=lower|(1<<id);
                if(toAdd>>j&1)p.el[j]|=1<<id;
            }
        }
        if(m>=0){
            // m is an ordinal with at least 0,1,2. Elements of m form
            // a transitive linear order, even when new points are named.
            V orders=p.el[m]|(1<<m);
            for(unsigned w=orders;w;w&=w-1){
                int i=least(w);
                if(p.down[i]!=p.el[i])return false;
                for(unsigned z=orders;z;z&=z-1){
                    int j=least(z);
                    if(i!=j&&!(p.el[i]>>j&1)&&!(p.el[j]>>i&1))return false;
                }
                unsigned expected=(1u<<m)-1;
                if(i>=core && (p.el[i]&expected)!=expected)return false;
            }
        }
        if(lim>=0 && p.down[lim]!=p.el[lim])return false;
        for(int j=0;j<p.n;++j)for(unsigned w=p.minimalIn[j];w;w&=w-1)
            if(p.down[j]&p.el[least(w)])return false;
        return true;
    }
    // If an outsider has precisely the named members of a closed point,
    // it has at least one unlisted member, by Extensionality.
    bool needs_extra(const Position &p,int i){
        for(unsigned w=p.exact;w;w&=w-1)
            if(p.el[i]==p.el[least(w)])return true;
        return false;
    }
    bool outside(int v,Position &p,int old,int mask,int more){
        int target=p.n-1;
        if(v==q||!more||p.n>=12||!needs_extra(p,target))return follow(v,p,old,mask);
        if(--budget<0)return false;
        unsigned all=(1u<<p.n)-1;
        unsigned targets=all&~p.exact&~(1u<<target);
        for(unsigned plus=0;;plus=(plus-targets)&targets){
            unsigned up=plus|(1u<<target),allow=all&~up;
            for(unsigned below=0;;below=(below-allow)&allow){
                Position ext=p;ext.make(p.n,below);
                if(consistent(ext,up)&&!outside(v,ext,old,mask,more-1))return false;
                if(below==allow)break;
            }
            if(plus==targets)break;
        }
        return true;
    }
    // Pick the least-rank element of a named nonempty set. Its type
    // need not be known, so the response must win for every possibility.
    bool minimum(int v,const Position &p,int mask,int s){
        if((p.exact>>s)&1 || (!p.el[s] && s==0))return false;
        for(unsigned w=p.el[s];w;w&=w-1){
            int i=least(w);
            if(p.down[i]&p.el[s])continue;
            Position q=p;q.minimalIn[i]|=1u<<s;
            if(!follow(v,q,i,mask))return false;
        }
        unsigned all=(1u<<p.n)-1;
        unsigned targets=all&~p.exact&~(1u<<s);
        for(unsigned plus=0;;plus=(plus-targets)&targets){
            unsigned up=plus|(1u<<s),allow=all&~up;
            for(unsigned below=0;;below=(below-allow)&allow){
                Position ext=p;ext.make(p.n,below);
                ext.minimalIn[p.n]|=1u<<s;
                if(consistent(ext,up)&&!follow(v,ext,p.n,mask))return false;
                if(below==allow)break;
            }
            if(plus==targets)break;
        }
        return true;
    }
    bool play(int v,Position &p,int mask){
        if(v>q||budget<0)return false;
        bool e=choose[v];
        for(int i=0;i<p.n;i++){
            if(follow(v,p,i,mask)==e)return e;
            if(budget<0)return false;
        }
        // The answering player may choose a fresh high object with any
        // desired named members. For universal challenges also allow new
        // members of non-core sets, including the variable root m.
        unsigned all=(1u<<p.n)-1;
        const bool below_limit=lim>=0&&((p.el[lim]|(1u<<lim))==all);
        unsigned targets=e?(below_limit?(1u<<lim):0):(all&~p.exact);
        unsigned cover=0;
        for(int j=0;j<p.n;j++)if(p.cover[j])cover|=1u<<j;
        targets&=~cover;
        if(v==q){
            unsigned relevant=0;
            for(auto a:atoms){
                if(a.u==v&&a.v<v)relevant|=1u<<p.val[a.v];
                if(a.v==v&&a.u<v)relevant|=1u<<p.val[a.u];
            }
            // Project the last point onto the directly tested edges.
            // Dropping other edges can always preserve acyclicity.
            if(!cover)targets &= relevant;
            all &= relevant;
        }
        for(unsigned plus=targets;;plus=(plus-1)&targets){
            unsigned final=plus;
            if(!e)for(unsigned f=cover;f;f&=f-1)
                if(p.cover[least(f)]&final)final|=1u<<least(f);
            unsigned allow=all&~final;
            if(e&&v!=q&&p.n>=14)return false;
            for(unsigned below=allow;;below=(below-1)&allow){
                Position ext=p;ext.make(p.n,below);
                if(!e&&v==q){
                    if(ext.down[p.n]&final){
                        if(!below)break;
                        continue;
                    }
                    for(int j=0;j<p.n;++j)if(final>>j&1)ext.el[j]|=1u<<p.n;
                    bool fail=false;
                    // If i is minimal in A, the new point cannot be
                    // simultaneously a member of i and a member of A.
                    // A larger member of A containing i is allowed.
                    for(int i=0;i<p.n;++i)if((final>>i)&1 && (p.minimalIn[i]&final))fail=true;
                    if(fail){
                        if(!below)break;
                        continue;
                    }
                }else if(!e&&!consistent(ext,final)){
                    if(!below)break;
                    continue;
                }
                if(e){
                    if(final&&!consistent(ext,final)){
                        if(!below)break;
                        continue;
                    }
                    if(v==q){
                        if(follow(v,ext,p.n,mask))return true;
                    }else{
                        // Also try the exact finite set of named lower
                        // points when it cannot coincide with an old name
                        // or have an unknown edge to an old set.
                        unsigned open=((1u<<p.n)-1)&~p.exact;
                        unsigned under=ext.down[p.n];
                        if(m>=0&&below&&!(below&1))open&=~(1u<<m); // nonordinal
                        if(lim>=0 && final)open&=~(1u<<lim);
                        bool possible=!(open&~under);
                        for(unsigned w=p.exact;w;w&=w-1)
                            if(below==p.el[least(w)])possible=false;
                        if(possible){
                            Position y=ext;
                            y.exact|=1u<<p.n;
                            if(follow(v,y,p.n,mask))return true;
                        }
                        // The fresh set contains the selected old points
                        // and its own private marker, optionally also all
                        // unnamed elements of the previous sets.
                        int tag=ext.n;
                        ext.make(tag,0);
                        ext.el[p.n]|=1u<<tag;
                        ext.down[p.n]|=1u<<tag;
                        if(final)ext.el[lim]|=1u<<tag,ext.down[lim]|=1u<<tag;
                        ext.exact|=1u<<p.n;
                        if(follow(v,ext,p.n,mask))return true;
                        if(!final){
                            ext.exact^=1u<<p.n;ext.cover[p.n]=(1u<<p.n)-1;
                            if(follow(v,ext,p.n,mask))return true;
                        }
                    }
                }else if(!outside(v,ext,p.n,mask,augment?2:0))return false;
                if(budget<0)return false;
                if(!below)break;
            }
            if(!plus)break;
        }
        if(minimize&&e&&v<q&&p.n<10&&budget>0)
            for(int j=1;j<p.n;j++){
                if(minimum(v,p,mask,j))return true;
                if(budget<0)break;
            }
        return !e;
    }
    bool begin(int x,int fin,int cap,bool large=false){
        Position p;
        core=fin;m=x<0?(x==-1?3:-x-1):-1;
        const int extra[]={8,16,24,9,10,4,2};
        const int small[]={2,4,5,6};
        for(int i=0;i<fin;i++)p.make(i,i<4?(1<<i)-1:(x<0?extra[i-4]:small[i-4]));
        p.val[0]=x<0?m:x;
        p.exact=(1u<<fin)-1;
        if(m>=0)p.exact^=1<<m;
        lim=large?p.n:-1;
        if(lim>=0)p.make(lim,(1<<lim)-1);
        budget=cap;
        return play(1,p,0);
    }
    int solve(const string &s,int cap){
        for(int phase=0;phase<(cap>100000?9:1);phase++){
            helpers=phase==2||phase==6||phase==7;
            augment=phase==3||phase==4||phase==6;
            minimize=phase==4||phase==5||phase>=7;
            int order=phase==1||phase==6||phase==8?7:0;
            parse(s,false,order);
            if(begin(-2,2,cap)||begin(-3,3,cap)||begin(-1,4,cap))return 3;
            if(phase==0&&!augment&&(begin(-1,6,cap)||begin(-1,7,cap)))return 3;
            parse(s,true,order);
            if(begin(0,1,cap)||begin(1,2,cap)||begin(2,3,cap)||begin(2,3,cap,true))return 1;
            if(begin(-1,4,cap)||begin(-1,4,cap,true))return 2;
            if(phase==0&&(begin(0,4,cap)||begin(1,4,cap)||begin(2,4,cap)||
                          begin(4,6,cap)||begin(2,7,cap)))return 4;
        }
        return 0;
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 1;
    ifstream src(argv[1]);ofstream dst(argv[2]);
    auto t=chrono::steady_clock::now();
    int stats[5]{};
    Game g;
    string s;
    while(src>>s){
        int r=g.solve(s,stoi(argv[3]));
        stats[r]++;
        if(!r)dst<<s<<'\n';
    }
    for(auto x:stats)cout<<x<<" ";
    cout<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
    return !dst||!src.eof();
}
