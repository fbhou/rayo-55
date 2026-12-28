// Sound, incomplete certificate search in standard well-founded sets.
// For each region B = exists locals (positive facts AND NOT children),
// truth uses constructed witnesses; falsity uses arbitrary locals.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include "format.hpp"
#include "replay.hpp"
using namespace std;
using namespace cert;
constexpr int H=24;
using Mask=unsigned;
inline Mask bit(int i){return 1u<<i;}
inline int first(Mask x){return __builtin_ctz(x);}
#define EACH(k,r) for(unsigned k=(r);k;k&=k-1)
struct Edge{int u,v; bool eq;};
struct Node {
    int begin,end,from,to;
    Mask children,seen;
    int parent,depth;
};
struct Facts {
    // The vertex 0 always denotes the empty set.
    int n=0, id[7]{},big=-1,pred=-1,top=-1;
    Mask live=0, exact=0, ord=0;
    Mask els[H]{}, no[H]{}, diff[H]{};
    Mask list[H]{}, sub[H]{}, disjoint[H]{};
    int point(){
        if(n>=H)abort();
        live |= bit(n);
        return n++;
    }
    void distinct(int i,int j){
        diff[i]|=bit(j);diff[j]|=bit(i);
    }
    void forbid(int i,int j){no[j]|=bit(i);}
    bool merge(int i,int j){
        if(i==j)return true;
        if(diff[i]&bit(j))return false;
        if(j<i)swap(i,j);
        // Keeping only one of the two defining lists in an equality
        // weakens the assumptions, which is safe in a refutation.
        if(exact&bit(j)){
            if(!(exact&bit(i)))list[i]=list[j];
            exact=(exact&~bit(j))|bit(i);
        }
        live^=bit(j);
        auto replace=[&](Mask &m){if(m&bit(j))m=(m&~bit(j))|bit(i);};
        els[i]|=els[j];no[i]|=no[j];diff[i]|=diff[j];
        sub[i]|=sub[j];disjoint[i]|=disjoint[j];
        EACH(z,live){
            int k=first(z);
            replace(els[k]);replace(no[k]);replace(diff[k]);
            replace(list[k]);replace(sub[k]);replace(disjoint[k]);
        }
        for(int &key:id)if(key==j)key=i;
        if(pred==j)pred=i;
        if(top==j)top=i;
        if(big==j)big=i;
        replace(ord);
        return true;
    }
    void base(int root){
        // -1: arbitrary finite ordinal m>=2.
        // 0,1,2,3: the ordinals. 4: {1}.
        int k=root<0?2:max(2,root+1);
        for(int i=0;i<k;i++){
            point();
            exact|=bit(i);
            if(i<=3){els[i]=bit(i)-1;ord|=bit(i);}
            else if(i==4)els[i]=bit(1);
            else abort();
        }
        for(int i=0;i<k;i++){
            list[i]=els[i];
            no[i]=live^els[i];diff[i]=live^bit(i);
        }
        if(root<0){
            int x=point();
            ord|=bit(x);
            els[x]=3;distinct(0,x);distinct(1,x);id[0]=x;
        }else id[0]=root;
    }
    void hf(int count){
        for(int i=0;i<count;i++){
            point();
            exact|=bit(i);
            els[i]=i;
            if(i==0 || i==1 || i==3 || i==11)ord|=bit(i);
        }
        for(int i=0;i<count;i++){
            list[i]=els[i];
            no[i]=live^els[i];
            diff[i]=live^bit(i);
        }
    }
    void line(int count){
        assert(count>=2);
        for(int i=0;i<count;i++){
            point();
            exact|=bit(i);ord|=bit(i);
            list[i]=els[i]=bit(i)-1;
        }
        for(int i=0;i<count;i++){
            no[i]=live^els[i];
            diff[i]=live^bit(i);
        }
        id[0]=count-1;
    }
    void ordlarge(int minimum){
        // x>=minimum; pred=x-1 may equal the largest known small ordinal.
        line(minimum);
        pred=point();top=point();id[0]=top;
        els[pred]=bit(minimum-1)-1;
        els[top]=(bit(minimum)-1)|bit(pred);
        ord|=bit(pred)|bit(top);
        if(!close(true))abort();
    }
    void envelope(){
        if(big<0){
            // V_lambda at a limit rank above all currently named sets.
            Mask old=live;
            big=point();els[big]=old;
            EACH(z,old){distinct(first(z),big);forbid(big,first(z));}
        }else{
            // An element of V_lambda above all named elements of V_lambda.
            int d=point();els[d]=els[big];
            EACH(z,live&~bit(d))distinct(d,first(z));
            EACH(z,els[big])forbid(d,first(z));
            els[big]|=bit(d);
        }
    }
    void cap(){
        // A new set containing every old name and every member of an
        // old name. Add a high marker to guarantee freshness.
        Mask old=live;
        int d=point();
        els[d]=sub[d]=old;
        EACH(z,old){distinct(first(z),d);forbid(d,first(z));}
        close(true);
    }
    // Complete only consequences valid for all assignments compatible
    // with the facts. Return false if they cannot be realized.
    bool close(bool refine=false){
        if(top>=0){
            // Any known element distinct from the predecessor belongs to it.
            els[pred]|=els[top]&diff[pred];
            els[top]|=els[pred];
        }
        Mask below[H];
        EACH(z,live){
            int i=first(z);
            EACH(s,sub[i]){
                els[i]|=els[first(s)];
                no[first(s)]|=no[i];
            }
            below[i]=els[i];
        }
        EACH(z,live){
            int w=first(z);
            if(below[w]&bit(w))return false;
            EACH(v,live){
                int u=first(v);
                if(below[u]&bit(w))below[u]|=below[w];
            }
        }
        EACH(o,ord)ord|=below[first(o)];
        EACH(z,live){
            int i=first(z);
            if((ord&bit(i))||i==big)els[i]=below[i];
            EACH(w,disjoint[i]){
                if(els[i]&els[first(w)])return false;
                no[i]|=els[first(w)];
            }
            if(top>=0 && (els[top]&bit(i)) && (below[i]&bit(pred)))return false;
            if((below[i]|diff[i])&bit(i))return false;
            if(els[i]&no[i])return false;
            EACH(s,below[i])distinct(i,first(s));
        }
        if(refine){
            EACH(z,live){
                int i=first(z);
                if(els[i])distinct(0,i);
                EACH(w,live){
                    int j=first(w);
                    if(els[i]&no[j])distinct(i,j);
                }
            }
            EACH(z,ord){
                int i=first(z);
                if(diff[i]&1)els[i]|=1;
                if((diff[i]&3)==3)els[i]|=3;
                if(els[i]&no[i])return false;
            }
            EACH(z,exact){
                int i=first(z);
                EACH(w,live){
                    int u=first(w);
                    if((list[i]&~diff[u])==0)no[i]|=bit(u);
                }
            }
        }
        return true;
    }
};

struct Solver {
    vector<unsigned> proof;
    template<typename... T> void note(T... words){
        (proof.push_back(unsigned(words)),...);
    }
    template<class F> bool attempt(F code){
        auto start=proof.size();
        if(code())return true;
        proof.resize(start);
        return false;
    }
    bool clash(){note(Clash);return true;}
    Node nodes[8];
    Edge edges[6];
    int count=0,q=0,k=0;
    long long calls=0;
    int stage=0;
    long long stop=0;
    int split_depth=0;
    void parse(const string &s){
        size_t p=0;
        q=0;k=0;count=0;
        while(p<s.size()){
            int i=count++;
            int parent=-1;
            if(i){if(s[p++]!='/')abort();parent=s[p++]-'0';nodes[parent].children|=bit(i);}
            Node &t=nodes[i];
            t.parent=parent;t.depth=i?nodes[parent].depth+1:0;
            t.children=t.seen=0;t.begin=q+1;
            q+=s[p++]-'0';t.end=q+1;
            if(s[p++]!=':')abort();
            t.from=k;
            while(p<s.size()&&s[p]!='/'){
                edges[k++]={s[p]-'0',s[p+2]-'0',s[p+1]=='='};
                p+=3;
            }
            t.to=k;
        }
        for(int i=count-1;i>=0;i--){
            auto &t=nodes[i];
            for(int j=t.from;j<t.to;j++)t.seen|=bit(edges[j].u)|bit(edges[j].v);
            EACH(z,t.children)t.seen|=nodes[first(z)].seen;
        }
        if(q>5||k>6||count>6)abort();
    }

    bool refute(int b,Facts f){
        return attempt([&]{return refutation(b,f);});
    }
    bool refutation(int b,Facts &f){
        if(++calls>stop)return false;
        const Node &t=nodes[b];
        for(int v=t.begin;v<t.end;v++)f.id[v]=f.point();
        for(int j=t.from;j<t.to;j++){
            auto [u,v,eq]=edges[j];
            int x=f.id[u],y=f.id[v];
            if(eq){
                if(!f.merge(x,y))return clash();
            }else f.els[y]|=bit(x);
        }
        if(stage>=8){
            // A child saying "y has a member" must fail, so y is 0.
            EACH(z,t.children){
                auto &c=nodes[first(z)];
                if(c.children || c.to!=c.from+1 || c.end!=c.begin+1)continue;
                auto [u,v,eq]=edges[c.from];
                if(!eq && u==c.begin && v<c.begin && !f.merge(0,f.id[v]))return clash();
            }
        }
        return incompatible(b,f,split_depth);
    }
    // If B contains not exists y (P and not C), a known tuple
    // satisfying P forces all the ground atomic conjuncts of C.
    int consequences(const Node &r, const Node &c, int t, Facts &f){
        if(t<r.end){
            EACH(z,f.live){
                f.id[t]=first(z);
                int change=consequences(r,c,t+1,f);
                if(change)return change;
            }
            return 0;
        }
        for(int j=r.from;j<r.to;j++){
            auto [u,v,eq]=edges[j];
            int x=f.id[u],y=f.id[v];
            if(eq ? x!=y : !(f.els[y]&bit(x)))return 0;
        }
        for(int j=c.from;j<c.to;j++){
            auto [u,v,eq]=edges[j];
            if(u>=c.begin||v>=c.begin)continue;
            int x=f.id[u],y=f.id[v];
            if(eq ? x==y : bool(f.els[y]&bit(x)))continue;
            note(Implication,&r-nodes);
            for(int z=r.begin;z<r.end;z++)note(f.id[z]);
            if(eq)return f.merge(x,y)?1:-1;
            f.els[y]|=bit(x);
            return 1;
        }
        return 0;
    }
    bool equal_branch(int b,Facts g,int u,int v,int left){
        return g.merge(u,v) ? incompatible(b,g,left) : clash();
    }
    bool split_empty(int b,const Facts &f,int u,int left){
        if(f.n>=H-6)return false;
        note(SplitEmpty,u,!!(f.ord&bit(u)));
        if(!equal_branch(b,f,u,0,left-1))return false;
        Facts g=f;g.distinct(0,u);
        if(g.ord&bit(u))g.els[u]|=1;
        else g.els[u]|=bit(g.point());
        return incompatible(b,g,left-1);
    }
    bool incompatible(int b,Facts &f,int left){
        if(++calls>stop)return false;
        if(!f.close(stage>=2))return clash();
        if(stage>=8&&!f.close(true))return clash();
        // Any element of a named finite set equals one of its listed
        // elements. New vertices can only be aliases of these here.
        EACH(z,f.exact){
            int i=first(z);
            Mask unknown=f.els[i]&~f.list[i];
            if(!unknown)continue;
            int u=first(unknown);
            note(FiniteChoice,i,u,f.list[i]);
            EACH(s,f.list[i]){
                if(!equal_branch(b,f,first(s),u,left))return false;
            }
            return true;
        }
        if(stage>=11){
            EACH(z,nodes[b].children){
                const auto &r=nodes[first(z)];
                if(r.children || r.end!=r.begin+2)continue;
                int lower=-1,upper=-1;
                bool ok=true;
                for(int j=r.from;j<r.to;j++){
                    auto [u,v,eq]=edges[j];
                    if(u<r.begin && v<r.begin){
                        int x=f.id[u],y=f.id[v];
                        if(eq ? x!=y : !(f.els[y]&bit(x)))ok=false;
                    }else if(!eq && u>=r.begin && v>=r.begin && lower<0)lower=j;
                    else if(!eq && u>=r.begin && v<r.begin && upper<0)upper=j;
                    else ok=false;
                }
                if(!ok||lower<0||upper<0||edges[lower].v!=edges[upper].u)continue;
                int v=f.id[edges[upper].v];
                if(v<=1)continue;
                note(TwoRanks,first(z));
                for(int i=0;i<=1;i++){
                    if(!equal_branch(b,f,i,v,left))return false;
                }
                return true;
            }
        }
        if(stage>=9){
            EACH(z,nodes[b].children){
                const auto &r=nodes[first(z)];
                if(!r.children && r.end==r.begin+2 && r.to==r.from+2){
                    for(int j=r.from;j<r.to;j++){
                        Edge e=edges[j],d=edges[2*r.from+1-j];
                        if(e.eq||d.eq||e.u<r.begin||e.v!=d.u||d.u<r.begin||d.v>=r.begin)continue;
                        // The absence of a length-two descent leaves only 0,1.
                        int v=f.id[d.v];
                        if(v<=1)break;
                        note(TwoRanks,first(z));
                        for(int i=0;i<=1;i++){
                            if(!equal_branch(b,f,i,v,left))return false;
                        }
                        return true;
                    }
                }
                if(__builtin_popcount(r.children)!=1||r.end-r.begin>3)continue;
                const Node &c=nodes[first(r.children)];
                if(c.to==c.from)continue;
                int change=consequences(r,c,r.begin,f);
                if(change<0)return clash();
                if(change>0)return incompatible(b,f,left);
            }
        }
        EACH(z,nodes[b].children){
            note(ByChild,first(z));
            if(prove(first(z),f))return true;
            proof.resize(proof.size()-2);
        }
        if(left && nodes[b].children && calls<stop){
            Mask names=0,vars=0;
            EACH(z,nodes[b].children)vars|=nodes[first(z)].seen;
            EACH(z,vars&(bit(nodes[b].end)-1))names|=bit(f.id[first(z)]);
            if(stage>=8)EACH(z,names&~f.exact){
                int u=first(z);
                if(!f.els[u]&&f.n<H-7){
                    return split_empty(b,f,u,left);
                }
            }
            // Split the unknown equality/edge relations between parameters.
            EACH(z,names&~f.exact){
                int u=first(z);
                EACH(w,names&~bit(u)){
                    int v=first(w);
                    if(!(f.diff[u]&bit(v))){
                        note(SplitEquality,u,v);
                        if(!equal_branch(b,f,u,v,left-1))return false;
                        Facts g=f;g.distinct(u,v);return incompatible(b,g,left-1);
                    }
                    if(((f.els[u]&bit(v))|(f.els[v]&bit(u)))==0){
                        if(!(f.no[u]&bit(v))){
                            note(SplitMember,v,u);
                            Facts g=f;g.els[u]|=bit(v);
                            if(!incompatible(b,g,left-1))return false;
                            g=f;g.forbid(v,u);
                            if((g.ord&bit(u))&&(g.ord&bit(v)))g.els[v]|=bit(u);
                            return incompatible(b,g,left-1);
                        }
                        if(!(f.no[v]&bit(u))){
                            note(SplitMember,u,v);
                            Facts g=f;g.els[v]|=bit(u);
                            if(!incompatible(b,g,left-1))return false;
                            g=f;g.forbid(u,v);return incompatible(b,g,left-1);
                        }
                    }
                }
                if(!f.els[u]){
                    return split_empty(b,f,u,left);
                }
            }
        }
        return false;
    }
    bool prove(int b,const Facts &f){
        return attempt([&]{return positive(b,f);});
    }
    bool positive(int b,const Facts &f){
        if(++calls>stop)return false;
        const Node &t=nodes[b];
        for(int j=t.from;j<t.to;j++){
            auto [u,v,eq]=edges[j];
            if(u>=t.begin||v>=t.begin)continue;
            int x=f.id[u],y=f.id[v];
            if(eq ? x!=y : !(f.els[y]&bit(x)))return false;
        }
        if(t.begin==t.end){
            EACH(z,t.children)
                if(!refute(first(z),f))return false;
            return true;
        }
        Facts g=f;
        if(stage>=8 && t.children){
            Mask involved=0;
            for(int j=t.from;j<t.to;j++){
                auto [u,v,eq]=edges[j];
                if(u>=t.begin && v<t.begin && !eq)involved|=bit(g.id[v]);
            }
            EACH(z,involved&~g.exact&~g.ord){
                int i=first(z);
                if(g.n>=H-8 || !g.els[i] || (g.els[i]&g.disjoint[i]))continue;
                int m=g.point();
                note(MinimalElement,i);
                g.els[i]|=bit(m);g.distinct(m,i);
                g.disjoint[m]|=bit(i);
                g.disjoint[i]|=bit(m);
            }
        }
        if(stage>=9 && stage!=11 && b!=0 && g.n<H-8 && t.children){
            note(UpperSet,UpperSet);
            g.cap();
            g.cap();
        }else if(stage>=6 && g.n<H-7 && (b!=0 || stage>=7)){
            note(LimitSet);
            g.envelope();
        }
        return witness(b,t.begin,g.n,g);
    }
    bool witness(int b,int var,int n,Facts &f){
        if(++calls>stop)return false;
        const Node &t=nodes[b];
        if(var==t.end){
            // Fresh vertices can be realized with private markers and
            // the required direct predecessors. Check acyclicity.
            Facts g=f;
            for(int j=t.from;j<t.to;j++){
                auto [u,v,eq]=edges[j];
                int x=g.id[u],y=g.id[v];
                if(y>=n&&!eq)g.els[y]|=bit(x);
            }
            if(stage>=10 && g.n>n && t.children){
                if(precise(b,g,n))return true;
                for(int i=n;i<g.n;i++)EACH(z,g.live&~bit(i)&~g.els[i]){
                    Facts more=g;more.els[i]|=bit(first(z));
                    if(precise(b,more,n))return true;
                }
            }
            for(int i=n;i<g.n;i++){
                EACH(z,g.live){
                    int j=first(z);
                    if(i!=j)g.distinct(i,j);
                    if(j<n)g.forbid(i,j);
                }
            }
            if(check_witness(b,g,n))return true;
            if(stage<3 || g.n==n || !t.children)return false;
            // Also try fresh sets containing all old points or selected
            // specific parameters. No side-effects on the input facts.
            Mask old=g.live&(bit(n)-1);
            Facts bigger=g;
            for(int i=n;i<g.n;i++)bigger.els[i]|=old;
            if(check_witness(b,bigger,n))return true;
            if(stage>=5){
                Facts cover=g,all=bigger;
                for(int i=n;i<g.n;i++)cover.sub[i]=all.sub[i]=old;
                if(check_witness(b,cover,n)||check_witness(b,all,n))return true;
            }
            if(stage>=4 && g.n>=n+2){
                array<int,6> perm;
                for(int i=0;i<g.n-n;i++)perm[i]=i+n;
                do{
                    Facts ordered=bigger;
                    Mask prev=0;
                    for(int i=0;i<g.n-n;i++){
                        int v=perm[i];
                        ordered.els[v]|=prev;
                        prev|=bit(v);
                    }
                    if(check_witness(b,ordered,n))return true;
                }while(calls<stop && next_permutation(perm.begin(),perm.begin()+(g.n-n)));
            }
            for(int i=n;i<g.n;i++)EACH(z,g.live&~bit(i)&~g.els[i]){
                if(calls>stop)return false;
                Facts more=g;
                more.els[i]|=bit(first(z));
                if(check_witness(b,more,n))return true;
            }
            return false;
        }
        // Choose a known object or a new high one. Equal new vertices
        // are not required, so are not tried.
        Mask choices=(f.live&(stage>=6?~0u:bit(n)-1))|bit(f.n);
        for(int j=t.from;j<t.to;j++){
            auto [u,v,eq]=edges[j];
            if(u>var||v>var)continue;
            if(eq){if(u==var||v==var)abort();continue;}
            if(u==var){
                int y=f.id[v];
                if(y<n)choices&=f.els[y];
            }else if(v==var){
                Mask allowed=bit(f.n);
                if(stage>=6)allowed|=f.live&~(bit(n)-1);
                int x=f.id[u];
                EACH(z,choices&~bit(f.n)){
                    int y=first(z);
                    if(f.els[y]&bit(x))allowed|=bit(y);
                }
                choices&=allowed;
            }
        }
        EACH(z,choices){
            int val=first(z);
            f.id[var]=val;
            if(val==f.n){
                f.point();
                if(witness(b,var+1,n,f))return true;
                f.live^=bit(--f.n);
            }else if(witness(b,var+1,n,f))return true;
        }
        return false;
    }
    void record_tuple(int b,const Facts &g,int n,bool high){
        note(Tuple,g.n-n,high);
        for(int v=nodes[b].begin;v<nodes[b].end;v++)note(g.id[v]);
        int cursor=g.n;
        for(int i=n;i<g.n;i++){
            int tags=0;
            if(high&&stage>=5&&g.n*2-n<=H-5){
                ++cursor;++tags;
                if(stage>=11&&cursor<H-7){++cursor;++tags;}
            }
            note(g.els[i],g.sub[i],tags);
        }
    }
    bool precise(int b,Facts g,int n){
        return attempt([&]{
            record_tuple(b,g,n,false);
            return use_exact(b,g,n);
        });
    }
    bool use_exact(int b,Facts &g,int n){
        // Finite (possibly coinciding) sets described by exact lists.
        if(++calls>stop)return false;
        for(int i=n;i<g.n;i++){
            g.exact|=bit(i);g.list[i]=g.els[i];
        }
        if(!g.close(true))return false;
        EACH(z,nodes[b].children)
            if(!refute(first(z),g))return false;
        return true;
    }
    bool check_witness(int b,Facts g,int n){
        return attempt([&]{
            record_tuple(b,g,n,true);
            return use_high(b,g,n);
        });
    }
    bool use_high(int b,Facts &g,int n){
        if(++calls>stop)return false;
        if(g.n>n&&!g.close(stage>=2))return false;
        if(stage>=5&&g.n>n&&g.n*2-n<=H-5){
            // Give every constructed set a private high marker,
            // disjoint from all earlier names and all other markers.
            int last=g.n;
            for(int i=n;i<last;i++){
                int tag=g.point();
                for(int j=0;j<tag;j++)if(g.live&bit(j)){
                    g.distinct(tag,j);
                    g.forbid(j,tag);
                    if(j!=i)g.forbid(tag,j);
                }
                g.els[i]|=bit(tag);
                if(!g.sub[i]){
                    g.exact|=bit(i);
                    g.list[i]=g.els[i];
                }
                if(stage>=11 && g.n<H-7){
                    // The tag is a singleton whose member is itself above
                    // all original objects and contains none of them.
                    int high=g.point();
                    g.els[tag]=g.list[tag]=bit(high);
                    g.exact|=bit(tag);
                    EACH(z,g.live&~bit(high)){
                        int j=first(z);
                        g.distinct(high,j);
                        g.forbid(j,high);
                        if(j!=tag)g.forbid(high,j);
                    }
                }
            }
        }else if(stage>=2){
            for(int i=n;i<g.n;i++)EACH(z,g.live){
                int j=first(z);
                if(!g.sub[i]&&!(g.els[i]&~g.diff[j]))g.forbid(j,i);
            }
        }
        EACH(z,nodes[b].children)
            if(!refute(first(z),g))return false;
        return true;
    }

    int decide(){
        proof.clear();
        stop=calls+1000000;
        split_depth=(stage==2?7:stage==9?6:stage>=8?5:stage==6||stage==7?3:stage>=3?4:0);
        if(stage!=1 && stage!=6 && stage!=7){
            if(stage==2)stop=calls+8000;
            if(stage==3)stop=calls+4000;
            if(stage==4||stage==5)stop=calls+20000;
            if(stage==8)stop=calls+50000;
            Facts f;f.base(-1);
            note(FailsEverywhere);
            if(refute(0,f))return 1;
            proof[0]=HoldsEverywhere;
            if(prove(0,f))return 2;
            if(stage==3)return 0;
        }
        if(stage>=6){
            proof.clear();
            int bound=(stage<=7?5:4);
            bool big=(stage==7||stage==8||stage==9);
            note(TailAndPoints,bound,big);
            bool all=true;
            for(int r=2;r<=bound;r++){
                Facts f;
                if(r==bound)f.ordlarge(bound);else f.line(r+1);
                if(big)f.envelope();
                stop=calls+(stage<=7?20000:stage==8?50000:stage==9?100000:150000);
                if(!refute(0,f)){all=false;break;}
            }
            if(all)return 1;
        }
        proof.clear();
        note(TwoExamples);
        int truths=0;
        auto example=[&](Kind kind,int n,int r,bool big=false){
            Facts f;
            if(kind==FiniteOrdinals)f.line(n);
            if(kind==Hereditary)f.hf(n);
            if(kind==WithSingletonOne)f.base(4);
            f.id[0]=r;
            if(big)f.envelope();
            note(kind,n,r,big);
            if(prove(0,f))return ++truths==2;
            proof.resize(proof.size()-4);
            return false;
        };
        if(stage==1){
            for(int r=0;r<9;r++){
                if(example(Hereditary,9,r))return 3;
                if(r>=3&&!truths)break;
            }
        }else if(stage==4||stage==5){
            for(int r:{0,1,2,3,4,8,11,7}){
                stop=calls+(stage==5?5000:2500);
                if(example(Hereditary,max(5,r+1),r))return 3;
            }
        }else if(stage>=6){
            const int cap=(stage<=7?5000:stage==8?20000:stage==9?100000:150000);
            for(int r=0;r<(stage>=10?4:6);r++){
                stop=calls+cap;
                if(example(FiniteOrdinals,max(2,r+1),r,stage==7))return 3;
            }
        }else{
            for(int r:{0,1,2,4,3}){
                if(example(r==4?WithSingletonOne:FiniteOrdinals,max(2,r+1),r))return 3;
            }
        }
        return 0;
    }
};

#ifndef RAYO_SEARCH_LIBRARY
int main(int argc,char**argv){
    if(argc!=3 && argc!=4)throw runtime_error("usage: reason candidates residual [proofs]");
    long long stats[4]{},total=0, words=0;
    ifstream src(argv[1]);ofstream dst(argv[2]);
    ofstream archive;
    if(argc==4)archive.open(argv[3],ios::binary);
    if(!src||!dst||(argc==4&&!archive))return 2;
    auto start=chrono::steady_clock::now();
    Solver solver;
    string s;
    while(src>>s){
        solver.parse(s);
        int result=0;
        for(int i=0;i<=11&&!result;i++){
            solver.stage=i;
            result=solver.decide();
        }
        stats[result]++;total++;
        if(!result)dst<<s<<"\n";
        else {
            try {cert::verify(s,solver.proof);}
            catch(const exception &e){
                cerr<<"Invalid proof: "<<s<<" at stage "<<solver.stage<<" "<<e.what()<<"\n";
                for(unsigned v:solver.proof)cerr<<v<<" ";
                cerr<<"\n";return 3;
            }
            words+=solver.proof.size();
        }
        if(argc==4){
            unsigned length=result?unsigned(solver.proof.size()):0;
            archive.write(reinterpret_cast<const char*>(&length),sizeof(length));
            archive.write(reinterpret_cast<const char*>(solver.proof.data()),length*sizeof(unsigned));
        }
    }
    dst.close();if(!dst||!src.eof())return 4;
    if(argc==4){archive.close();if(!archive)return 5;}
    cout<<argv[1]<<" "<<total<<" left "<<stats[0]<<" refuted "<<stats[1]<<" uniform "<<stats[2]
        <<" witnesses "<<stats[3]<<" words "<<words<<" time "
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    return 0;
}
#endif
