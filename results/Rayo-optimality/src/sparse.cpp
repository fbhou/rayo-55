// Enumerate formulas after commuting conjunctions and existential
// quantifiers within each region between negations.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int MAX=7;
struct Atom { int u,v; bool eq; };
struct Block {
    int parent=-1,dep=0,anc=1,local=0,scope=0,count=0,kids=0;
    int begin=0,end=0;
    vector<Atom> options;
};
struct Shape {
    int k,q,r;
    Block a[MAX];
    int binder[MAX];
    Atom edge[MAX];
    int owner[MAX];
    U stats[20]{};
    ofstream out;

    bool reaches(int child,int ancestor) const {return a[child].anc>>ancestor &1;}
    void emit(){
        ++stats[10];
        if(!out.is_open())return;
        for(int i=0;i<=r;i++){
            if(i)out<<"/"<<a[i].parent;
            out<<a[i].local<<':';
            for(int j=a[i].begin;j<a[i].end;j++){
                auto e=edge[j];
                out<<e.u<<(e.eq?'=':'@')<<e.v;
            }
        }
        out<<'\n';
    }
    void check(){
        ++stats[0];
        int appear=0;
        for(int j=0;j<k;j++)appear|=(1<<edge[j].u)|(1<<edge[j].v);
        if(appear!=(1<<(q+1))-1)return;
        ++stats[1];
        int component=1;
        for(int step=0;step<q;step++){
            int old=component;
            for(int j=0;j<k;j++){
                int uv=(1<<edge[j].u)|(1<<edge[j].v);
                if(uv&component)component|=uv;
            }
            if(component==old)break;
        }
        if(component!=appear)return;
        ++stats[2];
        // Sort variables with a common binder by their incidence counts.
        U profile[MAX]{};
        int deg[MAX]{},only[MAX]{};
        for(int j=0;j<k;j++){
            int i=owner[j];
            auto [u,v,eq]=edge[j];
            profile[u]+=U(1)<<(9*i+(eq?6:0));
            profile[v]+=U(1)<<(9*i+(eq?6:3));
            deg[u]++;deg[v]++;only[u]=only[v]=j;
        }
        for(int v=2;v<=q;v++)if(binder[v]==binder[v-1] && profile[v]>profile[v-1])return;
        ++stats[3];
        // The free variable cannot occur monotonically just as a set.
        for(int v=0;v<=q;v++){
            int d=binder[v],asL=0,asR=0,asEq=0,posR=0,localR=0;
            bool positive=false,negative=false;
            for(int j=0;j<k;j++){
                auto [u,w,eq]=edge[j];
                if(v!=u&&v!=w)continue;
                int o=owner[j];
                bool pos=(a[o].dep-a[d].dep)%2==0;
                positive|=pos;negative|=!pos;
                if(eq){asEq++;continue;}
                if(v==u)asL++;
                else {asR++;posR+=pos;localR+=(o==d);}
            }
            if(v==0){
                if(!asL&&!asEq&&!(positive&&negative))return;
                continue;
            }
            if(!asL&&!asEq){
                if(!posR)return;  // empty set
                if(posR==localR && (posR==1||!negative))return;
            }
            if(deg[v]==1){
                int j=only[v];auto [u,w,eq]=edge[j];
                int other=v==w?u:w;
                if(reaches(d,binder[other])){
                    if(eq||!positive||v==w)return;
                }
            }
        }
        ++stats[4];
        // Consistency of the conjunction of positive ancestor atoms.
        for(int i=0;i<=r;i++){
            int reach[MAX]{};
            int eq[MAX];
            for(int w=0;w<=q;w++)eq[w]=1<<w;
            int seen=0;
            for(int j=0;j<a[i].end;j++)if(reaches(i,owner[j])){
                auto [u,v,same]=edge[j];
                if(same){
                    if(eq[u]&eq[v])return;
                    int m=eq[u]|eq[v];
                    for(int w=0;w<=q;w++)if(eq[w]&m)eq[w]=m;
                }
                seen |= 1<<j;
            }
            for(int j=0;j<a[i].end;j++)if((seen>>j&1)&&!edge[j].eq){
                int u=edge[j].u,v=edge[j].v;
                // Coinciding ancestor atoms after a descendant equality
                // cannot be deleted at the ancestor. Delete only an atom
                // of the block currently checked.
                if((reach[u]&eq[v]) && owner[j]==i)return;
                for(int w=0;w<=q;w++)if(eq[w]==eq[u])reach[w]|=eq[v];
            }
            for(int w=0;w<=q;w++)for(int u=0;u<=q;u++)
                if(reach[u]>>w&1)reach[u]|=reach[w];
            for(int v=0;v<=q;v++)if(reach[v]>>v&1)return;
        }
        ++stats[5];
        // Levels differing by one for membership and equal for equality.
        int h[MAX]{};int known=1;bool stratified=true;
        for(int step=0;step<=q;step++){
            int old=known;
            for(int j=0;j<k;j++){
                auto [u,v,same]=edge[j];
                if(known>>u&1){
                    if((known>>v&1)&&h[v]!=h[u]+!same)stratified=false;
                    h[v]=h[u]+!same;known |=1<<v;
                }else if(known>>v&1){
                    h[u]=h[v]-!same;known|=1<<u;
                }
            }
            if(old==known)break;
        }
        if(stratified && *min_element(h,h+q+1)>=-2)return;
        ++stats[6];
        emit();
    }
    void edges(int j,int at){
        if(j==k){check();return;}
        const auto &opt=a[owner[j]].options;
        int end=int(opt.size())-(a[owner[j]].end-j)+1;
        for(int i=at;i<end;i++){
            edge[j]=opt[i];
            edges(j+1,(j+1==a[owner[j]].end)?0:i+1);
        }
    }
    void sizes(int i,int used){
        if(i>r){
            if(used!=k)return;
            edges(0,0);return;
        }
        auto &s=a[i];
        s.begin=used;
        int low=int(s.kids==0 || (i && s.kids==1 && !s.local));
        int upper=min(int(s.options.size()),k-used);
        for(int l=low;l<=upper;l++){
            s.count=l;
            s.end=used+l;
            for(int j=s.begin;j<s.end;j++)owner[j]=i;
            sizes(i+1,used+l);
        }
    }
    void allocation(int i,int used){
        if(i>=MAX)abort();
        if(i>r){
            if(used==q)sizes(0,0);
            return;
        }
        auto &s=a[i];
        int par=i? a[s.parent].scope : 1;
        for(int n=0;n+used<=q;n++){
            s.local=n;
            s.scope=par|(((1<<n)-1)<<(used+1));
            for(int j=used+1;j<=used+n;j++)binder[j]=i;
            s.options.clear();
            for(int u=0;u<=q;u++)if(s.scope>>u&1)
                for(int w=0;w<=q;w++)if((s.scope>>w&1)&&u!=w){
                    s.options.push_back({u,w,false});
                    if(u<w && (par>>u&1) && (par>>w&1))s.options.push_back({u,w,true});
                }
            allocation(i+1,used+n);
        }
    }
    void shapes(int i){
        if(i>r){
            int leaves=0;
            for(int j=0;j<=r;j++)leaves+=(!a[j].kids);
            if(leaves<=k)allocation(0,0);
            return;
        }
        for(int par=i-1;par>=0;par=a[par].parent){
            a[i].parent=par;a[i].dep=a[par].dep+1;
            a[i].anc=a[par].anc|(1<<i);
            a[par].kids++;
            shapes(i+1);
            a[par].kids--;
        }
    }
    void run(int Q,int K,int R,string filename){
        const bool boundary=Q==4 && ((K==6&&R==2)||(K==5&&R==4));
        if(!boundary && (Q<4||Q>5||K<Q||K>5||R<1||R>5||6*K+4*Q+3*R>57))
            throw invalid_argument("dimensions out of range");
        k=K;q=Q;r=R;
        binder[0]=0;
        if(!filename.empty()){
            out.open(filename);if(!out)throw runtime_error("output file");
        }
        shapes(1);
        if(!filename.empty()){
            out.close();if(!out)throw runtime_error("write failed");
        }
        cout<<q<<k<<r;
        for(int i=0;i<=5;i++)cout<<" "<<stats[i];
        cout<<" "<<stats[10];
        cout<<endl;
    }
};
int main(int argc,char**argv){
    if(argc>=4){
        Shape s;
        s.run(stoi(argv[1]),stoi(argv[2]),stoi(argv[3]),argc>=5?argv[4]:"");
    }else{
        for(int q=4;q<=5;q++)for(int k=q;k<=5;k++)for(int r=1;6*k+4*q+3*r<=57;r++){
            Shape s;
            s.run(q,k,r,"");
        }
    }
}
