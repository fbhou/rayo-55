// Independent graph-first coverage test. No use of sparse.cpp.
// Generate connected multigraphs first. Distribute their edges over a
// plane tree of scopes. Compare the actual strings, including multiplicity.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=7;
struct Mark {
    int zone, a, b, eq;
    int order()const {return ((zone*N+a)*N+b)*2+eq;}
    bool operator<(const Mark &m)const {return order()<m.order();}
};
struct Graph {
    int n,k,r,degree[N]{},U[N],V[N],stock[N]{};
    Mark edge[N];
    int at[N]{},parent[N]{},depth[N]{},above[N]{},sons[N]{},placed[N]{};
    int capacity[N]{};
    vector<Mark> choices[N][N];
    vector<string> output;
    bool grouped=false;
    long long graphs=0,placements=0;
    // Unordered pairs in nondecreasing order; repeated pairs are allowed.
    void graphs_first(int d,int a,int b){
        if(d>=N)throw runtime_error("too many edges");
        if(d==k){
            for(int i=0;i<n;++i)if(degree[i]==0)return;
            bool yes[N]{};yes[0]=true;
            for(int t=1;t<n;++t)
                for(int i=0;i<k;++i)if(yes[U[i]]||yes[V[i]])yes[U[i]]=yes[V[i]]=true;
            for(int i=1;i<n;++i)if(!yes[i])return;
            ++graphs;
            if(grouped){bind(n,0);return;}
            for(int parens=0;parens<(1<<(2*r));parens++){
                int cur=0,z=0;
                fill_n(sons,N,0);parent[0]=-1;above[0]=1;
                bool ok=true;
                for(int j=0;j<2*r;++j){
                    if((parens>>j)&1){
                        if(z==r){ok=false;break;}
                        ++z;
                        parent[z]=cur;
                        depth[z]=depth[cur]+1;
                        above[z]=above[cur]|(1<<z);
                        ++sons[cur];
                        cur=z;
                    }else{
                        if(cur==0){ok=false;break;}
                        cur=parent[cur];
                    }
                }
                if(ok && cur==0 && z==r)bind(1,0);
            }
            return;
        }
        for(int i=a;i<n;i++)for(int j=(i==a?b:i+1);j<n;j++){
            U[d]=i;V[d]=j;
            ++degree[i];++degree[j];
            graphs_first(d+1,i,j);
            --degree[i];--degree[j];
        }
    }
    bool ancestor(int x,int z)const{return (above[z]>>at[x])&1;}
    void bind(int vertex,int minimum){
        if(vertex<n){
            for(int i=minimum;i<=r;i++){
                at[vertex]=i; ++stock[i];bind(vertex+1,i);--stock[i];
            }
            return;
        }
        int empty=0;
        for(int i=0;i<=r;++i){
            capacity[i]=(sons[i]==0||(i && sons[i]==1 && stock[i]==0));
            empty+=capacity[i];
        }
        if(empty>k)return;
        for(int j=0;j<k;j++){
            int s=U[j],t=V[j];
            auto &opts=choices[s][t];
            if(j>0&&U[j-1]==s&&V[j-1]==t)continue;
            opts.clear();
            for(int i=0;i<=r;++i)if(ancestor(s,i)&&ancestor(t,i)){
                for(int rel=0;rel<3;rel++){
                    int a=rel==1?t:s, b=rel==1?s:t;
                    if(rel==2 && (at[a]==i||at[b]==i))continue;
                    // A degree-one bound variable with its partner already
                    // available must occur as a positive member.
                    bool possible=true;
                    for(int u:{s,t})if(u && degree[u]==1){
                        int v=s+t-u;
                        bool plus=(depth[at[u]]%2==depth[i]%2);
                        if(ancestor(v,at[u])&&(!plus||rel==2||u!=a))possible=false;
                        if(rel!=2 && u==b && (!plus||at[u]==i))possible=false;
                        if(!possible)break;
                    }
                    if(possible)opts.push_back({i,a,b,int(rel==2)});
                }
            }
            if(opts.empty())return;
        }
        distribute(0,empty);
    }
    void distribute(int j,int empty){
        if(j>=N)throw runtime_error("too many marks");
        if(empty>k-j)return;
        if(j==k){check();return;}
        for(auto e:choices[U[j]][V[j]]){
            if(j && U[j-1]==U[j] && V[j-1]==V[j] && !(edge[j-1]<e))continue;
            int h=e.zone;
            edge[j]=e;
            bool fills=capacity[h] && !placed[h]++;
            distribute(j+1,empty-fills);
            if(capacity[h])--placed[h];
        }
    }
    void check(){
        ++placements;
        // Sort the same-binder incidence vectors lexicographically, in
        // descending priority of (scope, equality/right/left).
        array<unsigned char,3*N> profile[N]{};
        int signs[N]{},asSet[N]{},local[N]{};
        bool nonright[N]{};
        for(int j=0;j<k;++j){
            auto [i,u,v,eq]=edge[j];
            ++profile[u][3*N-1-(i*3+(eq?2:0))];
            ++profile[v][3*N-1-(i*3+(eq?2:1))];
            nonright[u]=true;
            if(eq)nonright[v]=true;
            else{
                bool p=depth[i]%2==depth[at[v]]%2;
                signs[v]|=p?1:2;
                asSet[v]+=p;
                local[v]+=(i==at[v]);
            }
        }
        if(!nonright[0]&&signs[0]!=3)return;
        for(int i=1;i<n;i++){
            if(i>1 && at[i]==at[i-1] && profile[i-1]<profile[i])return;
            if(!nonright[i]){
                if(!asSet[i])return;
                if(asSet[i]==local[i] && (asSet[i]==1||asSet[i]==degree[i]))return;
            }
        }
        // Level consistency by propagation from the root.
        int h[N];fill_n(h,N,100);h[0]=0;
        for(int reps=0;reps<n;reps++)for(int j=0;j<k;j++){
            auto [zone,u,v,same]=edge[j];
            if(h[u]==100&&h[v]!=100)h[u]=h[v]-!same;
            if(h[v]==100&&h[u]!=100)h[v]=h[u]+!same;
        }
        bool consistent=true;
        for(int j=0;j<k;j++){
            auto e=edge[j];
            if(h[e.b]-h[e.a]!=1-e.eq)consistent=false;
        }
        if(consistent&&*min_element(h,h+n)>=-2)return;
        // Conjunctions on each path: merge equality classes, detect
        // repeated local edges and topologically remove acyclic sources.
        for(int z=0;z<=r;z++){
            int cls[N]={0,1,2,3,4,5};
            for(int i=0;i<=z;i++)if(above[z]>>i&1){
                for(int j=0;j<k;j++){
                    auto e=edge[j];
                    if(e.zone==i&&e.eq){
                        int a=cls[e.a],b=cls[e.b];if(a==b)return;
                        for(int l=0;l<n;l++)if(cls[l]==a)cls[l]=b;
                    }
                }
            }
            int incoming[N]{};
            for(int j=0;j<k;j++)if(!edge[j].eq && (above[z]>>edge[j].zone&1)){
                auto e=edge[j];
                int a=cls[e.a],b=cls[e.b];
                if(e.zone==z){
                    for(int p=0;p<k;p++)if(p!=j){
                        auto f=edge[p];
                        if(!f.eq && (above[z]>>f.zone&1) && cls[f.a]==a&&cls[f.b]==b)return;
                    }
                }
                incoming[b]|=1<<a;
            }
            int rem=(1<<n)-1;
            while(rem){
                int before=rem;
                for(int i=0;i<n;i++)if(!(incoming[i]&rem))rem&=~(1<<i);
                if(before==rem)return;
            }
        }
        string s;
        for(int z=0;z<=r;z++){
            if(z){s+='/';s+=char('0'+parent[z]);}
            s+=char('0'+stock[z]);s+=':';
            vector<Mark> items;
            for(int j=0;j<k;j++)if(edge[j].zone==z)items.push_back(edge[j]);
            sort(items.begin(),items.end());
            for(auto e:items){
                s+=char('0'+e.a);s+=e.eq?'=':'@';s+=char('0'+e.b);
            }
        }
        output.push_back(std::move(s));
    }
    // At exactly 55 symbols, compare in batches for individual binding
    // patterns. This keeps both lists small even for the 40M-record case.
    long long matches=0;
    void group_bind(int vertex,int minimum,istream &file){
        if(vertex<n){
            for(int i=r;i>=minimum;i--){
                at[vertex]=i;++stock[i];
                group_bind(vertex+1,i,file);--stock[i];
            }
            return;
        }
        graphs_first(0,0,1);
        vector<string> next(output.size());
        for(auto &s:next)if(!(file>>s))throw runtime_error("incomplete group");
        sort(output.begin(),output.end());
        sort(next.begin(),next.end());
        if(output!=next)throw runtime_error("different candidates at row "+to_string(matches));
        matches+=next.size();output.clear();
    }
    void compare_groups(istream &file){
        grouped=true;
        vector<array<int,N>> shapes;
        for(int bits=0;bits<(1<<(2*r));bits++){
            int current=0,created=0;
            array<int,N> links{};
            for(int i=0;i<2*r;i++){
                if((bits>>i)&1){
                    if(created==r){current=-1;break;}
                    links[++created]=current;current=created;
                }else{
                    if(current==0){current=-1;break;}
                    current=links[current];
                }
            }
            if(current==0&&created==r)shapes.push_back(links);
        }
        sort(shapes.rbegin(),shapes.rend());
        for(auto &links:shapes){
            above[0]=1;parent[0]=-1;
            fill_n(sons,N,0);
            for(int i=1;i<=r;++i){
                parent[i]=links[i];++sons[parent[i]];
                above[i]=above[parent[i]]|(1<<i);
                depth[i]=depth[parent[i]]+1;
            }
            group_bind(1,0,file);
        }
        string extra;
        if(file>>extra || !file.eof())throw runtime_error("unmatched group");
        cout<<placements<<" placements, "<<matches<<" strings match\n";
    }
};
int main(int argc,char **argv){
    if(argc!=5)return 1;
    Graph g;
    g.n=stoi(argv[1])+1;g.k=stoi(argv[2]);g.r=stoi(argv[3]);
    if(g.n==5&&((g.k==6&&g.r==2)||(g.k==5&&g.r==4))){
        ifstream src(argv[4]);
        if(!src)throw runtime_error("file missing");
        g.compare_groups(src);
        return 0;
    }
    if(g.n<5||g.n>6||g.k<g.n-1||g.k>5||g.r<1||g.r>5)return 2;
    g.graphs_first(0,0,1);
    sort(g.output.begin(),g.output.end());
    ifstream file(argv[4]);
    if(!file)throw runtime_error("input error");
    vector<string> reference;
    string s;
    while(file>>s)reference.push_back(s);
    if(!file.eof())throw runtime_error("incomplete input");
    sort(reference.begin(),reference.end());
    if(g.output!=reference){
        size_t i=0;
        while(i<reference.size()&&i<g.output.size()&&reference[i]==g.output[i])i++;
        cerr<<g.output.size()<<" vs "<<reference.size()<<" first mismatch "<<i<<": "
            <<(i<g.output.size()?g.output[i]:"-")<<" / "
            <<(i<reference.size()?reference[i]:"-")<<"\n";
        return 3;
    }
    cout<<g.graphs<<" graphs, "<<g.placements<<" placements, "<<g.output.size()<<" strings match\n";
}
