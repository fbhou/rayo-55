// Enumerate Boolean matrices over complete diagrams of x,a,b,c.
// No assumption here that the set-theoretic universe is finite.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U=uint64_t;
constexpr int W=12,N=715,L=42;
using Bits=array<U,W>;
struct Gate {char type; size_t start,stop;};
struct Query {string name; int cap,pos,neg; uint64_t hits[43]{};};
vector<Gate> gates;
vector<int> args;
vector<Query> queries;
vector<U> state;
vector<pair<string,Bits>> atoms;
Bits full;
int sample_limit=5;

void load(istream &in) {
    int n=0,na=0,ng=0,nq=0;
    in>>n>>na>>ng>>nq;
    if(n!=N||na!=18||nq<1)throw runtime_error("wrong dimensions");
    for(int i=0;i<N;i++)full[i/64]|=U(1)<<(i%64);
    for(int i=0;i<na;i++){
        string name; int k; in>>name>>k;
        Bits val{};
        for(int j=0;j<k;j++){int r;in>>r;val.at(r/64)|=U(1)<<(r%64);}
        atoms.emplace_back(name,val);
    }
    state.resize(N+ng);
    for(int i=0;i<ng;i++){
        char op; int k;in>>op>>k;
        if(op!='&'&&op!='|')throw runtime_error("bad gate");
        gates.push_back({op,args.size(),args.size()+k});
        for(int j=0;j<k;j++){
            int u;in>>u;
            if(u<0||u>=N+i)throw runtime_error("bad dependency");
            args.push_back(u);
        }
    }
    queries.resize(nq);
    for(auto &q:queries)in>>q.name>>q.cap>>q.pos>>q.neg;
    if(!in)throw runtime_error("incomplete data");
}
// Parallel evaluation of a circuit on up to 64 distinct matrices.
struct Form {const string *a,*b; bool neg; int len;
    string str() const {
        string s=b?"("+*a+"&"+*b+")":*a;
        if(neg)s="(!"+s+")";
        if(int(s.size())!=len)throw runtime_error("length mismatch");
        return s;
    }
};
int used;
U tile[W][64];
Form labels[64];
uint64_t total;
void flush_batch(){
    if(!used)return;
    for(int w=0;w<W;w++){
        // Transpose one 64 x 64 block with the low-bit-first convention.
        auto a=tile[w];
        for(int i=used;i<64;i++)a[i]=0;
        for(int j=1;j<64;j*=2){
            U mask=~U(0)/((U(1)<<j)+1);
            for(int k=0;k<64;k=(k+j+1)&~j){
                U u=((a[k]>>j)^a[k+j])&mask;
                a[k]^=u<<j;
                a[k+j]^=u;
            }
        }
        copy_n(a,min(64,N-w*64),state.begin()+w*64);
    }
    int cur=N;
    for(const auto &g:gates){
        U value;
        if(g.type=='&'){
            value=~U(0);
            for(size_t i=g.start;i<g.stop;++i)value &= state[args[i]];
        }else{
            value=U(0);
            for(size_t i=g.start;i<g.stop;++i)value |= state[args[i]];
        }
        state[cur++]=value;
    }
    for(auto &q:queries){
        U hits=state[q.pos]&~state[q.neg];
        if(used<64)hits&=(U(1)<<used)-1;
        for(;hits;hits&=hits-1){
            auto &f=labels[__builtin_ctzll(hits)];
            if(f.len>q.cap)continue;
            if(++q.hits[f.len]<=uint64_t(sample_limit))
                cout<<q.name<<" "<<f.len<<" "<<f.str()<<"\n";
        }
    }

    total+=used;
    used=0;
}

void test(const Bits &v, Form f){
    for(int i=0;i<W;i++)tile[i][used]=v[i];
    labels[used++]=f;
    if(used==64)flush_batch();
}
using Cache=map<Bits,string>;
Cache known;
array<vector<const Cache::value_type *>,L+1> level;
bool constrained=false;
void add(const Bits &v,Form f){
    if(v==Bits{}||v==full)return;
    if(f.len<=L-6){
        auto place=known.lower_bound(v);
        if(place!=known.end() && place->first==v)return;
        auto node=known.emplace_hint(place,v,f.str());
        level[f.len].push_back(&*node);
    }
    if(constrained)return;
    test(v,f);
    // Above 36 symbols the only possible parent is negation.
    if(!f.neg && f.len>L-6 && f.len+3<=L){
        Bits opposite;
        for(int i=0;i<W;++i)opposite[i]=full[i]^v[i];
        test(opposite,{f.a,f.b,true,f.len+3});
    }
}
auto start=chrono::steady_clock::now();
void generate(string exclude,int cap){
    known.clear();
    for(auto &v:level)v.clear();
    for(auto &[name,v]:atoms)if(name.find_first_of(exclude)==string::npos)
        add(v,{&name,nullptr,false,3});
    for(int len=6;len<=cap;len+=3){
        for(auto child:level[len-3]){
            if(child->second.compare(0,2,"(!")==0)continue;
            Bits v;
            for(int w=0;w<W;w++)v[w]=full[w]^child->first[w];
            add(v,{&child->second,nullptr,true,len});
        }
        for(int l=3;2*l<=len-3;l+=3){
            int r=len-3-l;
            for(auto a:level[l])for(auto b:level[r]){
                if(l==r && a==b)break;
                Bits v;
                for(int w=0;w<W;w++)v[w]=a->first[w]&b->first[w];
                if(v!=a->first && v!=b->first)add(v,{&a->second,&b->second,false,len});
            }
        }
        flush_batch();
        if(len==cap || !constrained)cerr<<len<<" retained "<<known.size()<<" tested "<<total<<" elapsed "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
    }
}
// Quantifier scope discipline for EAE: P & !(Q & !R), with P over x,a,
// Q over x,a,b, R arbitrary. P and Q may be absent.
using Library=array<vector<pair<Bits,string>>,L+1>;
Library factors(const string &exclude){
    generate(exclude,L-12);
    Library pool;
    pool[0].push_back({full,""});
    for(const auto &[bits,f]:known)pool[f.size()+3].push_back({bits,f});
    return pool;
}
void alternation(){
    constrained=true;
    auto P=factors("bc"),Q=factors("c");
    generate("",L-6);
    array<string,64> store;
    for(int i=0;i<=L-9;i+=3)for(int j=0;i+j<=L-9;j+=3){
        for(const auto &[p,f]:P[i])for(const auto &[q,g]:Q[j]){
            for(int k=3;k+i+j<=L-6;k+=3)for(auto r:level[k]){
                Bits bits;
                for(int w=0;w<W;w++)bits[w]=p[w]&(~q[w]|r->first[w]);
                string &s=store[used];
                s="(!"+r->second+")";
                if(j)s="("+g+"&"+s+")";
                s="(!"+s+")";
                if(i)s="("+f+"&"+s+")";
                test(bits,{&s,nullptr,false,i+j+k+6});
            }
        }
    }
    flush_batch();
    cerr<<"nested tested "<<total<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
int main(int argc,char **argv){
    if(argc!=3)throw runtime_error("usage: matrix input {plain|nested}");
    ifstream file(argv[1]);load(file);
    if(string(argv[2])=="plain")generate("",L);
    else if(string(argv[2])=="nested")alternation();
    else throw runtime_error("unknown mode");
    uint64_t failures=0;
    for(const auto &q:queries){
        uint64_t hits=0;
        for(auto n:q.hits)hits+=n;
        cout<<q.name<<" "<<hits<<"\n";
        failures+=hits;
    }
    cout<<"Matrices tested "<<total<<", survivors "<<failures<<"\n";
    return failures?1:0;
}
