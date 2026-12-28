// Find implications between four-quantifier matrices using five-object
// diagrams. Rechecked independently by Rayo.Edge.Five.transfer.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int D=35382, W=(D+63)/64;
struct Bits {
    U v[W]{};
    void set(int i){v[i/64]|=U(1)<<(i%64);}
    void And(const Bits& b){for(int j=0;j<W;j++)v[j]&=b.v[j];}
    void minus(const Bits& b){for(int j=0;j<W;j++)v[j]&=~b.v[j];}
    void inv();
};
Bits atoms[5][5][2],full,ord,zeroX;
void Bits::inv(){for(int j=0;j<W;++j)v[j]^=full.v[j];}
void init(){
    ifstream in("domains5.dat");int ct=0;in>>ct;
    if(ct!=D)throw logic_error("wrong domain size");
    for(int d=0;d<D;d++){
        for(int j=1;j<5;j++)for(int i=0;i<j;i++){
            int r;in>>r;
            if(r==1){atoms[i][j][1].set(d);atoms[j][i][1].set(d);}
            if(r==2)atoms[i][j][0].set(d);
            if(r==3)atoms[j][i][0].set(d);
        }
        int o,e;in>>o>>e;full.set(d);if(o)ord.set(d);if(e)zeroX.set(d);
    }
    if(!in)throw logic_error("missing diagrams");
}
using Perm=array<int,5>;
Perm identity={0,1,2,3,4};
struct Matrix {
    Bits bits;
    int mask=0;
    Matrix(const string& s,const Perm& perm=identity){
        // The first local in the block is the last in its prefix group.
        Bits body[12]; int par[12]{},sign[12]{},u[5]{},k=-1,count=0;
        int j=0;
        while(j<int(s.size())){
            ++k;
            if(k){++j;par[k]=s.at(j++)-'0';sign[k]=sign[par[k]]^1;}
            int n=s.at(j++)-'0';++j;
            if(sign[k])mask|=((1<<n)-1)<<count;
            for(int v=1;v<=n;v++)u[count+v]=perm[count+n+1-v];
            count+=n;body[k]=full;
            while(j<int(s.size())&&s[j]!='/'&&s[j]!='\r'){
                int l=u[s.at(j)-'0'],r=u[s.at(j+2)-'0'];
                body[k].And(atoms[l][r][s.at(j+1)=='=']);j+=3;
            }
            if(j<int(s.size())&&s[j]=='\r')break;
        }
#ifdef RAYO_FIVE_LIBRARY
        if(count<3 || count>4)throw logic_error("unexpected arity");
#else
        if(count!=4)throw logic_error("wrong arity");
#endif
        for(int b=k;b>0;b--)body[par[b]].minus(body[b]);
        bits=body[0];
    }
};
vector<pair<Perm,string>> permutationsOf(int mask){
    vector<pair<Perm,string>> q{{identity,"-"}};
    for(size_t i=0;i<q.size();i++)for(int j=0;j<3;j++){
        if(((mask>>j)&1)!=((mask>>(j+1))&1))continue;
        // inverse map of source variable labels into the target order
        auto p=q[i].first;swap(p[j+1],p[j+2]);
        if(any_of(q.begin(),q.end(),[&](auto& t){return t.first==p;}))continue;
        q.push_back({p,q[i].second+char('0'+j)});
    }
    return q;
}

struct Target {int id;string swaps;bool goal;Bits forbidden;};
struct Filter {U mask;int slot;int index;};
vector<Target> terms;
vector<Filter> query[3][16];
vector<bool> done;
ofstream dst;
int solved=0;
void include(int id,const string& s){
    int mask=Matrix(s).mask;
    for(auto& [perm,swaps]:permutationsOf(mask)){
        Matrix m(s,perm);
        for(int goal:{0,1}) {
            if(goal)m.bits.inv();
            int i=terms.size();terms.push_back({id,swaps,bool(goal),m.bits});
            for(int r=0;r<3;r++){
                if(r!=1&&!goal)continue;
                auto& d=r==0?full:r==1?ord:zeroX;
                U best=0;int at=0,score=0;
                for(int j=0;j<W;++j){
                    U a=d.v[j]&m.bits.v[j];int c=__builtin_popcountll(a);
                    if(c>score){score=c;best=a;at=j;}
                }
                query[r][mask^(goal?0:15)].push_back({best,at,i});
            }
        }
    }
}
inline bool disjoint(const Bits& m,const Bits& b,const Bits& d){
    for(int j=0;j<W;j++)if(m.v[j]&b.v[j]&d.v[j])return false;
    return true;
}
void offer(Matrix& m,const string& s,const string& tape){
    int mode=tape[0]-33;
    if(mode<1||mode>7)return;
    int r=mode==4?0:mode==5?(tape[3]==33?2:0):1;
    auto& d=r==0?full:r==1?ord:zeroX;
    if(mode==1||mode==3||mode==7){m.bits.inv();m.mask^=15;}
    auto& test=query[r][m.mask];
    size_t sz=test.size();
    for(size_t i=0;i<sz;){
        auto f=test[i];
        if(f.mask&m.bits.v[f.slot]){++i;continue;}
        auto& t=terms[f.index];
        if(!done[t.id]){
            if(!disjoint(m.bits,t.forbidden,d)){++i;continue;}
            dst<<t.id<<" "<<t.goal<<" "<<t.swaps<<" "<<s<<" "<<tape<<"\n";
            done[t.id]=true;solved++;
        }
        test[i]=test[--sz];
    }
    test.resize(sz);
}
#ifndef RAYO_FIVE_LIBRARY
int main(int argc,char**argv){
    if(argc<3)return 1;
    init();
    string name=argv[2];string line;
    dst.open("edge/"+name+".yes",ios::binary);
    ifstream cand("edge/gaps.txt");vector<string> holes;
    while(cand>>line)holes.push_back(line);done.resize(holes.size());
    ifstream in("edge/"+string(argv[1]));
    vector<int> requests;int id;
    while(in>>id>>line){include(id,line);requests.push_back(id);}
    cerr<<"requests "<<requests.size()<<" orientations "<<terms.size()<<endl;
    for(int i=3;i<argc;i++){
        ifstream src("edge/"+string(argv[i])+".yes");
        while(src>>id>>line){
            Matrix m(holes.at(id));offer(m,holes[id],line);
        }
    }
    cerr<<"solved locally "<<solved<<endl;
    long long n=0;
    for(string dir:{"cases/","edge/"}){
        ifstream list(dir+"pack.log");string row;
        while(getline(list,row)){
            string key=row.substr(0,row.find(' '));
            if(key.empty()||key[0]!='4')continue;
            ifstream ss(dir+key+".txt"),tt(dir+key+".tape");
            string s,t;
            while(ss>>s){
                getline(tt,t);
                if(t.empty()||t[0]=='!')continue;
                Matrix m(s);offer(m,s,t);
                if(++n%1000000==0){cerr<<n<<" "<<solved<<endl;dst.flush();}
            }
        }
    }
    ofstream left("edge/"+name+".left");
    for(int i:requests)if(!done[i])left<<i<<" "<<holes[i]<<"\n";
    cout<<n<<" "<<solved<<" / "<<requests.size()<<endl;
}
#endif
