// Independent scalar cross-check for the matrix search. Each formula is
// checked directly by a short-circuit traversal of the generated predicates.
// No packed parallel evaluation or expression strings from matrix.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Word=uint64_t;
constexpr int N=715,W=12;
using Row=array<Word,W>;
Row all;
void include(Row &row,int index){
    if(index<0||index>=N)throw logic_error("bad diagram");
    // Use a different layout: put every 12th diagram in the same word.
    row[index%W]|=Word(1)<<(index/W);
}
Row meet(const Row &a,const Row &b){
    Row r;
    for(int i=0;i<W;i++)r[i]=a[i]&b[i];
    return r;
}
Row complement(const Row &a){
    Row r;
    for(int i=0;i<W;i++)r[i]=all[i]^a[i];
    return r;
}
struct Gate {
    bool conjunction=false;
    vector<int> nodes,raw;
    unsigned epoch=0;
    bool result=false;
};
struct Test{string label;int cost,positive,negative;};
struct Circuit {
    vector<Test> tests;
    vector<Gate> gates;
    vector<pair<string,Row>> atoms;
    unsigned time=0;
    explicit Circuit(const char *path){
        ifstream in(path);
        int n=0,count=0,ops=0,q=0;in>>n>>count>>ops>>q;
        if(n!=N||count!=18||q<1)throw logic_error("header");
        for(int i=0;i<N;i++)include(all,i);
        for(int i=0;i<count;i++){
            string label;int size;
            in>>label>>size;
            Row row{};
            while(size--){int j;in>>j;include(row,j);}
            atoms.emplace_back(label,row);
        }
        gates.resize(ops);
        for(int i=0;i<ops;i++){
            Gate &g=gates[i];char op;int k;in>>op>>k;
            g.conjunction=op=='&';
            if(op!='&'&&op!='|')throw logic_error("gate");
            for(int j=0;j<k;j++){
                int arg;in>>arg;
                if(arg<0||arg>=i+N)throw logic_error("input index");
                (arg<N?g.raw:g.nodes).push_back(arg);
            }
        }
        tests.resize(q);
        for(auto &t:tests)in>>t.label>>t.cost>>t.positive>>t.negative;
        if(!in)throw logic_error("short circuit file");
    }
    static bool get(const Row &in,int v){return (in[v%W]>>(v/W))&1;}
    bool eval(int v,const Row &in){
        if(v<N)return get(in,v);
        Gate &g=gates[v-N];
        if(g.epoch==time)return g.result;
        g.epoch=time;
        bool sense=g.conjunction;
        for(int i:g.raw)if(get(in,i)!=sense)return g.result=!sense;
        for(int i:g.nodes)if(eval(i,in)!=sense)return g.result=!sense;
        return g.result=sense;
    }
    void check(const Row &input,int length){
        if(++time==0)throw logic_error("counter overflow");
        for(auto &t:tests)if(length*3<=t.cost&&eval(t.positive,input)&&!eval(t.negative,input))
            throw logic_error("surviving matrix "+t.label);
    }
};

// Store the least cost in units of three. Constants cannot separate points.
// In the one-change run, the two nonreusable final layers are streamed.
struct Library {
    array<vector<const Row*>,13> list;
    set<Row> arena;
    void see(int k,const Row &b){
        if(b==Row{}||b==all)return;
        auto entry=arena.insert(b);
        if(entry.second)list[k].push_back(&*entry.first);
    }
    Library(Circuit &c,int vars,int budget,bool inspect){
        for(auto &a:c.atoms)if(string("xabc").find(a.first[0])<size_t(vars)
                             && string("xabc").find(a.first[2])<size_t(vars))
            see(1,a.second);
        for(int k=1;k<=budget;k++){
            if(k>=2&&k<=13){
                for(auto child:list[k-1]){
                    Row r=complement(*child);
                    if(k<=12)see(k,r);else c.check(r,k);
                }
            }
            for(int left=1;left<=k-1-left;left++){
                int right=k-1-left;
                const auto &lhs=list[left];
                const auto &rhs=list[right];
                for(size_t i=0;i<lhs.size();i++)for(size_t j=(left==right?i+1:0);j<rhs.size();j++){
                    Row r=meet(*lhs[i],*rhs[j]);
                    if(k<=12)see(k,r);
                    else{
                        c.check(r,k);
                        if(k==13)c.check(complement(r),14);
                    }
                }
            }
            if(inspect&&k<=12)for(const Row *a:list[k])c.check(*a,k);
        }
        cout<<vars<<" variables, "<<arena.size()<<" stored\n";
    }
};
int main(int argc,char **argv){
    if(argc!=3)throw runtime_error("usage: matrix_audit input {plain|nested}");
    Circuit c(argv[1]);
    if(string(argv[2])=="plain"){
        Library raw(c,4,14,true);
    }else if(string(argv[2])=="nested"){
        Library r(c,4,12,false),q(c,3,10,false),p(c,2,10,false);
        p.list[0].push_back(&all);
        q.list[0].push_back(&all);
        for(int n=1;n<=12;n++)for(const auto *v:r.list[n])
            for(int a=0;a<=10;a++){
                int price=n+2+a+(a!=0);
                if(price>14)break;
                for(const auto *w:q.list[a]){
                    Row part=complement(meet(*w,complement(*v)));
                    for(int b=0;b<=10&&price+b+(b!=0)<=14;b++)
                        for(const auto *u:p.list[b])c.check(meet(*u,part),price+b+(b!=0));
                }
            }
    }else throw runtime_error("unknown mode");
    cout<<"Scalar checks "<<c.time<<", no surviving matrices\n";
}
