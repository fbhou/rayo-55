// Produce a catalogue of innermost existential projections with four
// variables. Input to the outer Python DP. Lengths count Unicode symbols.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

// Each array lists the bit masks of the elements of each object.
const int models[][8] = {
    {0,1,3,7,2,4,5,6},
    {0,1,3,7,15,31,63,127},
    {0,1,3,7,2,19,16,83},
};
constexpr int words=12, dest=24;
using Bits=array<uint64_t,words>;
using Image=array<uint64_t,dest>;
template<class A> void put(A &a, int i){ a.at(i/64)|=uint64_t(1)<<(i%64); }
template<class A> void join(A &a,const A &b){
    for(size_t i=0;i<a.size();++i) a[i]|=b[i];
}
Bits full;
Image lut[words*8][256];
const string vars="xabc";
map<string,Bits> atoms;
void initialize(){
    map<unsigned,int> indices;
    for(int lane=0;lane<3;++lane){
        for(int j=0;j<4096;++j){
            int v[]={j&7,(j>>3)&7,(j>>6)&7,j>>9};
            unsigned type=0;
            vector<string> true_atoms;
            for(int i=0;i<4;++i)for(int h=0;h<4;++h){
                if(i==h) continue;
                bool in=(models[lane][v[h]]>>v[i])&1;
                bool eq=(v[i]==v[h]);
                type=4*type+2*in+eq;
                if(in) true_atoms.push_back(vars.substr(i,1)+"@"+vars[h]);
                if(eq&&i<h) true_atoms.push_back(vars.substr(i,1)+"="+vars[h]);
            }
            int id=indices.emplace(type,int(indices.size())).first->second;
            put(full,id);
            for(auto &atom:true_atoms)put(atoms[atom],id);
            put(lut[id/8][1<<(id%8)],(j%512)*3+lane);
        }
    }
    for(auto &block:lut) for(int i=1;i<256;++i){
        if((i&(i-1))==0)continue;
        block[i]=block[i&(i-1)];
        join(block[i],block[i&-i]);
    }
    cerr<<"Four-variable types "<<indices.size()<<"\n";
}
struct Expression{int len; string code;};
map<Image,Expression> projected;
void project(const Bits &b,int len,const string &u,const string &v,bool neg){
    Image result{};
    for(int i=0;i<words;++i){
        auto chunk=b[i];
        for(int j=0;chunk;++j,chunk>>=8)
            if(chunk&255)join(result,lut[i*8+j][chunk&255]);
    }
    auto it=projected.lower_bound(result);
    if(it!=projected.end() && it->first==result && it->second.len<=len)return;
    string code=v.empty()?u:"("+u+"&"+v+")";
    if(neg)code="(!"+code+")";
    if(int(code.size())!=len)throw logic_error("wrong length");
    projected.insert_or_assign(it,result,Expression{len,move(code)});
}
constexpr int cap=42;
using Table=map<Bits,string>;
Table cache;
vector<const Table::value_type*> layers[cap+1];
void emit(const Bits &b,int len,const string &u,const string &v={},bool neg=false){
    if(b==Bits{}||b==full)return;
    if(len<=cap-6){
        auto it=cache.lower_bound(b);
        if(it!=cache.end() && it->first==b)return;
        string code=v.empty()?u:"("+u+"&"+v+")";
        if(neg)code="(!"+code+")";
        auto node=cache.emplace_hint(it,b,move(code));
        layers[len].push_back(&*node);
    }
    project(b,len,u,v,neg);
    // No larger conjunction can use such a child. Stream its negation
    // directly too, as it will not have a retained entry in layers[].
    if(!neg && len>cap-6 && len+3<=cap){
        Bits dual;
        for(int i=0;i<words;++i)dual[i]=b[i]^full[i];
        project(dual,len+3,u,v,true);
    }
}
int main(){
    auto start=chrono::steady_clock::now();
    initialize();
    for(auto &[name,b]:atoms)emit(b,3,name);
    for(int l=6;l<=cap;l+=3){
        for(auto f:layers[l-3]){
            if(f->second.substr(0,2)=="(!")continue;
            Bits b;
            for(int i=0;i<words;++i)b[i]=full[i]^f->first[i];
            emit(b,l,f->second,{},true);
        }
        for(int a=3;a*2<=l-3;a+=3){
            int c=l-a-3;
            for(auto f:layers[a])for(auto g:layers[c]){
                if(a==c && f==g)break;
                Bits b;
                for(int i=0;i<words;++i)b[i]=f->first[i]&g->first[i];
                if(b!=f->first && b!=g->first)emit(b,l,f->second,g->second);
            }
        }
        cerr<<"length "<<l<<" stored "<<cache.size()<<" projected "<<projected.size()
            <<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
    }
    ofstream out("four.bin",ios::binary);
    for(auto &[bits,f]:projected){
        out.write(reinterpret_cast<const char*>(bits.data()),sizeof(bits));
        out<<f.code<<'\n';
    }
    return !out.good();
}
