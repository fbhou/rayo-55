// Translate heuristic proof records to Lean tableau instructions.
// This is an untrusted producer. No calls back into the C++ solver at replay time.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <array>
#include <string>
#include <vector>
#include "replay.hpp"
using namespace std;
using namespace cert;

namespace {
using U = uint64_t;
U bit(int i) {
    if (i<0 || i>=36) throw logic_error("address beyond mask");
    return U(1)<<i;
}
struct Mapping {
    int n=0, used=0, front=0;
    int name[48]{}, variable[10]{};
    void init(int size,int x) {
        n=used=size;
        for (int j=0;j<size;++j) name[j]=j;
        variable[0]=x;
    }
    int at(int i) const {
        if(i<0||i>=used||name[i]<0)throw logic_error("bad name");
        return name[i];
    }
    U mask(Word a) const {
        U m=0;for(;a;a&=a-1)m|=bit(at(least(a)));
        return m;
    }
    int reserve() {
        if(used>=48)throw logic_error("table too large");
        name[used]=-1;
        return used++;
    }
    void newpoint() { int i=reserve();name[i]=n++; }
    void affirm(const Block& b, int extra=0) {
        front=0;
        if(extra) {
            int m=reserve();
            name[m]=n+b.end-b.begin;
        }
        for(int j=b.begin;j<b.end;j++) {
            variable[j]=n;
            newpoint();
        }
        if(extra)++n;
    }
};

struct Compiler {
    vector<Block> tree;
    vector<Word> data;
    size_t pc;
    string proof;
    int peak=0;
    Word next(){ return data.at(pc++); }
    void digit(int i) {
        if(i<0||i>=93)throw logic_error("digit out of range");
        proof.push_back(char(33+i));
    }
    void word(U v) {
        if(v<93){digit(int(v));return;}
        if(v>>36)throw logic_error("oversize integer");
        proof.push_back('~');
        for(int j=5;j>=0;--j)digit((v>>(6*j))&63);
    }
    void tuple(const vector<int>& xs) {
        digit(int(xs.size()));for(int i:xs)digit(i);
    }
    void fire(int idx,const vector<int>& xs) { digit(1);digit(idx);tuple(xs); }
    int child(int b,int d,Mapping w) {
        const auto& kids=tree.at(b).children;
        auto it=find(kids.begin(),kids.end(),d);
        if(it==kids.end())throw logic_error("not a child");
        return w.front+int(it-kids.begin());
    }
    vector<int> witnesses(const Block& b,Mapping& w) {
        if(b.begin==b.end)return {};
        for(;;){
            Word op=next();
            if(op==MinimalElement){digit(7);digit(w.at(next()));w.newpoint();}
            else if(op==LimitSet){digit(8);w.newpoint();}
            else if(op==UpperSet){digit(9);w.newpoint();}
            else if(op==Tuple)break;
            else throw logic_error("no tuple");
        }
        int old=w.used;
        int count=next(), high=next();
        for(int i=0;i<count;i++)w.reserve();
        vector<int> loc;
        for(int j=b.begin;j<b.end;j++)loc.push_back(next());
        struct Obj { Word el,cv;int tag=-1,d=-1; };
        vector<Obj> recipes(count);
        for(auto& p:recipes){
            p.el=next();p.cv=next();int visible=next();
            if(visible)p.tag=w.reserve();
            if(visible==2)p.d=w.reserve();
        }
        Word seen=one(old)-1;
        for(int round=0;round<count;round++)for(int j=0;j<count;j++){
            auto& p=recipes[j];int u=j+old;
            if((seen&one(u))||(p.el&~seen))continue;
            U entries=w.mask(p.el);
            if(high){
                // Build markers only after their predecessors, so cyclic
                // recipes never produce a legal instruction sequence.
                digit(10);int tag=w.n++;
                if(p.d>=0){
                    w.name[p.d]=tag;
                    digit(11);word(bit(tag));tag=w.n++;
                }
                if(p.tag>=0)w.name[p.tag]=tag;
                entries|=bit(tag);
            }
            if(p.cv){digit(12);word(entries);word(w.mask(p.cv));}
            else{digit(11);word(entries);}
            w.name[u]=w.n++;
            seen|=one(u);
        }
        if(seen!=one(old+count)-1)throw logic_error("cycle");
        for(int j=b.begin;j<b.end;j++)
            w.variable[j]=loc[j-b.begin]=w.at(loc[j-b.begin]);
        return loc;
    }
    void prove(int b,int idx,Mapping w) {
        auto xs=witnesses(tree.at(b),w);
        fire(idx,xs);
        peak=max(peak,w.n);
        for(int d:tree.at(b).children)refute(d,w);
    }
    void refute(int b,Mapping w,bool extra=false){
        w.affirm(tree.at(b),extra);
        if(extra)digit(8);
        contradict(b,w);
    }
    void contradict(int b,Mapping w) {
        peak=max(peak,w.n);
        Word op=next();
        if(op==Clash){digit(0);return;}
        if(op==ByChild){int d=next();prove(d,child(b,d,w),w);return;}
        if(op==TwoRanks){
            int d=next();auto& c=tree.at(d);
            int outer=-1,mid=-1;
            for(auto e:c.atoms)if(e.left>=c.begin&&e.right<c.begin){
                outer=w.variable[e.right];
                mid=e.left;
            }
            if(outer<0||mid<0||c.end-c.begin!=2)throw logic_error("invalid chain");
            digit(5);digit(outer);contradict(b,w);contradict(b,w);
            vector<int> xs{w.n+1,w.n+1};
            xs[mid-c.begin]=w.n;
            fire(child(b,d,w),xs);
            return;
        }
        if(op==Implication){
            int d=next();auto& p=tree.at(d);
            vector<int> xs;
            for(int j=p.begin;j<p.end;j++)xs.push_back(w.at(next()));
            fire(child(b,d,w),xs);
            if(p.children.size()!=1)throw logic_error("wrong implication");
            auto& c=tree.at(p.children.front());
            w.front+=int(c.children.size());w.n+=c.end-c.begin;
            contradict(b,w);return;
        }
        int i=w.at(next());
        if(op==SplitEmpty){
            digit(4);digit(i);bool ord=next();
            contradict(b,w);
            if(ord)++w.n;else w.newpoint();
            contradict(b,w);return;
        }
        int j=w.at(next());
        if(op==FiniteChoice){
            digit(6);digit(i);digit(j);
            vector<int> xs;for(Word z=next();z;z&=z-1)xs.push_back(w.at(least(z)));
            tuple(xs);for(size_t k=0;k<xs.size();++k)contradict(b,w);
            return;
        }
        if(op!=SplitEquality&&op!=SplitMember)throw logic_error("not a split");
        digit(op==SplitEquality?2:3);digit(i);digit(j);
        contradict(b,w);contradict(b,w);
    }
    void sample(string& head) {
        int mode=next(),size=next(),x=next(),extra=next();
        Mapping w;w.init(size,x);
        if(mode==WithSingletonOne){
            int hf[5]={0,1,3,11,2};
            w.n=12;for(int i=0;i<5;i++)w.name[i]=hf[i];
            w.variable[0]=hf[x];
        }
        head.push_back(char(33+(mode!=FiniteOrdinals)));
        head.push_back(char(33+w.n));
        head.push_back(char(33+w.variable[0]));
        if(extra){digit(8);w.newpoint();}
        prove(0,0,w);
    }
    void encodeNode(ostream& os,int i,array<int,10> pos) {
        const auto& b=tree.at(i);
        int k=b.end-b.begin;
        for(int& x:pos)x+=k;
        for(int j=b.begin;j<b.end;j++)pos[j]=j-b.begin;
        os.put(char(33+k));os.put(char(33+b.atoms.size()));os.put(char(33+b.children.size()));
        for(auto a:b.atoms){
            os.put(char(33+pos[a.left]));os.put(char(33+pos[a.right]));os.put(char(33+a.eq));
        }
        for(int j:b.children)encodeNode(os,j,pos);
    }
    void translate(const string& s) {
        proof.clear();pc=0;
        tree=read_tree(s);
        if(data.empty()){digit(0);return;}
        int m=next();digit(m-100);
        if(m==FailsEverywhere||m==HoldsEverywhere){
            Mapping w;w.init(3,2);
            if(m==FailsEverywhere)refute(0,w);
            else prove(0,0,w);
        }else if(m==TailAndPoints){
            int k=next();bool extra=next();digit(k-2);
            for(int j=2;j<=k;j++){
                Mapping w;
                int x=j+int(j==k);w.init(x+1,x);
                refute(0,w,extra);
            }
        }else if(m==TwoExamples){
            string h;sample(h);sample(h);
            proof.insert(1,h);
        }else throw logic_error("bad header");
        if(pc!=data.size())throw logic_error("wrong record length");
    }
};
} // namespace
#ifndef RAYO_RECODE_LIBRARY
int main(int argc,char**argv) {
    if(argc<2||argc>4)return 1;
    int offset=argc>2?stoi(argv[2]):0;
    bool debug=argc>3;
    string key=argv[1];
    ifstream src(key+".txt"),in(key+".cert",ios::binary);
    ofstream out(key+".tape",ios::binary);
    ofstream proto,gaps(key+".gaps",ios::binary);
    if(debug)proto.open(key+".proto",ios::binary);
    if(!src||!in||!out||!gaps||(debug&&!proto))return 2;
    Compiler c;string s;
    long long count=0,missed=0,total=0;
    while(src>>s){
        Word len=0;in.read(reinterpret_cast<char*>(&len),sizeof(len));
        c.data.resize(len);in.read(reinterpret_cast<char*>(c.data.data()),len*sizeof(Word));
        if(!in)throw logic_error("missing input");
        try {c.translate(s);}
        catch(const exception& e){cerr<<key<<" "<<count<<" "<<s<<" "<<e.what()<<"\n";return 3;}
        if(debug)c.encodeNode(proto,0,{});
        if(!len){c.word(offset+missed);c.encodeNode(gaps,0,{});gaps.put('\n');}
        out<<c.proof<<'\n';total+=c.proof.size()+1;count++;missed+=!len;
    }
    if(!src.eof()||in.peek()!=EOF||!out)return 4;
    cout<<key<<" "<<count<<" "<<missed<<" "<<total<<" "<<c.peak<<"\n";
}
#endif
