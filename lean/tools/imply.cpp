// Search for known, already certified matrices bounding the remaining ones.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include <string>
#include <cstdint>
using namespace std;
using W=uint64_t;
struct Bits {
    array<W,12> v{};
    void set(int i){v[i/64]|=W(1)<<(i%64);}
    Bits operator&(const Bits& b)const{Bits z;for(int i=0;i<12;i++)z.v[i]=v[i]&b.v[i];return z;}
    Bits operator^(const Bits& b)const{Bits z;for(int i=0;i<12;i++)z.v[i]=v[i]^b.v[i];return z;}
    bool subset(const Bits& b)const{
        for(int i=0;i<12;i++)if(v[i]&~b.v[i])return false;
        return true;
    }
};
Bits atoms[4][4][2],full,ord,emptyX;
void init(){
    ifstream in("domains.dat");
    for(int d=0;d<715;d++){
        for(int j=1;j<4;j++)for(int i=0;i<j;i++){
            int r;in>>r;
            if(r==1){atoms[i][j][1].set(d);atoms[j][i][1].set(d);}
            if(r==2)atoms[i][j][0].set(d);
            if(r==3)atoms[j][i][0].set(d);
        }
        int o,e;in>>o>>e;full.set(d);if(o)ord.set(d);if(e)emptyX.set(d);
    }
    if(!in)throw logic_error("missing diagram input");
}
struct Matrix {
    Bits bits;
    int mask=0;
    Matrix(const string& s){
        Bits body[14];
        int par[14]{},sign[14]{},u[4]{},k=-1,count=0;
        int j=0;
        while(j<int(s.size())){
            ++k;
            if(k){++j;par[k]=s.at(j++)-'0';sign[k]=sign[par[k]]^1;}
            int n=s.at(j++)-'0';++j;
            if(sign[k])mask|=((1<<n)-1)<<count;
            for(int v=1;v<=n;v++)u[count+v]=count+n+1-v;
            count+=n;body[k]=full;
            while(j<int(s.size())&&s[j]!='/'&&s[j]!='\r'){
                int l=u[s.at(j)-'0'],r=u[s.at(j+2)-'0'];
                body[k]=body[k]&atoms[l][r][s.at(j+1)=='='];j+=3;
            }
            if(j<int(s.size())&&s[j]=='\r')break;
        }
        if(count!=3)throw logic_error("not a three-quantifier matrix");
        for(int b=k;b>0;b--)body[par[b]]=body[par[b]]&(full^body[b]);
        bits=body[0];
    }
};
struct Target {
    int id;
    Bits askAny,askOrd,askZero;
    string line;
};
vector<Target> query[2][8];
ofstream out;
int solved=0;
void offer(const Matrix& m,const string& s,const string& src,bool positive,bool negate,bool num,bool zero){
    Bits v=m.bits;
    if(negate!=positive)v=v^full;
    auto& list=query[positive][m.mask^(negate?7:0)];
    for(size_t i=0;i<list.size();){
        auto& a=list[i];const auto& mask=num?a.askOrd:zero?a.askZero:a.askAny;
        if(mask.subset(v)){
            out<<a.id<<" "<<positive<<" "<<negate<<" "<<(num?1:zero?2:0)<<" "<<s<<" "<<src<<"\n";
            if(i+1!=list.size())list[i]=std::move(list.back());
            list.pop_back();solved++;
        }else ++i;
    }
}
void source(const string& s,const string& src){
    int mode=src.at(0)-33;
    if(mode==0)return;
    Matrix m(s);
    if(mode<=3){
        offer(m,s,src,mode==2,false,true,false);
        offer(m,s,src,mode!=2,true,true,false);
    }else if(mode==4)offer(m,s,src,true,false,false,false);
    else if(mode==5)offer(m,s,src,true,false,false,src.at(3)==33);
}
#ifndef RAYO_IMPLY_LIBRARY
int main(int argc,char** argv){
    if(argc<3)return 1;
    init();
    ifstream todo(argv[1]);
    string name=argv[2],line;
    out.open(name+".yes");
    while(getline(todo,line)){
        istringstream in(line);
        int id;string pre,k,flags,s;
        in>>id>>pre>>k>>flags>>s;
        Matrix m(s);
        bool pos=(k!="none");
        Bits b=pos?full^m.bits:m.bits;
        query[pos][m.mask].push_back({id,b,b&ord,b&emptyX,line});
    }
    ifstream candidates("cases/gaps.txt");
    vector<string> all;string tmp;
    while(candidates>>tmp)all.push_back(tmp);
    for(int i=3;i<argc;i++){
        ifstream pass(argv[i]);int id;string src;
        while(pass>>id>>src)source(all.at(id),src);
    }
    cerr<<"prior "<<solved<<endl;
    ifstream list("cases/pack.log");
    long long seen=0,next=1000000;
    while(getline(list,line)){
        string key=line.substr(0,line.find(' '));
        if(key.empty()||key[0]!='3')continue;
        ifstream ss("cases/"+key+".txt"),tt("cases/"+key+".tape");
        string s,src;
        while(ss>>s){
            getline(tt,src);source(s,src);
            if(++seen==next){cerr<<seen<<" "<<solved<<endl;next+=1000000;out.flush();}
        }
    }
    ofstream rest(name+".left");
    for(auto& g:query)for(auto& v:g)for(auto& t:v)rest<<t.line<<"\n";
    cout<<seen<<" solved "<<solved<<endl;
}
#endif
