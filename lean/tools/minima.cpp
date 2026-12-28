// Minimize the signed matrix library for use by the boundary search.
#define RAYO_IMPLY_LIBRARY
#include "imply.cpp"
struct Known { Bits m; string f,t; };
vector<Known> antichain[3][8];
void addCertificate(const string& formula,const string& proof) {
    int op=proof.at(0)-33;
    if(!op)return;
    Matrix m(formula);
    int domain=op==4?0:op==5?(proof.at(3)==33?2:0):1;
    if(op==1||op==3){m.mask^=7;m.bits=m.bits^full;}
    auto bits=m.bits&(domain==0?full:domain==1?ord:emptyX);
    auto& rows=antichain[domain][m.mask];
    for(auto& r:rows)if(r.m.subset(bits))return;
    rows.erase(remove_if(rows.begin(),rows.end(),[&](auto& r){return bits.subset(r.m);}),rows.end());
    rows.push_back({bits,formula,proof});
}
int main(int argc,char**argv){
    init();
    ifstream list("cases/pack.log");string line,f,t;
    long long n=0;
    while(getline(list,line)){
        string key="cases/"+line.substr(0,line.find(' '));
        if(key[6]!='3')continue;
        ifstream ss(key+".txt"),tt(key+".tape");
        while(ss>>f){getline(tt,t);addCertificate(f,t);++n;}
    }
    vector<string> all;
    ifstream src("cases/gaps.txt");while(src>>f)all.push_back(f);
    for(int i=1;i<argc;i++){
        ifstream extra(argv[i]);int j;
        while(extra>>j>>t)addCertificate(all.at(j),t);
    }
    ofstream data("known.txt");
    for(int d=0;d<=2;d++){
        for(int i=0;i<8;i++){
            auto& rows=antichain[d][i];cout<<rows.size()<<" ";
            for(auto& a:rows)data<<d<<" "<<i<<" "<<a.f<<" "<<a.t<<"\n";
        }
        cout<<endl;
    }
}
