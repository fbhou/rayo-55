#define RAYO_FIVE_LIBRARY
#include "imply55.cpp"

vector<pair<int,Bits>> constraints[5];
void prepare(bool richer){
    for(int v=1;v<=4;v++){
        auto& opts=constraints[v];
        opts.push_back({0,full});
        for(int g=0;g<v;g++)opts.push_back({g+1,atoms[v][g][1]});
        if(!richer)continue;
        for(int s=0;s<(1<<v);s++)for(int a=-2;a<v;a++){
            if(a>=0&&!s)continue;
            if(a>=0&&__builtin_popcount(s)>1)continue;
            Bits valid=full;
            for(int j=0;j<5;j++){
                if(a==-2&&j>=v)continue;
                if(a==-2){
                    valid.minus(atoms[v][j][1]);valid.minus(atoms[v][j][0]);
                }
                for(int w=0;w<W;w++){
                    U t=a<0?0:atoms[j][a][0].v[w];
                    for(int k=0;k<v;k++)if((s>>k)&1)t|=(k==j?full:atoms[k][j][1]).v[w];
                    valid.v[w]&=~(t^atoms[j][v][0].v[w]);
                }
            }
            opts.push_back({16*(a+3)+s,valid});
        }
    }
}
void query3(int source,int pos,int dom,const string& text,const string& proof){
    // Enumerate all order-preserving placements, then the allowed exchanges
    // in the original homogeneous quantifier runs.
    auto& domain=dom==0?full:dom==1?ord:zeroX;
    for(int v=1;v<=4;v++){
        int lo=(1<<(v-1))-1;
        int mask=(source&lo)|((source&~lo)<<1);
        for(auto [inv,word]:permutationsOf(source | ((source&4)?0:8))){
            if(inv[4]!=4)continue;
            Perm send={};
            for(int j=0;j<4;j++)send[inv[j]]=j+(j>=v);
            Matrix m(text,send);
            if(!pos)m.bits.inv();
            m.bits.And(domain);
            for(const auto& [tag,guard]:constraints[v]){
                Bits cur=m.bits;
                cur.And(guard);
                for(int isAll=0;isAll<=(tag==0);++isAll){
                    auto& tests=query[dom][mask|(isAll<<(v-1))];
                    for(size_t j=0;j<tests.size();){
                        auto e=tests[j];
                        if(e.mask&cur.v[e.slot]){++j;continue;}
                        auto& t=terms[e.index];
                        if(!done[t.id]){
                            if(!disjoint(cur,t.forbidden,full)){++j;continue;}
                            dst<<t.id<<" "<<t.goal<<" "<<word<<" "<<v-1<<" "<<isAll<<" "<<tag<<" "<<text<<" "<<proof<<"\n";
                            done[t.id]=true;solved++;
                        }
                        tests[j]=tests.back();tests.pop_back();
                    }
                }
            }
        }
    }
}

int main(int argc,char**argv){
    if(argc<3)return 1;
    init();prepare(argc>3&&string(argv[3])=="rich");string name=argv[2];
    ifstream in("edge/"+string(argv[1]));
    dst.open("edge/"+name+".yes",ios::binary);
    string line;
    ifstream f("edge/gaps.txt");vector<string> holes;
    while(f>>line)holes.push_back(line);
    done.resize(holes.size());
    vector<int> requests;int id;
    while(in>>id>>line){
        requests.push_back(id);Matrix m(line);
        for(int positive:{0,1}){
            int mask=m.mask^(positive?0:15);
            if(positive)m.bits.inv();
            int idx=terms.size();terms.push_back({id,"",bool(positive),m.bits});
            for(int d=0;d<3;d++){
                if(d!=1&&!positive)continue;
                auto& ds=d==0?full:d==1?ord:zeroX;
                U best=0;int score=-1,at=0;
                for(int j=0;j<W;j++){
                    U x=ds.v[j]&m.bits.v[j];int c=__builtin_popcountll(x);
                    if(c>score){score=c;best=x;at=j;}
                }
                query[d][mask].push_back({best,at,idx});
            }
        }
    }
    int ct=0;
    ifstream lib(argc>4?argv[4]:"known.txt");int dom,mask;string s,t;
    while(lib>>dom>>mask>>s>>t){
        int mode=t[0]-33;
        query3(mask,mode!=1&&mode!=3,dom,s,t);
        if(++ct%1000==0)cerr<<ct<<" "<<solved<<"\n";
    }
    ofstream left("edge/"+name+".left");
    for(int i:requests)if(!done[i])left<<i<<" "<<holes[i]<<"\n";
    cout<<ct<<" "<<solved<<" / "<<requests.size()<<endl;
}
