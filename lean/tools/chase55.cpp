// Seek shorter ground proof scripts at the boundary. No search failure
// or time limit is treated as a successful argument.
#define RAYO_TERMS_LIBRARY
#include "terms.cpp"

struct Wide : Terms {
    int allCalls=0;
    State seed(int value){
        State s;Env a{};
        code.clear();
        if(value<0){
            s.w.tail(3);
            x=a[0]=4;
            if(value==-1){emit(7);emit(0);}
            else emit(6);
        }else{
            int n=max(4,value+1);
            s.w.finite(Hereditary,n);
            x=a[0]=value;
            emit(5);emit(1);emit(n);emit(value);
        }
        if(value==-1)affirm(s,0,a);
        else if(g[0].end==1&&g[0].atoms.empty()&&g[0].children.size()==1){
            fire(0,0,a);affirm(s,g[0].children[0],a);
        }else s.bans.push_back({0,a,s.w.n});
        s.initial=s.w.n;
        y=s.arbitrary?least(s.arbitrary):x;
        return s;
    }
    bool solveWide(int level){
        vector<int> vals={-1,3,-2,0,1,2,4,5};
        if(level>=2)vals.insert(vals.end(),{7,6,8,9,10,12,13,14,15});
        for(int opt:vals){
            auto s=seed(opt);
            string header=code;
            if(level==0){
                for(int m:{0,3}){
                    boost=0;mode=m;steps=0;budget=180;code=header;
                    if(go(s,2))return true;
                }
            }
            if(level==1){
                for(int v:{1,2,3,4,6}){
                    if(opt>3&&v!=2)continue;
                    for(int m:{0,3}){
                        State t=s;code=header;
                        extras(t,v);
                        boost=0;mode=m;steps=0;budget=420;
                        if(go(std::move(t),3))return true;
                    }
                }
            }
            if(level==2){
                if(opt>=6){
                    code=header;mode=0;boost=0;steps=0;budget=220;
                    if(go(s,2))return true;
                }
                code=header;
                if(direct(s,-1,1,2,280))return true;
                if(opt<0||opt==3||opt==0){
                    code=header;steps=0;budget=800;mode=1;boost=2;
                    if(go(s,4))return true;
                }
            }
            if(level==3){
                if(s.w.n>9)continue;
                for(int k:{0,1,2,3,4,5,6,7,8,9,10,11,12}){
                    if(s.w.n+(k==6||k==11?18:15)>25)continue;
                    code=header;
                    if(direct(s,k,0,0,260))return true;
                }
            }
            if(level==4){
                if(opt>=7)continue;
                code=header;
                if(direct(s,-1,2,6,1800))return true;
            }
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int stage=stoi(argv[1]),count=0,pass=0;size_t length=0;
    ifstream in(argv[2]);string name=argv[3],s;
    ofstream proved(name+".yes",ios::binary),todo(name+".left");
    int id;
    while(in>>id>>s){
        Wide c;c.setup(s);++count;
        if(c.solveWide(stage)){proved<<id<<" "<<c.code<<"\n";++pass;length+=c.code.size();}
        else todo<<id<<" "<<s<<"\n";
        if(count%200==0){cerr<<count<<" "<<pass<<endl;proved.flush();todo.flush();}
    }
    cout<<name<<" checked "<<count<<" passed "<<pass<<" left "<<count-pass<<" bytes "<<length<<endl;
}
