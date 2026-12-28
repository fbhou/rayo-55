// A term library for remaining tableaux. It only emits instructions already
// interpreted in Lean. These recipes are not part of the trusted argument.
#define RAYO_FOCUS_LIBRARY
#include "focus.cpp"

struct Terms : Focus {
    int x=0,y=0;
    int sing(World& w,int i){return build(w,one(i));}
    int pair(World& w,int i,int j){return build(w,one(i)|one(j));}
    int cover(World& w,Word d,Word c){
        int i=w.create();emit(12);word(d);word(c);
        w.include(d,i);
        for(Word z=c;z;z&=z-1)w.subset[least(z)]|=one(i);
        w.normalize();
        for(int j=0;j<=i;j++){
            if((d&~w.different[j])==0&&(c&~w.outside[j])==0)w.outside[j]|=one(i);
        }
        return i;
    }
    void terms(State& s,int kind){
        auto& w=s.w;
        if(kind==0){
            for(int src:{x,y}){
                int a=sing(w,src);int b=sing(w,a);int c=sing(w,b);sing(w,c);
                int d=pair(w,src,a);sing(w,d);pair(w,d,a);
            }
        }else if(kind==1){
            int a=sing(w,x),b=sing(w,a);
            int c=pair(w,x,a),d=pair(w,0,x);
            for(int i:{x,a,b,c,d}){
                pair(w,i,0);pair(w,i,1);
            }
        }else if(kind==2){
            int a=sing(w,x),b=sing(w,y);
            for(int k:{x,y,a,b}){
                int c=pair(w,x,k);pair(w,y,k);sing(w,c);
            }
        }else if(kind==3){
            int a=build(w,one(x),true),b=build(w,one(x),true);
            pair(w,a,b);int c=sing(w,a);pair(w,x,c);pair(w,a,x);sing(w,c);
        }else if(kind==4){
            int a=build(w,0,true),b=build(w,0,true);
            pair(w,a,b);int c=sing(w,a);pair(w,x,c);pair(w,a,x);sing(w,c);
        }else if(kind==5){
            for(int src:{x,y}){
                int a=cover(w,one(src),one(src));
                cover(w,one(a),one(a));cover(w,one(a),one(src));
                cover(w,one(x),one(src));cover(w,one(y),one(src));
            }
        }else if(kind==6){
            int a=sing(w,x),b=pair(w,x,a),c=sing(w,a);
            int d=pair(w,0,1),e=sing(w,1);
            for(int i:{x,a,b,c,d,e}){pair(w,a,i);pair(w,b,i);}
        }else if(kind==7){
            emit(8);w.limit_point();
            int l=w.limit;
            sing(w,l);pair(w,l,x);pair(w,l,y);
            int a=sing(w,x);pair(w,l,a);pair(w,a,x);
            emit(8);w.limit_point();
        }else if(kind==8){
            int a=sing(w,x),b=sing(w,a),c=sing(w,b);
            for(int i:{a,b,c}){
                pair(w,i,x);pair(w,i,a);pair(w,i,b);
                build(w,one(i)|one(x)|one(a));
            }
        }else if(kind==9){
            for(int j:{x,y}){
                int a=build(w,one(j),true),b=pair(w,a,j);
                int c=build(w,one(a)|one(b),true);
                sing(w,c);pair(w,a,c);
            }
        }else if(kind==10){
            for(int j:{x,y}){
                int a=build(w,one(j)|one(x),true);
                int b=build(w,one(a)|one(x),true);
                pair(w,a,b);pair(w,b,x);pair(w,a,y);sing(w,b);
            }
        }else if(kind==11){
            int a=sing(w,x);
            int b=pair(w,x,a);
            for(int i:{0,1,x,a,b}){
                cover(w,one(i),one(x));cover(w,one(i)|one(x),one(x));cover(w,one(i),one(y));
            }
        }else if(kind==12){
            w.normalize();
            if(!w.members(y))return;
            emit(7);emit(y);int a=w.n;w.minimum(y);
            int b=pair(w,a,x);pair(w,a,y);sing(w,b);sing(w,a);
        }
    }
    bool start(State& s,int target,int n,int positive){
        code.clear();
        s=State{};
        Env e{};
        if(positive){
            emit(5);emit(1);emit(n);emit(target);
            s.w.finite(Hereditary,n);x=e[0]=target;
            if(g[0].end==1&&g[0].atoms.empty()&&g[0].children.size()==1){
                fire(0,0,e);affirm(s,g[0].children[0],e);
            }else s.bans.push_back({0,e,n});
        }else{
            s.w.generic();emit(1);x=e[0]=2;affirm(s,0,e);
        }
        y=s.arbitrary?least(s.arbitrary):x;
        s.initial=s.w.n;
        return true;
    }
    bool direct(State s,int type,int depth=0,int how=0,int maxgo=600){
        steps=tried=0;limit=maxgo*10;budget=maxgo;mode=how;
        if(type>=0)terms(s,type);
        return search(std::move(s),depth);
    }
    bool solveTerms(int level,const string& flags){
        bool pos=flags.find('T')!=string::npos;
        int count=0;
        for(int t=0;t<16;t++){
            if(!pos&&t)break;
            if(pos&&(t==3||t==11||flags[t]!='T'))continue;
            if(++count>3)break;
            State s;int n=max(2,t+1);
            start(s,t,n,pos);
            string base=code;
            for(int kind=0;kind<13;kind++){
                if(s.w.n+(kind==6||kind==11?18:15)>25)continue;
                code=base;
                if(direct(s,kind,level,level?2:0,level?1200:400))return true;
            }
        }
        return false;
    }
};
#ifndef RAYO_TERMS_LIBRARY
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int stage=stoi(argv[1]),count=0,pass=0;size_t length=0;
    ifstream in(argv[2]);string name=argv[3],pre,kind,flags,s;
    ofstream proved(name+".yes",ios::binary),todo(name+".left");
    int id;
    while(in>>id>>pre>>kind>>flags>>s){
        Terms c;c.setup(s);++count;
        if(c.solveTerms(stage,flags)){proved<<id<<" "<<c.code<<"\n";++pass;length+=c.code.size();}
        else todo<<id<<"\t"<<pre<<"\t"<<kind<<"\t"<<flags<<"\t"<<s<<"\n";
        if(count%200==0){cerr<<count<<" "<<pass<<endl;proved.flush();todo.flush();}
    }
    cout<<name<<" checked "<<count<<" passed "<<pass<<" left "<<count-pass<<" bytes "<<length<<endl;
}
#endif
