// Optional boundary test. Only ordinals >=3 are targets here.
#define RAYO_SEARCH_LIBRARY
#include "../src/reason.cpp"

struct Boundary {
    Solver s;
    int limit=30000;
    string code;
    bool point(int phase,bool value,int mode,int idx,bool env){
        Facts f;
        cert::World w;
        if(mode==0){
            auto n=max(2,idx+1);
            f.line(n);f.id[0]=idx;
            w.finite(cert::FiniteOrdinals,n);w.var[0]=idx;
        }else if(mode==1){
            int n=max(5,idx+1);
            f.hf(n);f.id[0]=idx;
            w.finite(cert::Hereditary,n);w.var[0]=idx;
        }else{
            f.ordlarge(idx);w.tail(idx);
        }
        if(env){f.envelope();w.limit_point();}
        s.stage=phase;
        s.split_depth=phase<2?0:5;
        s.stop=s.calls+limit;
        s.proof.clear();
        bool result=value?s.prove(0,f):s.refute(0,f);
        if(!result)return false;
        cert::Reader reader(code,s.proof);
        try{
            if(value)reader.prove(0,w);else reader.refute(0,w);
            cert::require(reader.cursor==reader.data.size(),"incomplete");
        }catch(const exception &e){
            cerr<<code<<" phase "<<phase<<" value "<<value<<" mode "<<mode<<" idx "<<idx<<" "<<e.what()<<"\n";
            throw;
        }
        return true;
    }
    int decide(){
        s.parse(code);
        bool three=false, four=false, no3=false;
        for(int p:{0,2,5,8,11,9,10}){
            limit=p<8?5000:15000;
            if(point(p,true,0,2,false))return 1;
            if(point(p,false,2,3,false))return 2;
            if(!no3&&!three)no3=point(p,false,0,3,false);
            if(no3&&point(p,false,2,4,false))return 2;
            if(!three&&!no3)three=point(p,true,0,3,false);
            if(three&&!four)four=point(p,true,0,4,false);
            if(three&&four)return 3;
            if(p==5||p>=8){
                if(point(p,false,2,3,true))return 2;
                if(point(p,true,2,3,true))return 3;
                if(point(p,true,2,3,false))return 3;
                if(no3&&point(p,false,2,4,true))return 2;
            }
            if(p==5||p==11){
                for(int j:{0,1,2,3,4,5,6,7,8,9}){
                    if(point(p,true,1,j,false))return 4;
                }
            }
        }
        return 0;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    ifstream src(argv[1]);ofstream dst(argv[2]);
    if(!src||!dst)return 2;
    auto start=chrono::steady_clock::now();
    Boundary task;
    int stats[5]{};
    while(src>>task.code){
        int res=task.decide();
        stats[res]++;
        if(!res)dst<<task.code<<"\n";
    }
    if(!src.eof()||!dst)return 3;
    cout<<"left "<<stats[0]<<" at2 "<<stats[1]<<" false "<<stats[2]
        <<" nonunique "<<stats[3]<<" small "<<stats[4]<<" seconds "
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
