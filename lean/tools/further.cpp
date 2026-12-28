// Additional search at exactly 55 symbols. Adapted from the original
// boundary/further.cpp. Every proposed proof is exported for Lean replay.
#define RAYO_SEARCH_LIBRARY
#include "reason.cpp"
#define RAYO_RECODE_LIBRARY
#include "recode.cpp"

struct More {
    Solver s;
    Compiler c;
    string run(const string& src,int effort=0){
        s.parse(src);c.tree=read_tree(src);
        string three,negative;
        auto point=[&](int stage,bool yes,int type,int idx,bool lim=false)->string{
            Facts f;Mapping w;
            if(type==0){
                int n=max(2,idx+1);
                f.line(n);f.id[0]=idx;
                w.init(n,idx);
            }else if(type==1){
                int n=max(5,idx+1);
                f.hf(n);f.id[0]=idx;
                w.init(n,idx);
            }else{
                f.ordlarge(idx);
                w.init(idx+2,idx+1);
            }
            if(lim)f.envelope();
            s.stage=stage;
            s.split_depth=stage<2?0:5;
            s.stop=s.calls+(stage<8?5000:15000);
            s.proof.clear();
            if(!(yes?s.prove(0,f):s.refute(0,f)))return "";
            c.proof.clear();c.pc=0;c.data=s.proof;
            if(yes){
                if(lim){c.digit(8);w.newpoint();}
                c.prove(0,0,w);
            }else c.refute(0,w,lim);
            if(c.pc!=c.data.size())throw logic_error("unexpected words");
            return c.proof;
        };
        auto header=[](initializer_list<int> a){string h;for(int v:a)h+=char(v+33);return h;};
        for(int stage:{0,2,5,8,11,9,10}){
            if(effort==0&&stage>5)break;
            string proof=point(stage,true,0,2);
            if(!proof.empty())return header({5,0,3,2})+proof;
            proof=point(stage,false,2,3);
            if(!proof.empty())return header({7,0})+proof;
            if(negative.empty()&&three.empty())negative=point(stage,false,0,3);
            if(!negative.empty()){
                proof=point(stage,false,2,4);
                if(!proof.empty())return header({7,1})+negative+proof;
            }else{
                if(three.empty())three=point(stage,true,0,3);
                if(!three.empty()){
                    proof=point(stage,true,0,4);
                    if(!proof.empty())return header({4,0,4,3,0,5,4})+three+proof;
                }
            }
            if(stage>=5){
                proof=point(stage,false,2,3,true);
                if(!proof.empty())return header({7,0})+proof;
                for(int lim=0;lim<=1;lim++){
                    proof=point(stage,true,2,3,bool(lim));
                    if(!proof.empty())return header({6})+proof;
                }
                if(!negative.empty()){
                    proof=point(stage,false,2,4,true);
                    if(!proof.empty())return header({7,1})+negative+proof;
                }
            }
            if(stage==5||stage==11){
                for(int j:{0,1,3,2,4,5,6,7,8,9,10,12,13,14,15}){
                    proof=point(stage,true,1,j);
                    if(!proof.empty())return header({5,1,max(5,j+1),j})+proof;
                }
            }
        }
        return "";
    }
};
int main(int argc,char**argv){
    if(argc<4)return 1;
    int level=stoi(argv[1]),id,count=0,pass=0;string name=argv[3],text;
    ifstream file(argv[2]);ofstream out(name+".yes",ios::binary),no(name+".left");
    while(file>>id>>text){
        More task;
        auto proof=task.run(text,level);
        if(!proof.empty()){out<<id<<" "<<proof<<"\n";pass++;}
        else no<<id<<"\t"<<text<<"\n";
        if(++count%500==0){cerr<<count<<" "<<pass<<"\n";out.flush();no.flush();}
    }
    cout<<name<<" "<<count<<" "<<pass<<" "<<count-pass<<endl;
}
