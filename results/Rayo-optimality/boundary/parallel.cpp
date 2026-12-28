#define RAYO_SEARCH_LIBRARY
#include "../src/reason.cpp"
#include <future>
#include <sstream>
#include <mutex>
std::mutex writer;
struct Result {long long all=0,left=0;};
Result part(string filename,int worker,int workers,int width){
    Result counts;
    ifstream src(filename,ios::binary);
    if(!src)throw runtime_error("input");
    src.seekg(0,ios::end);
    long long length=src.tellg();
    if(length%width)throw runtime_error("width mismatch");
    long long rows=length/width;
    long long firstrow=rows*worker/workers,lastrow=rows*(worker+1)/workers;
    src.seekg(firstrow*width);
    ofstream dst("spare"+to_string(worker)+".txt");
    if(!dst)throw runtime_error("output");
    Solver solver;
    string s;
    auto start=chrono::steady_clock::now();
    for(long long i=firstrow;i<lastrow;++i){
        if(!getline(src,s)||s.size()+1!=unsigned(width))throw runtime_error("bad record");
        if(s.back()=='\r')s.pop_back();
        solver.parse(s);
        int result=0;
        for(int j=0;j<=11&&!result;j++){
            solver.stage=j;result=solver.decide();
        }
        ++counts.all;
        if(result){
            try {cert::verify(s,solver.proof);}
            catch(const exception &e){
                cerr<<s<<" "<<e.what()<<"\n";throw;
            }
        }else{dst<<s<<"\n";++counts.left;}
        if(counts.all%1000000==0 || i+1==lastrow){
            lock_guard<mutex> lock(writer);
            dst.flush();
            cout<<"worker "<<worker<<" checked "<<counts.all<<" / "<<lastrow-firstrow
                <<" left "<<counts.left<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        }
    }
    dst.close();
    if(!dst)throw runtime_error("incomplete output");
    return counts;
}
int main(int argc,char **argv){
    if(argc!=4)return 1;
    int jobs=stoi(argv[2]),width=stoi(argv[3]);
    vector<future<Result>> p;
    for(int i=0;i<jobs;i++)p.push_back(async(launch::async,part,string(argv[1]),i,jobs,width));
    Result total;
    for(auto &f:p){Result r=f.get();total.all+=r.all; total.left+=r.left;}
    cout<<"Total "<<total.all<<" left "<<total.left<<endl;
}
