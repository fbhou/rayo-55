// Standalone audit tool. No search routines linked.
#include "replay.hpp"
#include <fstream>
#include <iostream>
#include <string>

int main(int argc,char **argv){
    static_assert(sizeof(unsigned)==4,"certificate words require 32 bits");
    if(argc!=4)throw std::runtime_error("usage: replay cases proofs residual");
    std::ifstream cases(argv[1]), proofs(argv[2],std::ios::binary);
    std::ofstream residual(argv[3]);
    if(!cases||!proofs||!residual)throw std::runtime_error("path error");
    std::vector<unsigned> words;
    std::string code;
    unsigned count=0,open=0;
    while(cases>>code){
        ++count;
        unsigned size=0;
        proofs.read(reinterpret_cast<char*>(&size),4);
        if(!proofs||size>50000000)throw std::runtime_error("incomplete or invalid record");
        if(!size){ residual<<code<<"\n";++open;continue; }
        words.resize(size);
        proofs.read(reinterpret_cast<char*>(words.data()),4*size);
        if(!proofs)throw std::runtime_error("truncated proof");
        try {cert::verify(code,words);}
        catch(const std::exception &e){
            std::cerr<<"Record "<<count<<" of "<<argv[1]<<" "<<code<<": "<<e.what()<<"\n";
            return 1;
        }
    }
    residual.close();
    if(!cases.eof()||!residual||proofs.peek()!=std::char_traits<char>::eof())
        throw std::runtime_error("unmatched files");
    std::cout<<"Verified "<<count-open<<" certificates, left "<<open<<"\n";
}
