#pragma once
// Standalone proof checker for the sparse cases. It does not use the search
// data structures or their routines for merging, branching or closing facts.
#include "format.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace cert {
using Word = std::uint32_t;
constexpr int Capacity=28;
inline Word one(int p){return Word(1)<<p;}
inline int least(Word p){return __builtin_ctz(p);}
inline void require(bool condition, const char* what){
    if(!condition)throw std::logic_error(what);
}
struct Atom {int left,right; bool eq;};
struct Block {
    int begin=0, end=0, parent=-1;
    std::vector<Atom> atoms;
    std::vector<int> children;
};

// Parse a tree from scratch. Only earlier points on the same path and
// a block's own locals are in scope. The parent of a block precedes it.
inline std::vector<Block> read_tree(const std::string& code){
    std::vector<Block> tree;
    std::vector<Word> scopes;
    size_t i=0;
    int next=1;
    auto digit=[&](){
        int z=code.at(i++)-'0';
        require(z>=0 && z<=5,"bad digit");
        return z;
    };
    do {
        int p=-1;
        if(i){
            require(code.at(i++)=='/',"expected block");
            p=digit();
            tree.at(p).children.push_back(int(tree.size()));
        }
        Block b;
        b.parent=p;
        b.begin=next;
        next+=digit();
        require(next<=6,"too many variables");
        b.end=next;
        Word scope=(p<0?1u:scopes.at(p)) | (one(next)-one(b.begin));
        scopes.push_back(scope);
        require(code.at(i++)==':',"expected colon");
        while(i<code.size()&&code[i]!='/'){
            int a=digit();char op=code.at(i++);int c=digit();
            require((scope&one(a))&&(scope&one(c)),"out of scope variable");
            require(op=='@'||op=='=',"bad atom");
            b.atoms.push_back({a,c,op=='='});
        }
        tree.push_back(std::move(b));
    }while(i<code.size());
    return tree;
}

// Rows point from the element to the containing set. Keep ALL names,
// including aliases. A fixed point, not destructive substitution, closes
// the facts under equality and the listed elementary set-theoretic rules.
struct World {
    using Rel=std::array<Word,Capacity>;
    int n=0, top=-1, predecessor=-1, limit=-1;
    int var[6]{};
    Word ordinal=0, listed=0;
    Rel same{},different{},member{},outside{},subset{},disjoint{};
    Rel entries{},restricted{};
    bool absurd=false;
    Word all()const{return one(n)-1;}
    int create(){
        require(n<Capacity,"too many point names");
        same[n]=one(n);
        return n++;
    }
    void fact(bool cond,const char *message)const{require(absurd||cond,message);}
    void identify(int i,int j){
        Word both=same[i]|same[j];
        for(Word w=both;w;w&=w-1)same[least(w)]=both;
    }
    void different_points(int i,int j){
        different[i]|=one(j);different[j]|=one(i);
    }
    void include(Word elems,int container){
        for(;elems;elems&=elems-1)member[least(elems)]|=one(container);
    }
    void definition(int x,Word contents,bool exact=true){
        include(contents,x);
        entries[x]=contents;
        if(exact)listed|=one(x);
        else restricted[x]=all();
    }
    Word members(int x)const{
        Word answer=0;
        for(int i=0;i<n;i++)if(member[i]&one(x))answer|=one(i);
        return answer;
    }
    void finite(Kind mode,int size){
        require(n==0 && size>=2 && size<=16,"bad basis");
        for(int i=0;i<size;i++){
            create();
            Word elems=one(i)-1;
            if(mode==Hereditary){
                elems=Word(i);
                if(i==0||i==1||i==3||i==11)ordinal|=one(i);
            }else if(mode==WithSingletonOne && i==4){
                elems=one(1);
            }else ordinal|=one(i);
            definition(i,elems);
            for(int j=0;j<i;j++)different_points(j,i);
        }
    }
    void generic(){
        finite(FiniteOrdinals,2);
        top=create();
        ordinal|=one(top);var[0]=top;
        include(3,top);
    }
    void tail(int start){
        finite(FiniteOrdinals,start);
        predecessor=create();top=create();var[0]=top;
        ordinal|=one(top);
        include(one(start-1)-1,predecessor);
        include(one(top)-1,top);
    }
    void normalize(){
        if(absurd)return;
        bool change=true;
        while(change){
            change=false;
            auto add=[&](Word &line,Word bits){
                if(bits&~line){line|=bits;change=true;}
            };
            // If i=j, copy both outgoing and incoming relations.
            for(int i=0;i<n;i++)if(same[i]!=one(i)){
                for(auto r:{&member,&outside,&different,&subset,&disjoint}){
                    for(Word w=same[i];w;w&=w-1)add((*r)[i],(*r)[least(w)]);
                    for(int j=0;j<n;j++)if((*r)[j]&one(i))add((*r)[j],same[i]);
                }
                if(ordinal&one(i))add(ordinal,same[i]);
            }
            Rel reach=member;
            for(int j=0;j<n;j++)for(int i=0;i<n;i++)
                if(reach[i]&one(j))reach[i]|=reach[j];
            for(int i=0;i<n;i++){
                if(reach[i]&same[i]){absurd=true;return;}
                // Descendants of ordinals are smaller ordinals. A limit
                // rank V_lambda used as an auxiliary point is transitive.
                if(reach[i]&ordinal)add(ordinal,one(i));
                add(member[i],reach[i]&ordinal);
                if(limit>=0)add(member[i],reach[i]&same[limit]);
                add(different[i],reach[i]);
                add(outside[i],same[i]);
                if(ordinal&one(i)){
                    if(different[i]&1)add(member[0],one(i));
                    if((different[i]&3)==3)add(member[1],one(i));
                }
                for(Word w=member[i];w;w&=w-1){
                    int j=least(w);
                    add(outside[j],one(i));
                    add(different[j],one(i)|1u);
                    add(different[0],one(j));
                    add(member[i],subset[j]);
                    add(outside[i],disjoint[j]);
                    // A member of j which is not a member of t distinguishes them.
                    add(different[j],outside[i]);
                }
                for(Word w=outside[i];w;w&=w-1)
                    add(different[least(w)],member[i]);
                for(Word w=subset[i];w;w&=w-1){
                    int j=least(w);
                    for(int k=0;k<n;k++)if(outside[k]&one(j))add(outside[k],one(i));
                }
                for(Word w=different[i];w;w&=w-1)add(different[least(w)],one(i));
                for(Word w=ordinal&different[i]&outside[i];(ordinal&one(i)) && w;w&=w-1)
                    add(member[least(w)],one(i)); // linear order
                if(predecessor>=0 && (member[i]&one(top)) && (different[i]&one(predecessor)))
                    add(member[i],one(predecessor));
                for(int j=0;j<n;j++)if(((listed&one(j)) || (restricted[j]&one(i)))
                                     && !(entries[j]&~different[i]))
                    add(outside[i],one(j));
                if((different[i]&same[i]) || (member[i]&outside[i])){
                    absurd=true;
                    return;
                }
            }
        }
    }
    void limit_point(){
        normalize();
        int k=create();
        if(limit<0){
            // Choose V_lambda above all named sets, lambda a limit ordinal.
            limit=k;
            include(one(k)-1,k);
        }else{
            // A fresh element of V_lambda above every named member of V_lambda.
            Word low=members(limit)&(one(k)-1);
            include(low,k);
            member[k]|=one(limit);
            for(int i=0;i<k;i++)different_points(i,k);
        }
    }
    void upper_point(){
        int k=create();
        include(one(k)-1,k);
        for(int i=0;i<k;i++)subset[i]|=one(k);
    }
    void minimum(int i){
        normalize();
        fact(members(i)!=0,"empty domain for Foundation");
        int k=create();
        member[k]|=one(i);
        disjoint[k]|=one(i);disjoint[i]|=one(k);
    }
    bool true_atom(const Atom &a)const{
        return (a.eq?same:member)[var[a.left]]&one(var[a.right]);
    }
    void assert_atom(const Atom &a){
        if(a.eq)identify(var[a.left],var[a.right]);
        else member[var[a.left]]|=one(var[a.right]);
    }
};
struct Reader {
    const std::vector<unsigned>& data;
    size_t cursor=0;
    const std::vector<Block> tree;
    Reader(const std::string &raw,const std::vector<unsigned>& record)
        :data(record),tree(read_tree(raw)){}
    unsigned next(){return data.at(cursor++);}
    int point(const World &w){
        unsigned i=next();require(i<unsigned(w.n),"unknown name");return int(i);
    }
    int child(int b){
        int d=int(next());
        require(tree.at(d).parent==b,"invalid subformula");
        return d;
    }
    // Witness tuples are either finite lists, or sets with private high
    // tags and optional unions of old sets. Direct dependencies must be
    // acyclic. Nothing is inferred from two finite-list names being distinct
    // syntactic expressions.
    void witnesses(const Block &b,World &w){
        if(b.begin==b.end)return;
        for(;;){
            unsigned op=next();
            if(op==MinimalElement)w.minimum(point(w));
            else if(op==LimitSet)w.limit_point();
            else if(op==UpperSet)w.upper_point();
            else {require(op==Tuple,"expected tuple");break;}
        }
        int old=w.n;
        unsigned count=next(),high=next();
        require(count<=unsigned(b.end-b.begin) && high<=1,"bad tuple flags");
        for(unsigned j=0;j<count;j++)w.create();
        int end=w.n;
        for(int i=b.begin;i<b.end;i++)w.var[i]=point(w);
        Word names=w.all(), old_names=one(old)-1;
        World::Rel deps{};
        for(int i=old;i<end;i++){
            Word elements=next(), covers=next(), tags=next();
            require(!(elements&~names)&&!(covers&~old_names)&&tags<=2,"invalid constructor");
            deps[i]=elements;
            if(!high){
                require(!tags&&!covers,"invalid finite list");
                w.definition(i,elements);
                continue;
            }
            // The old sets have lower rank than any of the private tags.
            // A tag is {h}, with all h distinct sets of the same high rank
            // and having no old element. Any visible h is named too.
            for(int j=0;j<end;j++)if(i!=j){
                w.different_points(i,j);
                if(j<old)w.outside[i]|=one(j);
            }
            for(Word u=covers;u;u&=u-1)w.subset[least(u)]|=one(i);
            if(tags){
                int tag=w.create();
                for(int j=0;j<tag;j++){
                    w.different_points(tag,j);
                    w.outside[j]|=one(tag);
                    if(j!=i)w.outside[tag]|=one(j);
                }
                elements|=one(tag);
                if(tags==2){
                    int h=w.create();
                    w.definition(tag,one(h));
                    for(int j=0;j<h;j++){
                        w.different_points(h,j);
                        w.outside[j]|=one(h);
                        if(j!=tag)w.outside[h]|=one(j);
                    }
                }
            }
            if(!covers)w.definition(i,elements,tags!=0);
            else w.include(elements,i);
        }
        Word done=old_names;
        for(unsigned k=0;k<count;k++)
            for(int i=old;i<end;i++)if(!(deps[i]&~done))done|=one(i);
        require(done==names,"cyclic witness definitions");
    }
    void prove(int b,World w){
        const auto &node=tree.at(b);
        witnesses(node,w);
        w.normalize();
        for(const auto &e:node.atoms)w.fact(w.true_atom(e),"positive atom not justified");
        for(int d:node.children)refute(d,w);
    }
    void refute(int b,World w){
        const auto &node=tree.at(b);
        // Introduce arbitrary supposed witnesses. Their positive atoms
        // hold and each immediate child is false under this assignment.
        for(int i=node.begin;i<node.end;i++)w.var[i]=w.create();
        for(const auto &e:node.atoms)w.assert_atom(e);
        for(int d:node.children){
            const auto &c=tree[d];
            if(!c.children.empty()||c.atoms.size()!=1||c.end-c.begin!=1)continue;
            const auto &e=c.atoms[0];
            if(!e.eq && e.left==c.begin && e.right<c.begin)w.identify(0,w.var[e.right]);
        }
        contradict(b,w);
    }
    void equate(int b,World w,int i,int j){
        w.identify(i,j);contradict(b,w);
    }
    // Verify the exact syntactic antecedent of the two-level rule before
    // concluding that the distinguished point belongs to {0,1}.
    void two_ranks(int b,World &w){
        const auto &c=tree[child(b)];
        require(c.children.empty()&&c.end-c.begin==2,"bad descent");
        int low=-1,mid=-1,high=-1;
        for(const auto &e:c.atoms){
            int l=e.left,r=e.right;
            if(l<c.begin&&r<c.begin)w.fact(w.true_atom(e),"missing descent hypothesis");
            else if(!e.eq&&l>=c.begin&&r>=c.begin&&low<0){
                require(l!=r,"degenerate descent");
                low=l;mid=r;
            }else if(!e.eq&&l>=c.begin&&r<c.begin&&high<0){
                high=r;
            }else require(false,"not a descent");
        }
        require(low>=0&&high>=0,"incomplete descent");
        for(const auto &e:c.atoms)
            if(e.left>=c.begin&&e.right<c.begin)require(e.left==mid,"broken descent");
        equate(b,w,w.var[high],0);
        equate(b,w,w.var[high],1);
    }
    void contradict(int b,World &w){
        w.normalize();
        unsigned op=next();
        if(op==Clash){
            require(w.absurd,"unsupported contradiction");return;
        }
        if(op==ByChild){
            prove(child(b),w);return;
        }
        if(op==TwoRanks){two_ranks(b,w);return;}
        if(op==Implication){
            const auto &p=tree[child(b)];
            require(p.children.size()==1,"not an implication");
            for(int i=p.begin;i<p.end;i++)w.var[i]=point(w);
            for(const auto &e:p.atoms)w.fact(w.true_atom(e),"missing implication premise");
            const auto &q=tree[p.children[0]];
            for(const auto &e:q.atoms)
                if(e.left<q.begin&&e.right<q.begin)w.assert_atom(e);
            contradict(b,w);return;
        }
        int i=point(w);
        if(op==SplitEmpty){
            unsigned ord=next();
            equate(b,w,i,0);
            w.different_points(i,0);
            if(ord){
                w.fact(w.ordinal&one(i),"not an ordinal");
                w.member[0]|=one(i);
            }else{
                int name=w.create();w.member[name]|=one(i);
            }
            contradict(b,w);return;
        }
        int j=point(w);
        if(op==FiniteChoice){
            Word choices=next();
            require(!(choices&~w.all()),"bad choice");
            w.fact(w.member[j]&one(i),"not a known member");
            Word covered=0;
            for(Word z=choices;z;z&=z-1)covered|=w.same[least(z)];
            bool complete=false;
            for(Word v=w.listed&w.same[i];v;v&=v-1)
                if(!(w.entries[least(v)]&~covered))complete=true;
            w.fact(complete,"missing case of finite set");
            for(Word z=choices;z;z&=z-1)equate(b,w,j,least(z));
            return;
        }
        if(op==SplitMember){
            World positive=w;
            positive.member[i]|=one(j);
            contradict(b,positive);
            w.outside[i]|=one(j);
            contradict(b,w);return;
        }
        require(op==SplitEquality,"unrecognized branch");
        equate(b,w,i,j);
        w.different_points(i,j);
        contradict(b,w);
    }
    unsigned example(){
        unsigned mode=next(),n=next(),input=next(),extra=next();
        require(input<n&&n<=16&&n>=2,"basis size");
        require(mode==FiniteOrdinals||mode==Hereditary||(mode==WithSingletonOne&&n==5),"basis type");
        World w;w.finite(Kind(mode),n);w.var[0]=int(input);
        if(extra)w.limit_point();
        prove(0,w);
        // Cross-basis comparison for the finite roots.
        if(mode==Hereditary)return input;
        if(mode==WithSingletonOne&&input==4)return 2;
        return input==0?0:input==1?1:input==2?3:input==3?11:100+input;
    }
    void run(){
        unsigned mode=next();
        if(mode==TwoExamples){
            auto a=example();auto b=example();
            require(a!=b,"two examples coincide");
        }else if(mode==TailAndPoints){
            int k=int(next());unsigned extra=next();
            require(k>=2&&k<=6,"invalid tail cutoff");
            for(int m=2;m<=k;m++){
                World w;
                if(m==k)w.tail(k);
                else {w.finite(FiniteOrdinals,m+1);w.var[0]=m;}
                if(extra)w.limit_point();
                refute(0,w);
            }
        }else{
            World w;w.generic();
            if(mode==FailsEverywhere)refute(0,w);
            else {require(mode==HoldsEverywhere,"invalid header");prove(0,w);}
        }
        require(cursor==data.size(),"unconsumed proof data");
    }
};
inline void verify(const std::string &code,const std::vector<unsigned>& record){
    Reader read(code,record);
    try {read.run();}
    catch(const std::exception &e){
        throw std::runtime_error("word "+std::to_string(read.cursor)+" of "
             +std::to_string(record.size())+": "+e.what());
    }
}
} // namespace cert
