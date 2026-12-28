"""Small ground diagram input for the optional proof search."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import OLD,OUT
sys.path.insert(0,str(OLD/'src'))
from diagrams import FOURS,EQ,IN,HAS,REV

def ordinal(rel):
    vs=range(4)
    for i in vs:
        if rel(i,0)!=IN:continue
        for j in vs:
            if rel(j,i)==IN and rel(j,0)!=IN:return False
            if rel(j,0)==IN and rel(i,j)==0:return False
            if rel(j,i)==IN:
                for k in vs:
                    if rel(k,j)==IN and rel(k,i)!=IN:return False
    return True

def main():
    with (OUT/'domains.dat').open('w',encoding='ascii') as f:
        for t in FOURS:
            def r(i,j):
                if i==j:return EQ
                if i>j:return REV[r(j,i)]
                return t[j*(j-1)//2+i]
            print(*t,int(ordinal(r)),int(all(r(i,0)!=IN for i in range(1,4))),file=f)
if __name__=='__main__':main()
