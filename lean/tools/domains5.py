"""Materialize five-place masks only for the heuristic search."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import OLD,OUT
sys.path.insert(0,str(OLD/'src'))
from diagrams import FOURS,EQ,IN,HAS,REV,product

def main():
    out=[]
    for t in FOURS:
        base=[[EQ if i==j else None for j in range(5)]for i in range(5)]
        for j in range(4):
            for i in range(j):base[i][j]=t[j*(j-1)//2+i];base[j][i]=REV[base[i][j]]
        reach=[[base[i][j]==IN for j in range(4)]for i in range(4)]
        for k in range(4):
            for i in range(4):
                if reach[i][k]:
                    for j in range(4):reach[i][j]|=reach[k][j]
        for tail in product(range(4),repeat=4):
            if any((tail[i]==EQ and tail[j]!=base[j][i]) or
                   (base[i][j]==EQ and tail[i]!=tail[j]) or
                   (tail[i]==HAS and tail[j]==IN and reach[i][j])
                   for i in range(4) for j in range(4)):continue
            for i in range(4):
                base[i][4]=tail[i];base[4][i]=REV[tail[i]]
            members=[i for i in range(1,5)if base[i][0]==IN]
            ordinal=not any((base[j][i]==IN and (base[j][0]!=IN or
                  any(base[k][j]==IN and base[k][i]!=IN for k in range(5)))) or
                  (base[j][0]==IN and base[i][j]==0) for i in members for j in range(5))
            out.append((*t,*tail,int(ordinal),int(not members)))
    with (OUT/'domains5.dat').open('w',encoding='ascii') as f:
        print(len(out),file=f)
        # Interleave the chart rows to reject most non-matches early.
        import math
        inc=1961
        while math.gcd(inc,len(out))>1:inc+=1
        for j in range(len(out)):print(*out[(j*inc)%len(out)],file=f)
    print(len(out),sum(x[-2] for x in out),sum(x[-1] for x in out))
if __name__=='__main__':main()
