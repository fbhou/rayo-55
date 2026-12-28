"""Prepare untrusted implication witnesses from the search output."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check import OUT,OLD
sys.path.insert(0,str(OLD/'src'))
from inspect_cases import decode

def encode(text):
    b,c=decode(text)
    def pack(i,incoming):
        vs,ats=b[i]
        slots=['xabcde'.index(x) for x in vs]+incoming
        e=[len(vs),len(ats),len(c[i])]
        for x,r,y in ats:e.extend((slots.index(x),slots.index(y),int(r=='=')))
        return ''.join(chr(33+x) for x in e)+''.join(pack(j,slots) for j in c[i])
    return pack(0,[0])
def main(src,dst):
    with Path(dst).open('w',encoding='ascii',newline='\n') as out:
        for line in Path(src).read_text().splitlines():
            i,pos,neg,scope,target,proof=line.split()
            print(i,chr(33+int(pos))+encode(target)+proof,file=out)
if __name__=='__main__':main(*sys.argv[1:])
