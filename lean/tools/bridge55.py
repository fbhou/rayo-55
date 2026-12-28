from pathlib import Path
import sys
from bridge import encode

def main(src,dst):
    with Path(dst).open('w',encoding='ascii',newline='\n') as out:
        for l in Path(src).read_text().splitlines():
            i,positive,swaps,*arg,raw,proof=l.split()
            assert swaps[0]=='-'
            ids=([9]+list(map(int,arg)) if arg else [])+list(map(int,swaps[1:]))
            line=chr(33+int(positive))+chr(33+len(ids))+''.join(chr(33+k) for k in ids)
            print(i,line+encode(raw)+proof,file=out)
if __name__=='__main__':main(*sys.argv[1:])
