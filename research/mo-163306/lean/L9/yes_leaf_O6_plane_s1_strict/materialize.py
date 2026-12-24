"""Emit standalone GAP pc presentations from selected layer rows using cand_1 as template."""
from pathlib import Path
from layers import base

def emit(number,action,squares,word,central):
    source=Path("cand_1.g").read_text().replace("L9Strict1",f"L9Strict{number}")
    fields={"A":action,"L":squares,"v":[x|(z<<6) for x,z in zip(word,central,strict=True)]}
    for line in source.splitlines():
        key=line.strip().split(":=")[0]
        if key in fields:
            source=source.replace(line,"  "+key+":="+str(fields[key]).replace(" ","")+";")
    Path(f"cand_{number}.g").write_text(source)

if __name__=="__main__":
    emit(2,base,[0,0,3,0,3,0],[24,22,38,1,54,14,62,36,46,48,14,32,46,16,44],[2,0,2]+[0]*12)
    emit(3,base,[0,0,2,2,0,2],[16,32,14,1,40,48,22,18,48,46,56,8,48,38,50],[0]*15)
    emit(4,base,[0,0,2,2,0,2],[16,32,14,1,40,48,22,18,48,46,56,8,48,38,50],[1,1,2]+[0]*12)
    sheared=[row.copy() for row in base]
    sheared[0][0]=0
    sheared[2][0]=3
    sheared[4][-1]=2
    emit(5,sheared,[3,0,3,3,0,3],[18,2,0,1,2,16,36,34,16,36,10,0,42,14,48],[0,0,2]+[0]*12)
    sheared[0][0]=1
    sheared[1][0]=1
    emit(16,sheared,[2,0,1,0,1,0],[10,4,2,1,0,36,0,24,10,0,2,0,36,2,22],[2,0,3]+[0]*12)
