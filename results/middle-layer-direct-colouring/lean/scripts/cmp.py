import sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rule import c
bad=0;n=0
for line in open(sys.argv[1]):
    m,w,v=line.split(); x=[1 if ch=='1' else -1 for ch in w]
    n+=1
    if c(x)!=int(v): bad+=1
print(n,bad)
