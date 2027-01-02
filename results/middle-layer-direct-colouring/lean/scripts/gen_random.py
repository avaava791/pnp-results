import random,sys
random.seed(1)
out=[]
for m in list(range(9,41))+[63,64,65,96,127,128,129]:
    for _ in range(300):
        kind=random.random()
        if kind<0.3:
            # structured: constant dyadic blocks with random level
            j=random.randint(0,max(0,(2*m).bit_length()-2))
            b=2**j
            if (2*m)%b: b=1
            nb=2*m//b
            if nb%2: b=1; nb=2*m
            blocks=[1]*(nb//2)+[0]*(nb//2); random.shuffle(blocks)
            x=[v for v in blocks for _ in range(b)]
            # maybe break one pair
        elif kind<0.4:
            x=[1,0]*m if random.random()<.5 else [0,1]*m
        else:
            x=[1]*m+[0]*m; random.shuffle(x)
        out.append(''.join(map(str,x)))
print('\n'.join(out))
