# cold start: forced exponents count
def oddpart(x):
    while x%2==0: x//=2
    return x
for n in range(3,41):
    forced=[x for x in range(1,2*n+1) if 2*oddpart(x)>n]   # odd part > n/2 : column height <=2
    # column height of odd m: number of 2^j m <= 2n
    print(n, len(forced)-n, end=' | ')
    if n%8==2: print()
