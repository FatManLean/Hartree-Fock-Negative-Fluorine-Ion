import math
def hoB(s,BR,bS,q,B): return B*BR//2**s+(q+1)+bS
def hoD(s,BR,dR,dS,q,B,d): return (B*dR+BR*d+d*dR)//2**s+(q+2)+dS
def FK(L,J,BA,dA,BE,dE,BR):
    """smallest b, e allowed by the structure PU.FK"""
    assert 14+L<=24 and J*(BA*BE)<2**175
    B0=J*(BA*BE)//2**44+14;dS=J*(BA*dE+BE*dA+dA*dE)//2**44+15;q,B,d=14,0,0
    for _ in range(L):
        assert B*BR<2**175;B,d=hoB(60,BR,B0,q,B),hoD(60,BR,3,dS,q,B,d);q+=1
    return B,d
