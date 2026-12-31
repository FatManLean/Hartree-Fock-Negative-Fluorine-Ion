"""DQ.lean: matrix products with fixed shifts (column width 3024 bits)"""
o=['import KF','set_option linter.unusedVariables false','set_option maxRecDepth 100000','noncomputable section','namespace PU','open PK','universe w','variable {δ : Type w}']
def dl(K):
    t='Nat.mul (Nat.land A M) b0'
    for k in range(1,K): t='Nat.add (%s) (Nat.mul (Nat.land (Nat.shiftRight A %d) M) b%d)'%(t,3024*k,k)
    return 'def dq%d (M : Nat) (l rows : List Nat) : List Nat := '%K+' '.join('uc l fun b%d l =>'%k for k in range(K))+' mp (fun A => %s) rows'%t
def tl(K):
    t='Nat.land (Nat.shiftRight b0 q) M'
    for k in range(1,K): t='Nat.add (%s) (Nat.shiftLeft (Nat.land (Nat.shiftRight b%d q) M) %d)'%(t,k,3024*k)
    return 'def tq%d (M : Nat) (l qs : List Nat) : List Nat := '%K+' '.join('uc l fun b%d l =>'%k for k in range(K))+' mp (fun q => %s) qs'%t
for K in range(2,54,2): o.append(dl(K));o.append(tl(K))
o.append('def tq (L : Nat) : Nat → List Nat → List Nat → List Nat :=')
for K in range(2,52,2): o.append('  cond (Nat.ble L %d) tq%d ('%(K,K))
o.append('  tq52'+')'*25)
o.append('def dq (L : Nat) : Nat → List Nat → List Nat → List Nat :=')
for K in range(2,52,2): o.append('  cond (Nat.ble L %d) dq%d ('%(K,K))
o.append('  dq52'+')'*25)
o.append('end PU\nend')
open('DQ.lean','w').write('\n'.join(o)+'\n')
