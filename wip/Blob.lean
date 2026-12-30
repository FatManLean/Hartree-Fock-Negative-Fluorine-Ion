import Lean
open Lean Meta Elab Term
/-- big natural number from bytes, little endian, by halving -/
partial def natOf (b : ByteArray) (i n : Nat) : Nat :=
  if n ≤ 8 then Id.run do
    let mut r := 0
    for j in [0:n] do r := r + (b.get! (i+j)).toNat <<< (8*j)
    return r
  else let h := n / 2; natOf b i h + (natOf b (i+h) (n-h)) <<< (8*h)
/-- file: records  sign(1) length(4) bytes -/
partial def readInts (b : ByteArray) (i : Nat) (acc : Array Int) : Array Int :=
  if i ≥ b.size then acc else
    let n := natOf b (i+1) 4; let v := natOf b (i+5) n
    readInts b (i+5+n) (acc.push (if b.get! i == 1 then -(v : Int) else v))
def intE (z : Int) : Expr := if z ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit z.toNat) else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-z-1).toNat)
def listE (l : List Int) : Expr := l.foldr (fun z e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Int) (intE z) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Int))
elab "blob%" s:str : term => do
  let b ← IO.FS.readBinFile s.getString
  return listE (readInts b 0 #[]).toList
/-- nested list literal: blob2% n "file" : list of lists of n naturals -/
def natE (z : Int) : Expr := mkRawNatLit z.toNat
def listN (l : List Expr) (t : Expr) : Expr := l.foldr (fun z e => mkApp3 (mkConst ``List.cons [0]) t z e) (mkApp (mkConst ``List.nil [0]) t)
partial def chunk {α} (n : Nat) (l : List α) : List (List α) := if l.isEmpty then [] else l.take n :: chunk n (l.drop n)
elab "blob1%" s:str : term => do
  let b ← IO.FS.readBinFile s.getString
  return listN ((readInts b 0 #[]).toList.map natE) (Lean.mkConst ``Nat)
elab "blob2%" n:num s:str : term => do
  let b ← IO.FS.readBinFile s.getString
  let t := Lean.mkConst ``Nat
  return listN ((chunk n.getNat ((readInts b 0 #[]).toList.map natE)).map fun l => listN l t) (mkApp (Lean.mkConst ``List [0]) t)
/-- upper triangle: N rows, entries of p leaves -/
elab "blobU%" n:num p:num s:str : term => do
  let b ← IO.FS.readBinFile s.getString
  let t := Lean.mkConst ``Nat; let lt := mkApp (Lean.mkConst ``List [0]) t; let llt := mkApp (Lean.mkConst ``List [0]) lt
  let mut es := chunk p.getNat ((readInts b 0 #[]).toList.map natE)
  let mut rows : Array Expr := #[]
  for i in [0:n.getNat] do
    let m := n.getNat - i
    rows := rows.push (listN ((es.take m).map fun l => listN l t) lt); es := es.drop m
  return listN rows.toList llt
/-- rows of integers -/
elab "blobI%" n:num s:str : term => do
  let b ← IO.FS.readBinFile s.getString
  let t := Lean.mkConst ``Int; let lt := mkApp (Lean.mkConst ``List [0]) t
  return listN ((chunk n.getNat ((readInts b 0 #[]).toList.map intE)).map fun l => listN l t) lt
/-- one integer of a file -/
elab "blob1i%" i:num s:str : term => do
  let b ← IO.FS.readBinFile s.getString
  return intE ((readInts b 0 #[])[i.getNat]!)
elab "blob1n%" i:num s:str : term => do
  let b ← IO.FS.readBinFile s.getString
  return natE ((readInts b 0 #[])[i.getNat]!)
