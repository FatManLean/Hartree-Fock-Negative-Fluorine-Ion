import W_E
import Blob
set_option maxRecDepth 1000000
noncomputable section
open PK
def c0 : Cst := { w := 108, De := 20, Dx := 22, n := 21, k := 6, q := 9, p := 10, b := 42, s := 32, h := 10, Kf := 2^60, Km := 2^80, Kr := 2^40, cm := 2^100, ln := 4, ld := 1, rm := 700000000 }
def kon : Kon := { X := blob1n% 0 "kon.bin", Y := blob1n% 1 "kon.bin", B := blob1n% 2 "kon.bin", B1 := blob1n% 3 "kon.bin", H1 := blob1n% 4 "kon.bin", H := blob1n% 5 "kon.bin", hX := blob1i% 6 "kon.bin", s2 := blob1i% 7 "kon.bin", s3 := blob1i% 8 "kon.bin", bv := blob1i% 9 "kon.bin", bd := blob1i% 10 "kon.bin" }
def Z21 : List ℤ := lst 21 fun _ => 0
def dat : Dat := { Kv := blob% "k.bin", Mr := blob% "Mr.bin", F1r := blob% "F1r.bin", F2r := blob% "F2r.bin", F1t := blobI% 6 "F1t.bin", F2t := blobI% 6 "F2t.bin", rr := blob1i% 11 "kon.bin", eD := Z21, eG := Z21, eGt := lst 6 fun _ => 0, eH := lst 6 fun _ => 0 }
def UU : List (List (List ℕ)) := blobU% 27 11 "U.bin"
set_option profiler true
theorem test : cellck c0 kon dat UU = true := by decide +kernel
