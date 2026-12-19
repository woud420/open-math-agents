import A211384Track22JointManyLayout

/-!
# A finite budget for the first thirty deletion intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def manyScale := 2^30

def manyBudget (p : Nat) : Nat → Nat
  | 0 => 0
  | 1 => if p%3=1 then 3579855241216 else 4624606035968
  | 2 => if p%3=1 then 6064493821952 else 7159710482432
  | 3 => if p%3=1 then 7956426915840 else 9001177710592
  | 4 => if p%3=1 then 9112578424832 else 9848091574272
  | 5 => if p%3=1 then 9690654179328 else 10271548506112
  | 6 => if p%3=1 then 9979692056576 else 10483276972032
  | 7 => if p%3=1 then 10124210995200 else 10589141204992
  | 8 => if p%3=1 then 10196470464512 else 10642073321472
  | 9 => if p%3=1 then 10232600199168 else 10668539379712
  | 10 => if p%3=1 then 10250665066496 else 10681772408832
  | 11 => if p%3=1 then 10259697500160 else 10688388923392
  | 12 => if p%3=1 then 10264213716992 else 10691697180672
  | 13 => if p%3=1 then 10266471825408 else 10693351309312
  | 14 => if p%3=1 then 10267600879616 else 10694178373632
  | 15 => if p%3=1 then 10268165406720 else 10694591905792
  | 16 => if p%3=1 then 10268447670272 else 10694798671872
  | 17 => if p%3=1 then 10268588802048 else 10694902054912
  | 18 => if p%3=1 then 10268659367936 else 10694953746432
  | 19 => if p%3=1 then 10268694650880 else 10694979592192
  | 20 => if p%3=1 then 10268712292352 else 10694992515072
  | 21 => if p%3=1 then 10268721113088 else 10694998976512
  | 22 => if p%3=1 then 10268725523456 else 10695002207232
  | 23 => if p%3=1 then 10268727728640 else 10695003822592
  | 24 => if p%3=1 then 10268728831232 else 10695004630272
  | 25 => if p%3=1 then 10268729382528 else 10695005034112
  | 26 => if p%3=1 then 10268729658176 else 10695005236032
  | 27 => if p%3=1 then 10268729796000 else 10695005336992
  | 28 => if p%3=1 then 10268729864912 else 10695005387472
  | 29 => if p%3=1 then 10268729899368 else 10695005412712
  | 30 => if p%3=1 then 10268729916596 else 10695005425332
  | _ => 9970*manyScale

def manyLevel (p i j : Nat) := min 11 (i+j+1+manyExtra p i j)

def manyDepth (p i j : Nat) := i+j+1-manyLoss p

def manyRate (n : Nat) := if n%2=1 then 6310 else 4307
def manyWeight (p i j : Nat) :=
  let n := manyDepth p i j
  let s := fiveRate (manyLevel p i j)*manyScale
  let r := if n=0 then s else min s (manyRate n*2^(30-(n-1)/2))
  if p%3=1 ∧ i≤2 then r else max r (manyRate (i+j+1)*2^(30-(i+j)/2))

def manyCheck (p : Nat) := (List.range 31).all (fun i =>
    decide (manyBudget p i≤9970*manyScale) &&
    (List.range i).all (fun j =>
      decide (manyBudget p j+(i-j)*manyWeight p i j≤manyBudget p i)))

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem many_check_one : manyCheck 1 = true := by decide +kernel
theorem many_check_two : manyCheck 2 = true := by decide +kernel

end A211384Rounding
#print axioms A211384Rounding.many_check_one
#print axioms A211384Rounding.many_check_two
