import A211384ABCPellSmall

/-!
# Uniform sign tests for the remaining coefficients

For j=Gd≥3 the ratio B/A=1+(H+1)/(Hj) is in (1,3/2].
The discriminants and depressed coefficients have fixed signs
there. For each resultant finitely many smaller j or H have
to be checked separately.
-/

namespace A211384ABC

set_option maxHeartbeats 3200000
set_option maxRecDepth 2200

local macro "gap_sign " H:ident j:ident : tactic =>
  `(tactic|
    (try unfold cubicR
     try unfold cubicQ
     obtain ⟨t,ht,hT⟩ : ∃ t : ℤ, 0≤t ∧ $H=t+2 := ⟨$H-2,by omega,by omega⟩
     obtain ⟨v,hv,hV⟩ : ∃ v : ℤ, 0≤v ∧ $j=v+3 := ⟨$j-3,by omega,by omega⟩
     rw [hT,hV]
     first
     | (apply ne_of_gt; ring_nf; positivity)
     | (apply ne_of_lt; rw [← neg_pos]; ring_nf; positivity)
     | (rw [← sub_pos]; ring_nf; positivity)))

local macro "gap_res " H:ident j:ident h₀:num j₀:num : tactic =>
  `(tactic|
    (obtain ⟨t,ht,hT⟩ : ∃ t : ℤ, 0≤t ∧ $H=t+$h₀ := ⟨$H-$h₀,by omega,by omega⟩
     obtain ⟨v,hv,hV⟩ : ∃ v : ℤ, 0≤v ∧ $j=v+$j₀ := ⟨$j-$j₀,by omega,by omega⟩
     rw [hT,hV]
     first
     | (apply ne_of_gt; ring_nf; positivity)
     | (apply ne_of_lt; rw [← neg_pos]; ring_nf; positivity)))

local macro "gap_single " H:ident h₀:num : tactic =>
  `(tactic|
    (obtain ⟨t,ht,hT⟩ : ∃ t : ℤ, 0≤t ∧ $H=t+$h₀ := ⟨$H-$h₀,by omega,by omega⟩
     rw [hT]
     first
     | (apply ne_of_gt; ring_nf; positivity)
     | (apply ne_of_lt; rw [← neg_pos]; ring_nf; positivity)))

theorem gap_certificate4A {H j : ℤ} (hh : 2≤H) (hj : 3≤j) (hex : H≠2 ∨ j≠3) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 4 A B A := by
  intro A B
  refine ⟨A,B+2*A,2*B-A,B-3*A,2*B^2-9*A*B+9*A^2,?_,?_,?_,?_,?_,?_,bezout4A A B⟩
  · dsimp [B,A]; positivity
  · dsimp [B,A]; positivity
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  dsimp [B,A]
  by_cases he : H=2
  · rw [he]
    gap_single j 4
  gap_res H j 3 3

theorem gap_certificate4B {H j : ℤ} (hh : 2≤H) (hj : 3≤j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 4 A B B := by
  intro A B
  refine ⟨B,2*B+A,2*A,-B+A,B^3-6*A*B^2+10*A^2*B-4*A^3,?_,?_,?_,?_,?_,?_,bezout4B A B⟩
  · dsimp [B,A]; positivity
  · dsimp [B,A]; positivity
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  dsimp [B,A]
  gap_res H j 2 3

theorem gap_certificate5A {H j : ℤ} (hh : 2≤H) (hj : 3≤j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 5 A B A := by
  intro A B
  refine ⟨A,B,-A,-A,-2*B^3+15*A*B^2-35*A^2*B+25*A^3,?_,?_,?_,?_,?_,?_,bezout5A A B⟩
  · dsimp [B,A]; positivity
  · dsimp [B,A]; positivity
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  dsimp [B,A]
  by_cases he : j=3
  · rw [he]
    by_cases h : H<7
    · interval_cases H <;> norm_num
    gap_single H 7
  gap_res H j 2 4

theorem gap_certificate5B {H j : ℤ} (hh : 2≤H) (hj : 3≤j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 5 A B B := by
  intro A B
  refine ⟨B,A,-B,0,B^4-9*A*B^3+27*A^2*B^2-30*A^3*B+9*A^4,?_,?_,?_,?_,?_,?_,bezout5B A B⟩
  · dsimp [B,A]; positivity
  · dsimp [B,A]; positivity
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  dsimp [B,A]
  gap_res H j 2 3

theorem gap_certificate6A {H j : ℤ} (hh : 2≤H) (hj : 3≤j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 6 A B A := by
  intro A B
  refine ⟨A,B+A,B-A,-A,-4*B^4+26*A*B^3-52*A^2*B^2+32*A^3*B,?_,?_,?_,?_,?_,?_,bezout6A A B⟩
  · dsimp [B,A]; positivity
  · dsimp [B,A]; positivity
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  dsimp [B,A]
  by_cases he : j<7
  · interval_cases j
    · gap_single H 2
    · gap_single H 2
    · by_cases h : H<11
      · interval_cases H <;> norm_num
      gap_single H 11
    by_cases h : H<4
    · interval_cases H <;> norm_num
    gap_single H 4
  gap_res H j 2 7

theorem gap_certificate6B {H j : ℤ} (hh : 2≤H) (hj : 3≤j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 6 A B B := by
  intro A B
  refine ⟨B,B+A,-2*B+A,-B-A,-B^4+7*A*B^3-13*A^2*B^2+5*A^3*B,?_,?_,?_,?_,?_,?_,bezout6B A B⟩
  · dsimp [B,A]; positivity
  · dsimp [B,A]; positivity
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  dsimp [B,A]
  gap_res H j 2 3

theorem gap_certificate7B {H j : ℤ} (hh : 2≤H) (hj : 3≤j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 7 A B B := by
  intro A B
  refine ⟨B,A,-2*B,-A,-B^5+9*A*B^4-26*A^2*B^3+27*A^3*B^2-8*A^4*B,?_,?_,?_,?_,?_,?_,bezout7B A B⟩
  · dsimp [B,A]; positivity
  · dsimp [B,A]; positivity
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  · dsimp [B,A]; gap_sign H j
  dsimp [B,A]
  by_cases he : j<5
  · interval_cases j
    · gap_single H 2
    by_cases h : H<4
    · interval_cases H <;> norm_num
    gap_single H 4
  gap_res H j 2 5

end A211384ABC

#print axioms A211384ABC.gap_certificate7B
