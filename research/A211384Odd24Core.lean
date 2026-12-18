import A211384Odd23Rise
import A211384EdgeSemiGcd

namespace A211384Odd24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}
variable {K L H U V X Y Z B D j : ℕ}

/-- Set X=a(q−1), Y=a(d−2), B=a(d−1), Z=a(d), K=Q₂(d),
L=Q₂(d−1), H=Q₂(d−2), and U=Q₃(q−1). -/
structure Step (X Y B Z H L K U : ℕ) : Prop where
  large : 100≤X
  order : X<Y ∧ Y<B ∧ B<Z
  parity : 2∣Y ∧ ¬2∣Z
  before : H*Y=U*X
  middle : H*Y<L*B
  greedy : K*Z≤L*B+4*X+5
  base : 2≤H ∧ 2≤L
  high : L<K

theorem step (hu : Bad (2*d)) (hp : q.Prime) (hd : 2*d-1=3*q)
    (hr : mult 2 (d-1)< mult 2 d) :
    Step (a (q-1)) (a (d-2)) (a (d-1)) (a d)
      (mult 2 (d-2)) (mult 2 (d-1)) (mult 2 d) (mult 3 (q-1)) := by
  have hn : 5000000<2*d := lt_of_not_ge fun h => bounded _ h hu
  have hq : 3≤q := by omega
  have h₁ := OMA.A211384.prime_increment q hq hp
  have h₂ : 4∣a (2*d-1) := (show 4∣a 3 by decide).trans (term_dvd (by omega))
  have h₃ : ¬2∣a d := fun h => by
    have := h.trans (term_dvd (dvd_mul_left d 2))
    have := hu.2.2.2.2
    omega
  have h₄ : 4∣a (d-2) := (show 4∣a 3 by decide).trans (term_dvd (by omega))
  have h₅ := greedy (3*q) (by omega)
  have h₆ := A211384Odd23.modulus Nat.prime_three hp
  rw [show a 3=4 by decide,h₁] at h₆
  rw [show 3*q-1=2*(d-1) by omega] at h₅
  refine ⟨(by omega : 100≤q-1).trans (increasing.id_le _),
    ⟨increasing (by omega),increasing (by omega),increasing (by omega)⟩,
    ⟨by omega,h₃⟩,?_,?_,?_,⟨mult_lower (by omega) 2,mult_lower (by omega) 2⟩,hr⟩
  · rw [←mult_eq,←mult_eq,show 2*(d-2)=3*(q-1) by omega]
  · rw [←mult_eq,←mult_eq]
    exact increasing (by omega)
  rw [←mult_eq,←mult_eq,hu.2.2.2.2,hd]
  omega

theorem steady (hu : Bad (2*d)) (hp : q.Prime) (hd : 2*d-1=3*q)
    (hs : mult 3 q≤ mult 3 (q-1)) :
    mult 2 d*a d≤ mult 2 (d-2)*a (d-2)+mult 3 (q-1)+1 := by
  have hn : 5000000<2*d := lt_of_not_ge fun h => bounded _ h hu
  have h := Nat.mul_le_mul_right (a q) hs
  rw [←mult_eq,OMA.A211384.prime_increment q (by omega) hp,mul_add,mul_one,←mult_eq] at h
  rw [←mult_eq,←mult_eq,hu.2.2.2.2,hd,show 2*(d-2)=3*(q-1) by omega]
  omega

end A211384Odd24
#print axioms A211384Odd24.step
#print axioms A211384Odd24.steady
