import A211384Track20FirstFit

/-!
# Two strict losses at the next base
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem strict_adjacent (hp : p.Prime) (hx : 1<x) (hb : x<p) (he : x=z+1)
    (hi : p*z≤ i*x) : p*z< i*x := by
  refine lt_of_le_of_ne hi (fun hh => ?_)
  have ht : x∣p := (Nat.dvd_add_right
    (show x∣p*z by rw [hh];exact dvd_mul_left ..)).mp (by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,←he];exact dvd_mul_left ..)
  rcases (Nat.dvd_prime hp).mp ht with ht|ht <;> omega

theorem First.both (h : First p q z) (hp : 2*(z+1)≤p) (hq : z+1<q) :
    ∃ i y : ℕ, p*z< i*(z+1) ∧ q*z<y*(z+1) ∧ i*y*(z+1)<p*q*z ∧
      a (p*z)/a (z+1)< mult i (z+1) ∧ mult i (z+1)< mult p (q*z) ∧
      a (q*z)/a (z+1)< mult y (z+1) ∧ mult y (z+1)< mult q (p*z) ∧
      (lost p q z+1)*a (z+1)< mult p z*(a (z+1)-a z) ∧
      (lost q p z+1)*a (z+1)< mult q z*(a (z+1)-a z) := by
  have hz := h.hz
  have hx : 1<z+1 := by omega
  obtain ⟨i,y,hi,hy,ho,ha,hb,hu⟩ := fit_adjacent hx hp hq.le rfl
  have ho' := ho (by have := h.hp.eq_two_or_odd;omega)
  have ha' := strict_adjacent h.hp hx (by omega) rfl ha
  have hb' := strict_adjacent h.hq hx (by omega) rfl hb
  have hu' : y*i*(z+1)<q*p*z := by rw [mul_comm y,mul_comm q];exact hu
  obtain ⟨h₁,h₂,h₃⟩ := h.squeeze (by omega : z<z+1) hi hy (.inl ho') hu ha' hb
  obtain ⟨h₄,h₅,h₆⟩ := h.swap.squeeze (by omega : z<z+1) hy hi (.inr ho') hu' hb' ha
  exact ⟨i,y,ha',hb',hu,h₁,h₂,h₄,h₅,h₃,h₆⟩

end A211384Track20
#print axioms A211384Track20.strict_adjacent
#print axioms A211384Track20.First.both
