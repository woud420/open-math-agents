import A211384GreedyLarge

/-!
# A large multiplier forces a unit step at the half index
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem small {G H c d t : ℕ} (hg : 0<G) (hd : 0<d) (ht : 0<t) (hh : 4≤H)
    (hc : c∣G) (h : d*(t*(G*H))=t*(H+1)+c*d^2*H)
    (h₀ : H∣t) (hb : d*G*H≤(d+1)*(H+1)) : G=1 := by
  by_contra! hn
  have h₁ := Nat.mul_le_mul_right H (Nat.mul_le_mul_left d (show 2≤G by omega))
  have he : d=1 := by
    by_contra! ho
    have h₃ : 0≤((d:ℤ)-2)*(H-4) := mul_nonneg (by omega) (by omega)
    zify at hb h₁
    nlinarith only [hb,h₁,h₃,show (4:ℤ)≤H by omega,show (2:ℤ)≤d by omega]
  subst d
  have he' : G=2 := by
    by_contra! ho
    nlinarith only [hb,hh,Nat.mul_le_mul_right H (show 3≤G by omega)]
  subst G
  have h₃ := Nat.le_of_dvd hg hc
  have h₄ := Nat.le_of_dvd ht h₀
  have h₅ := Nat.mul_le_mul_right H h₃
  have h₆ := Nat.mul_le_mul_right t hh
  nlinarith only [h,h₄,h₅,h₆,ht]

#print axioms small
end A211384Greedy
