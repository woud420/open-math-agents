import A211384Track20Cofactor

/-!
# A strict comparison with the reduced value at a divisor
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
variable {j e L c R g : ℕ}

theorem reduced_lift (hd : 2≤d) (hx : 0<x) (hr : 0<R)
    (ha : a (d-1)=g*(R-1)) (hs : a x∣R^k) :
    R*a x ≤ a (d*x) := by
  have hh : (R-1).Coprime R := by
    have h : (R-1).Coprime (R-1+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel hr] at h
  have h₀ : R-1∣a (d-1) := by rw [ha];exact dvd_mul_left ..
  have h₁ := ((hh.pow_right k).of_dvd_right hs).mul_dvd_of_dvd_of_dvd
    (h₀.trans (term_dvd (dvd_mul_right (d-1) x))) (term_dvd (dvd_mul_left x (d-1)))
  have h₂ := (Nat.le_of_dvd (pos _ (Nat.mul_pos (by omega) hx)) h₁).trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_right (show d-1<d by omega) hx))
  rw [mult_eq] at h₂
  have := Nat.lt_of_mul_lt_mul_right h₂
  rw [mult_eq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem chain_lift (hd : 2≤d) (hr : 0<R)
    (ha : a (d-1)=g*(R-1)) (hb : a d=g*R)
    (hs : a n=R^k) (hm : d^m∣n) :
    g*R^(m+1) ≤ a (d^(m+1)) := by
  induction m with
  | zero => simpa using hb.ge
  | succ m ih =>
    have h₀ := ih ((pow_dvd_pow _ (Nat.le_succ m)).trans hm)
    have h₁ := reduced_lift hd (Nat.pow_pos (by omega : 0<d)) hr ha
      (show a (d^(m+1))∣R^k by rw [←hs];exact term_dvd hm)
    rw [pow_succ' d (m+1),pow_succ' R (m+1),mul_left_comm]
    exact (Nat.mul_le_mul_left R h₀).trans h₁

theorem exact_ratio (hd : 2≤d) (hk : 0<k) (hg : g=a d-a (d-1))
    (hm : d^(k-1)∣n) (hs : d^k≤n)
    (he : a n*g^k=a d^k) :
    a d=a (d-1)+1 ∧ a n=a d^k := by
  have h₀ := increasing (show d-1<d by omega)
  have hg₀ : 0<g := by omega
  have h₁ := (Nat.pow_dvd_pow_iff hk.ne').mp (show g^k∣a d^k by rw [←he];exact dvd_mul_left ..)
  obtain ⟨R,hR⟩ := h₁
  have hr : 0<R := Nat.pos_of_mul_pos_left (by omega : 0<g*R)
  have h₂ : a (d-1)=g*(R-1) := by rw [Nat.mul_sub,mul_one];omega
  have h₃ : a n=R^k := by
    rw [hR,mul_pow,mul_comm (a n)] at he
    exact Nat.mul_left_cancel (Nat.pow_pos hg₀) he
  have h₄ := chain_lift hd hr h₂ hR h₃ hm
  rw [Nat.sub_add_cancel hk] at h₄
  have h₅ := (h₄.trans (increasing.monotone hs)).trans_eq h₃
  have h₆ := Nat.le_of_mul_le_mul_right (h₅.trans_eq (one_mul _).symm) (Nat.pow_pos hr)
  rw [show g=1 by omega,one_pow,mul_one] at he
  exact ⟨by omega,he⟩

end A211384Track20
#print axioms A211384Track20.reduced_lift
#print axioms A211384Track20.chain_lift
#print axioms A211384Track20.exact_ratio
