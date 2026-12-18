import A211384Track20HalfCost

/-!
# A necessary logarithmic window when the half index is a prime square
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
variable {e j l : ℕ}

theorem half_square (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2)
    (hq : p=2*q+1) (hr : r.Prime) (hd : d=r^2) :
    let R := mult 2 q
    let A := a (d-1)/a (p-1)
    let W := 2^(e-k%e)
    W*a p<R^2*a r ∧ W<R^2 ∧ (R≤2^l → 3*e<k+2*l) ∧
      (R≤W → A<a r) := by
  intro R A W
  obtain ⟨_,_,_,hw,h₁,_⟩ := half_cost (l:=l) hu hp hi hs ha ht hq (j:=k%e) rfl
  have hm : M d≤a r := by
    rw [hd]
    simpa using power_modulus hr 1
  have h₂ : r<p := by
    by_contra! h
    have h₀ := Nat.pow_le_pow_left h 2
    have := (scale_floor hu hp hi).1
    have : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
    omega
  have h₃ := increasing h₂
  have h₄ : W*a p<R^2*a r := by rw [mul_comm W];exact hw.trans_le (Nat.mul_le_mul_left _ hm)
  have h₅ : W<R^2 := Nat.lt_of_mul_lt_mul_right
    (h₄.trans_le (Nat.mul_le_mul_left _ h₃.le))
  refine ⟨h₄,h₅,?_,?_⟩
  · intro hl
    have h₆ := h₅.trans_le (Nat.pow_le_pow_left hl 2)
    unfold W at h₆
    rw [←pow_mul] at h₆
    have := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₆
    have h₇ := Nat.mod_add_div k e
    rw [ht] at h₇
    omega
  intro h
  have h₆ := greedy d (by by_contra! hh;exact bounded _ (by omega) hu)
  by_contra! h₇
  exact h.not_gt (h₁ (h₆.trans (hm.trans h₇)))

end A211384Track20
#print axioms A211384Track20.half_square
