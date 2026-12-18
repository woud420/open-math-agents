import A211384Track21FloorPair
import A211384Track21ThreeCost

/-!
# Divisor tests at the larger prime for arbitrary bases
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem TopBase.prime_prior (h : TopBase p q z) (hq : p*z≤q) (ho : ¬2∣p ∨ ¬2∣z) :
    mult p (q-1)≤ mult p q ∧ mult p q≤ mult p (q*z) := by
  have hz := h.hz
  have hq' : z<q := (show z<p*z by simpa using Nat.mul_lt_mul_of_pos_right h.hp.one_lt (show 0<z by omega)).trans_le hq
  have ht := h.after hq' (mul_comm ..) ho
  refine ⟨?_,ht⟩
  have hv := increasing.monotone hq
  rw [mult_eq p z,OMA.A211384.prime_increment q (by omega) h.hq] at hv
  have hm := Nat.le_mul_of_pos_right (mult p z) (pos z (by omega))
  have hs := increasing (Nat.mul_lt_mul_of_pos_left (show q-1<q by omega) h.hp.pos)
  rw [mult_eq p (q-1),mult_eq p q,OMA.A211384.prime_increment q (by omega) h.hq,
    mul_add,mul_one] at hs
  by_contra! hh
  have := Nat.mul_le_mul_right (a (q-1)) hh
  rw [Nat.succ_mul] at this
  have := h.hd
  omega

theorem TopBase.prime_divisor (h : TopBase p q z) (hq : p*z≤q) (ho : ¬2∣p ∨ ¬2∣z)
    (ht : 1<t) (he : m*t=q-1) (hm : ¬2∣p ∨ ¬2∣m) :
    mult p t≤ mult p (q*z) := by
  have hh := h.hq.one_lt
  have ht' := Nat.pos_of_mul_pos_right (show 0< m*t by omega)
  have hc : q≤q*z := Nat.le_mul_of_pos_right _ (by have := h.hz;omega)
  have h₀ := mono_product h.prior h.hp.pos ht ht' hm
    (by rw [mul_assoc,mul_assoc,he];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  rw [he] at h₀
  obtain ⟨h₁,h₂⟩ := h.prime_prior hq ho
  exact h₀.trans (h₁.trans h₂)

theorem TopBase.prime_congruence (h : TopBase p q z) (ho : ¬2∣p)
    (he : z∣q-1) :
    q<p*z ∧ a q<factorG p q z := by
  have hq := h.hq.one_lt
  obtain ⟨k,hk⟩ := he
  have hz := h.hz
  have hk₀ := Nat.pos_of_mul_pos_left (show 0<z*k by omega)
  have hf : k*z=q-1 := (mul_comm k z).trans hk.symm
  have hzq : z<q := by have := Nat.le_mul_of_pos_left z hk₀;omega
  have h₁ := h.after hzq (mul_comm ..) (.inl ho)
  have h₂ := h.toFirst.three_cost (show k*z<q by omega)
    (Nat.le_mul_of_pos_right q (by omega)) hk₀ (.inl ho) h₁
  rw [hf,OMA.A211384.prime_increment q (by omega) h.hq,Nat.add_sub_cancel_left,mul_one] at h₂
  refine ⟨lt_of_not_ge fun hh => h.hd.not_ge (h.prime_divisor hh (.inl ho) h.hz hf (.inl ho)),?_⟩
  rwa [OMA.A211384.prime_increment q (by omega) h.hq]

theorem TopBase.prime_near (h : TopBase p q z) (hq : p*z≤q) (ho : ¬2∣p ∨ ¬2∣z)
    (he : m*(k*z+1)=q-1) (hm : ¬2∣p ∨ ¬2∣m)
    (hk : 0<k) (ho' : ¬2∣p ∨ ¬2∣k) :
    a (k*z+1)<factorG p q z*(a (k*z+1)-a (k*z)) ∧
    (p≤k → ¬(k*z+1).Prime) ∧
    (∀ u v : ℕ, u.Prime → v.Prime → k*z+1=u*v →
       mult 2 v<4*factorG p q z ∧ (120000≤v → 2^120<factorG p q z)) := by
  have hz := h.hz
  have hl := Nat.le_mul_of_pos_left z hk
  have hq' := h.hq.one_lt
  have ha := h.prime_divisor hq ho (show 1<k*z+1 by omega) he hm
  have hx := Nat.le_mul_of_pos_left (k*z+1) (Nat.pos_of_mul_pos_right
    (show 0< m*(k*z+1) by omega))
  have ht := (show k*z+1<q by omega).trans_le (Nat.le_mul_of_pos_right q (by omega : 0<z))
  obtain ⟨d,hc⟩ := h.toFirst.cross_last hk
    (Nat.lt_of_mul_lt_mul_right ((Nat.lt_succ_self _).trans ht)) ho'
  have hd : d=k*z+1 := by
    have := hc.index
    exact le_antisymm (le_of_not_gt fun hh => (ha.trans_lt h.hd).not_ge
      (hc.bound _ (Nat.le_succ _) hh)) (by omega)
  subst d
  refine ⟨h.toFirst.three_cost (Nat.lt_succ_self _) ht.le hk ho' ha,
    fun hk' => (hc.large_jump ((Nat.mul_le_mul_right _ hk').trans (Nat.le_succ _))).2.2,?_⟩
  intro u v hu hv hh
  exact h.toFirst.three_semi_cost hu hv hh (hh ▸ ht.le) hk ho' (hh ▸ ha)

end A211384Track20
#print axioms A211384Track20.TopBase.prime_prior
#print axioms A211384Track20.TopBase.prime_divisor
#print axioms A211384Track20.TopBase.prime_congruence
#print axioms A211384Track20.TopBase.prime_near
