import A211384Track20ShortExponent

/-!
# The first crossing after a prescribed multiple in the last interval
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

/-- Track the first quotient below the level at z after the multiple mz. -/
structure CrossLast (p q z m d : ℕ) : Prop where
  source : First p q z
  index : m*z<d
  right : d≤q*z
  size : 3≤d
  low : mult p d< mult p z
  bound : ∀ x, m*z≤x → x<d → mult p z≤ mult p x

theorem First.cross_last (h : First p q z) (hm : 0< m) (hl : m<q)
    (ho : ¬2∣p ∨ ¬2∣m) : ∃ d, CrossLast p q z m d := by
  classical
  have hz := h.hz
  have hmz : 1< m*z := hz.trans_le (Nat.le_mul_of_pos_left _ hm)
  have ht : p*m*z<p*q*z :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hl h.hp.pos) (by omega)
  have h₀ := mono_product h.prior h.hp.pos hz hm ho ht
  have ex : ∃ x, m*z<x ∧ mult p x< mult p z :=
    ⟨q*z,Nat.mul_lt_mul_of_pos_right hl (by omega),h.hd⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,h,h₁,Nat.find_min' ex ⟨Nat.mul_lt_mul_of_pos_right hl
    (by omega),h.hd⟩,by omega,h₂,?_⟩
  intro x hx hy
  rcases eq_or_lt_of_le hx with he|ht
  · rwa [←he]
  exact le_of_not_gt fun h₃ => Nat.find_min ex hy ⟨ht,h₃⟩

theorem CrossLast.before (h : CrossLast p q z m d) : mult p z≤ mult p (d-1) :=
  h.bound _ (Nat.le_sub_one_of_lt h.index) (by have := h.size;omega)

theorem CrossLast.cost (h : CrossLast p q z m d) :
    a d+p ≤ mult p z*(a d-a (d-1)) := by
  have hs : a (p*(d-1))+p≤a (p*d) := by
    have h₀ : StrictMono (fun i : ℕ => a (p*(d-1)+i)) := fun _ _ hi =>
      increasing (Nat.add_lt_add_left hi _)
    have h₁ : ∀ i : ℕ, a (p*(d-1))+i≤a (p*(d-1)+i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h₀ (Nat.lt_succ_self _)))
    have hd := h.size
    simpa [←Nat.mul_succ,show d-1+1=d by omega] using h₁ p
  have h₀ := Nat.mul_le_mul_right (a (d-1)) h.before
  have h₁ := Nat.mul_le_mul_right (a d) (Nat.succ_le_of_lt h.low)
  rw [Nat.succ_mul,←mult_eq] at h₁
  rw [←mult_eq] at h₀
  rw [Nat.mul_sub]
  omega

theorem CrossLast.cheap (h : CrossLast p q z m d) :
    a d/M d< mult p z := by
  refine (Nat.div_lt_iff_lt_mul (modulus_pos h.size)).mpr ?_
  have h₀ := h.cost.trans (Nat.mul_le_mul_left _ (greedy d h.size))
  have := h.source.hp.pos
  omega

end A211384Track20
#print axioms A211384Track20.First.cross_last
#print axioms A211384Track20.CrossLast.before
#print axioms A211384Track20.CrossLast.cost
#print axioms A211384Track20.CrossLast.cheap
