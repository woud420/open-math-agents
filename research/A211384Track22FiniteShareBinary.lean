import A211384Track22FiniteShareDivide
import A211384Track22OriginTriple

/-!
# A pair bound for a common divisor at a binary decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.share_pair (h : Prior n) (hx : 3≤x) (hi : Removed 2 x i)
    (hj : Removed 2 x j) (hl : j< i) (hh : i<2*j) (hn : x≤n)
    (he : ¬(x=3*i ∧ x=5*j)) : Q 2 i*(Q 2 j*a j)≤a (x-1) := by
  have hj' := Nat.pos_of_dvd_of_pos hj.dvd (by omega : 0<x)
  have hi' : 1 < i := by omega
  rcases tie_pair_clear (by omega) hi hj hl he with ha|ha|⟨ha,hb⟩
  · omega
  · rw [quot]
    exact h.origin_join (by decide : 0<2) hi' (by decide : 0<3) (.inr (by decide))
      (by omega) (by omega) (by omega)
  have hk : 1 < j := by omega
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (term_mono hl.le)))
  rw [quot]
  exact h.origin_join (by decide : 0<2) hk (by decide : 0<3) (.inr (by decide))
    ha (by omega) (by omega)

theorem share_least_two (x : Nat) : TieLeast 2 (2*x) :=
  ⟨twoPrime,fun _ hr=>hr.prime.large⟩

theorem Removed.share_bounds (h : Removed 2 x i) (hx : 3≤x) (hc : ¬IsPrime x) :
    2≤ i ∧ 2*i≤x-1 ∧ 2*x≤2*i*(x-1) := by
  obtain ⟨r,hr,hr',he⟩ := h
  have hi := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  have hh : i≠1 := fun hh=>hc (by rwa [he,hh,Nat.mul_one])
  have ht := Nat.mul_le_mul_right i (by have := hr.large;omega : 3≤r)
  have := Nat.mul_le_mul_right (x-1) (by omega : 4≤2*i)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.share_pair
#print axioms A211384Rounding.share_least_two
#print axioms A211384Rounding.Removed.share_bounds
