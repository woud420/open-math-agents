import A211384Track22OffsetLEndEarlier
import A211384Track22OffsetLOddFinite

/-!
# Nonmaximal first decreases at every fixed base with at most two prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_endpoint_previous (k b : Nat) :
    ∃ w, ∀ q z, Prior (2*(q*z)) → IsPrime q → 1<z → z≤k → ¬ThreeDistinct z →
      w≤q → Q 2 (q*z)≤b → Q 2 (q*z-1)≤Q 2 (q*z) := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.end_previous k b
  refine ⟨u+1,?_⟩
  intro q z h hq hz hk hd hw
  have := hu _ h
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  omega

theorem finite_endpoint_odd (hc : 2≤c) (k t : Nat) :
    ∃ w, ∀ p q z, Prior (p*q*z) → Pair p q → p≤q → 1<z → z≤k → ¬ThreeDistinct z →
      w≤q → Q p (q*z)≤Q p z →
      p=2 ∧ Q 2 (q*z-1)≤Q 2 (q*z) ∧
        ∃ y, OffsetOddWitness (p*q*z) (c^6*a (2*k)) c t y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.end_first hc k t
  refine ⟨u+1,?_⟩
  intro p q z h hp hl hz hk hd hw
  have := hu _ h
  have := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  have := Nat.le_mul_of_pos_left q (by have := hp.left.large;omega : 0<p)
  omega

theorem finite_endpoint_bound (hs : ∀ b, ∃ c t, OffsetOddStop b c t) (k : Nat) :
    ∃ w, ∀ p q z, Prior (p*q*z) → Pair p q → p≤q → 1<z → z≤k → ¬ThreeDistinct z →
      w≤q → Q p z<Q p (q*z) := by
  obtain ⟨u,hu⟩ := finite_endpoint_odd (by decide : 2≤2) k 1
  obtain ⟨v,hv⟩ := finite_low_iff_jump.mpr hs (a (2*k))
  refine ⟨u+v+1,?_⟩
  intro p q z h hp hl hz hk hd hw
  apply Nat.lt_of_not_ge
  intro hh
  obtain ⟨rfl,he,_⟩ := hu p q z h hp hl hz hk hd (by omega) hh
  have hj := Nat.le_trans he (Nat.le_trans hh (bounded_transfer (by omega) hk))
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  have := hv _ (q*z-1) h (by rw [Nat.mul_assoc];omega) hj
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_endpoint_previous
#print axioms A211384Rounding.finite_endpoint_odd
#print axioms A211384Rounding.finite_endpoint_bound
