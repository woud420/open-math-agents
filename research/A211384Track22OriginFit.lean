import A211384Track22OriginNinth
import A211384Track22JointSemi

/-!
# Moving any earlier doubling interval above half the base scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_fit (h : Prior n) (hn : 3*t<n)
    (hd : 0<d) (he : d≤t) (hc : c≤a (t/2)) : Q 2 d*c≤a (3*t) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  by_cases ha : t/2≤d
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono ha)) (by rw [quot];exact term_mono (by omega))
  by_cases hi : d=1
  · rw [hi,show Q 2 1=3 by decide]
    have h₁ := joint_double (by omega : 0<t/2)
    have h₂ := joint_double (by omega : 0<2*(t/2))
    exact Nat.le_trans (by omega : 3*a (t/2)≤a (2*(2*(t/2)))) (term_mono (by omega))
  obtain ⟨k,hk,ho,h₁,h₂⟩ := interp_odd_near hd (by omega : 0<t/2)
  exact h.origin_join (by decide) (by omega) hk (.inr ho) h₁ (by omega) hn

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_fit
