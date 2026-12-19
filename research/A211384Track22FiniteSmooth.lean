import A211384Track22PrimeScale
import A211384Track22OffsetLMersenneFinite

/-!
# Bounded smooth parts and descent to smaller low primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_smooth_bound (b t : Nat) :
    ∃ w, ∀ n x m, Prior n → 0<x → 2*x<n → Q 2 x≤b →
      m∣x → Smooth m t → m≤w := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.offset_smooth_bound b t
  refine ⟨u,?_⟩
  intro n x m h hx hn _ hd _
  have := hu n h
  have := Nat.le_of_dvd hx hd
  omega

theorem finite_prime_half (b t : Nat) :
    ∃ w, ∀ n q, Prior n → IsPrime q → w≤q → 2*q<n → Q 2 q≤b →
      ∃ r, IsPrime r ∧ t≤r ∧ 2*r<q ∧ Q 2 r≤b := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.prime_half b t
  refine ⟨u+1,?_⟩
  intro n q h _ hx hn _
  have := hu n h
  omega

theorem finite_binary_half (b t : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → w≤q →
      ∃ r, IsPrime r ∧ t≤r ∧ 2*r<q ∧ Q 2 r≤b := by
  obtain ⟨w,hw⟩ := finite_prime_half b t
  refine ⟨w,?_⟩
  intro q z h ho hb hq
  have hp := h.pair.right
  have hh := hp.large
  have hn := lt_index h.base (by omega : 0<q)
  rw [Nat.mul_comm z] at hn
  apply hw _ _ h.before hp hq _ (h.joint_all ho hb _ hh (Nat.dvd_mul_right ..))
  rw [Nat.mul_assoc]
  omega

end A211384Rounding
#print axioms A211384Rounding.finite_smooth_bound
#print axioms A211384Rounding.finite_prime_half
#print axioms A211384Rounding.finite_binary_half
