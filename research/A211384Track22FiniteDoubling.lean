import A211384Track22OffsetLJunctionTwoStep
import A211384Track22FinitePrimeRows

/-!
# Uniform doubling growth and the bound for every fixed base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem remaining_primes : RemainingPrimes := by
  intro p hp hl hr
  exact fixed_step_two hp.1 (by omega) hr

theorem doubling_bound (b : Nat) :
    ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w :=
  remaining_primes.growth b

theorem uniform_quotients (b : Nat) :
    ∃ w, ∀ n u x, Prior n → 2≤u → w≤x → 2*x<n → b<Q u x := by
  obtain ⟨w,hw⟩ := doubling_bound b
  refine ⟨w+1,?_⟩
  intro n u x h hu hx hn
  have hl : b<Q 2 x := Nat.lt_of_not_ge fun he=>Nat.not_lt_of_ge
    (by omega : w≤x) (hw n x h hn he)
  exact Nat.lt_of_lt_of_le hl (Nat.le_trans (Nat.le_add_right _ _)
    (quotient_spacing (by omega) (by decide : 0<2) hu))

theorem binary_peak_bound (b : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → q*z<w :=
  remaining_primes.binary b

theorem all_base_bound (k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → z≤k → p*q*z<w :=
  remaining_primes.bases k

theorem uniform_peak_quotients (b : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤p*q*z → ∀ u, 2≤u → b<Q u z := by
  obtain ⟨u,hu⟩ := uniform_quotients b
  obtain ⟨v,hv⟩ := all_base_bound u
  refine ⟨v,?_⟩
  intro p q z h hn r hr
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have ht : u<z := Nat.lt_of_not_ge fun he=>Nat.not_lt_of_ge hn (hv _ _ _ h he)
  have hi := Nat.mul_le_mul_right z (Nat.mul_le_mul hp hq)
  exact hu _ r z h.before hr (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.remaining_primes
#print axioms A211384Rounding.doubling_bound
#print axioms A211384Rounding.uniform_quotients
#print axioms A211384Rounding.binary_peak_bound
#print axioms A211384Rounding.all_base_bound
#print axioms A211384Rounding.uniform_peak_quotients
