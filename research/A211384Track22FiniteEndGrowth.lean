import A211384Track22FiniteDoubling

/-!
# A bounded endpoint quotient forces an arbitrarily large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem low_end_jump (b c : Nat) :
    ∃ t, ∀ x, Prior (2*x) → t≤x → Q 2 x≤b →
      c*a (x-1)<a x ∧ a x=modulus x ∧ 2*a (x-1)<a x := by
  obtain ⟨t,ht⟩ := doubling_bound (b*(c+2))
  refine ⟨t+3,?_⟩
  intro x h hx hb
  have hp := positive (by omega : 0<x-1)
  have hl : b*(c+2)<Q 2 (x-1) :=
    Nat.lt_of_not_ge fun he=>Nat.not_lt_of_ge (by omega : t≤x-1) (ht _ _ h (by omega) he)
  have hu := Nat.mul_lt_mul_of_pos_right hl hp
  have hv := Nat.mul_le_mul_right (a x) hb
  rw [quot,Nat.mul_assoc] at hu
  rw [quot] at hv
  have hi := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hu
    (Nat.le_trans (term_mono (by omega : 2*(x-1)≤2*x)) hv))
  have hj := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2≤c+2)) hi
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : c≤c+2)) hi,
    reset_large (by omega) hj,hj⟩

theorem binary_low_end (b c : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → t≤q*z → Q 2 (q*z)≤b →
      c*a (q*z-1)<a (q*z) ∧ a (q*z)=modulus (q*z) ∧
      (ThreeDistinct (q*z) ∨ TwoSpans (q*z)) ∧ b<Q 2 z := by
  obtain ⟨v,hv⟩ := low_end_jump b c
  obtain ⟨u,hu⟩ := binary_peak_bound b
  refine ⟨v+u+3,?_⟩
  intro q z h ht hb
  have hn := h.before
  rw [Nat.mul_assoc] at hn
  obtain ⟨hi,he,hl⟩ := hv _ hn (by omega) hb
  exact ⟨hi,he,Classical.or_iff_not_imp_left.mpr (hn.step_pair (by omega) (by omega) hl),
    Nat.lt_of_not_ge fun hh=>Nat.not_lt_of_ge (by omega : u≤q*z) (hu _ _ h hh)⟩

theorem end_growth (b c : Nat) :
    ∃ t, ∀ n x, Prior n → t≤x → 2*x≤n → a x≤c*a (x-1) → b<Q 2 x := by
  obtain ⟨t,ht⟩ := low_end_jump b c
  refine ⟨t,?_⟩
  intro n x hn hx he hc
  have h : Prior (2*x) :=
    fun p q z hp hz hl=>hn p q z hp hz (Nat.lt_of_lt_of_le hl he)
  exact Nat.lt_of_not_ge fun hh=>Nat.not_le_of_lt (ht _ h hx hh).1 hc

theorem end_low_anomaly (b c : Nat) :
    ∃ t, ∀ n x, Prior n → t≤x → 2*x≤n → Q 2 x≤b →
      2*x=n ∧ c*a (x-1)<a x ∧ a x=modulus x := by
  obtain ⟨v,hv⟩ := low_end_jump b c
  obtain ⟨u,hu⟩ := doubling_bound b
  refine ⟨u+v,?_⟩
  intro n x hn hx he hb
  have hl : n≤2*x := Nat.le_of_not_lt fun hh=>
    Nat.not_lt_of_ge (by omega : u≤x) (hu _ _ hn hh hb)
  have hh : 2*x=n := by omega
  subst n
  have hi := hv _ hn (by omega) hb
  exact ⟨rfl,hi.1,hi.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.low_end_jump
#print axioms A211384Rounding.binary_low_end
#print axioms A211384Rounding.end_growth
#print axioms A211384Rounding.end_low_anomaly
