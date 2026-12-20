import A211384Track22FiniteSpanGridToll
import A211384Track22FiniteSlotPower

/-!
# The jump toll absorbs any fixed polynomial in the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B c : Nat} {e : Finset Nat}

set_option exponentiation.threshold 300 in
theorem span_grid_fees (hz : 2≤z) (hk : 2^k≤z^2)
    (he : e.card≤21*(Nat.log 2 z+1)) :
    6^(2*e.card)*12^k*7≤z^272 := by
  let l := Nat.log 2 z
  have h₀ : 2^l≤z := Nat.pow_log_le_self _ (by omega)
  have h₁ : z<2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : 0<l := Nat.log_pos (by decide) hz
  have h₃ : k≤(l+1)*2 := Nat.le_of_not_lt fun hh =>
    Nat.not_lt_of_ge (Nat.le_trans hk (Nat.le_trans (Nat.pow_le_pow_left h₁.le 2)
      (Nat.le_of_eq (Nat.pow_mul 2 (l+1) 2).symm))) (Nat.pow_lt_pow_right (by decide) hh)
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left (by decide : 6≤2^3) (2*e.card))
    (Nat.pow_le_pow_left (by decide : 12≤2^4) k)) (by decide : 7≤2^3)
  rw [← Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,← Nat.pow_add] at h₄
  apply Nat.le_trans h₄
  apply Nat.le_trans _ (Nat.pow_le_pow_left h₀ _)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold l at *
  omega

theorem span_grid_toll_uniform (c d : Nat) :
    ∃ w, ∀ q z B k, ∀ e : Finset Nat, Peak 2 q z → w≤z →
    (test 2 q z).oneSided (a (z-1)+2) → (test 2 q z).fits (a (z-1)+2) →
    a (z-1)<2*(slots 2 q z+1) → Q 2 z*a (z-1)<6*Q 2 (z-1) →
    24*B^4≤q → 2≤B → 2^k≤B^2 → (∀ r∈e, SpanOddDiv z r ∧ r≤B^2) →
      c*z^d*a (z-1)^(2*e.card+2*k)<Q q z := by
  obtain ⟨w,hw⟩ := slot_root_power c (272+d)
  refine ⟨w+27,?_⟩
  intro q z B k e h hz hs hf hh hd hq hb hk he
  have hv : B≤z := by
    have ht := h.span_project_binary (by omega) hs hf hh
    have hu := Nat.le_self_pow (by decide : (4:Nat)≠0) B
    by_contra! h
    exact Nat.not_lt_of_ge (ht (by omega)) hd
  have h₀ : e⊆spanSmall z B := by
    intro r hr
    obtain ⟨ha,hb⟩ := he r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha⟩
  have h₁ := Nat.le_trans (Finset.card_le_card h₀) (h.span_grid_odd (by omega) hs hf hh hd hq hb)
  have h₂ := span_grid_fees (by omega) (Nat.le_trans hk (Nat.pow_le_pow_left hv _)) h₁
  have h₃ := Nat.le_mul_of_pos_left z (Nat.mul_pos (by decide : 0<2) (Nat.zero_lt_of_lt h.pair.right.large))
  have h₄ := Nat.le_trans (hw _ z h.before (by omega) h₃)
    (term_mono (by have := Nat.sqrt_lt_self (by omega : 1<z);omega : Nat.sqrt z≤z-1))
  have h₅ : 6^(2*e.card)*12^k*7*(c*z^d)≤a (z-1) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ h₂)
    rw [Nat.mul_left_comm,←Nat.pow_add]
    omega
  have h₆ := h.span_grid_toll_pow (by omega) hs hf hh hd
    (by rwa [← Nat.pow_mul] : 24*(B^2)^2≤q) hk he
  rw [Nat.pow_succ'] at h₆
  apply Nat.lt_of_mul_lt_mul_left (a:=6^(2*e.card)*12^k*7)
  rw [←Nat.mul_assoc _ (c*z^d)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₅) h₆

end A211384Rounding
#print axioms A211384Rounding.span_grid_fees
#print axioms A211384Rounding.span_grid_toll_uniform
