import A211384Track22FiniteSpanGridRoot

/-!
# The other prime is smaller than every fixed positive power at a binary-side drop
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

def spanGridFactor (m : Nat) :=
  (24*((spanGridCost (4*m))^(4*m))^4)^m*3^(4*m)

theorem Peak.span_grid_subpower (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (hm : 0<m)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) : q^m<spanGridFactor m*z := by
  obtain ⟨t,ht,hl,ht'⟩ := span_grid_root hz (by omega : 0<4*m)
  have h₁ : q<spanGridThreshold (4*m) t :=
    Nat.lt_of_not_ge fun hq=>Nat.not_lt_of_ge (h.span_grid_threshold hz hs hf hh ht hl hq) hd
  unfold spanGridThreshold at h₁
  rw [Nat.mul_pow,←Nat.mul_assoc] at h₁
  have h₂ := Nat.pow_lt_pow_left h₁ (by omega : m≠0)
  rw [Nat.mul_pow,←Nat.pow_mul t] at h₂
  unfold spanGridFactor
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le h₂ (Nat.mul_le_mul_left _ ht')

theorem Peak.span_grid_other_power (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (hm : 0<m)
    (hq : spanGridFactor m*z≤q^m) : Q q z*a (z-1)<6*Q q (z-1) :=
  (h.drop_high hz hs hf hh).resolve_left
    (fun hd=>Nat.not_lt_of_ge hq (h.span_grid_subpower hz hs hf hh hm hd))

theorem Peak.span_grid_small_power (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (hm : 0<m)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : spanGridFactor (m+1)≤q) :
    q^m<z := by
  have h₁ := h.span_grid_subpower hz hs hf hh (by omega : 0<m+1) hd
  rw [Nat.pow_succ'] at h₁
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_right _ hq))

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_subpower
#print axioms A211384Rounding.Peak.span_grid_other_power
#print axioms A211384Rounding.Peak.span_grid_small_power
