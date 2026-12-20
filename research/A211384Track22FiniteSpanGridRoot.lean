import A211384Track22FiniteSpanGridPeak

/-!
# An explicit fourth power of any integral root suffices
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

def spanGridThreshold (k t : Nat) := 24*((spanGridCost k)^k*t)^4

theorem Peak.span_grid_threshold (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : 3≤t) (hl : z≤t^k) (hq : spanGridThreshold k t≤q) :
    6*Q 2 (z-1)≤Q 2 z*a (z-1) := by
  have ha : 1<spanGridCost k := by
    unfold spanGridCost
    have := Nat.pow_pos (n:=k) (by decide : 0<2)
    have := Nat.pow_pos (n:=k) (by decide : 0<3)
    omega
  obtain ⟨B,hb,hb',hv⟩ := span_grid_vacant (by omega : 0<z) (by omega) ha hl
  apply h.span_grid_binary hz hs hf hh ht hl hb hv
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' 4)) hq

theorem Peak.span_grid_other (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : 3≤t) (hl : z≤t^k) (hq : spanGridThreshold k t≤q) :
    Q q z*a (z-1)<6*Q q (z-1) :=
  (h.drop_high hz hs hf hh).resolve_left
    (Nat.not_lt_of_ge (h.span_grid_threshold hz hs hf hh ht hl hq))

theorem span_grid_root (hz : 27≤z) (hk : 0<k) :
    ∃ t, 3≤t ∧ z≤t^k ∧ t^k≤3^k*z := by
  classical
  have ex : ∃ u, 3≤u ∧ z≤u^k :=
    ⟨z,by omega,Nat.le_trans (Nat.le_of_eq (Nat.pow_one z).symm)
      (Nat.pow_le_pow_right (by omega) hk)⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec ex
  refine ⟨_,h₁,h₂,?_⟩
  have h₃ := Nat.find_min ex (by omega : Nat.find ex-1<Nat.find ex)
  generalize Nat.find ex=t at *
  by_cases ht : t=3
  · rw [ht]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h₅ : (t-1)^k<z := by omega
  have h₆ := Nat.pow_le_pow_left (by omega : t≤3*(t-1)) k
  rw [Nat.mul_pow] at h₆
  exact Nat.le_trans h₆ (Nat.mul_le_mul_left _ h₅.le)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_threshold
#print axioms A211384Rounding.Peak.span_grid_other
#print axioms A211384Rounding.span_grid_root
