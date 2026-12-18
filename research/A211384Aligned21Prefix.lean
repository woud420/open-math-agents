import A211384Aligned21Lift

/-!
# Simultaneous quotient equalities at all small dilations
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem upper_prefix (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : r*s=l) (hs : 2≤ s)
    (hj : 1<j) (hx : j≤ s*(q-p)) : mult r j ≤ mult r (q-p) := by
  have hr : r∣l := ⟨s,hl.symm⟩
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have hr' : ¬2∣r := fun hh => ho (hh.trans hr)
  have hp := h.odd
  let u := (s*(p-1))/j
  have h₀ : u*j≤ s*(p-1) := Nat.div_mul_le_self _ _
  have h₁ : s*(p-1)<(u+1)*j := by
    by_contra! hh
    have h₂ : u+1 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr hh
    omega
  have h₂ : (u+1)*j≤ s*q := by
    have h₃ := Nat.mul_le_mul_left s (Nat.sub_le p 1)
    rw [Nat.mul_sub] at hx
    rw [Nat.succ_mul];omega
  have h₃ := Nat.mul_le_mul_left r h₂
  rw [←mul_assoc r s,hl,←h.second] at h₃
  have h₄ := mono_product he hr₀ hj (show 0<u+1 from Nat.succ_pos u) (.inl hr')
    (by rw [mul_assoc];have := h.bad.1;omega)
  exact h₄.trans_eq (h.lift_odd he ho hl hs h₁.le h₂)

theorem exact_prefix (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : r*s=l) (hs : 2≤ s)
    (hx : 0<x) (hx' : x≤ s) :
    mult r (x*(q-p)) = mult r (q-p) ∧
    mult x (r*(q-p)) = mult x (q-p) ∧
    mult (r*x) (q-p)=mult r (q-p)*mult x (q-p) := by
  have hr : r∣l := ⟨s,hl.symm⟩
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have hr' : ¬2∣r := fun hh => ho (hh.trans hr)
  have ht := h.grid_gap.1
  have h₀ := h.upper_prefix he ho hl hs (ht.trans (Nat.le_mul_of_pos_left _ hx))
    (Nat.mul_le_mul_right _ hx')
  have h₁ := mono_product he hr₀ ht hx (.inl hr') (by
    have h₂ := Nat.mul_le_mul_left r hx'
    rw [hl] at h₂
    exact (Nat.mul_le_mul_right _ h₂).trans_lt
      (by
        rw [←h.cofactor.1,h.first]
        have := Nat.le_mul_of_pos_left p (show 0<l+1 from Nat.succ_pos l)
        have := h.odd;omega))
  have h₂ := le_antisymm h₀ h₁
  have h₃ : mult (r*x) (q-p)=mult r (q-p)*mult x (q-p) := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<q-p))
    rw [mul_assoc (mult r _),←mult_eq,←h₂,←mult_eq,←mult_eq,mul_assoc]
  refine ⟨h₂,?_,h₃⟩
  apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<q-p))
  apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hr₀ (by omega : 0<q-p)))
  rw [mul_right_comm,←mult_eq,mul_left_comm x,←mul_assoc r x,mult_eq (r*x),h₃,
    mult_eq r (q-p)]
  ring

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.upper_prefix
#print axioms A211384Reflect19.Aligned.exact_prefix
