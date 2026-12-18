import A211384Aligned20Binary

/-!
# Flat factorizations at q
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem fac_row (hr : r*s=l) (ht : 0<t) :
    mult l t = mult s (r*t)*mult r t := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
  rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,←hr,mul_comm r s,mul_assoc]

theorem odd_factor (h : Aligned n p q l V) (he : ¬Decrease n)
    (hs : s∣l) (ho : ¬2∣s) (hr : r∣l) : mult s (r*(q-p))=mult s (q-p) := by
  have hs₀ := Nat.pos_of_dvd_of_pos hs h.size
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have h₀ := h.odd_row he hs ho (i:=p-1) le_rfl (by have := h.order;omega)
  rw [h.cofactor.1] at h₀
  have h₁ : s*l*(q-p)<n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((Nat.le_of_dvd h.size hs).trans (Nat.le_succ l)))).trans_lt h.grid_gap.2
  apply le_antisymm
  · rw [←h₀]
    obtain ⟨x,hx⟩ := hr
    rw [hx,mul_comm r x,mul_assoc]
    exact mono_product he hs₀ (h.grid_gap.1.trans (Nat.le_mul_of_pos_left _ hr₀))
      (Nat.pos_of_mul_pos_left (by rw [←hx];exact h.size : 0<r*x)) (.inl ho)
      (by rw [hx] at h₁;convert h₁ using 1;ring)
  exact mono_product he hs₀ h.grid_gap.1 hr₀ (.inl ho)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd h.size hr))).trans_lt h₁)

theorem flat_factors (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : r*s=l) (ho : ¬2∣s) :
    mult r q=mult r (q-p) ∧ mult s q=mult s (q-p) ∧
    mult s (r*q)=mult s q ∧ mult s q*mult r q=V := by
  have hr' : r∣l := ⟨s,hr.symm⟩
  have hs' : s∣l := ⟨r,hr.symm.trans (mul_comm ..)⟩
  have hr₀ := Nat.pos_of_dvd_of_pos hr' h.size
  have hs₀ := Nat.pos_of_dvd_of_pos hs' h.size
  have ht := Nat.sub_pos_of_lt h.order
  have aux (x : ℕ) (hx : x∣l) : mult x (q-p) ≤ mult x q := by
    rw [←h.row_at_right he hx]
    exact h.monotone (Nat.le_of_dvd h.size hx) (by have := h.order;omega) (by omega) le_rfl
  have h₀ := aux r hr'
  have h₁ := aux s hs'
  have h₂ := mono_product he hs₀ h.right.one_lt hr₀ (.inl ho)
    (by rw [mul_comm s,hr,←h.second];have := h.bad.1;omega)
  have h₃ := h.quotients.2.1.trans (h.grid_split he).2.1.symm
  rw [fac_row hr h.right.pos,fac_row hr ht,h.odd_factor he hs' ho hr'] at h₃
  have h₄ := Nat.mul_le_mul_left (mult s (q-p)) h₀
  have h₅ := Nat.mul_le_mul_right (mult r q) (h₁.trans h₂)
  rw [←h₃] at h₄
  rw [h₃] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₄ (hr₀.trans_le (mult_lower h.right.pos _))
  have h₇ := Nat.le_of_mul_le_mul_left h₅ (hs₀.trans_le (mult_lower ht _))
  refine ⟨le_antisymm h₇ h₀,by omega,by omega,?_⟩
  rw [←h.quotients.2.1,fac_row hr h.right.pos,show mult s (r*q)=mult s q by omega]

theorem split_divisors (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : r*s=l) (ho : ¬2∣s) :
    a r∣ mult r (q-p) ∧ a s∣ mult s (q-p) ∧ a r*a s∣V := by
  have hr' : r∣l := ⟨s,hr.symm⟩
  have hs' : s∣l := ⟨r,hr.symm.trans (mul_comm ..)⟩
  obtain ⟨h₀,h₁,_,h₂⟩ := h.flat_factors he hr ho
  have aux (x : ℕ) (hx : x∣l) (hh : mult x q=mult x (q-p)) : a x∣ mult x q :=
    scale_constant_dvd (h.odd.trans h.order.le) h.right ((h.row_at_right he hx).trans hh.symm)
  rw [←h₀,←h₁,←h₂,mul_comm (mult s q)]
  exact ⟨aux _ hr' h₀,aux _ hs' h₁,mul_dvd_mul (aux _ hr' h₀) (aux _ hs' h₁)⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.odd_factor
#print axioms A211384Reflect19.Aligned.flat_factors
#print axioms A211384Reflect19.Aligned.split_divisors
