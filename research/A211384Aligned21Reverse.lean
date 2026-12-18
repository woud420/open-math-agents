import A211384Aligned21Prefix

/-!
# Reverse monotonicity on the last cofactor interval
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem unit_width (h : Aligned n p q l V) :
    a n=a ((l+1)*(p-1))+(V+1) ∧ V+1<a (p-1) := by
  have hp := h.odd
  have h₀ := h.width.1
  have hv : 2≤V := by
    rw [←h.quotients.2.1];exact h.limits.2.1.trans (mult_lower h.right.pos _)
  have ht := h.grid_gap.1
  have h₁ := increasing (show p<q-1 by omega)
  have h₂ := increasing (show q-1<q by omega)
  have h₃ := Nat.mul_le_mul_left V (show 2≤a q-a p by omega)
  rw [mul_two] at h₃
  refine ⟨?_,by omega⟩
  rw [h.top,mult_eq,h.quotients.2.2.1,OMA.A211384.prime_increment _ hp h.left,
    add_mul,one_mul,mul_comm (a (p-1))]

theorem reverse_row (h : Aligned n p q l V) (hr : r≤l+1)
    (h₀ : (l+1)*(p-1)≤r*x) (h₁ : x≤y) (h₂ : r*y≤n) :
    mult r y ≤ mult r x := by
  have hp := h.odd
  have hx : p-1≤x := by
    by_contra! hh
    have := (Nat.mul_le_mul_right x hr).trans_lt (Nat.mul_lt_mul_of_pos_left hh
      (show 0<l+1 by omega))
    omega
  have h₃ := increasing.monotone h₀
  have h₄ := increasing.monotone h₂
  rw [mult_eq r x] at h₃
  rw [mult_eq r y] at h₄
  have h₅ := increasing.monotone hx
  have h₆ := increasing.monotone h₁
  have h₇ := Nat.mul_le_mul_left (mult r x) h₆
  obtain ⟨h₈,h₉⟩ := h.unit_width
  by_contra! hh
  have h₁₀ := Nat.mul_le_mul_right (a y) hh
  rw [Nat.succ_mul] at h₁₀
  omega

theorem reverse_factor (h : Aligned n p q l V) (hl : r*s=l+1) :
    mult r (s*p) ≤ mult r (s*(p-1)) ∧ mult s (p-1) ≤ mult s p ∧
    (mult r (s*p)< mult r (s*(p-1)) ↔ mult s (p-1)< mult s p) := by
  have hp := h.odd
  have hp' := h.left.pos
  have hr := Nat.le_of_dvd (by omega : 0<l+1) (show r∣l+1 from ⟨s,hl.symm⟩)
  have h₀ := h.reverse_row hr (by rw [←mul_assoc,hl] : (l+1)*(p-1)≤r*(s*(p-1)))
    (Nat.mul_le_mul_left s (Nat.sub_le p 1)) (by rw [←mul_assoc,hl,←h.first])
  have prod (x : ℕ) (hx : 0<x) :
      mult (l+1) x=mult r (s*x)*mult s x := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
    rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,←hl,mul_assoc]
  have h₁ := h.quotients.2.2.1.trans h.quotients.1.symm
  rw [prod _ (by omega),prod _ hp'] at h₁
  have h₂ : 0< mult r (s*p)*mult s p := by rw [←prod _ hp',h.quotients.1];omega
  have h₃ := Nat.pos_of_mul_pos_right h₂
  have h₄ := Nat.pos_of_mul_pos_left h₂
  have h₅ := Nat.mul_le_mul_right (mult s (p-1)) h₀
  rw [h₁] at h₅
  have h₆ := Nat.le_of_mul_le_mul_left h₅ h₃
  refine ⟨h₀,h₆,?_,?_⟩
  · intro hh
    apply lt_of_le_of_ne h₆
    intro hz
    rw [hz] at h₁
    exact hh.ne (Nat.eq_of_mul_eq_mul_right h₄ h₁).symm
  intro hh
  apply lt_of_le_of_ne h₀
  intro hz
  rw [←hz] at h₁
  exact hh.ne (Nat.eq_of_mul_eq_mul_left h₃ h₁)

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.unit_width
#print axioms A211384Reflect19.Aligned.reverse_row
#print axioms A211384Reflect19.Aligned.reverse_factor
