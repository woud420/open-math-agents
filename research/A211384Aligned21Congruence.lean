import A211384Aligned21Descent

/-!
# A larger descent threshold from a shared predecessor divisor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem constant_descent (h : Aligned n p q l V)
    (hr : 2≤r) (hs : 2≤ s) (hl : r*s=l+1)
    (hc : mult s (p-1)=mult s p) (hd : c∣p-1) (hf : c∣s-1)
    (hz : a c∣ mult s p-1)
    (hw : a (n-1)+1<a (n-r)+(a c+1)*mult r (s*p)) :
    Bad (s*p) ∧ Earlier n := by
  have hp := h.limits.1
  have ht := Nat.le_mul_of_pos_left p (by omega : 0<s)
  have hx := Nat.mul_lt_mul_of_pos_right (by omega : 1<r) (show 0<s*p by omega)
  rw [one_mul,←mul_assoc,hl,←h.first] at hx
  have hy := Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (show 0<s by omega)
  rw [mul_one] at hy
  have h₀ : r*(s*p)=n := by rw [←mul_assoc,hl,←h.first]
  have h₁ : (l+1)*(p-1)≤r*(s*p-1) := by
    rw [←hl,mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_sub,mul_one];omega)
  have h₂ : r≤l+1 := Nat.le_of_dvd (by omega : 0<l+1) ⟨s,hl.symm⟩
  have h₃ := h.reverse_factor hl
  have h₄ := h₃.1.eq_or_lt.resolve_right (fun hh => (h₃.2.2.mp hh).ne hc)
  have h₅ := h.reverse_row h₂ h₁ (by omega : s*p-1≤ s*p) h₀.le
  have h₆ := h.reverse_row h₂ (by rw [←mul_assoc,hl] : (l+1)*(p-1)≤r*(s*(p-1)))
    (by rw [Nat.mul_sub,mul_one];omega : s*(p-1)≤ s*p-1)
    ((Nat.mul_le_mul_left r (Nat.sub_le (s*p) 1)).trans h₀.le)
  have h₇ : mult r (s*p)=mult r (s*p-1) := by omega
  have h₈ : r*(s*p-1)=n-r := by rw [Nat.mul_sub,mul_one,h₀]
  have h₁₁ := h.bad.2.2.2.2
  have h₁₂ : a n=mult r (s*p)*a (s*p) := by rw [←mult_eq,h₀]
  have h₁₃ : a (n-r)=mult r (s*p)*a (s*p-1) := by rw [h₇,←mult_eq,h₈]
  have h₁₄ := increasing (show s*p-1<s*p by omega)
  have h₁₅ : a c∣a (s*p)-1 := by
    have h₁₅₀ := mult_lower h.left.pos s
    rw [mult_eq s p,OMA.A211384.prime_increment _ h.odd h.left,mul_add,mul_one,
      Nat.add_sub_assoc (by omega)]
    exact dvd_add (dvd_mul_of_dvd_right (term_dvd hd) _) hz
  have h₁₆ : a c∣a (s*p-1) := by
    apply term_dvd
    rw [show s*p-1=s*(p-1)+(s-1) by rw [Nat.mul_sub,mul_one];omega]
    exact dvd_add (dvd_mul_of_dvd_right hd _) hf
  have hb : Bad (s*p) := by
    refine ⟨by omega,Nat.not_prime_of_dvd_of_ne (dvd_mul_right s p) (by omega) hy.ne,
      by omega,by omega,?_⟩
    by_contra! hh
    have hz' := Nat.le_of_dvd (by omega : 0<a (s*p)-1-a (s*p-1)) (Nat.dvd_sub h₁₅ h₁₆)
    have := Nat.mul_le_mul_left (mult r (s*p)) (by omega : a (s*p-1)+(a c+1)≤a (s*p))
    rw [mul_add,mul_comm _ (a c+1)] at this
    omega
  exact ⟨hb,s*p,hx,hb⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.constant_descent
