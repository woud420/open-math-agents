import A211384Track22FiniteSpanPackReach

/-!
# A product estimate up to a prescribed endpoint
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b c : Nat}

theorem Peak.span_pack_interval (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : q≤z) (hm : 2≤m) (hy : m*y≤q*z)
    (hu : 2*z≤u) (ht : q*z≤2^t*(m-1)*u) :
    a y≤a (2*z)^t*a u := by
  have hu {y t : Nat} (hl : y≤u) : a y≤a (2*z)^t*a u :=
    Nat.le_trans (term_mono hl) (Nat.le_mul_of_pos_left _
      (Nat.pow_pos (positive (by omega : 0<2*z))))
  induction t generalizing m y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at ht
    have := Nat.le_of_mul_le_mul_left (Nat.le_trans hy (Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.sub_le ..)))) (by omega)
    exact hu (by omega)
  | succ t ih =>
    by_cases h₀ : y≤u
    · exact hu h₀
    obtain ⟨i,hi,h₁,h₂,h₃⟩ := span_pack_reach hq hm hy (by omega)
    have h₄ := h.pack_fan hz hb hs hf hi (by omega : ¬2∣2*m-1) h₁ h₂
    have h₅ : Q 2 i≤a (2*z) := Nat.le_trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<2))
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<z-1))) h₄.le)
    have h₆ := ih (by omega : 2≤2*m-1) h₂.le (by
      rw [show 2*m-1-1=2*(m-1) by omega,←Nat.mul_assoc,←Nat.pow_succ]
      exact ht)
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (term_mono h₃) (by rw [←quot];exact Nat.mul_le_mul h₅ h₆)

theorem Peak.span_pack_ratio (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : q≤z) (ht : 1<s) (hr : s<r) (hu : 0<u) (he : r*(s*u)=z) :
    Q s (q*u)≤a (2*z)^(Nat.log 2 s+2) := by
  have hx := Nat.lt_pow_succ_log_self (by decide : 1<2) s
  have hi : s*r≤2^(Nat.log 2 s+1)*(r-1) := by
    have hw := Nat.mul_le_mul_right (r-1) hx
    rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_one] at hw
    change _ + _ ≤ 2^(Nat.log 2 s+1)*(r-1) at hw
    omega
  have hq' := h.pair.right.large
  have hh := positive (Nat.mul_pos (by omega : 0<q) hu)
  apply Nat.le_of_mul_le_mul_right _ hh
  rw [quot,Nat.pow_succ _ (Nat.log 2 s+1),Nat.mul_assoc]
  apply Nat.le_trans (h.span_pack_interval hz hb hs hf hq (by omega : 2≤r)
    (Nat.le_of_eq (by rw [←he];ac_rfl)) (le_max_left (2*z) (q*u))
    (Nat.le_trans (Nat.le_of_eq (by rw [←he];ac_rfl))
      (Nat.mul_le_mul hi (le_max_right _ _))))
  apply Nat.mul_le_mul_left
  rcases max_choice (2*z) (q*u) with hl|hl
  · rw [hl];exact Nat.le_mul_of_pos_right _ hh
  rw [hl];exact Nat.le_mul_of_pos_left _ (positive (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.span_pack_interval
#print axioms A211384Rounding.Peak.span_pack_ratio
