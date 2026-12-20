import A211384Track22FiniteSquareBinaryLadder

/-!
# A cutoff for the whole product from O(c log c) odd dilations
-/
namespace A211384Rounding

variable {q z b c n r k : ℕ}

def binaryLength (c : ℕ) := c*(Nat.log 2 c+1)

theorem binary_powers (hc : 0<c) : c^(binaryLength c+1)<(c+1)^binaryLength c := by
  have h₁ := one_add_mul_le_pow (show (-2:ℝ)≤1/c by
    have : (0:ℝ)≤1/c := by positivity
    linarith) c
  have h₂ : 2*(c:ℝ)^c≤((c:ℝ)+1)^c := by
    have h₀ : (0:ℝ)<c := by exact_mod_cast hc
    rw [show 1+(c:ℝ)*(1/c)=2 by field_simp;ring,
      show 1+1/(c:ℝ)=((c:ℝ)+1)/c by field_simp,div_pow] at h₁
    exact (le_div_iff₀ (pow_pos h₀ c)).mp h₁
  have h₃ : 2*c^c≤(c+1)^c := by exact_mod_cast h₂
  have h₄ := Nat.pow_le_pow_left h₃ (Nat.log 2 c+1)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at h₄
  rw [Nat.pow_succ']
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_pow_succ_log_self (by decide : 1<2) c) (Nat.pow_pos hc)) h₄

theorem Peak.binary_tower (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hc : packCeiling z≤c)
    (hq : 4*binaryLength c+3≤q) :
    q*z≤(4*binaryLength c+3)^2*(2*binaryGridBox c+1) := by
  have h₀ := Nat.mul_le_mul_left q hz
  have h₁ := h.binary_inside hz hb hs hf hc (by decide : 1<3) (by decide) (by omega)
  have h₂ := q_pos (by decide : 0<2) (by omega : 0<(q*z-1)/3)
  have h₃ : 0<c := by omega
  have h₄ : 0<binaryLength c := Nat.mul_pos h₃ (by omega)
  apply Nat.le_of_not_lt
  intro he
  apply Nat.not_le_of_lt (binary_powers h₃)
  exact binary_ladder h.before (by rw [Nat.mul_assoc];omega : q*z-1≤2*q*z)
    h₄ (by omega) (fun _ hi hu ho=>h.binary_inside hz hb hs hf hc hi ho (by omega))

theorem Peak.binary_tower_descent (h : Peak 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hr : packCeiling z≤r) (hq : 4*binaryLength r+3≤q)
    (hh : (4*binaryLength r+3)^2*(2*binaryGridBox r+1)<q*z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_le_of_lt hh (h.binary_tower hz (by omega) hs hf hr hq)

end A211384Rounding
#print axioms A211384Rounding.binary_powers
#print axioms A211384Rounding.Peak.binary_tower
#print axioms A211384Rounding.Peak.binary_tower_descent
