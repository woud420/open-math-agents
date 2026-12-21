import A211384Track22FiniteOrbitDouble

/-!
# Cost of the final quotient in a doubling estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 4096 in
theorem Peak.orbit_bill (h : Peak 2 q z) (hz : 26≤z)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (h₁ : 2^40≤s) (h₂ : 2^34*s≤q) (h₃ : 2^34*s≤z)
    (hx : 1<x) (hl : x≤w) (hu : w≤16387*x) (he : s*w=q*z) :
    Q 16387 x≤packCeiling z^31 := by
  let m := s/32768+1
  have h₄ : m*16387≤s := by dsimp [m];omega
  have h₅ : s*16387≤2^31*(m-1) := by
    have h₀ := Nat.mod_add_div s 32768
    have ht := Nat.mod_lt s (by decide : 0<32768)
    dsimp [m]
    rw [Nat.mul_comm s 16387]
    omega
  have h₆ : m*(16387*x)≤q*z := by
    rw [←he,←Nat.mul_assoc]
    exact Nat.mul_le_mul h₄ hl
  have h₇ : q*z≤2^31*(m-1)*x := by
    rw [←he]
    exact le_trans (Nat.mul_le_mul_left s hu)
      (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ h₅)
  have h₈ : 2*(2^31*(m-1)+1)≤2^34*s := by dsimp [m];omega
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot]
  exact h.orbit_chain_from hz hb hs hf (le_trans h₈ h₂) (le_trans h₈ h₃)
    (by dsimp [m];omega) h₆ hx h₇

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_bill
