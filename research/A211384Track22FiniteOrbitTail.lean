import A211384Track22FiniteOrbitBill

/-!
# Uniform bounds for doublings below the second sequence of centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 10000 in
theorem Peak.orbit_tail (h : Peak 2 q z) (hz : 26≤z)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (h₁ : 2^1300≤s) (h₂ : 2^34*s≤q) (h₃ : 2^34*s≤z)
    (hR : OrbitRun (2*q*z) (Q 2 z) w s 8192) (he : s*(s^8192*w)=q*z)
    (hd : 1<d) (hw : d≤2^303*w) :
    Q 2 d^8193≤Q 2 z^8192*packCeiling z^31 := by
  obtain ⟨x,hx,_,ht,hu⟩ := h.before.orbit_double hd hw h₁ hR le_rfl
  obtain ⟨hl,hr⟩ := ht (by decide)
  have h₄ : 2^40≤s := le_trans (Nat.pow_le_pow_right (by decide)
    (by decide : 40≤1300)) h₁
  have h₅ := h.orbit_bill hz hb hs hf h₄ h₂ h₃ hx hl hr he
  exact le_trans hu (Nat.mul_le_mul_left _ h₅)

theorem orbit_telescope (hx : 1<x) (hw : 2^t*x≤w)
    (hh : ∀ d, 1<d → d≤w → Q 2 d^k≤b) :
    a (2^t*x)^k≤b^t*a x^k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hw ⊢
    have h₀ := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<2) : 0<2^t)
    rw [←quot 2 (2^t*x),Nat.mul_pow,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul (hh _ (by omega) (by omega)) (ih (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_tail
#print axioms A211384Rounding.orbit_telescope
