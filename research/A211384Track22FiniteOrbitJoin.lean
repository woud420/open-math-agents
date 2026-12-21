import A211384Track22FiniteOrbitTail

/-!
# Combining tripling and doubling along consecutive runs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 10000 in
theorem Peak.orbit_join (h : Peak 2 q z) (hz : 26≤z)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (h₁ : 2^1300≤s) (h₂ : 2^34*s≤q) (h₃ : 2^34*s≤z)
    (hL : OrbitRun (2*q*z) (Q 2 z) u s 512)
    (hR : OrbitRun (2*q*z) (Q 2 z) (s^512*u) s 8192)
    (he : s*(s^8192*(s^512*u))=q*z)
    (hd : 1<d) (hu : d≤u) :
    (Q 3 d^513)^8193≤(Q 2 z^512)^8193*(Q 2 z^8192*packCeiling z^31)^303 := by
  obtain ⟨j,x,_,_,hj,hx,hw,ht⟩ := h.before.orbit_triple hd hu hL le_rfl
  have h₄ := orbit_scale_bound le_rfl hj
  have h₅ := orbit_telescope (k:=8193) hx (Nat.mul_le_mul_left (2^303) hw)
    (fun _ => h.orbit_tail hz hb hs hf h₁ h₂ h₃ hR he)
  have h₆ : Q j x^8193≤(Q 2 z^8192*packCeiling z^31)^303 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=8193) (positive (by omega : 0<x)))
    rw [←Nat.mul_pow,quot]
    exact le_trans (Nat.pow_le_pow_left (term_mono (Nat.mul_le_mul_right x h₄)) _) h₅
  have h₇ := Nat.pow_le_pow_left ht 8193
  rw [Nat.mul_pow] at h₇
  exact le_trans h₇ (Nat.mul_le_mul_left _ h₆)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_join
