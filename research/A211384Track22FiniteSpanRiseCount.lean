import A211384Track22FiniteSpanRiseRoots

/-!
# More than twice the number of doublings in prime factors above the cutoff
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_rise_count (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hu : 0<u) (hb : RungEarly q z u b) (hb' : 0<b)
    (hm : 14*12^k*b≤a (Nat.sqrt z)) :
    RungPack z q u (2*((k+1)*u)) := by
  have hv := slot_gcd h
  have h₀ := Nat.mul_pos (by omega : 0<k+1) hu
  have h₁ : a (z-1)^2≤2*(Q 2 z*a (z-1)) := by
    rw [Nat.pow_two,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₂ := Nat.pow_le_pow_left h₁ ((k+1)*u)
  rw [←Nat.pow_mul,Nat.mul_pow 2] at h₂
  have h₃ : (7*6^k*b)^u*2^((k+1)*u)≤a (Nat.sqrt z)^u := by
    rw [Nat.pow_mul,←Nat.mul_pow]
    apply Nat.pow_le_pow_left
    apply Nat.le_trans _ hm
    rw [show 12=6*2 by decide,Nat.mul_pow 6 2,Nat.pow_succ]
    exact Nat.le_of_eq (by ring)
  have h₄ : u≤2*((k+1)*u)-1 := by
    have := Nat.le_mul_of_pos_left u (by omega : 0<k+1)
    omega
  have h₅ := Nat.le_trans h₃ (Nat.pow_le_pow_right (positive (Nat.sqrt_pos.mpr (by omega))) h₄)
  have h₆ := Nat.mul_le_mul_left ((7*6^k*b)^u) h₂
  rw [←Nat.mul_assoc ((7*6^k*b)^u),Nat.mul_comm _ ((Q 2 z*a (z-1))^_)] at h₆
  have h₇ := Nat.le_trans h₆ (Nat.mul_le_mul_left _ h₅)
  have h₈ := h.span_rise_pattern (m:=2*((k+1)*u)-1) hz hs hf hh hd hq hu hb hb'
    (by rw [Nat.sub_add_cancel (by omega)];exact h₇)
  rwa [Nat.sub_add_cancel (by omega)] at h₈

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_count
