import A211384Track22MixedFlexible

/-!
# Rounding both sevenfold transfers around the same multiple of thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem mixed_v_fit (hy : 10000≤y) (hz : 2*y+10≤z) (hu : 2*z≤7*y) :
    ∃ j v, 0<j ∧ y≤3*v ∧ 125*v≤44*y ∧ (7*z+12)/13≤j*v ∧ 3*(j*v)≤2*z := by
  by_cases he : 5*z≤13*y
  · exact ⟨4,max ((y+2)/3) ((7*z+51)/52),by decide,by omega,by omega,by omega,by omega⟩
  by_cases he' : 5*z≤16*y
  · exact ⟨5,max ((y+2)/3) ((7*z+64)/65),by decide,by omega,by omega,by omega,by omega⟩
  exact ⟨6,(y+2)/3,by decide,by omega,by omega,by omega,by omega⟩

theorem Prior.mixed_shift (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hz : 2*y+10≤z) (hu : 2*z≤7*y) (hn : 2*z<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hl : z≤2*u) (hr : u≤(7*z+12)/13) :
    Q 7 x≤b^3*Q 2 u := by
  obtain ⟨j,v,hj,h₁,h₂,h₃,h₄⟩ := mixed_v_fit (by omega) hz hu
  have ha := h.mixed_flexible hx hy (by omega) hc hf h₁ h₂
  have hb := h.fo_compress (by omega : 1<v) (by decide : 0<3) hj (.inl (by decide))
    (Nat.le_trans hr h₃) h₄ hl hn hg
  rw [Nat.pow_succ b 2,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.mixed_overlap (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hz : 2*y+10≤z) (hu : 2*z≤7*y) (hn : 20*z<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (7*z)≤b)
    (hl : 14*z+24≤3*d) (hr : d≤7*z-13) :
    Q 7 x^2≤b^7*Q 3 d := by
  let u := 7*z/13
  let v := (7*z+12)/13
  have h₀ : 13*u≤7*z ∧ 7*z≤13*v ∧ 13*v≤7*z+12 ∧ 7*z≤13*u+12 := by unfold u v;omega
  have h₁ := h.mixed_shift hx hy hz hu (by omega) hc hf hg (by omega : z≤2*u) (by unfold u;omega)
  have h₂ := h.mixed_shift hx hy hz hu (by omega) hc hf hg (by omega : z≤2*v) (Nat.le_refl _)
  have h₃ := h.row (by decide : 0<2) (by decide : 0<13) (by omega : 1<u) (.inr (by decide)) (by omega)
  have h₄ := h.row (by decide : 0<2) (by decide : 0<13) (by omega : 1<v) (.inr (by decide)) (by omega)
  have h₅ := Nat.mul_le_mul (Nat.le_trans h₂ (Nat.mul_le_mul_left _ h₄))
    (Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₃))
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add] at h₅
  have h₆ := tri_overlap (by omega : 0<d) (by omega : d≤13*u) (by omega : 2*(13*u)≤2*(7*z))
    h₀.2.1 (by omega : 2*(13*v)≤3*d) hh
  rw [Nat.pow_two,Nat.pow_succ b 6,Nat.mul_assoc]
  exact Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₆)

end A211384Rounding
#print axioms A211384Rounding.mixed_v_fit
#print axioms A211384Rounding.Prior.mixed_shift
#print axioms A211384Rounding.Prior.mixed_overlap
