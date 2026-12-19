import A211384Track22FourBoundMixedFar

/-!
# A narrow prefix when the middle ratio exceeds six
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_prefix_six (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hz : 6*y≤z) (hl : 2*z+10≤13*y) (ht : 26*z+100≤t) (hn : 26*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (13*y)≤b) (hi : Q 2 (13*z)≤b) (hj : Q 2 t≤b) :
    Q 13 x^2≤b^10*Q 2 ((524*t+999)/1000) := by
  by_cases ht' : 78*z≤t
  · exact h.fb_mixed_prefix_far hx hy (by omega) hl ht' hn hc hf hg hh hi hj
  let u := 13*z/11
  let v := (13*z+10)/11
  have h₀ : 11*u≤13*z ∧ 13*z≤11*v ∧ 11*v≤13*z+10 ∧ 13*z≤11*u+10 := by unfold u v;omega
  have ha := h.fb_thirteen_first hx hy (by omega) (by omega) hc hf hg
  have hb := h.fo_compress (by omega : 1<(z+2)/3) (by decide : 0<3) (by decide : 0<4) (.inl (by decide))
    (by omega : u≤4*((z+2)/3)) (by omega) (by omega : 13*y≤2*u) (by omega) hh
  have hc' := h.fo_compress (by omega : 1<(z+2)/3) (by decide : 0<3) (by decide : 0<4) (.inl (by decide))
    (by omega : v≤4*((z+2)/3)) (by omega) (by omega : 13*y≤2*v) (by omega) hh
  have hi₁ := h.row (by decide : 0<2) (by decide : 0<11) (by omega : 1<u) (.inr (by decide)) (by omega)
  have hi₂ := h.row (by decide : 0<2) (by decide : 0<11) (by omega : 1<v) (.inr (by decide)) (by omega)
  have hi₃ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hi₁)))
  have hi₄ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hc' (Nat.mul_le_mul_left _ hi₂)))
  have hi₅ := Nat.mul_le_mul hi₄ hi₃
  rw [←Nat.mul_assoc (b^3),←Nat.mul_assoc (b^3),←Nat.pow_succ,Nat.mul_mul_mul_comm,
    ←Nat.pow_add,←Nat.pow_two] at hi₅
  obtain ⟨i,d,hi',hl',hr',hw',hg'⟩ :
      ∃ i d : Nat, 0<i ∧ 26*z+20≤3*d ∧ d≤13*z-10 ∧ 524*t≤1000*(i*d) ∧ 3*(i*d)≤2*t := by
    by_cases he : t≤45*z
    · exact ⟨2,max ((26*z+22)/3) ((524*t+1999)/2000),by decide,by omega,by omega,by omega,by omega⟩
    by_cases he' : t≤65*z
    · exact ⟨3,max ((26*z+22)/3) ((524*t+2999)/3000),by decide,by omega,by omega,by omega,by omega⟩
    exact ⟨4,max ((26*z+22)/3) ((524*t+3999)/4000),by decide,by omega,by omega,by omega,by omega⟩
  have hi₆ := tri_overlap (by omega : 0<d) (by omega : d≤11*u) (by omega : 2*(11*u)≤2*(13*z))
    h₀.2.1 (by omega : 2*(11*v)≤3*d) hi
  have hi₇ := h.fo_compress (by omega : 1<d) (by decide : 0<3) hi' (.inl (by decide))
    (by omega : (524*t+999)/1000≤i*d) hg' (by omega : t≤2*((524*t+999)/1000)) (by omega) hj
  rw [Nat.pow_succ b 9,Nat.pow_succ b 8,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans hi₅ (Nat.mul_le_mul_left _ (Nat.le_trans hi₆ (Nat.mul_le_mul_left _ hi₇)))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_prefix_six
