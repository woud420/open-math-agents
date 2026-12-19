import A211384Track22FourBoundMixedPack

/-!
# A placement when the next ratio reaches seventy eight
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_prefix_far (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hz : 2*y+10≤z) (hl : 2*z+10≤13*y) (ht : 78*z≤t) (hn : 26*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (13*y)≤b) (hi : Q 2 (13*z)≤b) (hj : Q 2 t≤b) :
    Q 13 x^2≤b^10*Q 2 ((524*t+999)/1000) := by
  obtain ⟨d,h₁,h₂,ha⟩ := h.fb_mixed_prefix hx hy hz hl (by omega) hc hf hg hh hi
  obtain ⟨i,hi',h₃,h₄⟩ := ceil_mul (by omega : 0<d) (by omega : 0<(524*t+999)/1000)
  have h₅ : 3*(i*d)≤2*t := by
    by_cases hh : i≤4
    · have := Nat.mul_le_mul_right d hh
      omega
    have := Nat.mul_le_mul_right d (by omega : 5≤i)
    omega
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<3) hi' (.inl (by decide))
    h₃ h₅ (by omega : t≤2*((524*t+999)/1000)) (by omega) hj
  rw [Nat.pow_succ b 9,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)


theorem Prior.fb_mixed_middle_all (h : Prior n) (hy : 1000≤y) (hz : 2*y≤z)
    (ht : 26*z+100≤t) (hn : 26*t<n)
    (hf : Q 2 y≤b) (hi : Q 2 (13*z)≤b) (hj : Q 2 t≤b) :
    Q 13 y≤b^3*Q 3 ((t+2)/3) := by
  by_cases ht' : 40*z≤t
  · exact h.fb_mixed_middle hy hz ht' hn hf hi hj
  have h₁ := h.fb_thirteen_five hy (by omega : 26*y≤13*z) (by omega) hf hi
  have h₂ := h.fb_thirteen_five_wide hy (by omega : 26*y≤13*z) (by omega) hf hi
  have aux (i d : Nat) (hi : 0<i) (hd : 1<d) (hu : (t+2)/3≤i*d) (hl : 5*(i*d)≤2*t)
      (ha : Q 13 y≤b^2*Q 5 d) :
      Q 13 y≤b^3*Q 3 ((t+2)/3) := by
    have hb := h.fo_compress hd (by decide : 0<5) hi (.inl (by decide))
      hu hl (by omega : t≤3*((t+2)/3)) (by omega) hj
    rw [Nat.pow_succ b 2,Nat.mul_assoc]
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)
  by_cases h30 : t≤30*z
  · exact aux 4 _ (by decide) (by omega) (by omega) (by omega) h₁
  by_cases h32 : 100*t≤3260*z
  · exact aux 4 _ (by decide) (by omega) (by omega) (by omega) h₂
  by_cases h37 : t≤37*z
  · exact aux 5 _ (by decide) (by omega) (by omega) (by omega) h₁
  exact aux 5 _ (by decide) (by omega) (by omega) (by omega) h₂

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_prefix_far
#print axioms A211384Rounding.Prior.fb_mixed_middle_all
