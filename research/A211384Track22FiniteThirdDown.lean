import A211384Track22FiniteThirdRange

/-!
# A four-prime obstruction within a factor of sixty
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tenths_down (h : Prior n) (hi : 1<d)
    (hd : d≤2*u) (he : 7*d≤10*v) (hn : v<n) (hn' : u<n)
    (hw : ThirdRange n d (b*d) 6) (hu : a u*a v<b*modulus d) :
    FourWindow n d (b*d) 6 := by
  have hl := Nat.le_mul_of_pos_right b (by omega : 0<d)
  have hh := hw.self (by decide)
  rcases h.tenths_outcome hi hd he hn hn' (hh.weaken hl) hu with ha|⟨x,rfl,hx,hc⟩
  · exact ⟨d,u,v,by omega,by omega,by omega,he,.inl hd,hn',hn,ha,
      Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ hl)⟩
  have hb := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left b (by omega : 2≤30*x))
    (hh.lower (by omega : 2≤3*x) (by omega) (by omega))) (Nat.le_refl _)
  rw [Nat.mul_comm b] at hb
  obtain ⟨j,hj,hj',hj''⟩ := tenths_thirty hx hc (by omega) (by omega) hu hb
  have hp := Nat.lt_of_lt_of_le hj'' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b
    (by omega : j≤30*x)))
  have hf := h.ratio_four (by omega) (by omega) (by omega) (by omega)
    (hw j (by omega) (by omega)).1 hp
  exact ⟨j,3*x,5*x,by omega,by omega,by omega,by omega,.inl (by omega),by omega,by omega,hf,hp⟩

theorem Prior.third_down (h : Prior n) (hi : 1<d)
    (hd : d≤3*u) (he : 5*d≤6*v) (hn : v<n) (hn' : u<n)
    (hw : ThirdRange n d (b*d^2) 60) (hu : a u*a v<b*modulus d) :
    FourWindow n d (b*d^2) 60 := by
  have hp := Nat.le_mul_of_pos_right b (by omega : 0<d)
  have hl := Nat.mul_le_mul_left b (Nat.le_self_pow (by decide : 2≠0) d)
  have hh := (hw.self (by decide)).weaken hl
  rcases h.third_outcome hi hd he hn hn' (hh.weaken hp) hu with ha|⟨x,rfl,hx,hc⟩|⟨x,rfl,hx,hc⟩
  · exact ⟨d,u,v,by omega,by omega,hd,by omega,.inr he,hn',hn,ha,
      Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (Nat.le_trans hp hl))⟩
  · have hb := Nat.le_trans (Nat.mul_le_mul_left b (by omega : 2≤30*x))
      (hh.lower (by omega : 2≤3*x) (by omega) (by omega))
    rw [Nat.mul_comm b] at hb
    obtain ⟨j,hj,hj',hj''⟩ := tenths_thirty hx hc hd (by omega) hu hb
    have ha := Nat.lt_of_lt_of_le hj'' (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.mul_le_mul_left b (by omega : j≤30*x)) hl))
    have hf := h.ratio_four (by omega) (by omega) (by omega) (by omega)
      (hw j (by omega) (by omega)).1 ha
    exact ⟨j,3*x,5*x,by omega,by omega,by omega,by omega,.inl (by omega),by omega,by omega,hf,ha⟩
  have hb := Nat.le_trans (Nat.mul_le_mul_left b (by omega : 2≤70*x))
    (hh.lower (by omega : 2≤5*x) (by omega) (by omega))
  rw [Nat.mul_comm b] at hb
  obtain ⟨j,hj,hj',hj''⟩ := tenths_seventy hx hc hd (by omega) hu hb
  have hv : b*j*j≤b*(70*x)^2 := by
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hg := hw.step (by omega : 70*x≤10*j) (by omega : j≤70*x) (m:=6)
  have ha := h.tenths_down (by omega) (by omega) (by omega) (by omega) (by omega)
    (hg.weaken hv (Nat.le_refl _)) hj''
  exact ha.step (by omega : 70*x≤10*j) (by omega) hv

end A211384Rounding
#print axioms A211384Rounding.Prior.tenths_down
#print axioms A211384Rounding.Prior.third_down
