import A211384Track22OffsetLSixBound

/-!
# The two-fifths estimate inside the sixfold gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_six_fifth (h : Prior n) (hy : 10000≤y)
    (hp : 53*y≤p*y) (hp' : p*y≤59*y)
    (hz : 6*y≤z) (hu : 6*z≤p*y) (hn : 2*(p*y)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) (hh : Q 2 z≤b) :
    a z^5≤b^6*(a (p*y)^2*a y^3) := by
  let u := (z+4)/5
  let v := (z+1)/2
  have hu' : z≤5*u ∧ 5*u≤z+4 := by unfold u;omega
  have hv : z≤2*v ∧ 2*v≤z+1 := by unfold v;omega
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (p*y)) hf
  have he := Nat.mul_le_mul_right (a z) hh
  rw [quot] at ha hb he
  let w := (v+2)/3
  have hw : v≤3*w ∧ 3*w≤v+2 := by unfold w;omega
  have h₀ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<w) (.inr (by decide)) (by omega)
  have h₁ := h.product (by decide : 0<5) (by decide : 0<5)
    (by omega : 1<u) (.inl (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<2) (by decide : 0<11)
    (by omega : 1<v) (.inr (by decide)) (by omega)
  have h₃ : a v^2≤b*a z*(b*a y) := by
    rw [Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : v≤3*w))
      (term_mono (by omega : v≤3*w)))
    exact Nat.le_trans h₀ (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) he) (Nat.le_trans (term_mono (by omega)) ha))
  have h₄ : a z*a z≤a (11*v)*(b*a y) :=
    Nat.le_trans (Nat.mul_le_mul (term_mono hu'.1) (term_mono hu'.1))
      (Nat.le_trans h₁ (Nat.mul_le_mul (term_mono (by omega))
        (Nat.le_trans (term_mono (by omega)) ha)))
  have h₅ : a z*a (11*v)≤b*a (p*y)*a v :=
    Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hv.1)) (Nat.le_trans h₂
      (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) hb)))
  have h₆ := Nat.mul_le_mul_left (a z) h₄
  rw [←Nat.mul_assoc _ (a (11*v))] at h₆
  have h₇ := Nat.pow_le_pow_left (Nat.le_trans h₆ (Nat.mul_le_mul_right _ h₅)) 2
  rw [Nat.mul_pow (b*a (p*y)*a v),Nat.mul_pow (b*a (p*y))] at h₇
  have h₈ := Nat.le_trans h₇ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  apply Nat.le_trans _ (Nat.le_trans h₈ (Nat.le_of_eq ?_))
  · rw [Nat.pow_succ (a z) 4,Nat.pow_succ (a z) 3,Nat.pow_succ (a z) 2,
      Nat.pow_two,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.mul_pow,Nat.mul_pow,show 6=2+2+2 by decide,Nat.pow_add,Nat.pow_add,Nat.pow_two b,
    Nat.pow_succ (a y) 2,Nat.pow_two (a y)]
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Prior.off_six_fifth
