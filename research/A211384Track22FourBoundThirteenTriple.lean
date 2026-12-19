import A211384Track22FourBoundThirteenPair

/-!
# A thirteenfold triple transfer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_thirteen_finish (h : Prior n) (hz : 1000≤z)
    (ht : 10000*z≤t) (hn : 26*t<n) (hg : Q 2 z≤b)
    (hi : Q 2 t≤b) (hj : Q 2 (13*t)≤b)
    (hd : 8*z≤d ∧ d≤9*z) (ha : Q 13 z*Q 13 x≤b^5*Q 11 d) :
    Q 13 z*Q 13 x*Q 13 z≤b^9*Q 13 t := by
  obtain ⟨j,hj',h₁,h₂⟩ := ceil_mul (by omega : 0<6*d) (by omega : 0<t)
  rw [Nat.mul_left_comm j 6] at h₁ h₂
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<11) hj' (.inl (by decide))
    (Nat.le_refl _) (by omega) (by omega : t≤6*(j*d)) (by omega) hi
  let e := (13*z+6)/7
  have hd' : 13*z≤7*e ∧ 7*e≤13*z+6 := by unfold e;omega
  let u := (32*t+124)/125
  have hu : 32*t≤125*u ∧ 125*u≤32*t+124 := by unfold u;omega
  obtain ⟨i,hi',h₃,h₄⟩ := ceil_mul (by omega : 0<e) (by omega : 0<u)
  have he : Q 13 z≤b^2*Q 4 u := by
    have ha' := h.fo_compress (by omega : 1<e) (by decide : 0<7) hi' (.inl (by decide))
      h₃ (by omega) (by omega : t≤4*u) (by omega) hi
    have hb' := Nat.mul_le_mul_right (a z) hg
    rw [quot] at hb'
    have hh' := Nat.mul_le_mul_left (Q 7 e) (Nat.le_trans (term_mono (by omega : e≤2*z)) hb')
    rw [quot,Nat.mul_left_comm] at hh'
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [quot,Nat.pow_two,Nat.mul_assoc b b,Nat.mul_assoc b]
    exact Nat.le_trans (term_mono hd'.1) (Nat.le_trans hh' (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ ha')))
  let v := j*d
  have hv : t≤6*v ∧ 6*v<t+6*d := ⟨h₁,h₂⟩
  have hl := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<2*v) (.inl (by decide))
    (by omega)
  have hl' := h.row (by decide : 0<2) (by decide : 0<19) (by omega : 1<v) (.inr (by decide))
    (by omega)
  have hm := h.row (by decide : 0<4) (by decide : 0<25) (by omega : 1<u) (.inr (by decide))
    (by omega)
  have h₅ := Nat.le_trans ha (Nat.mul_le_mul_left _ hb)
  have h₆ := Nat.le_trans he (Nat.mul_le_mul_left _ hm)
  have h₇ := Nat.mul_le_mul hl (term_mono (by omega : t≤3*(2*v)))
  rw [quot] at h₇
  have h₇' := Nat.mul_le_mul hl' (Nat.le_trans h₇ (term_mono (by omega : 3*(3*(2*v))≤19*v)))
  rw [quot] at h₇'
  have h₈ := Nat.mul_le_mul_left (Q 4 (25*u)) (Nat.le_trans h₇' (term_mono (by omega : 2*(19*v)≤25*u)))
  rw [quot] at h₈
  have h₉ := Nat.mul_le_mul_right (a (13*t)) hj
  rw [quot] at h₉
  have hw : Q 6 v*Q 4 (25*u)≤b*Q 13 t := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [show 6=3*2 by decide,q_mul (by decide : 0<2) (by omega : 0<v),
      Nat.mul_comm (Q 3 _),Nat.mul_comm (_*_) (Q 4 _),Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_assoc,quot]
    exact Nat.le_trans h₈ (Nat.le_trans (term_mono (by omega)) h₉)
  have hs := Nat.mul_le_mul h₅ h₆
  rw [←Nat.mul_assoc (b^5),←Nat.pow_succ,
    Nat.mul_mul_mul_comm,←Nat.pow_add] at hs
  rw [Nat.pow_succ b 8,Nat.mul_assoc (b^8)]
  exact Nat.le_trans hs (Nat.mul_le_mul_left _ hw)

theorem Prior.fb_thirteen_triple (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y) (hz : 2*y+10≤z)
    (ht : 10000*z≤t) (hn : 26*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (13*z)≤b)
    (hi : Q 2 t≤b) (hj : Q 2 (13*t)≤b) :
    Q 13 z*Q 13 x*Q 13 z≤b^9*Q 13 t := by
  have ha := h.fb_thirteen_pair hx hy hz (by omega) hc hf hg hh
  let d := 25*((z+2)/3)
  have hd : 8*z≤d ∧ d≤9*z := by unfold d;omega
  exact h.fb_thirteen_finish (by omega) ht hn hg hi hj hd ha

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_thirteen_finish
#print axioms A211384Rounding.Prior.fb_thirteen_triple
