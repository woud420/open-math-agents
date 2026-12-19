import A211384Track22FourBoundPair

/-!
# A second copy of the largest deletion at an endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_triple (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y) (hz : 2*y≤z)
    (ht : 1000*z≤t) (hn : 14*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (7*z)≤b)
    (hi : Q 2 t≤b) (hj : Q 2 (7*t)≤b) :
    Q 7 z*Q 7 x*Q 7 z≤b^9*Q 7 t := by
  have ha := h.fb_pair hx hy hz (by omega) hc hf hg hh
  let d := 13*((z+1)/2)
  have hd : 6*z≤d ∧ d≤7*z := by unfold d;omega
  obtain ⟨j,hj',ho,h₁,h₂⟩ := odd_above (by omega : 0<6*d) (by omega : 0<2*t-12*d)
  rw [Nat.mul_left_comm j 6] at h₁ h₂
  obtain ⟨i,hi',ho',h₃,h₄⟩ := odd_above (by omega : 0<4*(2*z)) (by omega : 0<2*t-16*z)
  rw [Nat.mul_left_comm i 4] at h₃ h₄
  let u := (t+2)/3
  let v := (3*(3*u)+10)/11
  have hu : t≤3*u ∧ 3*u≤t+2 := by unfold u;omega
  have hv : 3*(3*u)≤11*v ∧ 11*v≤3*(3*u)+10 := by unfold v;omega
  have hb := h.fo_compress (by omega : 1<d) (by decide : 0<6) hj' (.inr ho)
    (by omega : v≤j*d) (by omega) (by omega : t≤4*v) (by omega) hi
  have he := h.fb_four (by omega : 1<z) (Nat.le_refl _) (by omega) hi' ho' (by omega) hg
  have hf' := h.fo_compress (by omega : 1<i*(2*z)) (by decide : 0<4) (by decide : 0<1)
    (.inr (by decide)) (by omega : u≤1*(i*(2*z))) (by omega) hu.1 (by omega) hi
  have hl := h.row (by decide : 0<4) (by decide : 0<11) (by omega : 1<v) (.inr (by decide))
    (by omega)
  have hm := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<u) (.inr (by decide))
    (by omega)
  have h₅ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hl)))
  have h₆ := Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.le_trans hf' (Nat.mul_le_mul_left _ hm)))
  have h₇ := Nat.mul_le_mul_left (Q 3 (3*u)) (term_mono hu.1)
  rw [quot] at h₇
  have h₈ := Nat.mul_le_mul_left (Q 4 (11*v)) (Nat.le_trans h₇ (term_mono hv.1))
  rw [quot] at h₈
  have h₉ := Nat.mul_le_mul_right (a (7*t)) hj
  rw [quot] at h₉
  have hw : Q 4 (11*v)*Q 3 (3*u)≤b*Q 7 t := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_assoc, Nat.mul_assoc,quot]
    exact Nat.le_trans h₈ (Nat.le_trans (term_mono (by omega)) h₉)
  have hs := Nat.mul_le_mul h₅ h₆
  rw [←Nat.mul_assoc (b^5),←Nat.pow_succ,←Nat.mul_assoc b b,←Nat.pow_two,
    Nat.mul_mul_mul_comm,←Nat.pow_add] at hs
  rw [Nat.pow_succ b 8,Nat.mul_assoc (b^8)]
  exact Nat.le_trans hs (Nat.mul_le_mul_left _ hw)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_triple
