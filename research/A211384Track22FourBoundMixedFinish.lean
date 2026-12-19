import A211384Track22FourBoundMixedLarge

/-!
# Three compressed factors within a thirteenfold window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_last (h : Prior n) (hz : 1000≤z) (ht : 200*z≤t) (hn : 26*t<n)
    (hg : Q 2 z≤b) (hj : Q 2 t≤b) :
    Q 13 z≤b^2*Q 4 ((t+3)/4) := by
  let d := (t+3)/4
  let e := (13*z+6)/7
  have hd : t≤4*d ∧ 4*d≤t+3 := by unfold d;omega
  have he : 13*z≤7*e ∧ 7*e≤13*z+6 := by unfold e;omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<e) (by omega : 0<d)
  have ha := h.fo_compress (by omega : 1<e) (by decide : 0<7) hi (.inl (by decide))
    h₁ (by omega) hd.1 (by omega) hj
  have hb := Nat.mul_le_mul_right (a z) hg
  rw [quot] at hb
  have hh := Nat.mul_le_mul_left (Q 7 e) (Nat.le_trans (term_mono (by omega : e≤2*z)) hb)
  rw [quot,Nat.mul_left_comm] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot,Nat.pow_two,Nat.mul_assoc b b,Nat.mul_assoc b]
  exact Nat.le_trans (term_mono he.1) (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ha)))

theorem Prior.fb_mixed_finish (h : Prior n) (ht : 1000≤t) (hn : 26*t<n)
    (hj : Q 2 (13*t)≤b) :
    Q 4 ((t+3)/4)*(Q 2 ((3*t+14)/5)*Q 3 ((t+2)/3))≤b*Q 13 t := by
  let x := (3*t+14)/5
  let y := (t+2)/3
  let z := (t+3)/4
  have hx : 3*t+10≤5*x ∧ 5*x≤3*t+14 := by unfold x;omega
  have hy : t≤3*y ∧ 3*y≤t+2 := by unfold y;omega
  have hz : t≤4*z ∧ 4*z≤t+3 := by unfold z;omega
  have h₁ := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<y)
    (.inl (by decide)) (by omega)
  have h₂ := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<x)
    (.inr (by decide)) (by omega)
  have h₃ := h.row (by decide : 0<4) (by decide : 0<25) (by omega : 1<z)
    (.inr (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul h₁ (term_mono hy.1)
  rw [quot] at h₄
  have h₅ := Nat.mul_le_mul h₂ (Nat.le_trans h₄ (term_mono (by omega : 3*(3*y)≤5*x)))
  rw [quot] at h₅
  have h₆ := Nat.mul_le_mul h₃ (Nat.le_trans h₅ (term_mono (by omega : 2*(5*x)≤25*z)))
  rw [quot] at h₆
  have h₇ := Nat.mul_le_mul_right (a (13*t)) hj
  rw [quot] at h₇
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,quot]
  exact Nat.le_trans h₆ (Nat.le_trans (term_mono (by omega)) h₇)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_last
#print axioms A211384Rounding.Prior.fb_mixed_finish
