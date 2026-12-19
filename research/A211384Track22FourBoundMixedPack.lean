import A211384Track22FourBoundMixedNines

/-!
# Packing four contributions with total ratio twenty four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_pack (h : Prior n) (ht : 10000≤t) (hn : 26*t<n)
    (hj : Q 2 (13*t)≤b) :
    Q 2 ((524*t+999)/1000)*(Q 2 ((547*t+999)/1000)*Q 2 ((601*t+999)/1000))*Q 3 ((t+2)/3)
      ≤b*Q 13 t := by
  let v := (524*t+999)/1000
  let u := (547*t+999)/1000
  let w := (601*t+999)/1000
  let d := (t+2)/3
  have hu : 547*t≤1000*u ∧ 1000*u≤547*t+999 := by unfold u;omega
  have hv : 524*t≤1000*v ∧ 1000*v≤524*t+999 := by unfold v;omega
  have hw : 601*t≤1000*w ∧ 1000*w≤601*t+999 := by unfold w;omega
  have hd : t≤3*d ∧ 3*d≤t+2 := by unfold d;omega
  have h₁ := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<d)
    (.inl (by decide)) (by omega)
  have h₂ := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<w)
    (.inr (by decide)) (by omega)
  have h₃ := h.row (by decide : 0<2) (by decide : 0<11) (by omega : 1<u)
    (.inr (by decide)) (by omega)
  have h₄ := h.row (by decide : 0<2) (by decide : 0<23) (by omega : 1<v)
    (.inr (by decide)) (by omega)
  have h₅ := Nat.mul_le_mul h₁ (term_mono hd.1)
  rw [quot] at h₅
  have h₆ := Nat.mul_le_mul h₂ (Nat.le_trans h₅ (term_mono (by omega : 3*(3*d)≤5*w)))
  rw [quot] at h₆
  have h₇ := Nat.mul_le_mul h₃ (Nat.le_trans h₆ (term_mono (by omega : 2*(5*w)≤11*u)))
  rw [quot] at h₇
  have h₈ := Nat.mul_le_mul h₄ (Nat.le_trans h₇ (term_mono (by omega : 2*(11*u)≤23*v)))
  rw [quot] at h₈
  have h₉ := Nat.mul_le_mul_right (a (13*t)) hj
  rw [quot] at h₉
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  simp only [Nat.mul_assoc]
  rw [quot]
  exact Nat.le_trans h₈ (Nat.le_trans (term_mono (by omega)) h₉)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_pack
