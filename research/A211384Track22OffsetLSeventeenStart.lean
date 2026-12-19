import A211384Track22OffsetLSeventeenGap

/-!
# Inserting an arbitrary small quotient at the first deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seventeen_nine (h : Prior n) (hu : 2≤x)
    (hk : 0<k) (hn : 9*(k*(2*x))<n) (hc : Q 2 x≤b) :
    Q 17 x≤b*Q 9 (k*(2*x)) := by
  have h₁ := h.row (by decide : 0<9) hk (by omega : 1<2*x) (.inl (by decide)) hn
  have h₂ := Nat.mul_le_mul_right (a x) hc
  rw [quot] at h₂
  have h₃ := Nat.mul_le_mul_left (Q 9 (2*x)) h₂
  rw [quot,Nat.mul_left_comm _ b] at h₃
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega : 17*x≤9*(2*x)))
    (Nat.le_trans h₃ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)))

theorem Prior.off_seventeen_tiny (h : Prior n) (hx : 2≤x) (hi : 1<i)
    (hz : 36*x≤z) (hv : 1000*i≤z) (hn : 2*z<n)
    (hc : Q 2 x≤b) (hf : Q 2 z≤b) :
    Q 17 x*Q 2 i≤b^2*Q 13 ((z+12)/13) := by
  let d := (z+12)/13
  have hd : z≤13*d ∧ 13*d≤z+12 := by unfold d;omega
  obtain ⟨j,hj,ho,h₁,h₂⟩ := odd_above (by omega : 0<i) (by omega : 0<d)
  obtain ⟨k,hk,h₃,h₄⟩ := ceil_mul (by omega : 0<2*x) (by omega : 0<2*(j*i))
  have ha := h.off_seventeen_nine hx hk (by omega) hc
  have hb := h.row (by decide : 0<2) hj hi (.inr ho) (by omega)
  have ht := Nat.mul_le_mul hb (term_mono h₁)
  rw [quot] at ht
  have he := Nat.mul_le_mul ha (Nat.le_trans ht (term_mono h₃))
  rw [Nat.mul_assoc b,quot] at he
  have hh := Nat.mul_le_mul_right (a z) hf
  rw [quot] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
  rw [Nat.mul_assoc,Nat.mul_assoc,quot,Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega))
    (Nat.le_trans hh (Nat.mul_le_mul_left _ (term_mono hd.1)))))

theorem Prior.off_seventeen_first (h : Prior n) (hx : 2≤x) (hi : 1<i)
    (hy : 6*x≤y) (hz : 6*y≤z) (hu : 2*z≤17*y)
    (hv : 1000*i≤z) (ht : 1000*z≤t) (hn : 2*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 z≤b) (hg : Q 2 (17*y)≤b)
    (hh : Q 2 (17*z)≤b) (hj : Q 2 t≤b) :
    Q 17 x*Q 2 i≤b^5*Q 3 ((t+2)/3) := by
  let u := (z+12)/13
  let v := (17*y+8)/9
  have hu' : z≤13*u ∧ 13*u≤z+12 := by unfold u;omega
  have hv' : 17*y≤9*v ∧ 9*v≤17*y+8 := by unfold v;omega
  have ha := h.off_seventeen_tiny hx hi (by omega : 36*x≤z) hv (by omega) hc hf
  obtain ⟨l,hl,h₁,h₂⟩ := ceil_mul (by omega : 0<u) (by omega : 0<v)
  have hb := h.fo_compress (by omega : 1<u) (by decide : 0<13) hl (.inl (by decide))
    h₁ (by omega : 13*(l*u)≤2*(17*y)) hv'.1 (by omega) hg
  obtain ⟨k,hk,h₃,h₄⟩ := ceil_mul (by omega : 0<5*v) (by omega : 0<17*z)
  rw [Nat.mul_left_comm k 5] at h₃ h₄
  have hd := h.fo_compress (by omega : 1<v) (by decide : 0<9) hk (.inl (by decide))
    (Nat.le_refl _) (by omega) h₃ (by omega) hh
  obtain ⟨j,hj',h₅,h₆⟩ := ceil_mul (by omega : 0<3*(k*v)) (by omega : 0<t)
  rw [Nat.mul_left_comm j 3] at h₅ h₆
  have he := h.fo_compress (by omega : 1<k*v) (by decide : 0<5) hj' (.inl (by decide))
    (by omega : (t+2)/3≤j*(k*v)) (by omega) (by omega : t≤3*((t+2)/3)) hn hj
  have ha' := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb
    (Nat.mul_le_mul_left _ (Nat.le_trans hd (Nat.mul_le_mul_left _ he)))))
  rw [←Nat.mul_assoc (b^2) b,←Nat.pow_succ,←Nat.mul_assoc (b^3) b,
    ←Nat.pow_succ,←Nat.mul_assoc,←Nat.pow_succ] at ha'
  exact ha'

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seventeen_nine
#print axioms A211384Rounding.Prior.off_seventeen_tiny
#print axioms A211384Rounding.Prior.off_seventeen_first
