import A211384Track22FourBoundOneSoloBound

/-!
# Nearly coincident odd multiples on opposite sides of a low center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem dual_odd (hu : 10000≤u) (hx : x=3*u+1) (hz : 6*x≤z) :
    ∃ i d e, 0<i ∧ ¬2∣i ∧ i*x≤2*z ∧ (x+1)/2≤d ∧ d≤2*u ∧ (x+1)/2≤e ∧ e≤2*u ∧
      i*d≤z ∧ z≤i*d+i ∧ z≤i*e ∧ i*e≤z+i := by
  obtain ⟨i,hi,ho,hl,hv⟩ := odd_above (by omega : 0<19*x) (by omega : 0<31*z)
  rw [Nat.mul_left_comm i] at hl hv
  have ha := Nat.mul_le_mul_left i (by omega : 30000≤x)
  rw [Nat.mul_comm i 30000] at ha
  obtain ⟨e,he,h₁,h₂⟩ := ceil_mul hi (by omega : 0<z)
  rw [Nat.mul_comm e] at h₁ h₂
  have h₄ : i*x=i*(3*u)+i := by rw [hx,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_left_comm] at h₄
  have h₅ : e≤2*u := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm i];omega) hi
  have h₆ : i*(e-1)+i=i*e := by rw [Nat.mul_sub_one];omega
  have h₇ : (x+1)/2≤e-1 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    apply Nat.le_of_mul_le_mul_left _ hi
    have hh := Nat.mul_le_mul_left i (by omega : 2*((x+1)/2)≤x+1)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm i] at hh
    rw [Nat.mul_left_comm i,Nat.mul_left_comm i 2]
    omega
  exact ⟨i,e-1,e,hi,ho,by omega,h₇,by omega,by omega,h₅,by omega,by omega,h₁,by omega⟩

theorem Prior.dual_three (h : Prior n) (hu : 10000≤u) (hx : x=3*u+1)
    (hz : 6*x≤z) (hn : 4*z<n) (hh : Q 2 u≤b) (hc : Q 2 z≤b) :
    ∃ i, 0<i ∧ i*x≤2*z ∧ ∀ d, d+i≤z → 2*(z+i)≤3*d → halfQ x^2≤b^3*Q 3 d := by
  obtain ⟨i,s,r,hi,ho,hl,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := dual_odd hu hx hz
  have ha := Nat.mul_le_mul_left i (by omega : 30000≤x)
  rw [Nat.mul_comm i 30000] at ha
  refine ⟨i,hi,hl,?_⟩
  intro d hd he
  have hb := Nat.le_trans (flex_half hu hx hh h₁ h₂) (Nat.mul_le_mul_left _
    (h.scale twoPrime (by omega) hi (.inr ho) (by omega)))
  have hv := Nat.le_trans (flex_half hu hx hh h₃ h₄) (Nat.mul_le_mul_left _
    (h.scale twoPrime (by omega) hi (.inr ho) (by omega)))
  have hw := overlap (by omega : 2*(i*s)≤2*z) h₇ hc
    (Nat.le_of_eq (quot 2 (i*s))) (Nat.le_of_eq (quot 2 (i*r)))
  have h₉ : Q 2 (i*r)*Q 2 (i*s)≤b*Q 3 d := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
    rw [Nat.mul_assoc b,quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : d≤i*s)))
      (Nat.le_trans hw (Nat.mul_le_mul_left _ (term_mono (by omega))))
  rw [Nat.pow_two,Nat.pow_succ b 2,Nat.pow_two b,Nat.mul_assoc (b*b)]
  apply Nat.le_trans (Nat.mul_le_mul hv hb)
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ h₉

end A211384Rounding
#print axioms A211384Rounding.dual_odd
#print axioms A211384Rounding.Prior.dual_three
