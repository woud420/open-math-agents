import A211384Track22FourBoundOneDualPlace

/-!
# Transfer on either side of the exceptional center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem dual_range (hi : 0<i) (hz : 10000*i≤z) (hv : 2*(z+i+2)≤v) :
    ∃ j d, 0<j ∧ 1<d ∧ d+i≤z ∧ 2*(z+i)≤3*d ∧ 3*v≤5*(j*d) ∧ 3*(j*d)≤2*v := by
  let w := z-i
  have hw : w+i=z := by unfold w;omega
  obtain ⟨j,hj,hl,hh⟩ := ceil_mul (by omega : 0<5*w) (by omega : 0<3*v)
  rw [Nat.mul_left_comm j 5] at hl hh
  have h₀ := Nat.mul_le_mul_left j (by omega : 9000*i≤w)
  rw [Nat.mul_left_comm j] at h₀
  have h₁ := Nat.le_mul_of_pos_right j hi
  have h₂ : j*(z+i+2)≤v := by
    by_cases he : j≤2
    · have := Nat.mul_le_mul_right (z+i+2) he
      omega
    have := Nat.mul_le_mul_right w (by omega : 3≤j)
    rw [←hw,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_comm j 2]
    omega
  have h₃ := h₂
  rw [Nat.mul_add,Nat.mul_comm j 2] at h₃
  obtain ⟨d,hd,h₄,h₅⟩ := ceil_mul (by omega : 0<5*j)
    (by omega : 0<max (3*v) (5*j*((2*(z+i)+2)/3)))
  rw [Nat.mul_comm d] at h₄ h₅
  have h₆ : d≤w := by
    apply Nat.le_of_not_gt
    intro he
    have h₇ := Nat.mul_le_mul_left (5*j) (by omega : w+1≤d)
    have h₈ := Nat.mul_le_mul_left (5*j) (by omega : (2*(z+i)+2)/3≤w)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at h₇
    rw [Nat.mul_assoc 5 j w] at h₈
    rw [Nat.mul_assoc 5 j d] at h₅
    rw [Nat.mul_assoc 5 j d] at h₇
    omega
  have h₇ := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_max_right _ _) h₄) (by omega : 0<5*j)
  have h₈ : 3*(j*d)≤2*v := by
    by_cases he : d≤(2*(z+i)+2)/3
    · have := Nat.mul_le_mul_left j (by omega : 3*d≤2*(z+i+2))
      rw [Nat.mul_left_comm j,Nat.mul_left_comm j 2] at this
      omega
    have h₉ := Nat.mul_le_mul_left (5*j) (by omega : (2*(z+i)+2)/3+1≤d)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc] at h₉
    rw [Nat.mul_assoc,Nat.mul_assoc] at h₅
    have : 100*j≤v := by
      have := Nat.mul_le_mul_left j (by omega : 100≤z+i+2)
      rw [Nat.mul_comm j 100] at this
      omega
    omega
  rw [Nat.mul_assoc] at h₄
  rw [Nat.mul_assoc] at h₄
  exact ⟨j,d,hj,by omega,by omega,by omega,by omega,h₈⟩

theorem Prior.dual_shrink (h : Prior n) (hu : 10000≤u) (hx : x=3*u+1)
    (hz : 6*x≤z) (hn : 2*v<n) (hh : Q 2 u≤b) (hc : Q 2 z≤b) (hf : Q 2 v≤b)
    (hl : 2*z≤v) (he : ∀ i, 0<i → i*x≤2*z → 2*(z+i+2)≤v) :
    halfQ x^2 ≤ b^4*Q 2 (3*v/5) := by
  obtain ⟨i,hi,h₁,h₂⟩ := h.dual_three hu hx hz (by omega) hh hc
  have h₃ := Nat.mul_le_mul_left i (by omega : 30000≤x)
  rw [Nat.mul_comm i 30000] at h₃
  obtain ⟨j,d,hj,hd,h₄,h₅,h₆,h₇⟩ := dual_range hi (by omega) (he i hi h₁)
  have hv := h.fo_compress hd (by decide : 0<3) hj (.inl (by decide))
    (by omega : 3*v/5≤j*d) h₇ (by omega : v≤2*(3*v/5)) hn hf
  rw [Nat.pow_succ b 3,Nat.mul_assoc]
  exact Nat.le_trans (h₂ d h₄ h₅) (Nat.mul_le_mul_left _ hv)

theorem Prior.dual_mixed (h : Prior n) (hu : 10000≤u) (hx : x=3*u+1)
    (hz : 6*x≤z) (hy : y=3*v+1) (hn : 2*y<n) (hh : Q 2 u≤b)
    (hc : Q 2 z≤b) (hf : Q 2 v≤b) (hg : Q 2 y≤b)
    (hl : 2*z+4≤v) (he : ∀ i, 0<i → i*x≤2*z → 2*(z+i+2)≤v) :
    halfQ x^2*halfQ z ≤ b^6*halfQ y := by
  have h₀ := h.dual_shrink hu hx hz (by omega) hh hc hf (by omega) he
  let d := (z+1)/2
  let e := 3*v/5
  have hd : z≤2*d ∧ 2*d≤z+1 := by unfold d;omega
  have hv : 5*e≤3*v ∧ 3*v≤5*e+4 := by unfold e;omega
  obtain ⟨j,hj,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<v)
  have h₃ : 2*(j*d)≤5*e := by
    by_cases hj' : j≤5
    · have := Nat.mul_le_mul_right d hj';omega
    have := Nat.mul_le_mul_right d (by omega : 7≤j)
    omega
  have h₄ := h.scale twoPrime (by omega : 1<d) hj (.inr ho) (by omega)
  have h₅ := h.scale twoPrime (by omega : 1<e) (by decide : 0<5) (.inr (by decide)) (by omega)
  have h₆ := Nat.mul_le_mul_right (a v) hf
  have h₇ := Nat.mul_le_mul_right (a y) hg
  rw [quot] at h₆ h₇
  have h₈ := Nat.le_trans (term_mono (by omega : (y+1)/2≤2*v)) (Nat.le_trans h₆
    (Nat.mul_le_mul_left _ (term_mono h₁)))
  have h₉ := Nat.mul_le_mul h₄ h₈
  rw [Nat.mul_left_comm (Q 2 (j*d)),quot] at h₉
  have h₁₀ := Nat.mul_le_mul h₅ (Nat.le_trans h₉ (Nat.mul_le_mul_left _ (term_mono h₃)))
  rw [Nat.mul_left_comm (Q 2 (5*e)),quot,←Nat.mul_assoc (Q 2 e)] at h₁₀
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₀)
  rw [Nat.mul_assoc,show 6=4+2 by decide,Nat.pow_add,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(y+1)/2))
  apply Nat.le_trans h₁₀
  unfold halfQ
  rw [Nat.mul_assoc,quot,Nat.pow_two,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega : 2*(5*e)≤2*y))
    (Nat.le_trans h₇ (Nat.mul_le_mul_left _ (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.dual_range
#print axioms A211384Rounding.Prior.dual_shrink
#print axioms A211384Rounding.Prior.dual_mixed
