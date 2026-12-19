import A211384Track22FourBoundSevenSmallSecond

/-!
# Inserting an earlier doubling quotient near a sevenfold multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_seven_small_place (hy : 1000≤y) (hz : 2*y+10≤z) (hgap : 2*z≤5*y ∨ 5*y+10≤2*z)
    (hu : y≤2*u) (hu' : 2*u≤y+1) :
    ∃ j k f, 0<j ∧ ¬2∣j ∧ 0<k ∧ ¬2∣k ∧ 7*y≤4*f ∧ f≤2*y ∧ z≤j*u ∧
      2*(j*u)≤k*f ∧ 4*(k*f)≤14*z := by
  by_cases hi : 2*z≤5*y
  · exact ⟨5,3,(7*y+3)/4,by decide,by decide,by decide,by decide,by omega,by omega,
      by omega,by omega,by omega⟩
  by_cases hj : 2*z≤7*y
  · exact ⟨7,5,(7*y+3)/4,by decide,by decide,by decide,by decide,by omega,by omega,
      by omega,by omega,by omega⟩
  obtain ⟨j,hj',ho,h₁,h₂⟩ := odd_above (by omega : 0<u) (by omega : 0<z)
  obtain ⟨k,hk,ho',h₃,h₄⟩ := odd_above (by omega : 0<2*y) (by omega : 0<2*(j*u))
  rw [Nat.mul_left_comm k 2] at h₃ h₄
  let d := (7*y+3)/4
  have hd : 7*y≤4*d ∧ 4*d≤7*y+3 := by unfold d;omega
  obtain ⟨e,_,h₅,h₆⟩ := ceil_mul hk (by omega : 0<2*(j*u))
  rw [Nat.mul_comm e k] at h₅ h₆
  have h₇ := Nat.mul_le_mul_left k hy
  rw [Nat.mul_comm k 1000] at h₇
  have h₈ := Nat.mul_le_mul_left k hd.2
  rw [Nat.mul_left_comm k 4,Nat.mul_add,Nat.mul_left_comm k 7,Nat.mul_comm k 3] at h₈
  have h₉ : e≤2*y := by
    apply Nat.le_of_not_lt
    intro hel
    have := Nat.mul_le_mul_left k (show 2*y+1≤e by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 2] at this
    omega
  by_cases he : d≤e
  · exact ⟨j,k,e,hj',ho,hk,ho',by omega,by omega,h₁,h₅,by omega⟩
  have := Nat.mul_le_mul_left k (Nat.le_of_not_ge he)
  exact ⟨j,k,d,hj',ho,hk,ho',by omega,by omega,h₁,by omega,by omega⟩

theorem Prior.fb_seven_small_insert (h : Prior n) (hy : 1000≤y)
    (hz : 2*y+10≤z) (hgap : 2*z≤5*y ∨ 5*y+10≤2*z) (hn : 14*z<n) (hf : Q 2 y≤b) (hg : Q 2 (7*z)≤b) :
    Q 7 y*Q 2 ((y+1)/2)≤b^2*Q 7 z := by
  let u := (y+1)/2
  have hu : y≤2*u ∧ 2*u≤y+1 := by unfold u;omega
  obtain ⟨j,k,f,hj,ho,hk,ho',h₁,h₂,h₃,h₄,h₅⟩ := fb_seven_small_place hy hz hgap hu.1 hu.2
  have ha := h.fb_four (by omega) h₂ h₁ hk ho' (by omega) hf
  have h₆ := h.row (by decide : 0<2) hj (by omega : 1<u) (.inr ho) (by omega)
  have h₇ := Nat.mul_le_mul h₆ (term_mono h₃)
  rw [quot] at h₇
  have h₈ := Nat.mul_le_mul_left (Q 4 (k*f)) (Nat.le_trans h₇ (term_mono h₄))
  rw [quot] at h₈
  have h₉ := Nat.mul_le_mul_right (a (7*z)) hg
  rw [quot] at h₉
  have hh : Q 4 (k*f)*Q 2 u≤b*Q 7 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [Nat.mul_assoc,Nat.mul_assoc,quot]
    exact Nat.le_trans h₈ (Nat.le_trans (term_mono (by omega)) h₉)
  have h₁₀ := Nat.mul_le_mul_right (Q 2 u) ha
  rw [Nat.mul_assoc] at h₁₀
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans h₁₀ (Nat.mul_le_mul_left _ hh)

end A211384Rounding
#print axioms A211384Rounding.fb_seven_small_place
#print axioms A211384Rounding.Prior.fb_seven_small_insert
