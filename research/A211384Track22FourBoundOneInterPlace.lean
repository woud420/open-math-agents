import A211384Track22FourBoundOneInterRoom

/-!
# Combining the first two exceptional centers with their first lower half
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.inter_three (h : Prior n) (hu : 10000≤u) (hx : x=3*u+1)
    (hl : x≤w) (hz : 6*w≤z) (hn : 4*z<n) (hh : Q 2 u≤b) (hc : Q 2 z≤b) :
    ∃ i, 0<i ∧ i*x≤2*z ∧ ∀ d, 100*d≤82*z → 2*(z+i)≤3*d →
      halfQ x*halfQ w≤b^2*Q 3 d := by
  obtain ⟨i,s,r,hi,ho,hi',_,_,h₃,h₄,_,_,h₇,h₈⟩ := dual_odd hu hx (by omega : 6*x≤z)
  have h₀ := Nat.mul_le_mul_left i (by omega : 30000≤x)
  rw [Nat.mul_comm i 30000] at h₀
  let W := (w+1)/2
  have hw : w≤2*W ∧ 2*W≤w+1 := by unfold W;omega
  obtain ⟨j,hj,hj',hj₁,hj₂⟩ := odd_above (by omega : 0<W) (by omega : 0<z-2*W)
  refine ⟨i,hi,hi',?_⟩
  intro d hd he
  have hb := h.scale twoPrime (by omega : 1<W) hj (.inr hj') (by omega)
  have hv := Nat.le_trans (flex_half hu hx hh h₃ h₄) (Nat.mul_le_mul_left _
    (h.scale twoPrime (by omega) hi (.inr ho) (by omega)))
  have hw := overlap (by omega : 2*(j*W)≤2*z) h₇ hc
    (Nat.le_of_eq (quot 2 (j*W))) (Nat.le_of_eq (quot 2 (i*r)))
  have h₉ : Q 2 (i*r)*Q 2 (j*W)≤b*Q 3 d := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
    rw [Nat.mul_assoc b,quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : d≤j*W)))
      (Nat.le_trans hw (Nat.mul_le_mul_left _ (term_mono (by omega))))
  apply Nat.le_trans (Nat.mul_le_mul hv hb)
  rw [Nat.pow_two b,Nat.mul_assoc b b,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h₉

theorem Prior.inter_mixed (h : Prior n) (hu : 10000≤u) (hx : x=3*u+1) (h₁' : x≤w)
    (hz : 6*w≤z) (hy : y=3*v+1) (hn : 2*y<n) (hh : Q 2 u≤b)
    (hc : Q 2 z≤b) (hf : Q 2 v≤b) (hg : Q 2 y≤b)
    (hl : 2*z+6≤v) (he : ∀ i, 0<i → i*x≤2*z → 2*(z+i+2)≤v) :
    halfQ x*halfQ w*halfQ z ≤ b^5*halfQ y := by
  obtain ⟨i,hi,h₁,h₂⟩ := h.inter_three hu hx h₁' hz (by omega) hh hc
  have ha := Nat.mul_le_mul_left i (by omega : 30000≤x)
  rw [Nat.mul_comm i 30000] at ha
  obtain ⟨j,d₀,hj,hd,h₄,h₅,h₆,h₇⟩ := inter_range hi (by omega) (he i hi h₁)
  have hv := h.fo_compress hd (by decide : 0<3) hj (.inl (by decide))
    (by omega : min (j*d₀) (3*v/5)≤j*d₀) h₇ (by omega : v≤2*(min (j*d₀) (3*v/5))) (by omega) hf
  have h₀ : halfQ x*halfQ w≤b^3*Q 2 (min (j*d₀) (3*v/5)) := by
    rw [Nat.pow_succ b 2,Nat.mul_assoc]
    exact Nat.le_trans (h₂ d₀ h₄ h₅) (Nat.mul_le_mul_left _ hv)
  let d := (z+1)/2
  let e := min (j*d₀) (3*v/5)
  have hd : z≤2*d ∧ 2*d≤z+1 := by unfold d;omega
  have hv' : 5*((v+1)/2)≤5*e ∧ 2*(v+z+1)≤5*e ∧ 5*e≤3*v := by unfold e;omega
  obtain ⟨j,hj,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<v)
  have h₃ : 2*(j*d)≤5*e := by omega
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
  rw [Nat.mul_assoc,show 5=3+2 by decide,Nat.pow_add,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(y+1)/2))
  apply Nat.le_trans h₁₀
  unfold halfQ
  rw [Nat.mul_assoc,quot,Nat.pow_two,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega : 2*(5*e)≤2*y))
    (Nat.le_trans h₇ (Nat.mul_le_mul_left _ (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.inter_three
#print axioms A211384Rounding.Prior.inter_mixed
