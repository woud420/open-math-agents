import A211384Track22ShortRect

/-!
# A bounded-ratio obstruction from any earlier quotient decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem RectBefore.prior (h : RectBefore n) : Prior n := by
  intro p q z hp hz hl
  have h₁ := hp.left.large
  have h₂ := hp.right.large
  have h₃ := hp.odd
  have hm : p*z*(q*z)≤p*q*z*z := by
    apply Nat.le_of_eq
    ac_rfl
  have hh : Rect (p*z) (q*z) z (p*q*z) := by
    by_cases ho : 3≤q
    · exact h _ _ _ _ ⟨hz,Nat.mul_le_mul_right _ h₁,Nat.mul_le_mul_right _ ho,hm⟩ hl
    exact (h (q*z) (p*z) z _ ⟨hz,Nat.mul_le_mul_right _ h₂,
      Nat.mul_le_mul_right _ (by omega : 3≤p),by rw [Nat.mul_comm];exact hm⟩ hl).symm
  apply Nat.le_of_not_lt
  intro he
  have hv := Nat.mul_lt_mul_of_pos_right ((value_top (by omega) (by omega)).mp he)
    (positive (by omega : 0<z))
  rw [value,Nat.mul_right_comm (Q p z),quot] at hv
  exact Nat.not_le_of_lt hv hh

theorem rect_exists (h : ¬RectBefore n) :
    ∃ x y z w, FirstRect x y z w ∧ w<n := by
  let P := fun u => u<n ∧ ∃ x y z, Corner x y z u ∧ ¬Rect x y z u
  have he : ∃ u, P u := by
    apply Classical.byContradiction
    intro hn
    exact h (fun x y z u hh hu => Classical.byContradiction fun he =>
      hn ⟨u,hu,x,y,z,hh,he⟩)
  obtain ⟨w,⟨hw,x,y,z,hc,hf⟩,hh⟩ := least_of_exists he
  have hb : RectBefore w := fun a b c d hc' hd => Classical.byContradiction fun hf' =>
    hh d hd ⟨by omega,a,b,c,hc',hf'⟩
  obtain ⟨i,j,u,hs,he⟩ := cut_rect hc hb hf
  obtain ⟨hu,hi,hj,_⟩ := hs.1
  refine ⟨i,j,u,w,⟨hs,?_,hb,he⟩,hw⟩
  apply Nat.lt_of_not_ge
  intro hm
  exact he (Nat.le_trans (hb i j u (w-1) ⟨hu,hi,hj,hm⟩ (by have := hs.1.height;omega))
    (Nat.mul_le_mul_right _ (term_mono (by omega))))

theorem ShortCorner.cap (h : ShortCorner x y z w) (ht : (w-1)*z<x*y) : w≤27*z := by
  obtain ⟨hc,_,hx,hy,hi⟩ := h
  have he : x*y≤27*z*z := by
    by_cases hh : 3*z≤x
    · have hv := Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt (hi hh))
      rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hv
      exact Nat.le_trans hv (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    have hv := Nat.mul_le_mul (Nat.le_of_not_ge hh) (Nat.le_of_lt hy)
    rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hv
    exact hv
  have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ht he)
  omega

theorem reduce_ratios (h : ¬Prior n) :
    ∃ x y z w, FirstRect x y z w ∧ w<n ∧ 6*z≤w ∧ w≤27*z := by
  obtain ⟨x,y,z,w,hr,hw⟩ := rect_exists (fun h' => h h'.prior)
  exact ⟨x,y,z,w,hr,hw,hr.corner.1.height.2.2,hr.corner.cap hr.tight⟩

end A211384Rounding
#print axioms A211384Rounding.RectBefore.prior
#print axioms A211384Rounding.rect_exists
#print axioms A211384Rounding.ShortCorner.cap
#print axioms A211384Rounding.reduce_ratios
