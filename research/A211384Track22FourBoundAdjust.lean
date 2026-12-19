import A211384Track22FourOddDistinct

/-!
# Flexible transfers from a low sevenfold quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_four (h : Prior n) (hx : 1<x) (hd : d≤2*x) (hz : 7*x≤4*d)
    (hi : 0<i) (ho : ¬2∣i) (hn : 4*(i*d)<n) (hc : Q 2 x≤b) :
    Q 7 x≤b*Q 4 (i*d) := by
  have hh := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hh
  have hv := Nat.mul_le_mul_left (Q 4 d) (Nat.le_trans (term_mono hd) hh)
  rw [quot,Nat.mul_left_comm] at hv
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.mul_assoc]
  have hu := h.row (by decide : 0<4) hi (by omega : 1<d) (.inr ho) hn
  exact Nat.le_trans (term_mono hz) (Nat.le_trans hv (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ hu)))

def FbFit (x z : Nat) := ∃ d i, d≤2*x ∧ 7*x≤4*d ∧ 0<i ∧ ¬2∣i ∧ z=i*d

theorem Prior.fb_overlap (h : Prior n) (hx : 1<x) (hu : FbFit x u) (hv : FbFit x v)
    (h₁ : y≤3*u) (h₂ : 4*u≤2*y) (h₃ : y≤v) (h₄ : 4*v≤m*u) (h₅ : 3*(m*u)≤14*y)
    (hn : 14*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 (7*y)≤b) :
    Q 7 x^2≤b^4*Q 7 y := by
  obtain ⟨d,i,hd,hdi,hi,ho,rfl⟩ := hu
  obtain ⟨e,j,he,hej,hj,ho',rfl⟩ := hv
  have h₀ := Nat.le_mul_of_pos_left d hi
  have ha := h.fb_four hx hd hdi hi ho (by omega) hc
  have hb := h.fb_four hx he hej hj ho' (by omega) hc
  have ht := tri_overlap (by omega : 0<i*d) (Nat.le_refl _) h₂ h₃ h₄ hf
  have hh := h.row (by by_cases hm : m=0; · rw [hm,Nat.zero_mul] at h₄;omega
                       omega : 0<m) (by decide : 0<3) (by omega : 1<i*d)
    (.inr (by decide)) (by rw [Nat.mul_left_comm];omega)
  have hs := Nat.mul_le_mul hh (term_mono h₁)
  rw [quot,Nat.mul_left_comm] at hs
  have hh' := Nat.mul_le_mul_right (a (7*y)) hg
  rw [quot] at hh'
  have hz : Q m (i*d)≤b*Q 7 y := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
    rw [Nat.mul_assoc,quot]
    exact Nat.le_trans hs (Nat.le_trans (term_mono (by omega)) hh')
  have hm := Nat.mul_le_mul hb ha
  rw [Nat.mul_mul_mul_comm] at hm
  rw [Nat.pow_two,show 4=2+2 by decide,Nat.pow_add,Nat.pow_two,Nat.mul_assoc (b*b),Nat.mul_assoc b b (Q 7 y)]
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.le_trans ht (Nat.mul_le_mul_left _ hz)))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_four
#print axioms A211384Rounding.Prior.fb_overlap
