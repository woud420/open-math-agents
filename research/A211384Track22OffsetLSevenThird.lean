import A211384Track22OffsetLSevenFit

/-!
# Two tripling quotients at the low third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seven_third (h : Prior n) (hx : 10000≤x) (ht : 12*x+100≤t)
    (hn : 2*t<n) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) :
    ∃ u, x≤3*u ∧ 11*u≤4*x ∧ Q 3 u^2≤b^2*Q 5 ((t+4)/5) := by
  let d := 4*x/11
  have hd : 11*d≤4*x ∧ 4*x≤11*d+10 := by unfold d;omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<d) (by omega : 0<(t+4)/5)
  obtain ⟨v,hv,h₅,h₆⟩ := ceil_mul hi (by omega : 0<(t+4)/5)
  rw [Nat.mul_comm v] at h₅ h₆
  let u := max v ((x+2)/3)
  have hv' : v≤d := by
    apply Nat.le_of_not_gt
    intro he
    have := Nat.mul_le_mul_left i (show d+1≤v from he)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have he := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 10000] at he
  have hf := Nat.mul_le_mul_left i hd.2
  rw [Nat.mul_add,Nat.mul_comm i 10,Nat.mul_left_comm i 4,Nat.mul_left_comm i 11] at hf
  have hw : x≤3*u ∧ 11*u≤4*x := by unfold u;omega
  have h₇ := Nat.le_trans h₅ (Nat.mul_le_mul_left i (by unfold u;omega : v≤u))
  have h₈ : 3*(i*u)≤2*((t-1)/3) := by
    by_cases h : (x+2)/3≤v
    · rw [show u=v by unfold u;omega];omega
    have := Nat.mul_le_mul_left i (by unfold u;omega : 3*u≤x+2)
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_comm i 2] at this
    omega
  obtain ⟨j,hj',h₃,h₄⟩ := ceil_mul (by omega : 0<u) (by omega : 0<(t-1)/3)
  have ha := h.row (by decide : 0<3) hi (by omega : 1<u) (.inl (by decide)) (by omega)
  have hb := h.row (by decide : 0<3) hj' (by omega : 1<u) (.inl (by decide)) (by omega)
  have hc := overlap h₈ h₃ hu (Nat.le_of_eq (quot 3 (i*u))) (Nat.le_of_eq (quot 3 (j*u)))
  have hlow := Nat.mul_le_mul_right (a t) hj
  rw [quot] at hlow
  refine ⟨u,hw.1,hw.2,?_⟩
  rw [Nat.pow_two,Nat.pow_two,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul hb ha)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(t+4)/5))
  rw [Nat.mul_assoc b,Nat.mul_assoc b,quot]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₇))
  apply Nat.le_trans hc
  exact Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega)) (Nat.le_trans hlow
    (Nat.mul_le_mul_left _ (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seven_third
