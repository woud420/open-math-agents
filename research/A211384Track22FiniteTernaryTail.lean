import A211384Track22FiniteTernarySplit

/-!
# The remaining odd supports with factors three, five and seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ternary_tail (h : Prior n) (hx : 0<x) (hc : SpanSupport 3 5 7 t x)
    (hj : (t=11 ∧ j=83) ∨ (t=13 ∧ j=98))
    (hd : 105*(t*x)≤2*u) (he : 5*(105*(t*x))≤6*v) (hn : v<n) :
    modulus (105*(t*x))*a (35*x)*a (7*(t*x))≤a u*a v*a (j*x) := by
  have hl : 11*x≤t*x ∧ t*x≤13*x ∧ 3*(5*(t*x))≤2*(j*x) ∧ 7*(t*x)≤j*x ∧
      2*(3*(j*x))≤u := by rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hj' : j*x≤98*x := by rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have h₁ := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<j*x)
    (.inr (by decide)) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul (term_mono hl.2.2.1)
      (term_mono (by omega : 3*(7*(t*x))≤3*(j*x))))
    (Nat.le_trans h₁ (Nat.mul_le_mul_right _ (term_mono hl.2.2.2.2)))
  have h₂ := h.product (by decide : 0<2) (by decide : 0<9) (by omega : 1<53*x)
    (.inr (by decide)) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 3*(5*(7*x))≤2*(53*x)))
      (term_mono (by omega : 5*(7*(t*x))≤9*(53*x))))
    (Nat.le_trans h₂ (Nat.mul_le_mul (term_mono (by omega : 2*(9*(53*x))≤v))
      (term_mono (by omega : 53*x≤5*(t*x)))))
  have hh := ternary_weight hx hc (by decide) (by decide) (by omega)
  rw [show 3*(5*(7*(t*x)))=105*(t*x) by omega,show 5*(7*x)=35*x by omega] at hh
  rw [show 5*(7*x)=35*x by omega] at hb
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*(t*x)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.le_trans
    (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq (by ac_rfl)))))

theorem Prior.ternary_tail_step (h : Prior n) (hx : 0<x) (hc : SpanSupport 3 5 7 t x)
    (hd : 105*(t*x)≤2*u) (he : 5*(105*(t*x))≤6*v) (hn : v<n)
    (ht : t=11 ∨ t=13) (hu : a u*a v<b*modulus (105*(t*x))) (hb : 6*b≤a (35*x)) :
    ∃ j, 7*(t*x)<j ∧ 7*j≤53*(t*x) ∧ j≤98*x ∧
      a (35*x)*a (7*(t*x))<b*j*modulus j := by
  obtain ⟨k,hk⟩ : ∃ k, (t=11 ∧ k=83) ∨ (t=13 ∧ k=98) :=
    ht.elim (fun ht=>⟨83,.inl ⟨ht,rfl⟩⟩) (fun ht=>⟨98,.inr ⟨ht,rfl⟩⟩)
  have hh := h.ternary_tail hx hc hk hd he hn
  have hl : 2≤7*(t*x) ∧ 7*(t*x)≤k*x ∧ 3*(k*x-7*(t*x))≤7*(t*x) ∧
      7*(k*x)≤53*(t*x) ∧ k*x≤98*x := by rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hp := Nat.mul_lt_mul_of_pos_right hu (positive (by omega : 0<k*x))
  have hr : a (35*x)*a (7*(t*x))<b*a (k*x) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=modulus (105*(t*x)))
    rw [←Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt hh (Nat.lt_of_lt_of_le hp (Nat.le_of_eq (by ac_rfl)))
  have hv := Nat.lt_of_lt_of_le hr (Nat.mul_le_mul_right _ (by omega : b≤2*b))
  obtain ⟨j,hj,hj',hj''⟩ := lane_modulus hl.1 hl.2.1 hb hl.2.2.1 hv
  exact ⟨j,hj,by omega,by omega,hj''⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.ternary_tail
#print axioms A211384Rounding.Prior.ternary_tail_step
