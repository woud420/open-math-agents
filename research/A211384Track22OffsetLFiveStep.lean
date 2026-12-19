import A211384Track22MixedGap

/-!
# Compressing successive factors of five through two low indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_five_step (h : Prior n) (hd : 1<d) (hz : 25*d≤2*z) (ht : 2*z≤t)
    (hn : 2*t<n) (hc : Q 2 z≤b) (hf : Q 2 t≤b) :
    Q 5 d≤b^2*Q 2 ((t+1)/2) := by
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<z)
  rw [Nat.mul_left_comm j 3] at h₁ h₂
  have h₃ : 5*(j*d)≤2*z := by
    by_cases hj' : j≤5
    · have := Nat.mul_le_mul_right d hj';omega
    have := Nat.mul_le_mul_right d (by omega : 6≤j)
    omega
  obtain ⟨k,hk,h₄,h₅⟩ := ceil_mul (by omega : 0<2*(j*d)) (by omega : 0<t)
  rw [Nat.mul_left_comm k 2] at h₄ h₅
  have h₆ : 3*(k*(j*d))≤2*t := by
    by_cases hk' : k≤3
    · have := Nat.mul_le_mul_right (j*d) hk';omega
    have := Nat.mul_le_mul_right (j*d) (by omega : 4≤k)
    omega
  have ha := h.fo_compress hd (by decide : 0<5) hj (.inl (by decide))
    (Nat.le_refl _) h₃ h₁ (by omega) hc
  have hb := h.fo_compress (by omega : 1<j*d) (by decide : 0<3) hk (.inl (by decide))
    (by omega : (t+1)/2≤k*(j*d)) h₆ (by omega : t≤2*((t+1)/2)) hn hf
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.off_five_steps (h : Prior n) (hx : 1<x) (hy : 5<y) (ht : 2*z≤t)
    (hn : 2*t<n) (hc : Q 2 z≤b) (hf : Q 2 t≤b)
    (hz : 25*(y+4)≤10*z) (hl : y≤5^(k+1)*x) :
    a y≤(b^2*Q 2 ((t+1)/2))^(k+1)*a x := by
  let d := (y+4)/5
  let D := b^2*Q 2 ((t+1)/2)
  have hd : y≤5*d ∧ 5*d≤y+4 := by unfold d;omega
  have hg := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<5) (n:=k))
  rw [Nat.pow_succ',Nat.mul_assoc] at hl
  have hu : 0<D := by
    have := q_pos (by decide : 0<2) (by omega : 0<t)
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (q_pos (by decide) (by omega))
  have hi : ∀ i, 1<i → i≤d → Q 5 i≤D := fun i hi h' => h.off_five_step hi
    (by omega) ht hn hc hf
  have hh : a d≤D^k*a x := by
    suffices ∀ j, d≤5^j*x → a d≤D^j*a x from this k (by omega)
    intro j hj
    induction j with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at hj ⊢
      exact term_mono hj
    | succ j ih =>
      by_cases h₁ : d≤5^j*x
      · exact Nat.le_trans (ih h₁) (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right hu (by omega)))
      have hh' := fo_power_bound (by decide : 1<5) hi hx (by omega : 5^j*x≤d)
      have h₂ := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<5) (n:=j))
      have h₃ := Nat.mul_le_mul (hi (5^j*x) (by omega) (by omega)) hh'
      rw [←q_mul (Nat.pow_pos (by decide)) (by omega : 0<x), ←Nat.pow_succ',
        ← Nat.pow_succ'] at h₃
      have h₄ := Nat.mul_le_mul_right (a x) h₃
      rw [quot] at h₄
      exact Nat.le_trans (term_mono hj) h₄
  have h₂ := Nat.mul_le_mul (hi d (by omega) (Nat.le_refl _)) hh
  rw [quot,←Nat.mul_assoc,←Nat.pow_succ'] at h₂
  exact Nat.le_trans (term_mono hd.1) h₂

end A211384Rounding
#print axioms A211384Rounding.Prior.off_five_step
#print axioms A211384Rounding.Prior.off_five_steps
