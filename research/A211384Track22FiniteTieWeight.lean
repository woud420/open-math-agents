import A211384Track22FiniteTieFarShape

/-!
# Paying a polynomial weight and an independent doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieWeight (n d x : Nat) :=
  (∀ v, d≤160000*v → v<n → Q 2 (15*x)*(6*d^2)≤a v) ∧
  (∀ j v, 5*d≤6*v → v<n → 3*j≤d → Q 2 (15*x)*a j≤a v) ∧
  RatioPay n d (6*d^2)

theorem tie_weight_uniform :
    ∃ w, ∀ n d x, Prior n → 0<x → w*x≤d → TieWeight n d x := by
  obtain ⟨w,hw⟩ := ratio_pay_uniform 6 2
  obtain ⟨m,hm⟩ := prior_power_uniform 6 2
  let l := 10000000000
  refine ⟨w+m+l,?_⟩
  intro n d x h hx he
  have h₁ := Nat.le_mul_of_pos_right (w+m+l) hx
  have h₂ := Nat.mul_le_mul_right x (by unfold l;omega : 10000000000≤w+m+l)
  refine ⟨?_,?_,hw _ _ h (by omega)⟩
  · intro v hd hn
    let b := v/(5*x)
    have hb := Nat.div_add_mod v (5*x)
    have hh := Nat.mod_lt v (by omega : 0<5*x)
    rw [show 5*x*(v/(5*x))=5*(b*x) by unfold b;ac_rfl] at hb
    have ha : 600≤b := by
      by_contra! ho
      have := Nat.mul_le_mul_right x (by omega : b≤600)
      omega
    have hz := h.tie_fifteen_shift ha hx (by omega)
    have h₄ := Nat.mul_le_mul ha hx
    have h₅ := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1000≤2*(2*(b*x)))
      (by omega : 1000≤2*(2*(b*x)))) (by omega : b*x≤2*(2*(b*x)))
    have h₆ := hm _ _ (2*(b*x)) h (by omega : m≤d) (by
      rw [Nat.pow_succ,Nat.pow_two]
      omega) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₆) (Nat.le_trans hz (term_mono (by omega)))
  intro j v hd hn hj
  let k := v/(30*x)-1
  have hk := Nat.div_add_mod v (30*x)
  have hh := Nat.mod_lt v (by omega : 0<30*x)
  have hl : v/(30*x)≥2 := by
    by_contra! ho
    have := Nat.mul_le_mul_left (30*x) (by omega : v/(30*x)≤1)
    omega
  rw [show 30*x*(v/(30*x))=30*(k*x)+30*x by
    rw [show v/(30*x)=k+1 by unfold k;omega,Nat.mul_succ,Nat.mul_assoc,Nat.mul_comm x k]] at hk
  let b := if 2∣k then k+1 else k
  have hb : 0<b ∧ ¬2∣b ∧ k≤b ∧ b≤k+1 := by unfold b k;split <;> omega
  have h₄ := Nat.mul_le_mul_right x hb.2.2.1
  have h₅ := Nat.mul_le_mul_right x hb.2.2.2
  rw [Nat.succ_mul] at h₅
  have ha : 2*(b*(15*x))≤v := by rw [Nat.mul_left_comm b];omega
  have hz := h.scale twoPrime (by omega : 1<15*x) hb.1 (.inr hb.2.1) (by omega)
  have hv := Nat.mul_le_mul hz (term_mono (by rw [Nat.mul_left_comm b];omega : j≤b*(15*x)))
  rw [quot] at hv
  exact Nat.le_trans hv (term_mono ha)

end A211384Rounding
#print axioms A211384Rounding.tie_weight_uniform
