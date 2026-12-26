import A211384Track22RecoverStepRecord

/-!
# Growth at every sufficiently late index before a first contact
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L m : ℕ}

def stepCut (k L h : ℕ) := 13*h+(k+2^(L/2))
def stepGain (k L : ℕ) := k-2^(L/2)-8*L

theorem StepWindow.margin (h₀ : StepWindow k L h) :
    2*stepCut k L h ≤ 3*k ∧
    3*k ≤ 4*stepGain k L ∧ 13*h+1 ≤ stepGain k L := by
  have hv := h₀.room
  have hl := h₀.low
  have hx := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show L/2+3 ≤ L by omega)
  rw [Nat.pow_add] at hx
  have hh := h₀.left
  unfold stepCut stepGain
  omega

theorem FirstTie.smooth_lower (ht : FirstTie n z x y) (h₀ : StepWindow k L h)
    (hb : 3*2^(stepCut k L h) ≤ b) (hn : 2*b < n) :
    2^(stepGain k L) < Q 2 b^(13*h+1) := by
  obtain ⟨d,hd,hu,hr⟩ := h₀.record
  change d ≤ 2^(stepCut k L h) at hu
  have he : 2 < d := by
    by_contra! he
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) h₀.margin.2.2
    rw [show d=2 by omega,show Q 2 2=2 by decide] at hr
    exact hr.not_ge hl
  exact hr.trans_le (Nat.pow_le_pow_left
    ((Nat.le_succ _).trans (ht.lower (by decide : 2 ≤ 2) he (by omega) hn)) _)

theorem StepWindow.height (h₀ : StepWindow k L h) (hp : Prior n) (hn : x < n)
    (hx : 2^(stepCut k L h+1+m) ≤ x) :
    2^(stepGain k L*m) ≤ a x^(13*h+1) := by
  obtain ⟨d,hd,hu,hr⟩ := h₀.record
  change d ≤ 2^(stepCut k L h) at hu
  have ht : 2^m*((1+1)*d) ≤ x+d := by
    have hh := Nat.mul_le_mul_left (2^m) (Nat.mul_le_mul_left 2 hu)
    rw [←Nat.pow_succ',←Nat.pow_add,Nat.add_comm m] at hh
    exact hh.trans (hx.trans (Nat.le_add_right ..))
  have hi := hp.repeat_odd hd (by decide : 0 < 1) (by decide) ht hn
  have hh := Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _
    (positive (by omega : 0 < 1*d))).trans hi) (13*h+1)
  rw [←Nat.pow_mul,Nat.mul_comm m,Nat.pow_mul] at hh
  rw [Nat.pow_mul]
  exact (Nat.pow_le_pow_left hr.le _).trans hh

theorem StepWindow.quadratic (h₀ : StepWindow k L h) (hp : Prior n) (hn : x < n)
    (hx : 2^(4*k) ≤ x) :
    2^(k^2) ≤ a x^(13*h+1) := by
  have hv := h₀.margin
  have hl := h₀.low
  have hh := h₀.room
  have he : k^2 ≤ stepGain k L*(2*k) := by
    rw [sq,←Nat.mul_assoc,Nat.mul_comm (stepGain k L) 2]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.pow_le_pow_right (by decide) he).trans
    (h₀.height hp hn ((Nat.pow_le_pow_right (by decide) (by omega)).trans hx))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepWindow.margin
#print axioms A211384Rounding.LastFall.FirstTie.smooth_lower
#print axioms A211384Rounding.LastFall.StepWindow.height
#print axioms A211384Rounding.LastFall.StepWindow.quadratic
