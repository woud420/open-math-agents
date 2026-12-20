import A211384Track22FiniteSquareBinaryBreak

/-!
# A single exponential cutoff for a new doubling record

At r let k=⌊log₂r⌋+1. The gain from one record to the next costs
at most the same factor binaryGridFactor r k at all lower levels.
-/
namespace A211384Rounding

variable {i k z r w n b d : ℕ}

def binaryGridBox (r : ℕ) := 2*binaryGridFactor r (Nat.log 2 r + 1)^r

theorem binaryGridFactor_pos (r k : ℕ) : 0<binaryGridFactor r k := by
  unfold binaryGridFactor binaryGridSize
  positivity

theorem binaryGridBox_ge (r : ℕ) : 2≤binaryGridBox r :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (binaryGridFactor_pos _ _))

private theorem binaryGridFactor_le (hi : i≤r) : binaryGridFactor i k≤binaryGridFactor r k := by
  have hh : 4*(i*i+1)+1≤4*(r*r+1)+1 := by have := Nat.mul_le_mul hi hi;omega
  have hs : binaryGridSize i k≤binaryGridSize r k :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)) _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul hs (Nat.mul_le_mul hi hi)) _)) hs

theorem BinaryCap.grid_impossible (h : BinaryCap i w) (hn : Prior n)
    (hi : i≤r) (hw : 2*binaryGridFactor r (Nat.log 2 r+1)^i≤w)
    (hl : 2*w<n) : False := by
  induction i generalizing w with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at hw
    exact Nat.not_le_of_lt (q_pos (by decide : 0<2) (by decide : 0<2)) (h _ (by decide) hw)
  | succ i ih =>
    let k := Nat.log 2 r+1
    have h₀ : 0<binaryGridFactor r k := binaryGridFactor_pos ..
    have h₁ : 2*binaryGridFactor r k^i*binaryGridFactor r k≤w := by
      rw [Nat.mul_assoc,←Nat.pow_succ]
      exact hw
    have h₂ : 2*binaryGridFactor r k^i≤w := Nat.le_trans (Nat.le_mul_of_pos_right _ h₀) h₁
    refine ih (w:=2*binaryGridFactor r k^i) ?_ (by omega) le_rfl (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h₂) hl)
    intro z hz hu
    have ha := h z hz (by omega)
    by_cases he : Q 2 z=i+1
    · have h₃ := Nat.lt_pow_succ_log_self (by decide : 1<2) r
      have h₄ := Nat.mul_le_mul hu (binaryGridFactor_le (k:=k) hi)
      rw [Nat.mul_comm z] at h₄
      exact False.elim (h.grid_break hn hz he (by unfold k;omega : 1≤k)
        (by unfold k;omega) (Nat.le_trans h₄ h₁) hl)
    omega

theorem Prior.binary_grid_record (h : Prior n) (hl : 2*binaryGridBox r<n) :
    ∃ d, 1<d ∧ d≤binaryGridBox r ∧ r<Q 2 d := by
  apply Classical.byContradiction
  intro hh
  have hu : BinaryCap r (binaryGridBox r) := by
    intro d hd ht
    exact Nat.le_of_not_lt fun hs => hh ⟨d,hd,ht,hs⟩
  exact hu.grid_impossible h le_rfl le_rfl hl

end A211384Rounding
#print axioms A211384Rounding.binaryGridBox_ge
#print axioms A211384Rounding.BinaryCap.grid_impossible
#print axioms A211384Rounding.Prior.binary_grid_record
