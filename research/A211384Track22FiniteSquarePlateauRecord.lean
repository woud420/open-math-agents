import A211384Track22FiniteSquarePlateauBreak

/-!
# A single exponential cutoff for a new tripling record

At r let k=⌊log₃r⌋+1. The gain from one record to the next costs
at most the same factor gridFactor r k at all lower levels.
-/
namespace A211384Rounding

variable {i k z r w n b d : ℕ}

def gridBox (r : ℕ) := 2*gridFactor r (Nat.log 3 r + 1)^r

theorem gridFactor_pos (r k : ℕ) : 0<gridFactor r k := by
  unfold gridFactor
  positivity

theorem gridBox_ge (r : ℕ) : 2≤gridBox r :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (gridFactor_pos _ _))

private theorem gridFactor_le (hi : i≤r) : gridFactor i k≤gridFactor r k := by
  have hh : 4*(i*i+1)+1≤4*(r*r+1)+1 := by have := Nat.mul_le_mul hi hi;omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
    (Nat.mul_le_mul_left _ hh)

theorem TripleCap.grid_impossible (h : TripleCap i w) (hn : Prior n)
    (hi : i≤r) (hw : 2*gridFactor r (Nat.log 3 r+1)^i≤w)
    (hl : w<n) : False := by
  induction i generalizing w with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at hw
    exact Nat.not_le_of_lt (q_pos (by decide : 0<3) (by decide : 0<2)) (h _ (by decide) hw)
  | succ i ih =>
    let k := Nat.log 3 r+1
    have h₀ : 0<gridFactor r k := gridFactor_pos ..
    have h₁ : 2*gridFactor r k^i*gridFactor r k≤w := by
      rw [Nat.mul_assoc,←Nat.pow_succ]
      exact hw
    have h₂ : 2*gridFactor r k^i≤w := Nat.le_trans (Nat.le_mul_of_pos_right _ h₀) h₁
    refine ih (w:=2*gridFactor r k^i) ?_ (by omega) le_rfl (Nat.lt_of_le_of_lt h₂ hl)
    intro z hz hu
    have ha := h z hz (by omega)
    by_cases he : Q 3 z=i+1
    · have h₃ := Nat.lt_pow_succ_log_self (by decide : 1<3) r
      have h₄ := Nat.mul_le_mul hu (gridFactor_le (k:=k) hi)
      rw [Nat.mul_comm z] at h₄
      exact False.elim (h.grid_break hn hz he (by unfold k;omega : 1≤k)
        (by unfold k;omega) (Nat.le_trans h₄ h₁) hl)
    omega

theorem Prior.grid_record (h : Prior n) (hl : gridBox r<n) :
    ∃ d, 1<d ∧ d≤gridBox r ∧ r<Q 3 d := by
  apply Classical.byContradiction
  intro hh
  have hu : TripleCap r (gridBox r) := by
    intro d hd ht
    exact Nat.le_of_not_lt fun hs => hh ⟨d,hd,ht,hs⟩
  exact hu.grid_impossible h le_rfl le_rfl hl

end A211384Rounding
#print axioms A211384Rounding.gridBox_ge
#print axioms A211384Rounding.TripleCap.grid_impossible
#print axioms A211384Rounding.Prior.grid_record
