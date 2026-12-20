import A211384Track22FiniteTieMassUniversal

/-!
# The cost of a greedy interval is controlled by one modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_mass_largest (hy : 2≤y) (hh : y≤x) :
    ∃ d, y≤d ∧ d≤x ∧ a x≤a y+x*modulus d := by
  induction hh with
  | refl => exact ⟨y,le_rfl,le_rfl,by omega⟩
  | @step x hl ih =>
    obtain ⟨d,hd,ht,he⟩ := ih
    have hv := step_le (by omega : 3≤x+1)
    rw [Nat.add_sub_cancel] at hv
    rw [Nat.succ_eq_add_one]
    rcases le_total (modulus (x+1)) (modulus d) with hk|hk
    · exact ⟨d,hd,by omega,by rw [Nat.succ_mul];omega⟩
    exact ⟨x+1,by omega,le_rfl,by rw [Nat.succ_mul];have := Nat.mul_le_mul_left x hk;omega⟩

theorem tie_mass_interval (hy : 2≤y) (hh : y≤x) :
    ∃ d, y≤d ∧ d≤x ∧ tieBits x≤tieBits y+tieSum d+(x.log2+1) := by
  obtain ⟨d,hd,ht,he⟩ := tie_mass_largest hy hh
  refine ⟨d,hd,ht,?_⟩
  let u := tieBits y+tieSum d
  have hm : a y<2^u := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right
    (by decide) (Nat.le_add_right (tieBits y) _))
  have hv : modulus d≤2^u := Nat.le_trans (tie_mass_modulus (by omega))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have h₁ : a x<2^(u+(x.log2+1)) := by
    rw [Nat.pow_add,Nat.mul_comm]
    have h₂ := Nat.mul_le_mul_right (2^u) (Nat.lt_log2_self (n:=x))
    rw [Nat.succ_mul] at h₂
    have := Nat.mul_le_mul_left x hv
    omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.log2_self_le (positive (by omega : 0<x)).ne') h₁)

end A211384Rounding
#print axioms A211384Rounding.tie_mass_largest
#print axioms A211384Rounding.tie_mass_interval
