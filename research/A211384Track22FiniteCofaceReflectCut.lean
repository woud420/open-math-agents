import A211384Track22FiniteCofaceReflectDebt
import A211384Track22FiniteGreedyOriginPool
import A211384Track22CofaceReflectPowers

/-!
# Excluding every divisor of a prescribed list from the multiplier witnesses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReflectOutside (q z r b : Nat) (l : Finset Nat) :=
  ∃ i, 0< i ∧ i∣z/r ∧ (∀ j∈l,¬i∣j) ∧ ¬originPiece q (a z) i∣b

theorem reflect_cut {l : Finset Nat} (hq : IsPrime q) (hx : 0<x) (hd : x∣z)
    (hn : x<2^n) (hb : 0<b) (hl : ∀ j∈l,0<j ∧ q*j<z)
    (hh : b^n*a (z-1)^l.card<cofaceFree q z x) :
    ∃ i, 0< i ∧ i∣x ∧ (∀ j∈l,¬i∣j) ∧ ¬originPiece q (a z) i∣b := by
  let c := ∏ j∈l,a (q*j)
  have hp := Nat.zero_lt_of_lt hq.large
  have hc : 0<c := Finset.prod_pos fun j hj=>positive (Nat.mul_pos hp (hl j hj).1)
  have hu : c≤a (z-1)^l.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' fun j hj=>term_mono (by have := (hl j hj).2;omega)
  have hv : ¬a (q*x)∣b^n*(c*a z) := by
    intro he
    rw [←Nat.mul_assoc] at he
    have hf := (residual_spec (positive (Nat.mul_pos hp hx))).mpr he
    exact Nat.not_le_of_lt hh (le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb) hc) hf)
      (Nat.mul_le_mul_left _ hu))
  by_contra! he
  apply hv
  apply origin_chain_pay hq hx hn (Nat.dvd_mul_left_of_dvd (divides hd) c)
  intro i hi hi'
  by_cases ht : ∀ j∈l,¬i∣j
  · exact Nat.dvd_trans (origin_piece_drop hp hi (Nat.dvd_mul_left (a z) c)) (he i hi hi' ht)
  push Not at ht
  obtain ⟨j,hj,hd'⟩ := ht
  have hw : a (q*i)∣c := Nat.dvd_trans (divides (Nat.mul_dvd_mul_left q hd'))
    (Finset.dvd_prod_of_mem (fun j=>a (q*j)) hj)
  exact origin_piece_zero hp hi (Nat.dvd_mul_right_of_dvd hw (a z)) b

end A211384Rounding
#print axioms A211384Rounding.reflect_cut
