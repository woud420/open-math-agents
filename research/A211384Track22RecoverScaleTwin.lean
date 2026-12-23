import A211384Track22RecoverScaleDouble

/-!
# A compulsory reset at the successor of the base of a maximizing twin pair
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.twin_surge (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) :
    2*a z < a (z+1) ∧ a (z+1)=modulus (z+1) ∧ multiplier (z+1)=1 := by
  have hz := h.after_two
  have ht := (h.twin_square hp hq).1
  have hb := h.twin_band hp hq
  have hw : (x+2+1)*z ≤ x*(z+1) := by
    rw [show x+2+1=x+3 by omega,Nat.add_mul,Nat.mul_add,Nat.mul_one];omega
  have he := (prime_odd_step hq (by omega)).2.2.2
  have hh := (Nat.mul_le_mul_right (a z) (show 2 ≤ a (x+2+1)-a (x+2) by omega)).trans_lt
    (h.prime_charge hp (by omega) hw (by omega))
  exact ⟨hh,sudden_reset (by omega) hh⟩

theorem BestTie.twin_middle (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) :
    (a (x+3)-a (x+2))*a z < a (z+1) ∧
    (a (x+3)-a (x+2))*a (x-1) ≤ a (x+2) := by
  have hz := h.after_two
  have ht := (h.twin_square hp hq).1
  have hb := h.twin_band hp hq
  have hw : (x+2+1)*z ≤ x*(z+1) := by
    rw [show x+2+1=x+3 by omega,Nat.add_mul,Nat.mul_add,Nat.mul_one];omega
  exact ⟨h.prime_charge hp (by omega) hw (by omega),
    h.narrow_ratio (by omega) (by omega) (prime_step (prime_iff.mpr hp) (by omega))⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_surge
#print axioms A211384Rounding.LastFall.BestTie.twin_middle
