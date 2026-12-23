import A211384Track22ActualRecoverDivisor

/-!
# A short necessary inequality at every projected low value
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def repaid (n p z x w : ℕ) : Prop :=
  Q p z + accumulated (fallSize p) x w ≤ Q p x + accumulated (riseCap n p) x w

theorem repayment (h : Peak p q z) (hx : 2 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x < Q p z) (he : ¬Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧ z ∣ x+w ∧ Q p z ≤ Q p (x+w) ∧
      repaid (p*q*z) p z x w := by
  have hp := h.pair.left.large
  have hz := h.base
  obtain ⟨u,hu,ho,hu',hv⟩ := odd_above (show 0 < z by omega) (show 0 < x by omega)
  have ht := h.before.scale h.pair.left hz hu (.inr ho)
    (by rw [Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hh : x < u*z := lt_of_le_of_ne hu' (fun e => by rw [e] at hl;omega)
  refine ⟨u*z-x,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le hh.le]
  refine ⟨Nat.dvd_mul_left ..,ht,?_⟩
  have ht' := interval_balance hp hx he (u*z-x)
  rw [Nat.add_sub_of_le hh.le] at ht'
  unfold repaid
  omega

theorem projected_descent (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ z) (hq : 2*z ≤ q) (hd : x ∣ z) (ht : x < z)
    (hf : ∀ w, 0 < w → w < 2*z → z ∣ q*x+w → ¬repaid (p*q*z) p z (q*x) w) :
    Earlier (p*q*z) := by
  have hz := h.base
  have hp := h.pair.right.large
  have hx := Nat.pos_of_dvd_of_pos hd (by omega)
  have hv := lt_index hp hx
  have hj := Nat.mul_le_mul_left q (show x+1 ≤ z by omega)
  rw [Nat.mul_add,Nat.mul_one] at hj
  by_contra he
  obtain ⟨w,hl,hu,hd',_,hr⟩ := repayment h (by omega : 2 ≤ q*x) (by omega)
    (wide_divisor h hw ho (by omega) hd) he
  exact hf w hl hu hd' hr

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.repayment
#print axioms A211384Rounding.LastFall.projected_descent
