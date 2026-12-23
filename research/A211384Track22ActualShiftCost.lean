import A211384Track22ActualSixMove
import A211384Track22FiniteOrbitInsetProducts

/-!
# Transferring the cost of any final crossing to a multiple of the base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem shifted_cost (hp : 0 < p) (hi : 3 ≤ i)
    (hu : c ≤ Q p (i-1)) (hd : Q p i < c)
    (ht : p*x ≤ i) (hs : c ≤ Q p x) :
    a x < a i-a (i-1) ∧ a x < modulus i := by
  have hc := crossing_step hp hi hu hd
  have hh := (Nat.mul_le_mul_right (a x) hs)
  rw [quot] at hh
  have ha := (hh.trans (term_mono ht)).trans_lt
    ((Nat.lt_add_of_pos_right (positive hp)).trans_le hc)
  have := Nat.lt_of_mul_lt_mul_left ha
  have := step_le hi
  exact ⟨by omega,by omega⟩

theorem Exit.shift_cost (h : Exit p (q*z) c i) (hp : IsPrime p) (hz : 1 < z)
    (hb : Prior (p*q*z)) (hc : c ≤ Q p z) (hi : 3 ≤ i)
    (hu : 0 < u) (ho : p≠2 ∨ ¬2 ∣ u) (ht : p*(u*z) ≤ i) :
    a (u*z) < a i-a (i-1) ∧ a (u*z) < modulus i := by
  have hl := hp.large
  have hh := h.upto
  have hx := Nat.mul_pos hu (show 0 < z by omega)
  have hv := lt_index hl hx
  apply shifted_cost (by omega) hi h.high (h.low i le_rfl hh) ht
  apply hc.trans
  apply hb.scale hp hz hu ho
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem Exit.shift_double (h : Exit p (q*z) c i) (hp : IsPrime p) (hz : 1 < z)
    (hb : Prior (p*q*z)) (hc : c ≤ Q p z) (hi : 3 ≤ i)
    (hu : 0 < u) (ho : p≠2 ∨ ¬2 ∣ u) (ht : 2*(p*(u*z)) ≤ i) :
    Q 2 (p*(u*z))*a (u*z) < a i-a (i-1) := by
  have hl := hp.large
  have hh := h.upto
  have hx := Nat.mul_pos hu (show 0 < z by omega)
  have hv := lt_index hl hx
  have hs := hc.trans (hb.scale hp hz hu ho (by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  have hg := Nat.mul_le_mul_right (a (u*z)) hs
  rw [quot] at hg
  have hh' := Nat.mul_le_mul_left (Q 2 (p*(u*z))) hg
  rw [quot,Nat.mul_left_comm] at hh'
  have hi' := crossing_step (by omega : 0 < p) hi h.high (h.low i le_rfl hh)
  exact Nat.lt_of_mul_lt_mul_left ((hh'.trans (term_mono ht)).trans_lt
    ((Nat.lt_add_of_pos_right (positive (by omega : 0 < p))).trans_le hi'))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shifted_cost
#print axioms A211384Rounding.LastFall.Exit.shift_cost
#print axioms A211384Rounding.LastFall.Exit.shift_double
