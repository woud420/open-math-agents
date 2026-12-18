import A211384Track21GcdTop
import A211384Direct20Split

/-!
# Rigidity at a small cofactor of a maximal base

If both interiors are narrow but descent fails, the small-side
modulus must reach the final quotient. Every comparison is then
an equality, including the factor of two in the loss.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem TopBase.small_exact (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x) (hz : 26≤r*x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r)
    (hb : 2*upperG p q (r*x) ≤ factorG p q (r*x))
    (hp : narrow p (r*x)) (hq : narrow q (r*x))
    (hn : ¬Bad (r*x)) :
    2*upperG p q (r*x)=factorG p q (r*x) ∧
      pitch p (r*x)=mult p x ∧ mult p x=mult p (q*x) ∧
      mult p (q*x)=mult p (q*(r*x)) ∧ mult p (r*x)=2*mult p x ∧
      mult r (p*x)=2*mult r x := by
  have hc := Nat.not_prime_of_dvd_of_ne (dvd_mul_right r x) hr.ne_one
    (by simpa using (Nat.mul_lt_mul_of_pos_left hx hr.pos).ne)
  obtain ⟨ha,_,hm⟩ := h.small_pitch hr hrq ho hx hs
  obtain ⟨hd,he⟩ := h.small_cofactor hr hrq ho hx
  have h₁ := h.toFirst.double_side hz hc hn hb hp hq hm
  have h₂ : mult p (r*x)=2*pitch p (r*x) := by
    apply Nat.eq_of_mul_eq_mul_right (pos (r*x) (by omega))
    rw [mul_assoc 2,pitch_eq h.hp.one_lt (by omega),←mult_eq,h₁]
  have h₃ := h.toFirst.swap.transfer_upper
  rw [upperG,Nat.gcd_comm,←upperG,factorG,Nat.gcd_comm,←factorG,h₂,
    ←mul_assoc,mul_comm _ 2] at h₃
  have h₄ := Nat.mul_le_mul_left (2*upperG p q (r*x)) (ha.trans (hd.trans he))
  have h₅ : 2*upperG p q (r*x)=factorG p q (r*x) := by
    refine le_antisymm hb ?_
    rw [h₃] at h₄
    exact Nat.le_of_mul_le_mul_right h₄ (h.hp.pos.trans_le (mult_lower
      (Nat.mul_pos h.hq.pos (by omega)) _))
  rw [h₅] at h₃
  have h₆ := Nat.eq_of_mul_eq_mul_left (pair_gcd_pos h.hp.pos h.hq.pos (by omega)) h₃
  have h₇ : pitch p (r*x)=mult p x := by omega
  rw [h₇] at h₂
  refine ⟨h₅,h₇,by omega,by omega,h₂,?_⟩
  have hh := A211384Direct20.factor_identity p r (show 0<x by omega)
  rw [h₂,show mult r x*(2*mult p x)=mult p x*(2*mult r x) by ring] at hh
  exact Nat.eq_of_mul_eq_mul_left (h.hp.pos.trans_le (mult_lower (by omega) _)) hh

end A211384Track20
#print axioms A211384Track20.TopBase.small_exact
