import A211384SuperTripleOffsetEndpoint

/-!
# Transfer growth on the index pair to the two recovered quotients
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

def left (d p q : ℕ) := Q p (d/p)*Q 2 (d/q)
def right (d p q : ℕ) := Q q (d/q)*Q 2 (d/p)

theorem indices (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) (ho : p<q) :
    0<d/q ∧ d/q<d/p ∧ q≤d/p ∧ d≤(d/p)^2 ∧ p*(2*(d/p))=q*(2*(d/q)) := by
  obtain ⟨hp,hp',hd⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq,hq',_⟩ := Nat.mem_primeFactors.mp hq
  have h₁ := Nat.mul_div_cancel' hp'
  have h₂ := Nat.mul_div_cancel' hq'
  have h₃ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hq') hq.pos
  have h₄ : q∣d/p := (hq.dvd_mul.mp (h₁.symm ▸ hq' : q∣p*(d/p))).resolve_left
    (fun h => ho.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)
  have h₅ := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hp') hp.pos) h₄
  refine ⟨h₃,?_,h₅,?_,by rw [mul_left_comm p,mul_left_comm q,h₁,h₂]⟩
  · have := Nat.mul_lt_mul_of_pos_right ho h₃
    exact Nat.lt_of_mul_lt_mul_left (this.trans_eq (h₂.trans h₁.symm))
  rw [sq]
  exact h₁.symm.trans_le (Nat.mul_le_mul_right _ (ho.le.trans h₅))

theorem balance (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    left d p q*a (2*(d/p))=right d p q*a (2*(d/q)) := by
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have he : Q p (d/p)*a (d/p)=Q q (d/q)*a (d/q) := by rw [mul_Q,mul_Q,h₁,h₂]
  calc
    _ = Q 2 (d/q)*Q 2 (d/p)*(Q p (d/p)*a (d/p)) := by
      rw [left,←mul_Q 2 (d/p)]
      ring
    _ = _ := by
      rw [he,right,←mul_Q 2 (d/q)]
      ring

theorem translate (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) (ho : p<q)
    (h : C*(2*(d/p))^k*a (2*(d/q)) < (t*(2*(d/q)))^k*a (2*(d/p))) :
    C*q^k*left d p q < (t*p)^k*right d p q := by
  obtain ⟨h₁,h₂,_,_,he⟩ := indices hp hq ho
  have h₃ := (Nat.prime_of_mem_primeFactors hp).pos
  have ha (i : ℕ) (hi : 0< i) := hi.trans_le (increasing.id_le i)
  have h₄ : 0<left d p q := by
    apply Nat.mul_pos
    · exact Nat.pos_of_mul_pos_right ((ha _ (Nat.mul_pos h₃ (h₁.trans h₂))).trans_eq
        (mul_Q _ _).symm)
    exact Nat.pos_of_mul_pos_right ((ha _ (by omega : 0<2*(d/q))).trans_eq (mul_Q _ _).symm)
  apply Nat.lt_of_mul_lt_mul_right (a:=(2*(d/q))^k*a (2*(d/q)))
  calc
    _ = C*(q*(2*(d/q)))^k*left d p q*a (2*(d/q)) := by rw [mul_pow];ring
    _ = p^k*left d p q*(C*(2*(d/p))^k*a (2*(d/q))) := by rw [←he,mul_pow];ring
    _ < p^k*left d p q*((t*(2*(d/q)))^k*a (2*(d/p))) :=
      Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = (t*p)^k*(2*(d/q))^k*(left d p q*a (2*(d/p))) := by rw [mul_pow,mul_pow]; ring
    _ = _ := by rw [balance hp hq];ring

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.indices
#print axioms SuperGrowth.Triple.Offset.balance
#print axioms SuperGrowth.Triple.Offset.translate
