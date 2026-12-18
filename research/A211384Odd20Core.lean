import A211384Bit19Preserve
import A211384Dual18Triple

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

/-- The same row retains all powers of a fixed odd prime appearing
anywhere among the terms at doubled divisors. -/
theorem survivor (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hr : r.Prime) (ho : r≠2) :
    ∃ q∈d.primeFactors, ¬r∣mult 2 (d/q) ∧
      ∀ u, u∣d → ∀ i : ℕ, r^i∣a (2*u) → r^i∣a (d/q) := by
  obtain ⟨q,hq,h₁,h₂⟩ := odd_free hd hv hw hr ho
  have h₃ : ¬r∣2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  refine ⟨q,hq,?_,?_⟩
  · intro hh
    have ht := dvd_mul_of_dvd_right hh (mult q (2*(d/q)))
    rw [twice_relation hq hv] at ht
    exact (hr.dvd_mul.mp ht).elim h₃ h₁
  intro u hu i hi
  have ht := hi.trans (term_dvd (Nat.mul_dvd_mul_left 2 hu))
  rw [mult_eq 2 d,hv,←Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq),mult_eq q] at ht
  exact ((hr.coprime_iff_not_dvd.mpr h₁).pow_left i).dvd_of_dvd_mul_left
    (((hr.coprime_iff_not_dvd.mpr h₃).pow_left i).dvd_of_dvd_mul_left ht)

/-- An absorbed multiplier large enough to keep a preceding quotient
from being larger than the current one. -/
theorem no_fall (hx : 3≤x) (hk : k∣weight x) (hl : mult 2 x<k) :
    mult 2 (x-1)≤ mult 2 x := by
  apply Nat.le_of_lt_succ
  apply prior_cap hx hk (by omega) rfl
  rw [Nat.succ_mul,Nat.mul_sub,mul_one]
  omega

theorem deletion (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r) (ht : t∈(p*q*r).primeFactors) :
    ∃ x y, x.Prime ∧ y.Prime ∧ 3≤x ∧ 3≤y ∧ (p*q*r)/t=x*y := by
  rw [Nat.primeFactors_mul (Nat.mul_pos hp.pos hq.pos).ne' hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors] at ht
  simp only [Finset.mem_union,Finset.mem_singleton] at ht
  rcases ht with (rfl|rfl)|rfl
  · exact ⟨q,r,hq,hr,hq',hr',by rw [mul_assoc,Nat.mul_div_cancel_left _ hp.pos]⟩
  · exact ⟨p,r,hp,hr,hp',hr',by rw [mul_right_comm,Nat.mul_div_cancel _ hq.pos]⟩
  exact ⟨p,q,hp,hq,hp',hq',Nat.mul_div_cancel _ hr.pos⟩

theorem triple_survivor (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r)
    (hv : mult 2 (p*q*r)=2) (hw : 2< mult 2 (p*q*r-1)) :
    ∃ t∈(p*q*r).primeFactors, let x := p*q*r/t
      ¬3∣mult 2 x ∧ 3∣weight x ∧
      ∀ u, u∣p*q*r → ∀ i : ℕ, 3^i∣a (2*u) →
        3^i∣weight x ∧ (mult 2 (x-1)≤ mult 2 x ∨ 3^i≤ mult 2 x) := by
  have hd := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
  obtain ⟨t,ht,hx,hh⟩ := survivor (by omega) hv hw Nat.prime_three (by decide)
  refine ⟨t,ht,hx,?_⟩
  obtain ⟨y,z,hy,hz,hy',hz',he⟩ := deletion hp hq hr hp' hq' hr' ht
  rw [he] at hh ⊢
  have hl := Nat.mul_le_mul hy' hz'
  have hm (u) (hu : u∣p*q*r) (i : ℕ) (hi : 3^i∣a (2*u)) :=
    three_weight hy hz hy' hz' (hh u hu i hi)
  refine ⟨hm 1 (one_dvd _) 1 (by decide),?_⟩
  intro u hu i hi
  exact ⟨hm u hu i hi,or_iff_not_imp_right.mpr fun h =>
    no_fall (by omega) (hm u hu i hi) (by omega)⟩

end A211384Odd20
#print axioms A211384Odd20.survivor

#print axioms A211384Odd20.triple_survivor
