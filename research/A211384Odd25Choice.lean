import A211384Odd25Transfer

namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

/-- Choosing the least base among witnesses for the first product forces
large gains for every larger prime in the base. -/
structure LeastBase (p q z : ℕ) : Prop extends First p q z where
  least : ∀ {i j k : ℕ}, First i j k → i*j*k=p*q*z → z≤k

theorem leastBase_iff : Decrease n ↔ ∃ p q z, LeastBase p q z ∧ p*q*z<n := by
  classical
  rw [first_iff]
  refine ⟨?_,?_⟩
  · rintro ⟨i,j,k,h,hl⟩
    let D (z : ℕ) := ∃ p q, First p q z ∧ p*q*z=i*j*k
    have ex : ∃ z, D z := ⟨k,i,j,h,rfl⟩
    obtain ⟨p,q,hh,he⟩ := Nat.find_spec ex
    refine ⟨p,q,Nat.find ex,⟨hh,?_⟩,he.trans_lt hl⟩
    intro u v m hf hm
    exact Nat.find_min' ex ⟨u,v,hf,hm.trans he⟩
  · rintro ⟨p,q,z,h,hl⟩
    exact ⟨p,q,z,h.toFirst,hl⟩

theorem LeastBase.swap (h : LeastBase p q z) : LeastBase q p z := by
  refine ⟨h.toFirst.swap,?_⟩
  intro i j k hf he
  rw [mul_comm q p] at he
  exact h.least hf he

theorem LeastBase.gain (h : LeastBase p q (r*t)) (hr : r.Prime) (ht : 0<t)
    (hl : q<r) :
    factorG p q (r*t)*mult r t ≤ (factorG p q (r*t)-1)*mult r (p*t) := by
  have := h.hq.two_le
  refine (h.toFirst.transfer hr ht (by omega)).resolve_left fun hh => ?_
  exact (Nat.mul_lt_mul_of_pos_right hl ht).not_ge (h.least hh (by ring))

theorem LeastBase.gain_both (h : LeastBase p q (r*t)) (hr : r.Prime) (ht : 0<t)
    (hp : p<r) (hq : q<r) :
    factorG p q (r*t)*mult r t ≤
      (factorG p q (r*t)-1)*min (mult r (p*t)) (mult r (q*t)) := by
  have hv := h.swap.gain hr ht hp
  rw [show factorG q p (r*t)=factorG p q (r*t) from Nat.gcd_comm ..] at hv
  rcases le_total (mult r (p*t)) (mult r (q*t)) with hle|hle
  · rw [min_eq_left hle]
    exact h.gain hr ht hq
  rw [min_eq_right hle]
  exact hv

end A211384Track20
#print axioms A211384Track20.leastBase_iff
#print axioms A211384Track20.LeastBase.swap
#print axioms A211384Track20.LeastBase.gain
#print axioms A211384Track20.LeastBase.gain_both
