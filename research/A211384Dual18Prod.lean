import A211384Dual18Big

/-!
# Simultaneous restrictions on three prime deletions

For three prime deletions the product of their quotients divides
twice the product of the pair gains. For each single deletion only
the gains of its two incident pairs are needed.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

theorem ratio_two (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    gain (d/p) (d/q) * ratio d {p,q} = mult 2 (d/p) * mult 2 (d/q) := by
  have h := cross_balance (Finset.singleton_subset_iff.mpr hp)
    (Finset.singleton_subset_iff.mpr hq)
  rw [ratio_one,ratio_one] at h
  simpa [cross,basis,scaled,gain] using h

theorem Family.three (h : Family d t {p,q,r}) :
    mult 2 (d/p) ∣ t * gain (d/p) (d/q) * gain (d/p) (d/r) ∧
    mult 2 (d/p) * mult 2 (d/q) * mult 2 (d/r) ∣
      t * gain (d/p) (d/q) * gain (d/p) (d/r) * gain (d/q) (d/r) := by
  have hc := h.cut_dvd (Finset.singleton_nonempty p)
    (Finset.insert_nonempty q {r}) (by ext i; simp;tauto)
  rw [ratio_one] at hc
  have hp : pairs d {p} {q,r} ∣ gain (d/p) (d/q) * gain (d/p) (d/r) := by
    unfold pairs
    simp [Finset.lcm_insert]
  have hh := hc.trans (Nat.mul_dvd_mul_left _ hp)
  rw [←mul_assoc t] at hh
  refine ⟨(dvd_mul_right ..).trans hh,?_⟩
  have hx := Nat.mul_dvd_mul_right hh (gain (d/q) (d/r))
  rw [mul_assoc (mult 2 (d/p)),mul_comm (ratio _ _),
    ratio_two (h.sub (by simp : q∈_)) (h.sub (by simp : r∈_)),←mul_assoc] at hx
  exact hx

theorem upper_triple (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r))∣ t*M (p*q*r)) :
    mult 2 (q*r) ∣ t * gain (q*r) (p*r) * gain (q*r) (p*q) ∧
    mult 2 (q*r) * mult 2 (p*r) * mult 2 (p*q) ∣
      t * gain (q*r) (p*r) * gain (q*r) (p*q) * gain (p*r) (p*q) := by
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have h := full (by omega : 1<p*q*r) ha
  rw [Nat.primeFactors_mul (Nat.mul_pos hp.pos hq.pos).ne' hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors]
    at h
  have hh : Family (p*q*r) t {p,q,r} := by simpa using h
  have h₁ : p*q*r/p=q*r := by rw [mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have h₂ : p*q*r/q=p*r := by rw [mul_right_comm,Nat.mul_div_cancel _ hq.pos]
  have h₃ : p*q*r/r=p*q := Nat.mul_div_cancel _ hr.pos
  simpa only [h₁,h₂,h₃] using hh.three

end A211384Dual18
#print axioms A211384Dual18.upper_triple
