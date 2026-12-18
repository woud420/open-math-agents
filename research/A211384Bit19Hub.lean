import A211384Bit19Largest

/-!
# A single cofactor removes a prescribed odd prime on every row
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Drop
theorem row_at_top (hd : 3≤d) (_hr : r.Prime) (hk : 0<k) (ht : 0<t)
    (ha : a (k*d)∣t*M d) (hq : q∈d.primeFactors)
    (he : (a (d/q)).factorization r=(M d).factorization r) :
    (mult q (k*(d/q))).factorization r≤t.factorization r := by
  have hm := modulus_pos hd
  have hx := pos _ (row_pos hq)
  have hu := (Nat.prime_of_mem_primeFactors hq).pos.trans_le
    (mult_lower (Nat.mul_pos hk (row_pos hq)) q)
  have hh : mult q (k*(d/q))*a (d/q)∣t*M d :=
    (Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_left (d/q) k))).trans
      (by rw [at_row hq hk];exact ha)
  have hi := (Nat.factorization_le_iff_dvd (Nat.mul_pos hu hx).ne'
    (Nat.mul_pos ht hm).ne').mpr hh r
  rw [Nat.factorization_mul hu.ne' hx.ne',Nat.factorization_mul ht.ne' hm.ne',
    Finsupp.add_apply,Finsupp.add_apply,he] at hi
  omega

theorem common_row (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hr : r.Prime) :
    ∃ q∈d.primeFactors, (a (d/q)).factorization r=(M d).factorization r ∧
      (mult q (d/q)).factorization r≤(2:ℕ).factorization r ∧
      (mult q (2*(d/q))).factorization r≤(4:ℕ).factorization r := by
  obtain ⟨q,hq,he⟩ := at_cofactor (show 3≤d by omega) hr
  have ha : a (1*d)∣2*M d := by
    rw [one_mul]
    rcases (drop_two hd hv hw).2.1 with h|h
    · rw [h];exact dvd_mul_left ..
    rw [h]
  have hb : a (2*d)∣4*M d := by
    rw [mult_eq,hv,show (4:ℕ)=2*2 by decide,mul_assoc]
    exact Nat.mul_dvd_mul_left 2 (by simpa only [one_mul] using ha)
  have h₁ := row_at_top (by omega) hr (by decide : 0<1) (by decide : 0<2) ha hq he
  rw [one_mul] at h₁
  exact ⟨q,hq,he,h₁,row_at_top (by omega) hr (by decide) (by decide) hb hq he⟩

theorem odd_free (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hr : r.Prime) (ho : r≠2) :
    ∃ q∈d.primeFactors, ¬r∣mult q (d/q) ∧ ¬r∣mult q (2*(d/q)) := by
  obtain ⟨q,hq,_,h₁,h₂⟩ := common_row hd hv hw hr
  have h₃ : ¬r∣2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have h₄ : ¬r∣4 := fun h => h₃ (hr.dvd_of_dvd_pow (n:=2) h)
  rw [Nat.factorization_eq_zero_of_not_dvd h₃] at h₁
  rw [Nat.factorization_eq_zero_of_not_dvd h₄] at h₂
  have hh (x : ℕ) (hx : 0<x) (hy : x.factorization r≤0) : ¬r∣x := by
    intro hs
    have := (hr.pow_dvd_iff_le_factorization (k:=1) hx.ne').mp (by simpa)
    omega
  exact ⟨q,hq,hh _ ((Nat.prime_of_mem_primeFactors hq).pos.trans_le (mult_lower (row_pos hq) q)) h₁,
    hh _ ((Nat.prime_of_mem_primeFactors hq).pos.trans_le
      (mult_lower (Nat.mul_pos (by decide : 0<2) (row_pos hq)) q)) h₂⟩

end A211384Bit19
#print axioms A211384Bit19.row_at_top
#print axioms A211384Bit19.common_row
#print axioms A211384Bit19.odd_free
