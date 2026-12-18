import A211384AP19Verified
import A211384Bit19Dichotomy

/-!
# A prime cofactor with a factor surviving a prescribed earlier term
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
theorem survivor (hd : 3≤d) (hz : 0<z) (hk : 0<k) (hs : k*a z < M d) :
    ∃ q∈d.primeFactors, ∃ r i : ℕ, r.Prime ∧ ¬r^i∣k ∧
      r^i∣missing (a (d/q)) (a z) ∧ (a (d/q)).factorization r = (M d).factorization r := by
  have ha := pos _ hz
  have hm := modulus_pos hd
  have hx : ¬M d∣a z*k :=
    fun e => hs.not_ge (by rw [mul_comm k];exact Nat.le_of_dvd (Nat.mul_pos ha hk) e)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hx
  push Not at hx
  obtain ⟨r,j,hr,hj,hj'⟩ := hx
  obtain ⟨q,hq,hq'⟩ := at_cofactor hd hr
  have h₁ := (hr.pow_dvd_iff_le_factorization hm.ne').mp hj
  have h₂ := (hr.pow_dvd_iff_le_factorization (Nat.mul_pos ha hk).ne').not.mp hj'
  rw [Nat.factorization_mul ha.ne' hk.ne',Finsupp.add_apply] at h₂
  let i := (M d).factorization r - (a z).factorization r
  refine ⟨q,hq,r,i,hr,?_,?_,hq'⟩
  · rw [hr.pow_dvd_iff_le_factorization hk.ne']
    unfold i
    omega
  have hy := pos _ (row_pos hq)
  rw [hr.pow_dvd_iff_le_factorization (missing_pos _ hy).ne',val_missing hy ha,hq']

theorem drop_survivor (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (hu : 0<u) (hk : 0<k) (hz : 4*k*a (u*(d/p))<a (2*d)) :
    ∃ q∈d.primeFactors, p≠q ∧ ∃ r i : ℕ, r.Prime ∧ ¬r^i∣k ∧
      r^i∣missing (a (d/q)) (a (u*(d/p))) ∧ mult 2 (d/q)∣4*missing (M d) (a (d/q)) ∧
      (a (d/q)).factorization r = (M d).factorization r ∧
      (mult 2 (d/q)).factorization r ≤ (4:ℕ).factorization r := by
  have hz' := Nat.mul_pos hu (row_pos hp)
  have h₀ : a (2*d)≤4*M d ∧ a (2*d)∣4*M d := by
    rw [mult_eq,hv]
    rcases (drop_two hd hv hw).2.1 with h|h
    · rw [h];exact ⟨by omega,2,by ring⟩
    rw [h];exact ⟨by omega,dvd_of_eq (by ring)⟩
  have hs := Nat.lt_of_mul_lt_mul_left (show 4*(k*a (u*(d/p))) < 4*M d by rw [←mul_assoc];omega)
  obtain ⟨q,hq,r,i,hr,hi,hi',he⟩ := survivor (by omega) hz' hk hs
  have h₁ := (term_dvd (Nat.mul_dvd_mul_left 2
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)))).trans h₀.2
  have hy := pos _ (row_pos hq)
  have hy' := Nat.mul_pos (by decide : 0<2) (row_pos hq)
  have hm := modulus_pos (by omega : 3≤d)
  have h₂ := (Nat.factorization_le_iff_dvd (pos _ hy').ne'
      (Nat.mul_pos (by decide : 0<4) hm).ne').mpr h₁ r
  rw [mult_eq] at h₁ h₂
  have h₃ := (by decide : 0<2).trans_le (mult_lower (row_pos hq) 2)
  rw [Nat.factorization_mul h₃.ne' hy.ne',Nat.factorization_mul (by decide : (4:ℕ)≠0) hm.ne',
    Finsupp.add_apply,Finsupp.add_apply,he] at h₂
  refine ⟨q,hq,?_,r,i,hr,hi,hi',?_,he,by omega⟩
  · rintro rfl
    exact hi (hi'.trans ((lift_iff hy).mp (dvd_mul_of_dvd_left (term_dvd (dvd_mul_left ..)) _)))
  have h₄ : a (d/q)∣M d := by rw [←basis_eq (by omega : 0<d)];exact dvd_lcm hq
  apply Nat.dvd_of_mul_dvd_mul_right hy
  rw [mul_assoc,missing,Nat.gcd_eq_right h₄,Nat.div_mul_cancel h₄]
  exact h₁

end A211384Bit19
#print axioms A211384Bit19.survivor
#print axioms A211384Bit19.drop_survivor
