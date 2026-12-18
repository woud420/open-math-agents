import A211384Track20Peel

/-!
# Accounting for every repeated occurrence of the omitted prime
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Drop
variable {e : ℕ}

/-- If d=q^(e+1)m, this product visits m,qm,...,q^e m. -/
def layers (q m e : ℕ) := ∏ i ∈ Finset.range (e+1), weight (q^i*m)

theorem inside (hq : q.Prime) (hm : 0< m) (hs : ¬q∣m)
    (hy : ∀ p∈(q^e*m).primeFactors, p≠q → a (q^e*m/p)∣y) :
    a (q^e*m) ∣ layers q m e * y := by
  induction e with
  | zero =>
    simp only [pow_zero,one_mul] at hy ⊢
    have h : M m ∣ y := from_cofactors hm fun p hp =>
      hy p hp (by rintro rfl;exact hs (Nat.dvd_of_mem_primeFactors hp))
    have hh := Nat.mul_dvd_mul_left (weight m) h
    rw [weight,Nat.div_mul_cancel (A211384Jump.modulus_all hm)] at hh
    simpa [layers,weight] using hh
  | succ e ih =>
    have hx := Nat.mul_pos (pow_pos hq.pos e) hm
    have ht : q^(e+1)*m=q*(q^e*m) := by rw [pow_succ',mul_assoc]
    have h : M (q^(e+1)*m) ∣ layers q m e*y := by
      apply from_cofactors (Nat.mul_pos (pow_pos hq.pos _) hm)
      intro p hp
      by_cases hne : p=q
      · subst p
        rw [ht,Nat.mul_div_cancel_left _ hq.pos]
        apply ih
        intro t ht' hn
        have hd := Nat.dvd_of_mem_primeFactors ht'
        have hh : t∈(q^(e+1)*m).primeFactors := by
          rw [ht]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ht',
            hd.trans (dvd_mul_left ..),(Nat.mul_pos hq.pos hx).ne'⟩
        apply dvd_trans _ (hy t hh hn)
        rw [ht,Nat.mul_div_assoc _ hd]
        exact term_dvd (dvd_mul_left ..)
      exact (hy p hp hne).trans (dvd_mul_left ..)
    have hh := Nat.mul_dvd_mul_left (weight (q^(e+1)*m)) h
    have hl : weight (q^(e+1)*m)*M (q^(e+1)*m)=a (q^(e+1)*m) :=
      Nat.div_mul_cancel (A211384Jump.modulus_all (Nat.mul_pos (pow_pos hq.pos _) hm))
    rw [hl,←mul_assoc,mul_comm (weight _)] at hh
    unfold layers at hh ⊢
    rw [Finset.prod_range_succ]
    exact hh

theorem stack (hd : 0<d) (hq : q.Prime) (hs : ¬q∣m) (he : d=q^(e+1)*m)
    (hn : (d.primeFactors.erase q).Nonempty) (hv : a (2*d) ∣ C*M d)
    (hu : ∀ p∈d.primeFactors, p≠q →
      k∣mult p (d/p) ∨ k∣mult p (2*(d/p))) :
    k∣C*layers q m e := by
  let Y := basis d (d.primeFactors.erase q)
  have hq' : d=q*(q^e*m) := by rw [he,pow_succ',mul_assoc]
  have hm : 0< m := Nat.pos_of_mul_pos_left (hd.trans_eq he)
  have h : M d ∣ layers q m e*Y := by
    apply from_cofactors hd
    intro p hp
    by_cases hne : p=q
    · subst p
      rw [hq',Nat.mul_div_cancel_left _ hq.pos]
      apply inside hq hm hs
      intro t ht hn'
      have hd' := Nat.dvd_of_mem_primeFactors ht
      have hh : t∈d.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors ht,hd'.trans (by rw [hq'];exact dvd_mul_left ..),hd.ne'⟩
      apply dvd_trans _ (Finset.dvd_lcm (f:=fun i => a (d/i)) (Finset.mem_erase.mpr ⟨hn',hh⟩))
      rw [hq',Nat.mul_div_assoc _ hd']
      exact term_dvd (dvd_mul_left ..)
    exact (Finset.dvd_lcm (f:=fun t => a (d/t)) (Finset.mem_erase.mpr ⟨hne,hp⟩)).trans
      (dvd_mul_left ..)
  have hy := (outside hn hv hu).trans (Nat.mul_dvd_mul_left C h)
  rw [←mul_assoc] at hy
  exact Nat.dvd_of_mul_dvd_mul_right (basis_pos (Finset.erase_subset ..)) hy

end A211384Track20
#print axioms A211384Track20.inside
#print axioms A211384Track20.stack
