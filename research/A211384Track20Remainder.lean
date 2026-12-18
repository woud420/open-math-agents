import A211384Track20Half

/-!
# The jump at a prime square immediately before a unit step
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
variable {j e : ℕ}

theorem residue_power (hr : r.Prime) (he : 0<e) (hk : k%2=1) (he' : 2∣e)
    (h₀ : r^e-1∣t) (h₁ : t<r^k) (h₂ : r^k-t≤r^e) :
    r^k=t+r^(k%e) := by
  let j := k%e
  have hj := Nat.mod_lt k he
  have hj₀ : j%2=1 := (Nat.mod_mod_of_dvd k he').trans hk
  have h₃ : r^j<r^e := Nat.pow_lt_pow_right hr.one_lt hj
  have h₄ : 2≤r^j := hr.two_le.trans (by
    simpa using Nat.pow_le_pow_right hr.pos (show 1≤j by omega))
  have h₅ : r^j≤r^k := Nat.pow_le_pow_right hr.pos (Nat.mod_le ..)
  have hm : r^e-1 ∣ r^k-r^j := by
    have h := Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_right e (k/e))
    have hpow : r^k = r^(e*(k/e))*r^j := by rw [←pow_add,Nat.div_add_mod]
    rw [hpow]
    simpa [Nat.sub_mul] using dvd_mul_of_dvd_left h (r^j)
  have hn : r^k-t ≡ r^j [MOD r^e-1] := by
    have h := (Nat.modEq_iff_dvd' (show r^k-t ≤ r^k by omega)).mpr
      (by rwa [show r^k-(r^k-t)=t by omega] : r^e-1 ∣ r^k-(r^k-t))
    exact h.trans ((Nat.modEq_iff_dvd' h₅).mpr hm).symm
  have h₆ : r^k-t=r^j := by
    rcases le_total (r^k-t) (r^j) with h|h
    · by_contra hh
      have := Nat.le_of_dvd (by omega : 0<r^j-(r^k-t)) ((Nat.modEq_iff_dvd' h).mp hn)
      omega
    by_contra hh
    have := Nat.le_of_dvd (by omega : 0<r^k-t-r^j) ((Nat.modEq_iff_dvd' h).mp hn.symm)
    omega
  change r^k=t+r^j
  omega

theorem square_modulus (hp : p.Prime) : M (p^2)=a p := by
  have hp₀ := hp.two_le
  have hp₁ : 0<p^2 := Nat.pow_pos hp.pos
  apply Nat.dvd_antisymm
  · apply A211384Drop.from_cofactors hp₁
    intro t ht
    obtain ⟨ht',hd,_⟩ := Nat.mem_primeFactors.mp ht
    have := (Nat.prime_dvd_prime_iff_eq ht' hp).mp (ht'.dvd_of_dvd_pow hd)
    subst t
    rw [sq,Nat.mul_div_cancel_left _ hp.pos]
  exact Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨dvd_pow_self _ (by decide : 2≠0),by nlinarith⟩)

end A211384Track20
#print axioms A211384Track20.residue_power
#print axioms A211384Track20.square_modulus
