import A211384Track20ChainLoss

/-!
# Descent for powers from one common divisor and an earlier product comparison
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
variable {j e L g b : ℕ}

theorem chain_test (hd : 26≤d) (hc : ¬d.Prime) (hs : d^(m+2)≤n)
    (hg : g=a d-a (d-1)) (hl : g≤L)
    (hh : (a (d-1)).gcd (a (d^(m+1)))≤L)
    (he : g^(m+2)*a n≤a d^(m+2))
    (hw : 2≤g → L^m<g^(m+1)) :
    Bad d ∧ Earlier n := by
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : d<n := by
    apply lt_of_lt_of_le _ hs
    simpa using Nat.pow_lt_pow_right (by omega : 1<d) (by omega : 1< m+2)
  have h₂ := (twice_loss (by omega : 2≤d) hg hl hh).trans
    (Nat.mul_le_mul_left _ (increasing.monotone hs))
  have h₃ := Nat.le_of_mul_le_mul_right (he.trans h₂) (pos _ (by omega : 0<n))
  have h₄ : g=1 := by
    by_contra h
    have h₅ := Nat.mul_lt_mul_of_pos_left (hw (by omega)) (by omega : 0<g)
    rw [←pow_succ'] at h₅
    exact h₅.not_ge h₃
  have h₅ : Bad d := ⟨by omega,hc,by omega,by omega,by omega⟩
  exact ⟨h₅,d,h₁,h₅⟩

theorem chain_mod (hu : Bad n) (hd : 2≤d)
    (hg : g=a d-a (d-1)) (ha : a n=a d*H)
    (hb : b∣a (n-1)) (hy : b∣a (d-1))
    (ht : g^(m+2)*H<a d^(m+1)+b) :
    g^(m+2)*a n≤a d^(m+2) := by
  have h₀ := increasing (by omega : d-1<d)
  have h₁ : g ≡ a d [MOD b] := (Nat.modEq_iff_dvd' (by omega)).mpr
    (by rwa [show a d-g=a (d-1) by omega])
  have h₂ := (hb.modEq_zero_nat.add_right 1).mul_left (a d^(m+1))
  rw [←hu.2.2.2.2,ha,zero_add,mul_one,←mul_assoc,←pow_succ] at h₂
  have h₃ := ((h₁.pow (m+2)).mul_right H).trans h₂
  have h₄ : g^(m+2)*H≤a d^(m+1) := by
    by_contra! h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₃.symm)
    omega
  rw [ha,mul_comm (a d) H,←mul_assoc,pow_succ (a d) (m+1)]
  exact Nat.mul_le_mul_right _ h₄

end A211384Track20
#print axioms A211384Track20.chain_test
#print axioms A211384Track20.chain_mod
