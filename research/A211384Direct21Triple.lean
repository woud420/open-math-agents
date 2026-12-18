import A211384Direct21Det
import A211384GreedyTriple

/-!
# A forced comparison at 3p=2q+1

At primes p and q with neighbouring products, suppose the earlier
tripling quotient at p−1 is at most a(p−1). If the doubling quotient
at q is unchanged, the tripling quotient must be unchanged too.
This gives an exact earlier strict decrease or equality at scale 2
with multiplier 3. A prime at 2q−1 allows the doubling equality to
be tested using only one residue and one size bound.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple
variable {j : ℕ}

theorem triple (hu : Bad (3*p)) (hp : p.Prime) (hq : q.Prime)
    (hj : 2≤j) (h₁ : 2*j=p-1) (h₂ : 3*j=q-1) (he : 3*p=2*q+1)
    (hb : mult 3 (p-1)≤a (p-1)) (ht : mult 2 (q-1)=mult 2 q) :
    mult 3 (p-1)=mult 3 p ∧ mult 3 p=mult 2 q+1 ∧
    mult 2 (3*j)*Nat.gcd (mult 2 j) (a (3*p))∣mult 2 j ∧
    (mult 2 (3*j)< mult 2 j ∨
      (mult 2 (3*j)=mult 2 j ∧ mult 3 (2*j)=mult 3 j ∧
       mult 3 j=mult 2 j+1)) := by
  have h₀ : a (2*q)+1=a (3*p) := by
    simpa only [show 3*p-1=2*q by omega] using hu.2.2.2.2.symm
  have h₃ : mult 2 q< mult 3 (p-1) := by
    have h₄ := increasing (show p-1<q-1 by omega)
    have h₅ := Nat.mul_lt_mul_of_pos_left h₄
      ((by decide : 0<2).trans_le (mult_lower (by omega : 0<q-1) _))
    rw [←mult_eq,show 2*(q-1)=3*(p-1) by omega,mult_eq 3 (p-1),ht] at h₅
    exact Nat.lt_of_mul_lt_mul_right h₅
  have h₄ := OMA.A211384.prime_increment p (by omega) hp
  have h₅ := OMA.A211384.prime_increment q (by omega) hq
  have h₆ : mult 2 q*a (q-1)=mult 3 (p-1)*a (p-1) := by
    rw [←ht,←mult_eq,←mult_eq,show 2*(q-1)=3*(p-1) by omega]
  have h₇ := h₀
  rw [mult_eq 2 q,mult_eq 3 p,h₄,h₅,mul_add,mul_add,mul_one,mul_one,h₆] at h₇
  have h₈ : mult 3 (p-1)=mult 3 p := by
    apply le_antisymm
    · by_contra! hh
      have := Nat.mul_le_mul_right (a (p-1)) hh
      rw [Nat.succ_mul] at this
      omega
    by_contra! hh
    have := Nat.mul_le_mul_right (a (p-1)) hh
    rw [Nat.succ_mul] at this
    omega
  rw [h₈] at h₇
  have h₉ : mult 3 p=mult 2 q+1 := by omega
  have h₁₀ : Endpoints 3 p 2 j q :=
    ⟨hj,by decide,by decide,by rw [h₁,h₄],by rw [h₁,h₈],by omega,.inl h₀⟩
  have h₁₁ : mult 2 (3*j)=mult 2 q := by rw [h₂,ht]
  have h₁₂ := (h₁₀.constant h₁₁).1
  have h₁₃ := Nat.le_of_dvd ((by decide : 0<2).trans_le
    (mult_lower (by omega : 0 < j) _)) h₁₂
  refine ⟨h₈,h₉,h₁₀.lost_factor h₁₁ dvd_rfl,?_⟩
  rcases h₁₃.lt_or_eq with hh|hh
  · exact .inl hh
  have h₁₄ := A211384Direct20.factor_identity 3 2 (by omega : 0 < j)
  rw [hh,mul_comm (mult 3 j)] at h₁₄
  have h₁₅ := Nat.eq_of_mul_eq_mul_left
    ((by decide : 0<2).trans_le (mult_lower (by omega : 0 < j) _)) h₁₄
  exact .inr ⟨hh,h₁₅.symm,by rw [h₁₅,h₁,h₈,h₉,←h₁₁,hh]⟩

theorem triple_before (hu : Bad (3*p)) (hp : p.Prime) (hq : q.Prime)
    (hj : 2≤j) (h₁ : 2*j=p-1) (h₂ : 3*j=q-1) (he : 3*p=2*q+1)
    (hb : mult 3 (p-1)≤a (p-1)) (hs : (2*q-1).Prime) (ht : 3∣mult 2 (q-1)) :
    mult 2 (3*j)< mult 2 j ∨
      (mult 2 (3*j)=mult 2 j ∧ mult 3 (2*j)=mult 3 j ∧ mult 3 j=mult 2 j+1) := by
  have h₀ := increasing (show p-1<q-1 by omega)
  have h₃ := Nat.mul_lt_mul_of_pos_left h₀
    ((by decide : 0<2).trans_le (mult_lower (by omega : 0<q-1) _))
  rw [←mult_eq,show 2*(q-1)=3*(p-1) by omega,mult_eq 3 (p-1)] at h₃
  have := Nat.lt_of_mul_lt_mul_right h₃
  have h₄ := increasing (show p-1<q by omega)
  exact (triple hu hp hq hj h₁ h₂ he hb
    (equal_quotients hs hq (by omega) (by omega) ht (by omega))).2.2.2

end A211384Direct21
#print axioms A211384Direct21.triple
#print axioms A211384Direct21.triple_before
