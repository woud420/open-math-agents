import A211384GreedyEven

/-!
# Forcing an exact two-step increase using only earlier terms

Let n=2d be bad, A=a(n−2), X=a(d), J=M(n−1). For any positive
target m, gcd(A, K(X−m)) divides T−mK, with K=Q₂(d). At a unit
step K is determined before n. The case m=1 gives a sufficient
criterion for equality. The other targets force the first failure
of the equality to have a prescribed sign.
-/

namespace A211384Direct22
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {K L T F J m r s z : ℕ}

def prior (d : ℕ) : ℕ := (a (2*d-1)+1)/a d
def rise (d : ℕ) : ℕ := a (2*d-1)+1-a (2*(d-1))
def divisor (d m : ℕ) : ℕ :=
  Nat.gcd (a (2*(d-1))) (prior d*(a d-m))

theorem prior_eq (hu : Bad (2*d)) : prior d=mult 2 d := by
  rw [prior,←hu.2.2.2.2];rfl

theorem data (hd : 3≤d) (hu : Bad (2*d)) :
    a (2*(d-1))+rise d=prior d*a d ∧
    3≤ rise d ∧ rise d≤M (2*d-1)+1 ∧ 3∣rise d := by
  have h₀ := increasing (by omega : 2*(d-1)<2*d-1)
  have h₁ := increasing (by omega : 2*d-1<2*d)
  have h₂ := greedy (2*d-1) (by omega)
  rw [show 2*d-1-1=2*(d-1) by omega] at h₂
  have h₃ := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_right 2 d))
  have h₄ := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_right 2 (d-1)))
  rw [prior_eq hu,←mult_eq,rise,←hu.2.2.2.2]
  have := hu.2.2.2.2
  omega

theorem alternatives (hd : 3≤d) (hu : Bad (2*d)) (hm : m≤a d) :
    rise d=prior d*m ∨
    rise d+divisor d m≤ prior d*m ∨
    prior d*m+divisor d m≤ rise d := by
  have h₀ := (data hd hu).1
  have h₁ : divisor d m∣a (2*(d-1)) := Nat.gcd_dvd_left ..
  have h₂ : divisor d m∣prior d*(a d-m) := Nat.gcd_dvd_right ..
  have h₃ : prior d*(a d-m)+prior d*m=prior d*a d := by
    rw [←mul_add,Nat.sub_add_cancel hm]
  have h₄ := Nat.dvd_sub h₁ h₂
  have h₅ := Nat.dvd_sub h₂ h₁
  rcases lt_trichotomy (rise d) (prior d*m) with h|h|h
  · have := Nat.le_of_dvd (by omega : 0<a (2*(d-1))-prior d*(a d-m)) h₄
    exact .inr (.inl (by omega))
  · exact .inl h
  have := Nat.le_of_dvd (by omega : 0< prior d*(a d-m)-a (2*(d-1))) h₅
  exact .inr (.inr (by omega))

theorem force (hd : 3≤d) (hu : Bad (2*d))
    (ha : prior d< divisor d 1+3)
    (hb : M (2*d-1)+1< prior d+divisor d 1) :
    rise d=mult 2 d := by
  have h₀ := data hd hu
  have h₁ := alternatives hd hu ((by omega : 1≤d).trans (increasing.id_le d))
  simp only [mul_one] at h₁
  rw [←prior_eq hu]
  omega

theorem exclusion (hd : 3≤d) (hu : Bad (2*d)) (hm : m≤a d)
    (ha : prior d*m< divisor d m+3)
    (hb : M (2*d-1)+1< prior d*m) : False := by
  have h₀ := data hd hu
  have h₁ := alternatives hd hu hm
  omega

end A211384Direct22
#print axioms A211384Direct22.force
#print axioms A211384Direct22.exclusion
