import A211384Direct22Normalize

/-!
# Recovering the smaller increment entirely from earlier terms

Taking m=a(d)−a(d−1) makes the divisibility automatic. In this
case a single bound on the product of the smaller increment with
the previous quotient forces the exact formula for the increase.
At a composite half-index the formula gives a smaller bad step
whenever the preceding odd modulus is sufficiently small.
-/

namespace A211384Direct22
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {K T m r s z c : ℕ}

theorem exact_rise (hd : 3≤d) (hu : Bad (2*d))
    (ht : M (2*d-1)+1<a d)
    (hl : mult 2 (d-1)*(a d-a (d-1))≤a d) :
    mult 2 (d-1)=mult 2 d ∧
    rise d=mult 2 (d-1)*(a d-a (d-1)) := by
  have h₀ := increasing (show d-1<d by omega)
  have h₁ := pos _ (show 0<d-1 by omega)
  have h₂ : a d-(a d-a (d-1))=a (d-1) := by omega
  have h₃ : 1*a (2*(d-1))*(a d-a (d-1))≤a d*(a d-(a d-a (d-1))) := by
    rw [one_mul,mult_eq 2 (d-1),h₂,mul_right_comm]
    exact Nat.mul_le_mul_right _ hl
  have h₄ := (scaled_force hd hu (Nat.sub_le (a d) (a (d-1))) (by decide : 0<1)
    (by rw [h₂,one_mul];exact term_dvd (dvd_mul_left ..)) (by rwa [one_mul]) h₃).1
  have h₅ := (data hd hu).1
  rw [prior_eq hu,mult_eq 2 (d-1),h₄,Nat.mul_sub] at h₅
  have h₆ := Nat.mul_le_mul_left (mult 2 d) h₀.le
  have h₇ := Nat.eq_of_mul_eq_mul_right h₁ (show mult 2 (d-1)*a (d-1)=mult 2 d*a (d-1) by omega)
  exact ⟨h₇,by rw [h₇,h₄]⟩

theorem earlier (hd : 26≤d) (hu : Bad (2*d)) (hn : ¬d.Prime)
    (ht : M (2*d-1)+1<a d)
    (hl : mult 2 (d-1)*(a d-a (d-1))≤a d)
    (hm : M (2*d-1)+1<2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) := by
  have h₀ := (data (by omega) hu).2.2.1
  have h₁ := (exact_rise (by omega) hu ht hl).2
  have h₂ := increasing (by omega : d-1<d)
  have h₃ : a d=a (d-1)+1 := by
    by_contra! h
    have h₄ := Nat.mul_le_mul_left (mult 2 (d-1)) (by omega : 2≤a d-a (d-1))
    rw [mul_comm _ 2] at h₄
    omega
  have hb : Bad d := ⟨by omega,hn,by omega,by omega,h₃⟩
  exact ⟨hb,d,by omega,hb⟩

theorem prime_half (hd : 3≤d) (hu : Bad (2*d)) (hp : d.Prime)
    (ht : M (2*d-1)+1<a d)
    (hl : mult 2 (d-1)≤a d) :
    rise d=mult 2 d ∧ mult 2 (d-1)=mult 2 d ∧ 3∣mult 2 (d-1) := by
  have h₀ : a d-a (d-1)=1 := by have := OMA.A211384.prime_increment d hd hp;omega
  obtain ⟨h₁,h₂⟩ := exact_rise hd hu ht (by rwa [h₀,mul_one])
  rw [h₀,mul_one] at h₂
  exact ⟨h₂.trans h₁,h₁,h₂ ▸ (data hd hu).2.2.2⟩

end A211384Direct22
#print axioms A211384Direct22.earlier
#print axioms A211384Direct22.prime_half
