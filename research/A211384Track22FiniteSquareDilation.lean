import A211384Track22FiniteSquareBinaryCost
import Mathlib.NumberTheory.Chebyshev

/-!
# Comparing a prime unit step with a multiple of three
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


theorem dilated_step (ht : t%12=9) :
    a (t-1)+2≤a t := by
  have h₁ := Nat.dvd_trans (show 2∣a 3 by decide) (divides (show 3∣t by omega))
  have h₂ := Nat.dvd_trans (show 2∣a 4 by decide) (divides (show 4∣t-1 by omega))
  have := gap (show t-1≤t by omega)
  omega

theorem dilated_prime (hp : p.Prime) (hp' : 3≤p)
    (hk : 0<k) (hl : 0<l) (hr : Q k p≤R) (hr' : Q l t≤R)
    (ht : t%12=9) (hy : k*(p-1)≤l*(t-1)) (hx : l*t≤k*p) :
    2*a p≤a t ∨ 2*a (k*(p-1))^R≤a (k*p)^R ∨ 2*a (t-1)^R≤a t^R := by
  have jump {i j} (_ha : 0< i) (he : (R+1)*i≤R*j) : 2*i^R≤j^R := by
    have hr := q_pos hk hp.pos
    have hr₀ : 0<R := by omega
    have h₁ : (2:ℕ)*R^R≤(R+1)^R := by
      have h₂ : (0:ℝ)<R := by exact_mod_cast hr₀
      have h₃ := one_add_mul_le_pow (show (-2:ℝ)≤1/R by
        have : (0:ℝ)≤1/R := by positivity
        linarith) R
      rw [show 1+(R:ℝ)*(1/R)=2 by field_simp;ring,
        show 1+1/(R:ℝ)=((R:ℝ)+1)/R by field_simp,div_pow] at h₃
      exact_mod_cast (le_div_iff₀ (pow_pos h₂ R)).mp h₃
    have h₂ := Nat.pow_le_pow_left he R
    rw [Nat.mul_pow,Nat.mul_pow] at h₂
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hr₀ (n:=R))
    exact Nat.le_trans (Nat.le_of_eq (by ring))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₁) h₂)
  by_cases h₁ : Q k (p-1)<Q k p
  · right;left
    apply jump (positive (Nat.mul_pos hk (by omega)))
    have := Nat.mul_le_mul_right (a (p-1)) (show (R+1)*Q k (p-1)≤R*Q k p by
      have := Nat.mul_le_mul_left R (show Q k (p-1)+1≤Q k p by omega)
      rw [Nat.succ_mul];rw [Nat.mul_succ] at this;omega)
    rw [Nat.mul_assoc,Nat.mul_assoc R,quot] at this
    exact Nat.le_trans this (Nat.mul_le_mul_left _ (by
      rw [←quot k p];exact Nat.mul_le_mul_left _ (term_mono (by omega))))
  by_cases h₂ : Q l t<Q l (t-1)
  · right;right
    apply jump (positive (by omega))
    have ha := Nat.mul_le_mul_right (a (t-1)) (show Q l t + 1≤Q l (t-1) by omega)
    rw [quot,Nat.succ_mul] at ha
    have hh := Nat.le_trans ha (term_mono (Nat.mul_le_mul_left l (Nat.sub_le t 1)))
    rw [←quot l t] at hh
    have := Nat.mul_le_mul_right (a t-a (t-1)) hr'
    rw [Nat.mul_sub,Nat.mul_sub] at this
    have := positive (by omega : 0<t-1)
    rw [Nat.succ_mul];omega
  left
  have ha := Nat.mul_le_mul_right (a (p-1)) (Nat.le_of_not_lt h₁)
  have hb := Nat.mul_le_mul_right (a (t-1)) (Nat.le_of_not_lt h₂)
  rw [quot] at ha hb
  have hv := Nat.le_trans ha (Nat.le_trans (term_mono hy) hb)
  have hu := Nat.mul_le_mul_left (Q l t) (dilated_step ht)
  have hn := Nat.le_trans hu (by rw [quot];exact term_mono hx : Q l t*a t≤a (k*p))
  have he := prime_step (show IsPrime p from ⟨hp.one_lt,fun d=>hp.eq_one_or_self_of_dvd d⟩) hp'
  rw [←quot k p,he,Nat.mul_succ (Q k p),Nat.mul_add,Nat.mul_comm _ 2] at hn
  have h₀ : 2*a (p-1)≤a (t-1) := by
    apply Nat.le_of_mul_le_mul_left _ (q_pos hl (by omega : 0<t))
    rw [Nat.mul_left_comm,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2*Q l t≤Q k p)) hv
  have := dilated_step ht
  omega

end A211384Rounding
#print axioms A211384Rounding.dilated_prime
