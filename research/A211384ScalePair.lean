import A211384ScaleLow

/-!
# Multipliers at a product below the product of its terms

These restrictions hold without assuming a unit step at dp.
For an odd prime p with d+1<p and a(dp)<a(d)a(p), write
K=a(d), X=a(p), Z=X−1 and U=a(dp)/X, B=a(d(p−1))/Z.
Then B<U and both B(Z−K) and U(X−K)−B(Z−K) are
positive multiples of K. Thus U(X−K)≥2K. Furthermore
the width T=a(dp)−a(d(p−1)) satisfies T(X−K)+BK≥KX.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p : ℕ}

theorem product_step (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hl : d<p) (hs : mult d p < a d) :
    mult d (p-1)<mult d p := by
  have h₀ := increasing.monotone (by omega : d≤p-1)
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left (by omega : p-1<p)
    (by omega : 0<d))
  have h₂ := OMA.A211384.prime_increment p hp hp'
  rw [mult_eq d p,mult_eq d (p-1),h₂,mul_add,mul_one] at h₁
  rcases lt_trichotomy (mult d (p-1)) (mult d p) with h|h|h
  · exact h
  · have h₃ := Nat.dvd_sub (term_dvd (dvd_mul_right d p)) (term_dvd (dvd_mul_right d (p-1)))
    rw [mult_eq d p,mult_eq d (p-1),h,h₂,mul_add,mul_one,Nat.add_sub_cancel_left] at h₃
    exact (hs.not_ge (Nat.le_of_dvd ((by omega : 0<d).trans_le (mult_lower hp'.pos _)) h₃)).elim
  have h₃ := Nat.mul_le_mul_right (a (p-1)) h
  rw [Nat.succ_mul] at h₃
  omega

theorem cross_dvd (d p : ℕ) :
    a d ∣ mult d p*(a p-a d) := by
  rw [Nat.mul_sub,←mult_eq]
  exact Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (dvd_mul_left ..)

theorem two_multiples (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hl : d+1<p) (hs : mult d p < a d) :
    let u := mult d p*(a p-a d)
    let b := mult d (p-1)*(a (p-1)-a d)
    a d ≤ b ∧ b + a d ≤ u ∧ a d ∣ u ∧ a d ∣ b := by
  intro u b
  have h₀ := product_step hd hp hp' (by omega) hs
  have h₁ := increasing (show d<p-1 by omega)
  have h₂ := increasing (show p-1<p by omega)
  have h₃ : 0<b := Nat.mul_pos
    ((by omega : 0<d).trans_le (mult_lower (by omega) _)) (Nat.sub_pos_of_lt h₁)
  have h₄ : b<u :=
    (Nat.mul_lt_mul_of_pos_right h₀ (Nat.sub_pos_of_lt h₁)).trans_le
      (Nat.mul_le_mul_left _ (by omega))
  have h₅ : a d∣u := cross_dvd d p
  have h₆ : a d∣b := cross_dvd d (p-1)
  have h₇ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₄) (Nat.dvd_sub h₅ h₆)
  exact ⟨Nat.le_of_dvd h₃ h₆,by omega,h₅,h₆⟩

theorem width_product (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hl : d+1<p) (hs : mult d p < a d) :
    a d*a p ≤ (a (d*p)-a (d*(p-1)))*(a p-a d)+mult d (p-1)*a d := by
  obtain ⟨_,h₀,_,_⟩ := two_multiples hd hp hp' hl hs
  have h₁ := Nat.mul_le_mul_right (a p) h₀
  have h₂ := OMA.A211384.prime_increment p hp hp'
  have h₃ := increasing (show d<p-1 by omega)
  have h₄ := increasing (Nat.mul_lt_mul_of_pos_left (by omega : p-1<p)
    (by omega : 0<d))
  rw [mult_eq d p,mult_eq d (p-1)] at h₄ ⊢
  rw [Nat.sub_mul]
  have h₅ : mult d (p-1)*a (p-1)*(a p-a d) =
      mult d (p-1)*(a (p-1)-a d)*a p+mult d (p-1)*a d := by
    rw [h₂,show a (p-1)+1-a d=a (p-1)-a d+1 by omega]
    conv => lhs;arg 1;arg 2;rw [←Nat.sub_add_cancel h₃.le]
    conv => rhs;arg 1;arg 2;arg 1;rw [←Nat.sub_add_cancel h₃.le]
    ring
  rw [h₅,mul_right_comm (mult d p)]
  rw [add_mul] at h₁
  omega

end A211384Global
#print axioms A211384Global.two_multiples
#print axioms A211384Global.width_product
