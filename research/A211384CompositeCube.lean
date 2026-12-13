import A211384CompositeProduct

/-!
# A cubic growth estimate with unrestricted terms

For an odd prime p set X=a(p), Y=X−1, R=a(p²), S=a(p²−1).
The index products p(p²−1) and p²(p−1) give two lower bounds
involving the common divisors gcd(X,S) and gcd(Y,R). Both common
divisors divide R−S and they are coprime, so their product is at
most X. This gives a(p³)² ≥ X R² ≥ X⁵ without a unit hypothesis.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Finset

set_option maxHeartbeats 1400000

variable {p n : ℕ}

theorem square_floor (hp : p.Prime) (hp₃ : 3≤p) : (a p)^2 ≤ a (p^2) := by
  have hu := OMA.A211384.prime_increment p hp₃ hp
  have h₀ := product_lower (n:=p) hu hp.pos (dvd_refl _) hp hp₃ (dvd_refl _)
  rwa [sq,sq]

theorem square_width (hp : p.Prime) (hp₃ : 3≤p) :
    a (p^2) ≤ a (p^2-1) + a p := by
  have he : (p^2).properDivisors.lcm a = a p := by
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro d hd
      obtain ⟨j,hj,rfl⟩ := (Nat.mem_properDivisors_prime_pow hp _).mp hd
      exact term_dvd (show p^j∣p by simpa using pow_dvd_pow p (show j≤1 by omega))
    apply Finset.dvd_lcm
    exact (Nat.mem_properDivisors_prime_pow hp _).mpr ⟨1,by decide,pow_one _|>.symm⟩
  rw [recurrence (p^2) (by nlinarith),he,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem crossed {X Y R S : ℕ} (hx : X=Y+1) (hr : X∣R) (hs : Y∣S) :
    X.gcd S * Y.gcd R ∣ R-S := by
  have hc : X.Coprime Y := by
    rw [hx,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  have hc' : (X.gcd S).Coprime (Y.gcd R) :=
    (hc.of_dvd_left (Nat.gcd_dvd_left ..)).of_dvd_right (Nat.gcd_dvd_left ..)
  exact hc'.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub ((Nat.gcd_dvd_left ..).trans hr) (Nat.gcd_dvd_right ..))
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans hs))

private theorem product_step {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hd : i∣n) (hlt : i*j < n) :
    a i*(a j+(a i).gcd (a j)) ≤ (a i).gcd (a j)*a n := by
  have h₁ := Nat.lcm_dvd (term_dvd (dvd_mul_right i j)) (term_dvd (dvd_mul_left j i))
  have h₂ := Nat.le_of_dvd (pos _ (Nat.mul_pos hi hj)) h₁
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hlt))
    (Nat.dvd_sub (term_dvd hd) (term_dvd (dvd_mul_right ..)))
  have hi' := increasing hlt
  have h₄ := Nat.mul_le_mul_left ((a i).gcd (a j))
    (show (a i).lcm (a j)+a i ≤ a n by omega)
  rwa [mul_add,Nat.gcd_mul_lcm,mul_comm _ (a i),←mul_add] at h₄

private theorem arithmetic {X Y R S A d e : ℕ} (hx : X=Y+1)
    (hy : 0<Y) (hr : X^2 ≤ R) (hs : R≤S+X) (hd : 0<d) (he : 0<e)
    (h : d*e ≤ X) (h₁ : X*(S+d) ≤ d*A) (h₂ : R*(Y+e) ≤ e*A) :
    X*R^2 ≤ A^2 := by
  have hX : 1<X := by omega
  by_cases he' : e=1
  · rw [he',one_mul,←hx] at h₂
    apply le_trans _ (Nat.pow_le_pow_left h₂ 2)
    rw [mul_pow,mul_comm (R^2)]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have h₃ : R*X ≤ (S+d)*(Y+e) := by
    apply le_trans _ (Nat.mul_le_mul_left (S+d) (show X+1≤Y+e by omega))
    nlinarith only [Nat.mul_le_mul_right (X+1) (show R+1 ≤ S+d+X by omega),hr]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<X)
  calc
    _ = X*R*(R*X) := by ring
    _ ≤ X*R*((S+d)*(Y+e)) := Nat.mul_le_mul_left _ h₃
    _ = X*(S+d)*(R*(Y+e)) := by ring
    _ ≤ d*A*(e*A) := Nat.mul_le_mul h₁ h₂
    _ = d*e*A^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem cube_bound (hp : p.Prime) (hp₃ : 3≤p) :
    a p * (a (p^2))^2 ≤ (a (p^3))^2 := by
  have h₂ : 0<p^2-1 := by nlinarith [Nat.sub_add_cancel (show 1≤p^2 by nlinarith)]
  have h₀ := pos _ (show 0<p-1 by omega)
  have h₁ : p-1 ∣ p^2-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2)
  have hp' : p ∣ p^2 := dvd_pow_self _ (by decide)
  have h := OMA.A211384.prime_increment _ hp₃ hp
  have hd := crossed h (term_dvd hp') (term_dvd h₁)
  have hl := increasing (show p^2-1<p^2 by omega)
  have hr := square_width hp hp₃
  have hc := (Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd).trans (show a (p^2)-a (p^2-1)≤a p by omega)
  apply arithmetic h h₀ (square_floor hp hp₃) hr
    (Nat.gcd_pos_of_pos_left _ (pos _ hp.pos)) (Nat.gcd_pos_of_pos_left _ h₀) hc
  · apply product_step hp.pos h₂ (dvd_pow_self _ (by decide))
    rw [pow_succ' p 2]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  rw [Nat.gcd_comm]
  apply product_step (pow_pos hp.pos 2) (by omega) (pow_dvd_pow _ (by decide))
  rw [pow_succ p 2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos 2)

theorem cube_floor (hp : p.Prime) (hn : p^3≤n) :
    (a p)^5 ≤ (a n)^2 := by
  apply le_trans _ (Nat.pow_le_pow_left (increasing.monotone hn) 2)
  rcases hp.eq_two_or_odd with h|h
  · subst p;decide +kernel
  have hl : 3≤p := by have := hp.two_le;exact lt_of_le_of_ne this (by intro e;rw [←e] at h;contradiction)
  apply le_trans _ (cube_bound hp hl)
  rw [show (a p)^5=a p*((a p)^2)^2 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (square_floor hp hl) _)

#print axioms cube_floor

end A211384Composite
