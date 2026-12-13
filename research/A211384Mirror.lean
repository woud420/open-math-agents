import A211384Joint

/-!
# Crossing costs force large mirrored common divisors

Let p+s be prime, 2 ≤ s and s² < p. Put X=a(p), U=a(p−s),
V=a(p−s+1), A=a(p+s), B=a(p+s−1). At equality a(p²)=X² the
two adjacent multipliers u and u+1 give U ∣ Au and V ∣ B(u+1).
When V ≥ U+2, the determinant uV−(u+1)U is positive.
After multiplication by G=gcd(U,A)gcd(V,B), it is divisible by UV.
This imposes a quantitative cost on a small step V−U.
-/

namespace A211384Mirror
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Joint

set_option maxHeartbeats 1200000

def common (p s : ℕ) :=
  (a (p-s)).gcd (a (p+s)) * (a (p-(s-1))).gcd (a (p+s-1))

private theorem absorb {U A u : ℕ} (hu : 0 < U) (h : U ∣ A*u) :
    U ∣ U.gcd A * u := by
  have hg := Nat.gcd_pos_of_pos_left A hu
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hl : U / U.gcd A ∣ u := by
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact h
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] using mul_dvd_mul_left (U.gcd A) hl

theorem determinant {U V A B u X : ℕ}
    (hu : 0 < U) (huv : U+2 ≤ V) (hv : V ≤ X)
    (h₁ : U ∣ A*u) (h₂ : V ∣ B*(u+1)) (h₃ : X ≤ 2*u) (h₄ : u < X) :
    let G := U.gcd A * V.gcd B
    U*V ∣ G*(u*V-(u+1)*U) ∧ U*V < G*X*(V-U) := by
  let G := U.gcd A * V.gcd B
  have h₅ : U*V ∣ G*(u*V) := by
    rw [show G*(u*V)=((U.gcd A)*u)*((V.gcd B)*V) by unfold G; ring]
    exact mul_dvd_mul (absorb hu h₁) (dvd_mul_left ..)
  have h₆ : U*V ∣ G*((u+1)*U) := by
    rw [show G*((u+1)*U)=(U.gcd A * U)*(V.gcd B*(u+1)) by unfold G; ring]
    exact mul_dvd_mul (dvd_mul_left ..) (absorb (by omega) h₂)
  have hd := Nat.dvd_sub h₅ h₆
  rw [← Nat.mul_sub] at hd
  have hg : 0 < G := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hu) (Nat.gcd_pos_of_pos_left _ (by omega))
  have ht : (u+1)*U < u*V := by
    have := Nat.mul_le_mul_left u huv
    rw [add_mul,one_mul]
    rw [mul_add] at this
    omega
  have ht' : u*V-(u+1)*U < X*(V-U) := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (V-U) h₄.le)
    rw [Nat.mul_sub,add_mul,one_mul]
    rw [add_mul,one_mul] at ht
    omega
  refine ⟨hd,?_⟩
  have hh := Nat.le_of_dvd (Nat.mul_pos hg (Nat.sub_pos_of_lt ht)) hd
  rw [mul_assoc G X]
  exact hh.trans_lt (Nat.mul_lt_mul_of_pos_left ht' hg)

private theorem half {X A u : ℕ} (hx : 2 < X) (ha : A ≤ X+u)
    (h : X^2 < A*u+X) : X ≤ 2*u := by
  by_contra! h'
  have h₁ := Nat.mul_le_mul (show 2*A+1 ≤ 3*X by omega) (show 2*u+1 ≤ X by omega)
  have h₂ := Nat.mul_le_mul_right u ha
  nlinarith [Nat.mul_le_mul_right X (show 2*u+1 ≤ X by omega),
    Nat.mul_le_mul_right (2*u+1) (show 2*u+1 ≤ X by omega)]

theorem bound {p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (ht : (p+s).Prime) (he : a (p^2) = (a p)^2)
    (hj : a (p-s)+2 ≤ a (p-(s-1))) :
    a (p-s)*a (p-(s-1)) < common p s * a p * (a (p-(s-1))-a (p-s)) := by
  have hp3 : 3 ≤ p := by nlinarith
  have hp' : 2 < a p := lt_of_lt_of_le (by omega : 2 < p) (increasing.id_le p)
  have hs₁ : s < p := by nlinarith
  obtain ⟨u,hu,hu',h₁,h₂,h₃,h₄⟩ := adjacent hp hp3 he hs hs' ht
  have h₅ : a (p-(s-1)) ∣ a (p+s-1)*(u+1) := by
    rw [← h₂]
    apply term_dvd
    rw [Nat.pow_two_sub_pow_two]
    exact dvd_mul_left ..
  have hg := (residues hp hp3 he (by omega) hs').2.1
  have ht' := OMA.A211384.prime_increment (p+s) (by omega) ht
  have h₆ : a (p+s) ≤ a p+u := by omega
  have h₇ : (a p)^2 < a (p+s)*u+a p := by
    unfold gap at hg
    omega
  exact (determinant (positive _ (by omega)) hj
    (increasing.monotone (Nat.sub_le p (s-1))) h₃ h₅ (half hp' h₆ h₇) hu').2

theorem count {p s K : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (ht : (p+s).Prime) (he : a (p^2) = (a p)^2)
    (hj : a (p-s)+2 ≤ a (p-(s-1))) (hc : K*(a p-a (p-s)) < a (p-s)) :
    K ≤ common p s := by
  have h := bound hp hs hs' ht he hj
  have hs₁ : s < p := by nlinarith
  have hv := increasing (show p-(s-1) < p by omega)
  by_contra! hh
  have h₁ := Nat.mul_le_mul_right (a p) (show common p s+1 ≤ K by omega)
  rw [add_mul,one_mul] at h₁
  rw [Nat.mul_sub] at hc
  have h₂ : common p s * a p ≤ K * a (p-s) := by omega
  have h₃ := Nat.mul_le_mul h₂ (show a (p-(s-1))-a (p-s) ≤ a p-a (p-s) by omega)
  rw [mul_right_comm K] at h₃
  rw [← Nat.mul_sub] at hc
  have h₄ := Nat.mul_le_mul_right (a (p-s)) (hc.le.trans (by omega : a (p-s) ≤ a (p-(s-1))))
  rw [mul_comm (a (p-(s-1)))] at h₄
  exact h.not_ge (h₃.trans h₄)

/-- At symmetric prime pairs the necessary left step is automatic. -/
theorem symmetric {p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (ht : (p+s).Prime) (ht' : (p-s).Prime) (he : a (p^2) = (a p)^2) :
    a (p-s)*a (p-(s-1)) < common p s * a p * (a (p-(s-1))-a (p-s)) := by
  have hi : 3 ≤ p-s := by
    have : s+3 ≤ p := by nlinarith
    omega
  have ho : 2 ∣ p-s+1 := by
    have h := Nat.odd_iff.mp (ht'.odd_of_ne_two (by omega))
    omega
  have hn := OMA.A211384.even_after_prime (p-s+1) (by omega) ho (by simpa using ht')
  rw [Nat.add_sub_cancel] at hn
  have h := increasing (show p-s < p-s+1 by omega)
  have h' : p-(s-1)=p-s+1 := by omega
  apply bound hp hs hs' ht he
  rw [h']
  omega

end A211384Mirror
