import A211384Descent

/-!
# The last interval at a prime square in A211384

Write X = a(p) and Y = a(p−1), so X = Y+1. The interval from p(p−1)
to p²−1 has value width T·Y. Its left endpoint is a multiple of X·Y.
A unit step at p² is equivalent to T = r·X+1. Consequently the full
interval from p(p−1) to p² has width exactly X or at least X².
No primality or prime-power assumption is made on any sequence value.
-/

namespace A211384SquareInterval

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 800000

private theorem left {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ L : ℕ, 0 < L ∧ a (p*(p-1)) = a (p-1) * (a p*L) := by
  have hcop : (a (p-1)).Coprime (a p) := by
    rw [OMA.A211384.prime_increment p hp3 hp,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨L,hL⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_left (p-1) p)) (term_dvd (dvd_mul_right p (p-1)))
  have ht := positive _ (Nat.mul_pos hp.pos (show 0 < p-1 by omega))
  rw [hL] at ht
  exact ⟨L,Nat.pos_of_mul_pos_left ht,by rwa [← mul_assoc]⟩

private theorem indices {p : ℕ} (hp3 : 3 ≤ p) :
    p*(p-1) < p^2-1 ∧ p^2-1 = (p-1)*(p+1) := by
  rw [Nat.mul_sub,mul_one,Nat.sub_mul,one_mul,mul_add,mul_one,sq]
  have : p ≤ p*p := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem width {p : ℕ} (hp3 : 3 ≤ p) :
    ∃ T : ℕ, 0 < T ∧ a (p^2-1) = a (p*(p-1)) + a (p-1)*T := by
  obtain ⟨hlt,he⟩ := indices hp3
  have hi := increasing hlt
  have hb := term_dvd (show p-1 ∣ p^2-1 from ⟨p+1,he⟩)
  have hc := term_dvd (dvd_mul_left (p-1) p)
  obtain ⟨T,hT⟩ := Nat.dvd_sub hb hc
  have hpos : 0 < a (p-1)*T := by omega
  exact ⟨T,Nat.pos_of_mul_pos_left hpos,by omega⟩

theorem criterion {p T : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hT : 0 < T)
    (hw : a (p^2-1) = a (p*(p-1)) + a (p-1)*T) :
    a (p^2) = a (p^2-1)+1 ↔ a p ∣ T-1 := by
  have hp' := OMA.A211384.prime_increment p hp3 hp
  have hm : a (p-1)*T + 1 + (T-1) = a p*T := by
    rw [hp',add_mul,one_mul]
    omega
  have h₀ : 3 ≤ p^2 := by nlinarith
  have h₁ := unit_iff_prime_power (k:=1) hp h₀
  rw [pow_one] at h₁
  rw [h₁,hw,add_assoc,Nat.dvd_add_right (term_dvd (dvd_mul_right p (p-1)))]
  have hd : a p ∣ a (p-1)*T + 1 + (T-1) := by rw [hm]; exact dvd_mul_right ..
  exact ⟨fun h => (Nat.dvd_add_right h).mp hd,fun h => (Nat.dvd_add_left h).mp hd⟩

theorem decomposition {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) :
    ∃ L r : ℕ, 0 < L ∧
      a (p*(p-1)) = a (p-1) * (a p*L) ∧
      a (p^2-1) = a (p-1) * (a p*(L+r)+1) ∧
      a (p^2) = a (p*(p-1)) + a p*(a (p-1)*r+1) ∧
      a (p^2) = a p * (a (p-1)*(L+r)+1) := by
  obtain ⟨L,hL,hc⟩ := left hp hp3
  obtain ⟨T,hT,hw⟩ := width hp3
  obtain ⟨r,hr⟩ := (criterion hp hp3 hT hw).mp hu
  have hp' := OMA.A211384.prime_increment p hp3 hp
  have ht : T = a p*r+1 := by omega
  have hb : a (p^2-1) = a (p-1)*(a p*(L+r)+1) := by rw [hw,hc,ht]; ring
  exact ⟨L,r,hL,hc,hb,by rw [hu,hw,ht,hp']; ring,by rw [hu,hb,hp']; ring⟩

theorem dichotomy {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) :
    (a (p^2) = a (p*(p-1)) + a p ∧
      Nat.gcd (a (p*(p-1))) (a (p^2-1)) = a (p-1)) ∨
      a (p*(p-1)) + (a p)^2 ≤ a (p^2) := by
  obtain ⟨L,r,_,hc,hb,ha,_⟩ := decomposition hp hp3 hu
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · left
    constructor
    · simpa using ha
    · rw [hc,hb,add_zero,Nat.gcd_mul_left,add_comm (_*_) 1,Nat.gcd_add_self_right,Nat.gcd_one_right,mul_one]
  right
  rw [ha,sq]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [OMA.A211384.prime_increment p hp3 hp]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hr) _

theorem equality {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (he : a (p^2) = (a p)^2) :
    a (p*(p-1)) = a (p-1)*a p ∧
    a (p^2-1) = a (p-1)*(a p+1) ∧
    Nat.gcd (a (p*(p-1))) (a (p^2-1)) = a (p-1) := by
  have hc := positive _ (Nat.mul_pos hp.pos (show 0 < p-1 by omega))
  obtain ⟨ha,hg⟩ := (dichotomy hp hp3 hu).resolve_right (by omega)
  have h : (a p)^2 = a (p-1)*a p + a p := by
    rw [sq,← add_one_mul,← OMA.A211384.prime_increment p hp3 hp]
  have hp' := OMA.A211384.prime_increment p hp3 hp
  exact ⟨by omega,by rw [mul_add,mul_one]; omega,hg⟩

/-- All the divisors of the predecessor index constrain the same multiplier. -/
theorem earlier {p H d : ℕ} (hp3 : 3 ≤ p) (hd : d ∣ p^2-1)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    let u := a d / (a d).gcd (a (p-1))
    u ∣ a p*H+1 ∧ u.Coprime (a p*H) := by
  let y := a (p-1)
  let g := (a d).gcd y
  let u := a d / g
  have hdv := term_dvd hd
  rw [hb] at hdv
  have h : u ∣ a p*H+1 := by
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (positive _ (by omega : 0 < p-1))
    have hu : u.Coprime (y / g) := Nat.coprime_div_gcd_div_gcd hg
    apply hu.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← mul_assoc g _ (_ + _),Nat.mul_div_cancel' (show g ∣ y from Nat.gcd_dvd_right ..),
      show g*u = a d from Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
    exact hdv
  have hc : (a p*H+1).Coprime (a p*H) := by
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  exact ⟨h,hc.coprime_dvd_left h⟩

theorem successor {p H : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hH : 0 < H)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    let D := a (p+1)-a p
    let u := a (p+1) / (a (p+1)).gcd (a (p-1))
    2 ≤ D ∧ u ∣ H*D-1 ∧ u+1 ≤ H*D ∧ a (p+1) ∣ (D+1)*(H*D-1) := by
  let D := a (p+1)-a p
  let g := (a (p+1)).gcd (a (p-1))
  let u := a (p+1) / g
  have hi := increasing (show p < p+1 by omega)
  have hx : a p + D = a (p+1) := by unfold D; omega
  have ho : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
  have he := OMA.A211384.even_after_prime (p+1) (by omega) ho (by simpa using hp)
  rw [Nat.add_sub_cancel] at he
  have hD : 2 ≤ D := by omega
  have hHD : 2 ≤ H*D := hD.trans (Nat.le_mul_of_pos_left _ hH)
  have hgd : g ∣ a (p+1) := Nat.gcd_dvd_left ..
  have hgt : g ∣ D+1 := by
    have := Nat.dvd_sub hgd (show g ∣ a (p-1) from Nat.gcd_dvd_right ..)
    rwa [show a (p+1)-a (p-1) = D+1 by
      have := OMA.A211384.prime_increment p hp3 hp
      omega] at this
  have hug : g*u = a (p+1) := Nat.mul_div_cancel' hgd
  have hu : u ∣ a p*H+1 := (earlier hp3 (d:=p+1)
    (by rw [(indices hp3).2]; exact dvd_mul_left ..) hb).1
  have hv : u ∣ H*D-1 := by
    have h := dvd_mul_of_dvd_right (show u ∣ a (p+1) by rw [← hug]; exact dvd_mul_left ..) H
    have hh : H*a (p+1) = a p*H+1 + (H*D-1) := by
      rw [← hx,mul_add,mul_comm H (a p)]
      omega
    rw [hh,Nat.dvd_add_right hu] at h
    exact h
  have hl := Nat.le_of_dvd (show 0 < H*D-1 by omega) hv
  have hf := Nat.mul_dvd_mul hgt hv
  rw [hug] at hf
  exact ⟨hD,hv,show u+1 ≤ H*D by omega,hf⟩

/-- A shared factor in earlier terms rules out the short interval exactly
when it contributes a larger common multiple than the index p−1 supplies. -/
theorem long_of_shared {p d e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hd : d ∣ p*(p-1)) (he : e ∣ p^2-1)
    (hg : ¬ Nat.gcd (a d) (a e) ∣ a (p-1)) :
    a (p*(p-1)) + (a p)^2 ≤ a (p^2) := by
  apply (dichotomy hp hp3 hu).resolve_left
  rintro ⟨_,heq⟩
  apply hg
  rw [← heq]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (term_dvd hd))
    ((Nat.gcd_dvd_right ..).trans (term_dvd he))

/-- If k occurs on both sides after dividing out a(p−1), every factor of
k already dividing a(p−1) yields a lower bound on the width. -/
theorem long_of_repetition {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hky : k ∣ a (p-1))
    (hc : a (p-1)*k ∣ a (p*(p-1))) (hb : a (p-1)*k ∣ a (p^2-1)) :
    a (p*(p-1)) + a p*(a (p-1)*(k-1)+1) ≤ a (p^2) := by
  obtain ⟨L,r,_,hc',hb',ha,_⟩ := decomposition hp hp3 hu
  have hy := positive (p-1) (by omega)
  rw [hc',Nat.mul_dvd_mul_iff_left hy] at hc
  rw [hb',Nat.mul_dvd_mul_iff_left hy,mul_add,add_assoc,Nat.dvd_add_right hc] at hb
  rw [OMA.A211384.prime_increment p hp3 hp,add_mul,one_mul,add_assoc,
    Nat.dvd_add_right (dvd_mul_of_dvd_left hky r)] at hb
  have hr := Nat.le_of_dvd (show 0 < r+1 by omega) hb
  rw [ha]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (by omega : k-1 ≤ r)) _)) _

/-- Equality at p² forces disjoint factors (apart from 2) on the
two sides of p−1 at any smaller scale allowed by the indices. -/
theorem earlier_equality {p s t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (he : a (p^2) = (a p)^2)
    (hs : s ∣ p-1) (ht : t ∣ p+1) :
    a (p*s) / a p ∣ a (p-1) ∧
    a ((p-1)*t) / a (p-1) ∣ a p+1 ∧
    Nat.gcd (a (p*s) / a p) (a ((p-1)*t) / a (p-1)) ∣ 2 := by
  obtain ⟨hc,hb,_⟩ := equality hp hp3 hu he
  have h₁ := term_dvd (Nat.mul_dvd_mul (dvd_refl p) hs)
  have h₂ := term_dvd (Nat.mul_dvd_mul (dvd_refl (p-1)) ht)
  rw [hc,mul_comm (a (p-1))] at h₁
  rw [← (indices hp3).2,hb] at h₂
  have h₃ : a (p*s)/a p ∣ a (p-1) := by
    apply Nat.dvd_of_mul_dvd_mul_left (positive _ hp.pos)
    rwa [Nat.mul_div_cancel' (term_dvd (dvd_mul_right ..))]
  have h₄ : a ((p-1)*t)/a (p-1) ∣ a p+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (positive _ (by omega : 0 < p-1))
    rwa [Nat.mul_div_cancel' (term_dvd (dvd_mul_right ..))]
  refine ⟨h₃,h₄,?_⟩
  have h₅ := Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans h₄) ((Nat.gcd_dvd_left ..).trans h₃)
  rwa [show a p+1-a (p-1) = 2 by rw [OMA.A211384.prime_increment p hp3 hp]; omega] at h₅

end A211384SquareInterval
