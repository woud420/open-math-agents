import A211384FreeSemi
import A211384ExactThree

/-!
# A largest-prime obstruction for the unrestricted normalized predecessor

At a prime upper half-index q=(p+1)/2, take any prime factor r of
V=a(p²−1)/a(p−1)=XH+1 and write V=lr. At any such unit step,
l must satisfy a(q) ≤ 4l(l−1) and X ≤ 16l(l−1)².
This has no prime-power hypothesis on a(p²) and no bound on H.
-/

namespace A211384FreeLargest
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1800000

private theorem away {K E X P l : ℕ} (hE : 5 ≤ E) (hK : 2 ≤ K)
    (hX : X = K*(E-1)+1) (hl : 0 < l) (hP : P ∣ K*(E-1)*l) (hd : E ∣ P)
    (hlt : X < P) (hup : P ≤ X+3*E) :
    E ≤ 4*l*(l-1) ∧ X ≤ 16*l*(l-1)^2 := by
  have hk : E ∣ K*l := by
    have hc : E.Coprime (E-1) := by
      rw [Nat.coprime_self_sub_right (by omega : 1 ≤ E)]
      exact Nat.coprime_one_right _
    apply hc.dvd_of_dvd_mul_right
    rw [mul_right_comm]
    exact hd.trans hP
  have he := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < K) hl) hk
  obtain ⟨s,hs⟩ := hP
  have hsl : s < l := Nat.lt_of_mul_lt_mul_left (show P*s < P*l by
    rw [← hs]; exact Nat.mul_lt_mul_of_pos_right (by omega) hl)
  have h1 := Nat.mul_le_mul_left P (show s ≤ l-1 by omega)
  rw [← hs] at h1
  have h2 : P ≤  K*(E-1)+4*(E-1) := by omega
  have h3 := h1.trans (Nat.mul_le_mul_right _ h2)
  rw [add_mul,Nat.mul_sub (K*(E-1)) l 1,mul_one] at h3
  have h4 := Nat.le_mul_of_pos_right (K*(E-1)) hl
  have h5 : K ≤ 4*(l-1) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < E-1)
    rw [mul_right_comm 4]
    omega
  have h6 := he.trans (Nat.mul_le_mul_right _ h5)
  rw [mul_right_comm 4] at h6
  refine ⟨h6,?_⟩
  calc
    _ ≤ K*E := by rw [Nat.mul_sub,mul_one] at hX; have := Nat.le_mul_of_pos_right K (by omega : 0 < E); omega
    _ ≤ 4*(l-1)*(4*l*(l-1)) := Nat.mul_le_mul h5 h6
    _ = _ := by ring

theorem unconditional {p q l r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (h : p+1=2*q) (hu : a (p^2) = a (p^2-1)+1)
    (hr : r.Prime) (he : a (p^2-1) = a (p-1)*(l*r)) :
    (a q ≤ 4*l*(l-1) ∧ a p ≤ 16*l*(l-1)^2) := by
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have hE : 5 ≤ a q := (show 5 ≤ q by omega).trans (increasing.id_le q)
  have hE3 : 3 ∣ a q-1 := by
    rw [hq',Nat.add_sub_cancel]
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
    exact (show 3 ∣ a 2 by decide).trans (term_dvd (by omega))
  have hP3 : 3 ∣ a (p+1) := (show 3 ∣ a 2 by decide).trans (term_dvd ⟨q,h⟩)
  have hPE : a q ∣ a (p+1) := term_dvd (by rw [h]; exact dvd_mul_left ..)
  have hlt := increasing (show p < p+1 by omega)
  obtain ⟨K,hK⟩ := term_dvd (dvd_mul_left (q-1) 2)
  obtain ⟨L,hL⟩ := term_dvd (dvd_mul_left q 2)
  rw [mul_comm _ L] at hL
  rw [mul_comm _ K] at hK
  have hw := A211384Jump.window hq (by omega) hL hK
  have hX : a p = K*(a q-1)+1 := by
    rw [hp',hq',Nat.add_sub_cancel,← hK,show 2*(q-1)=p-1 by omega]
  have hup : a (p+1) ≤ a p + 3*a q := by
    rw [h,hL]
    obtain ⟨_,_,_,hjump,_⟩ := hw
    have ht := increasing (show 2*(q-1) < p by omega)
    unfold A211384Jump.jump at hjump
    rw [show 2*q-1=p by omega,hK,hq',mul_add K,mul_one] at hjump
    rw [hK] at ht
    rw [hq']
    omega
  obtain ⟨k,w,hk,_,hb,_,ha⟩ := A211384SquareInterval.decomposition hp (by omega) hu
  have hV := Nat.eq_of_mul_eq_mul_left (positive _ (by omega : 0 < p-1)) (hb.symm.trans he)
  have hlo : 0 < l := Nat.pos_of_mul_pos_right (show 0 < l*r by omega)
  by_cases hl : l < r
  · by_cases hrp : r ∣ a (p+1)
    · obtain ⟨hH,hK'⟩ := A211384FreeSemi.force hE3 hE hX hw.1 (by omega)
        hV hl hr hrp hPE hP3 hlt hup
      rw [hH,mul_one,← hp',← sq] at ha
      exact (A211384ExactThree.no_double hp hq h ha (by rw [hX,hK']; omega)).elim
    have hd : a (p+1) ∣ a (p-1)*l*r := by
      rw [mul_assoc,← he]
      apply term_dvd
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..
    have hd' := (hr.coprime_iff_not_dvd.mpr hrp).symm.dvd_of_dvd_mul_right hd
    have hy : a (p-1) = K*(a q-1) := by omega
    rw [hy] at hd'
    exact (away hE hw.1 hX hlo hd' hPE hlt hup)
  have h2 := hr.two_le
  have hr' : r ≤ 2*(l-1) := by omega
  have hmin : l*r ≤ 2*l*(l-1) := by
    rw [mul_comm 2 l,mul_assoc]
    exact Nat.mul_le_mul_left _ hr'
  have hm := Nat.le_mul_of_pos_right (a p) (show 0 < k+w by omega)
  have hpq := increasing (show q < p by omega)
  have h₁ := Nat.le_mul_of_pos_right (2*l*(l-1)) (by omega : 0 < l-1)
  rw [show 16*l*(l-1)^2=8*(2*l*(l-1)*(l-1)) by ring,show 4*l*(l-1)=2*(2*l*(l-1)) by ring]
  exact ⟨by omega,by omega⟩

theorem bound {p q l r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (h : p+1=2*q) (hu : a (p^2) = a (p^2-1)+1)
    (hr : r.Prime) (he : a (p^2-1) = a (p-1)*(l*r)) :
    (a q ≤ 4*l*(l-1) ∧ a p ≤ 16*l*(l-1)^2) ∨ a (q*p) = a (q*p-1)+1 :=
  Or.inl (unconditional hp hq hq5 h hu hr he)

theorem minimal {p q l r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (h : p+1=2*q) (hu : a (p^2) = a (p^2-1)+1)
    (hr : r.Prime) (he : a (p^2-1) = a (p-1)*(l*r))
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^2 → ¬ j.Prime → a j ≠ a (j-1)+1) :
    a q ≤ 4*l*(l-1) ∧ a p ≤ 16*l*(l-1)^2 := by
  apply (bound hp hq hq5 h hu hr he).resolve_right
  apply hmin (q*p) (by nlinarith) (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos)
  intro hpr
  rcases (Nat.dvd_prime hpr).mp (dvd_mul_right q p) with h₁|h₁
  · omega
  have := Nat.mul_lt_mul_of_pos_left hp.one_lt hq.pos
  omega

end A211384FreeLargest
