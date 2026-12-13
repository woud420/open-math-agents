import A211384ChebPrime
import A211384ExactCover
import A211384SquareBound
import A211384Largest

/-!
# Excluding the exceptional doubling quotient

A prime strictly between n and 3n/2 forces 3a(n) < a(3n).
The gain persists at every later multiple of n. At n=q(q−1)
this rules out X+1=2a(q) at exact squares for p=2q−1.
-/

namespace A211384ExactThree
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 1500000

theorem triple {n : ℕ} (hn : 210000000 ≤ n) : 3*a n < a (3*n) := by
  obtain ⟨t,ht,hl,hu⟩ := A211384Cheb.between hn
  exact (Nat.mul_lt_mul_of_pos_left (increasing hl) (by decide : 0 < 3)).trans
    ((A211384ExactCover.double_prime ht (by omega)).trans_lt (increasing hu))

theorem gain {n : ℕ} (hn : 210000000 ≤ n) (j : ℕ) :
    (4+j)*a n ≤ a ((3+j)*n) := by
  induction j with
  | zero =>
    obtain ⟨u,hu⟩ := term_dvd (dvd_mul_left n 3)
    have h := triple hn
    rw [hu,mul_comm _ u] at h
    have h₄ : 4 ≤ u := Nat.lt_of_mul_lt_mul_right h
    rw [Nat.add_zero,Nat.add_zero,hu,mul_comm _ u]
    exact Nat.mul_le_mul_right _ h₄
  | succ j ih =>
    obtain ⟨u,hu⟩ := term_dvd (dvd_mul_left n (3+j.succ))
    have h := ih.trans_lt (increasing (Nat.mul_lt_mul_of_pos_right
      (show 3+j<3+j.succ by omega) (show 0<n by omega)))
    rw [hu,mul_comm _ u] at h
    have h₄ : 4+j.succ ≤ u := Nat.lt_of_mul_lt_mul_right h
    rw [hu,mul_comm _ u]
    exact Nat.mul_le_mul_right _ h₄

theorem lower_unit {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (h : p+1=2*q)
    (hq' : a q = a (q-1)+1)
    (he : a (p^2) = (a p)^2) :
    3*a (q-1) ≤ a (p-1) := by
  have hp₃ : 3 ≤ p := by omega
  have hp' : 500000 < p := by
    by_contra! hn
    exact (A211384SquareBound.strict hp hp₃ hn).ne he.symm
  have hn : 210000000 ≤ q*(q-1) :=
    (show 210000000 ≤ 250000*249999 by decide).trans
      (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨K,hK⟩ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  rw [mul_comm _ K] at hK
  have ha := increasing (show q-1 < p-1 by omega)
  rw [hK] at ha ⊢
  have hK₀ : 1 < K := Nat.lt_of_mul_lt_mul_right
    (show 1*a (q-1) < K*a (q-1) by omega)
  apply Nat.mul_le_mul_right
  by_contra! hk
  have hx := OMA.A211384.prime_increment p hp₃ hp
  have hb := (A211384SquareInterval.equality hp hp₃
    (A211384GapDescent.equality hp hp₃ he) he).2.1
  rw [show K=2 by omega] at hK
  rw [hK,show a p+1=2*a q by omega] at hb
  have hl : a (q-1)*a q ≤ a (q*(q-1)) := by
    have hc : (a (q-1)).Coprime (a q) := by
      rw [hq',Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    exact Nat.le_of_dvd (positive _ (by omega)) (hc.mul_dvd_of_dvd_of_dvd
      (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_right ..)))
  have h₁ := gain hn 1
  have ht : (3+1)*(q*(q-1))=p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,
        h,show p-1=2*(q-1) by omega]
    ring
  rw [ht,hb] at h₁
  have hh := positive (q*(q-1)) (by omega)
  nlinarith only [hh,hl,h₁]

theorem lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p+1=2*q)
    (he : a (p^2) = (a p)^2) :
    3*a (q-1) ≤ a (p-1) := by
  have h₀ := hq.two_le
  by_cases ht : q=2
  · exact ((A211384SquareBound.strict hp (by omega) (by omega)).ne he.symm).elim
  exact lower_unit hp h₀ h (OMA.A211384.prime_increment q (by omega) hq) he

theorem no_double {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p+1=2*q)
    (he : a (p^2) = (a p)^2) : a p+1 ≠ 2*a q := by
  have h₀ := hq.two_le
  have h₁ := lower hp hq h he
  by_cases hq' : q=2
  · subst q
    exact ((A211384SquareBound.strict hp (by omega) (by omega)).ne he.symm).elim
  have h₂ : 0 < a (q-1) := positive _ (by omega)
  have a₁ := OMA.A211384.prime_increment p (by omega) hp
  have a₂ := OMA.A211384.prime_increment q (by omega) hq
  intro h₃
  linarith only [h₁,h₂,a₁,a₂,h₃]

theorem largest {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hr : r.Prime) (hs : a p+1=k*r) : r ≤ 16*k^2 :=
  (A211384Largest.bound hp hq hq₀ h he hr hs).resolve_right (no_double hp hq h he)

end A211384ExactThree
