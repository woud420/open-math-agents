import A211384GreedyDoubleFactor

/-!
# The two adjacent doubling quotients must be distinct
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem two_factors {p : ℕ} (hp : p.Prime) (hp₀ : 5≤p)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2) :
    let B := mult 2 p
    let Z := mult 2 (p-1)
    let Y := a (p-1)
    3∣B ∧ 2≤Z ∧ B∣Y ∧ Z∣Y+2 ∧ Z<B ∧ B.gcd Z∣2 := by
  intro B Z Y
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : B∣Y := by
    have h : 2∣p-1 := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega);omega
    have h' := term_dvd (mul_dvd_mul h (dvd_refl p))
    rw [mul_comm (p-1),exact_start hp (by omega) ha,mult_eq 2 p] at h'
    exact Nat.dvd_of_mul_dvd_mul_right (pos p hp.pos) h'
  have h₂ : Z∣Y+2 := by
    have := double_dvd hp hp₀ hu ha
    rw [h₀] at this
    exact this
  have h₃ : 3∣B := prime_multiple hp (by omega)
  have h₄ : B.gcd Z∣2 := by
    simpa using Nat.dvd_sub ((Nat.gcd_dvd_right B Z).trans h₂)
      ((Nat.gcd_dvd_left B Z).trans h₁)
  have h₅ : 2≤Z := mult_lower (by omega) _
  have h₆ := Nat.le_of_dvd (pos _ (by omega : 0<p-1)) h₁
  have h₇ := increasing (show 2*(p-1)<2*p by omega)
  rw [mult_eq 2 (p-1),mult_eq 2 p,h₀,mul_add,mul_one] at h₇
  change Z*Y<B*Y+B at h₇
  refine ⟨h₃,h₅,h₁,h₂,?_,h₄⟩
  by_contra! h
  rcases h.eq_or_lt with h'|h'
  · rw [←h',Nat.gcd_self] at h₄
    exact (by decide : ¬(3∣2)) (h₃.trans h₄)
  have h₈ := Nat.mul_le_mul_right Y (show B+1≤Z by omega)
  rw [add_mul,one_mul] at h₈
  omega

#print axioms two_factors
end A211384Greedy
