import A211384UniversalData59
import A211384UniversalData73
import A211384UniversalData109

/-!
# Removing the residual mixed powers when n is 750-smooth
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth A211384Edge
set_option maxHeartbeats 8000000

variable {n d k : ℕ}

private theorem via17 (hk : 3≤k) (hn : n=17*73^k+1)
    (ha : (a n).Coprime (a (n-1))) : False := by
  have h₁ := (show (73:ℕ)≡1 [MOD 18] by decide).pow k
  have h₂ := (h₁.mul_left 17).add_right 1
  rw [one_pow,mul_one,show 17+1=18 by decide] at h₂
  have h₃ : 18∣n := by rw [hn];exact Nat.dvd_of_mod_eq_zero h₂
  have h₄ : 5∣a (73^3) := by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel
  have h₅ : 73^3∣n-1 := by
    rw [hn,Nat.add_sub_cancel];exact dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _
  exact absurd (Nat.eq_one_of_dvd_coprimes ha
    ((show 5∣a 18 by decide +kernel).trans (term_dvd h₃))
    (h₄.trans (term_dvd h₅))) (by decide)

theorem mixed_previous (hu : Bad n) (he : 2∣n) (h₆ : 6∣a n)
    (hj : 5*a (n-2) < 4*a (n-1)) (hs : Smooth 126 (n-1)) :
    n%12=6 ∧ A211384GreedyTable.Fifth.Large 750 n := by
  have hr := smooth_previous hu he h₆ hj hs
  have hl : 5000000 < n := lt_of_not_ge fun h => bounded _ h hu
  have h₀ := (reset_of_jump (by omega) hu.2.2.2.2 h₆ hj).2.2
  have ha : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  refine ⟨hr,large_iff.mpr ?_⟩
  intro hg
  have h₁ : Smooth 113 (n-1) := by
    intro p hp hd
    have := hs p hp hd
    by_contra! h;interval_cases p <;> contradiction
  obtain ⟨p,hp,k,c,hk,hc,h⟩ := shape113 oddClosedFast113 (by omega) (by omega) h₁ h₀
  rcases hc with rfl|hc
  · rw [one_mul] at h
    have hp' : p.Prime := by simp at hp;rcases hp with rfl|rfl|rfl <;> decide
    exact no_previous_power (by omega) hu.2.2.2.2 h₆ hj (by omega) hp' k h
  simp at hp
  rcases hp with rfl|rfl|rfl
  · have hc' : c=101 := by simpa [allowed113] using hc
    subst c
    exact excludeMixed59 hk (by omega) ha hl.le hg hr
  · have hc' : c=17 ∨ c=41 := by simpa [allowed113] using hc
    rcases hc' with rfl|rfl
    · exact via17 hk (by omega) ha
    exact excludeMixed73 hk (by omega) ha hl.le hg hr
  have hc' : c=113 := by simpa [allowed113] using hc
  subst c
  exact excludeMixed109 hk (by omega) ha hl.le hg hr

theorem smooth_limit (hu : Bad n) (he : 2∣n) (h₆ : 6∣a n)
    (hs : Smooth 126 (n-1)) (h : Smooth 750 n) :
    4*a n ≤ 5*a (n-2)+4 := by
  have := hu.2.2.2.2
  by_contra! hj
  exact large_iff.mp (mixed_previous hu he h₆ (by omega) hs).2 h

theorem smooth_double (hd : 3 ≤ d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hs : Smooth 126 (2*d-1)) (h : Smooth 750 d) :
    8*a d ≤ 5*(mult 2 (d-1)*a (d-1))+4 := by
  have h₀ : Smooth 750 (2*d) := by
    intro p hp hd
    rcases hp.dvd_mul.mp hd with h'|h'
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'];decide
    exact h p hp h'
  have h₁ := even_three (dvd_mul_right 2 d)
  have h₂ : 6∣a (2*d) := by rw [mult_eq 2 d,hv] at h₁ ⊢; omega
  have h₃ := smooth_limit hu (by omega) h₂ hs h₀
  rw [mult_eq 2 d,hv,show 2*d-2=2*(d-1) by omega,mult_eq 2 (d-1)] at h₃
  omega

end A211384Universal
#print axioms A211384Universal.mixed_previous
#print axioms A211384Universal.smooth_double
