import A211384EdgeUnaligned
import A211384GlobalFiltered
import A211384GlobalOddReduce

/-!
# A large jump before an even counterexample

A multiple of four, or an even index coprime to three, needs a prime
factor above 126 in its predecessor. The size of the even index and
the multiplicities at the predecessor are unrestricted.
-/
namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth A211384Edge
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000
variable {n d k p c : ℕ}

private theorem reduced (hs : Smooth 126 d) : Smooth 113 d := by
  intro p hp hd
  have := hs p hp hd
  by_contra! h
  interval_cases p <;> contradiction

private theorem mixed_mod (hp : p≡1 [MOD 12]) (hc : c≡5 [MOD 12]) :
    (c*p^k+1)%12=6 := by
  have h := (hc.mul (hp.pow k)).add_right 1
  rw [one_pow,mul_one] at h
  exact h

private theorem mixed59 (hk : 3 ≤ k) (he : n-1=101*59^k) (hl : 1 ≤ n)
    (ha : (a n).Coprime (a (n-1))) : n%12=6 := by
  have h₀ : 7∣a (101*59) := by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel
  have h₁ : 101*59∣n-1 := by
    rw [he];exact Nat.mul_dvd_mul_left _ (dvd_pow_self 59 (by omega))
  have h₂ : ¬5∣n := fun hd => absurd (Nat.eq_one_of_dvd_coprimes ha
    ((show 7∣a 5 by decide).trans (term_dvd hd)) (h₀.trans (term_dvd h₁))) (by decide)
  have h := (((show 59^2≡1 [MOD 60] by decide).pow (k/2)).mul_left
    (59^(k%2))).mul_left 101
  rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h
  have h₃ : n=101*59^k+1 := by omega
  have h₄ : n%60=(101*59^(k%2)+1)%60 := by rw [h₃];exact h.add_right 1
  rcases (show k%2=0 ∨ k%2=1 by omega) with h|h <;> rw [h] at h₄ <;> norm_num at h₄ <;> omega

theorem smooth_previous (hu : Bad n) (he : 2∣n) (h₆ : 6∣a n)
    (hj : 5*a (n-2) < 4*a (n-1)) (hs : Smooth 126 (n-1)) :
    n%12=6 := by
  have hl : 5000000 < n := lt_of_not_ge fun h => bounded _ h hu
  have h₀ := (reset_of_jump (by omega) hu.2.2.2.2 h₆ hj).2.2
  obtain ⟨p,hp,k,c,hk,hc,h⟩ := shape113 oddClosedFast113 (by omega)
    (by omega) (reduced hs) h₀
  rcases hc with rfl|hc
  · rw [one_mul] at h
    have hp' : p.Prime := by simp at hp;rcases hp with rfl|rfl|rfl <;> decide
    exact (no_previous_power (by omega) hu.2.2.2.2 h₆ hj (by omega) hp' k h).elim
  simp at hp
  rcases hp with rfl|rfl|rfl
  · have hc' : c=101 := by simpa [allowed113] using hc
    subst c
    exact mixed59 hk h (by omega) (by rw [hu.2.2.2.2];simp)
  · have hc' : c=17 ∨ c=41 := by simpa [allowed113] using hc
    rw [show n=c*73^k+1 by omega]
    exact mixed_mod (by decide) (by rcases hc' with rfl|rfl <;> decide)
  have hc' : c=113 := by simpa [allowed113] using hc
  rw [show n=c*109^k+1 by omega]
  exact mixed_mod (by decide) (by rw [hc'];decide)

theorem jump_previous (hu : Bad n) (he : 2∣n) (h₆ : 6∣a n)
    (hs : Smooth 126 (n-1)) (hr : n%12≠6) :
    4*a n ≤ 5*a (n-2)+4 := by
  have h := hu.2.2.2.2
  by_contra! hj
  exact hr (smooth_previous hu he h₆ (by omega) hs)

theorem double_previous (hd : 3 ≤ d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hs : Smooth 126 (2*d-1)) (hr : d%6≠3) :
    8*a d ≤ 5*(mult 2 (d-1)*a (d-1))+4 := by
  have h₁ := even_three (dvd_mul_right 2 d)
  have h₂ : 6∣a (2*d) := by rw [mult_eq 2 d,hv] at h₁ ⊢; omega
  have h₃ := jump_previous hu (by omega) h₂ hs (by omega)
  rw [mult_eq 2 d,hv,show 2*d-2=2*(d-1) by omega,mult_eq 2 (d-1)] at h₃
  omega

end A211384Universal
#print axioms A211384Universal.smooth_previous
#print axioms A211384Universal.jump_previous
#print axioms A211384Universal.double_previous
