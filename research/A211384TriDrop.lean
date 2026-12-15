import A211384TriSeed
import A211384TriFour

/-!
# A restricted prime drop is forced by every low doubling quotient
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

open A211384Global

variable {n N : ℕ}

theorem small_double (he : ¬SmallDrop N) (hn : 7≤n) (hl : 2*n<N) :
    3 ≤ mult 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! h
    have hv := Nat.le_antisymm (show mult 2 n≤2 by omega)
      (mult_lower (show 0<n by omega) 2)
    have h₀ := low_double hn hv
    have hw := ih (n-1) (by omega) (by omega) (by omega)
    have h₁ := (drop_two (by omega) hv hw).2.2.1
    have h₂ : ∃ p, p.Prime ∧ p∣n ∧ p≠2 := by
      by_contra! h'
      exact h₁ 2 _ Nat.prime_two (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (h' _))
    obtain ⟨p,hp,⟨d,hd⟩,h₃⟩ := h₂
    have bound (r s : ℕ) (hr : r.Prime) (hr' : r≠2) (hs : n=r*s) :
        s≤6 := by
      by_contra! hh
      have h₄ : s<n := by
        rw [hs]
        simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (show 0<s by omega)
      have h₅ := ih s h₄ hh (by omega)
      rw [hs,mul_comm r s] at hl hv
      have h₆ := small_mono he (.inl rfl) (show 1<s by omega) hr.pos
        (.inr (fun h => ((Nat.dvd_prime hr).mp h).elim (by omega) (by omega))) hl
      omega
    have h₄ := bound p d hp h₃ hd
    have h₅ := Nat.pos_of_mul_pos_left (show 0<p*d by omega)
    have h₆ : 7≤p := by
      by_contra! h'
      have := Nat.mul_le_mul (show p≤6 by omega) h₄
      omega
    have h₇ : d=2 := by
      have h₈ : d≠1 := by
        intro h'
        exact h₁ p 1 hp (by rw [hd,h',mul_one,pow_one])
      have h₉ : d≠4 := by
        intro h'
        rw [hd,h',mul_comm p 4] at hl hv
        have h₁₀ := small_mono he (.inl rfl) (show 1<4 by decide) hp.pos
          (.inr (fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega))) hl
        have h₁₁ : mult 2 4=3 := by decide +kernel
        omega
      by_contra! h'
      have h₁₀ : ∃ r : ℕ, r.Prime ∧ r∣d ∧ r≠2 := by
        rcases (show d=3 ∨ d=5 ∨ d=6 by omega) with h|h|h <;> rw [h] <;>
          first | exact ⟨3,by decide,by decide,by decide⟩ | exact ⟨5,by decide,by decide,by decide⟩
      obtain ⟨r,hr,⟨s,hs⟩,hr'⟩ := h₁₀
      have hh := bound r (p*s) hr hr' (by rw [hd,hs,mul_left_comm p])
      have hh' := Nat.le_mul_of_pos_right p (Nat.pos_of_mul_pos_left (show 0<r*s by omega))
      omega
    rw [hd,h₇,mul_comm p 2] at hv hw hl
    have h₈ := (twice_prime hp (by omega) hv hw).2.2.2.2.1
    have h₉ := Nat.mul_le_mul_right (a p) (small_triple he h₆ (by omega))
    rw [←mult_eq] at h₉
    rcases (twice_prime hp (by omega) hv hw).1 with h'|h' <;> rw [h'] at h₈ <;> omega

theorem low_drop (hn : 7≤n) (hv : mult 2 n=2) : SmallDrop (2*n+1) := by
  by_contra he
  have := small_double he hn (by omega)
  omega

theorem low_strong (hn : 7≤n) (hv : mult 2 n=2) (hl : 2*n<N) : StrongPrimeDrop N := by
  by_contra he
  have := small_double (fun h => he (to_strong h)) hn hl
  omega

end A211384Tri
#print axioms A211384Tri.small_double
#print axioms A211384Tri.low_drop
#print axioms A211384Tri.low_strong
