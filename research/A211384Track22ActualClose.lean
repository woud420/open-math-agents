import A211384Track22Growth
import Mathlib.Data.Nat.Prime.Factorial

/-!
# A small certificate for exact terms from prime cofactors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- On small inputs, primality can be checked using one factorial gcd. -/
def primeCheck (m : ℕ) : Bool :=
  1 < m && m ≤ 4096 && Nat.gcd m (Nat.factorial (min (m-1) 64)) == 1

theorem prime_sound (h : primeCheck x = true) : x.Prime := by
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hx,hu⟩,hc⟩ := h
  by_contra hp
  have hh := Nat.minFac_prime (by omega : x ≠ 1)
  have hm := Nat.minFac_sq_le_self (by omega : 0 < x) hp
  have hl : x.minFac ≤ 64 := by
    by_contra! hg
    have : 4225 ≤ x.minFac^2 := Nat.pow_le_pow_left hg 2
    omega
  have hr : x.minFac < x := by
    have hk := Nat.le_of_dvd (by omega : 0 < x) (Nat.minFac_dvd x)
    exact Nat.lt_of_le_of_ne hk (fun he => hp (he ▸ hh))
  have hd := hh.dvd_factorial.mpr (show x.minFac ≤ min (x-1) 64 by omega)
  have he := Nat.dvd_gcd (Nat.minFac_dvd x) hd
  rw [hc] at he
  exact hh.not_dvd_one he

/-- Each proposed prime factor is checked independently. Returning zero rejects. -/
def pitchCheck (hint f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,m =>
    if hint m == 0 then
      if primeCheck m then f (n/m) else 0
    else if primeCheck (hint m) && m % hint m == 0 then
      Nat.lcm (f (n/hint m)) (pitchCheck hint f n k (m/hint m))
    else 0

theorem pitch_spec {hint f : ℕ → ℕ} (hn : 0 < n)
    (hf : ∀ i, 0 < i → i < n → f i = a i) (hd : x ∣ n)
    (hh : pitchCheck hint f n k x ≠ 0) :
    pitchCheck hint f n k x ∣ modulus n ∧
      ∀ p : ℕ, p.Prime → p ∣ x → a (n/p) ∣ pitchCheck hint f n k x := by
  have base (r : ℕ) (hr : r.Prime) (he : r ∣ n) :
      f (n/r) = a (n/r) ∧ a (n/r) ∣ modulus n := by
    have hl := Nat.div_lt_self hn hr.one_lt
    have hu := Nat.div_pos (Nat.le_of_dvd hn he) hr.pos
    exact ⟨hf _ hu hl,(part_spec n n _).mp (Nat.dvd_refl _) _ hu hl (Nat.div_dvd_of_dvd he)⟩
  induction k generalizing x with
  | zero => exact False.elim (hh rfl)
  | succ k ih =>
    rw [pitchCheck] at hh ⊢
    split at hh
    · rename_i hs
      rw [if_pos hs]
      split at hh
      · rename_i he
        have hp := prime_sound he
        obtain ⟨h₁,h₂⟩ := base x hp hd
        rw [if_pos he,h₁]
        exact ⟨h₂,fun p hpr hdv => by
          rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hdv]⟩
      exact False.elim (hh rfl)
    · rename_i hs
      rw [if_neg hs]
      split at hh
      · rename_i he
        rw [if_pos he]
        simp only [Bool.and_eq_true] at he
        obtain ⟨hp,hm⟩ := he
        have hp' := prime_sound hp
        have hm' := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)
        obtain ⟨h₁,h₂⟩ := base _ hp' (hm'.trans hd)
        have h₃ := (Nat.div_dvd_of_dvd hm').trans hd
        obtain ⟨ha,hb⟩ := ih h₃ (fun h => hh (Nat.lcm_eq_zero_iff.mpr (.inr h)))
        rw [h₁]
        refine ⟨Nat.lcm_dvd h₂ ha,?_⟩
        intro p hpr hpd
        rw [←Nat.mul_div_cancel' hm'] at hpd
        rcases hpr.dvd_mul.mp hpd with hl|hr
        · rw [(Nat.prime_dvd_prime_iff_eq hpr hp').mp hl]
          exact Nat.dvd_lcm_left ..
        exact (hb _ hpr hr).trans (Nat.dvd_lcm_right ..)
      exact False.elim (hh rfl)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prime_sound
#print axioms A211384Rounding.LastFall.pitch_spec
