import A211384GrowthTripleHighTri
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 1200000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

private theorem high_semiprime {b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≤ b) (hq' : q ≤ b) : M (p*q) ≤ a b^3 := by
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos))
    ((semi_upper hp hq).trans (Nat.lcm_dvd_mul ..))
  have h₆ := h₅.trans (Nat.mul_le_mul (increasing.monotone hp') (increasing.monotone hq'))
  rw [←sq] at h₆
  exact h₆.trans (Nat.pow_le_pow_right (pos b (by have := hp.pos;omega)) (by decide))

private theorem high_initial : 2^36 ≤ a 12000 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem high_double (he : ¬Decrease N) (hn : 12000≤n) (hl : 2*n<N) :
    2^36 ≤ mult 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n≤2500000
    · exact wide_seed hn hu
    by_contra! h
    have h₀ := ih (n-1) (by omega) (by omega) (by omega)
    have h₁ := Nat.mul_le_mul_right (a (n-1)) h₀
    have h₂ := Nat.mul_le_mul_right (a n) (show mult 2 n ≤2^36-1 by omega)
    rw [←mult_eq] at h₁ h₂
    have h₃ := increasing (show 2*(n-1) < 2*n by omega)
    have ha : ∀ q z : ℕ, q.Prime → q≠2 → n=q*z → z<12000 := by
      intro q z hq hr hz
      by_contra! hs
      have h₄ : z<n := by
        rw [hz]
        simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (show 0<z by omega)
      have h₅ := ih z h₄ hs (by omega)
      rw [hz,mul_comm q z] at h hl
      exact h.not_ge (h₅.trans (small_mono (small he) (.inl rfl) (by omega) hq.pos
        (.inr (fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)) hl))
    have h₄ := greedy n (by omega)
    rcases high_modulus (by omega : 2500000<n) ha with ⟨m,hm,hb⟩|⟨p,q,hp,hq,hp₀,hq₀,hh⟩|hp
    · have h₅ := Nat.mul_le_mul_right (a m) (high_triple he (n:=m) (by omega) (by omega))
      rw [←mult_eq] at h₅
      have h₆ := increasing (show 3*m < 2*n by omega)
      omega
    · have h₆ := high_semiprime (b:=48000) hp hq (by omega) (by omega)
      rw [←hh] at h₆
      have h₈ := (Nat.mul_le_mul_left (2^128) h₆).trans high_ratio
      have h₉ := increasing (show 1664100<n by omega)
      omega
    have h₅ := OMA.A211384.prime_increment n (by omega) hp
    have h₇ := increasing.monotone (show 12000≤n-1 by omega)
    have h₈ := high_initial
    omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.high_double
