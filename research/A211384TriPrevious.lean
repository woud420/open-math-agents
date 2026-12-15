import A211384TriReset

/-!
# Unaligned large jumps at a predecessor with repeated prime factors
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global

variable {n p q z : ℕ}

theorem two_base_previous (hn : 4 ≤ n) (hu : Bad n) (hd : 6∣a n) (hj : 5*a (n-2)<4*a (n-1))
    (hs : n-1=p*q*z) (h : TwoBases p q z) :
    (mult p z).gcd (mult q z)*mult p (q*z)=mult p z ∧
    (mult p z).Coprime 6 ∧ (mult q z).Coprime 6 ∧
    (mult p (q*z) < mult p z ∨
      ((mult p z).Coprime (mult q z) ∧ mult p (q*z)=mult p z)) := by
  obtain ⟨ha,_,hc⟩ := reset_of_jump hn hu.2.2.2.2 hd hj
  rw [hs] at ha hc
  have h₀ : a (p*z) ∣ a (p*q*z) := term_dvd (by rw [mul_right_comm]; exact dvd_mul_right ..)
  have h₁ : a (q*z) ∣ a (p*q*z) := term_dvd (by rw [mul_assoc]; exact dvd_mul_left ..)
  rw [mult_eq p z] at h₀
  rw [mult_eq q z] at h₁
  exact ⟨h.cross ha,hc.of_dvd_left ((dvd_mul_right ..).trans h₀),
    hc.of_dvd_left ((dvd_mul_right ..).trans h₁),h.obstruction ha⟩

theorem two_base_bound (hn : 4 ≤ n) (hu : Bad n) (hd : 6∣a n)
    (hs : n-1=p*q*z) (h : TwoBases p q z)
    (hh : mult p z < mult p (q*z) ∨
      (mult p z ≤ mult p (q*z) ∧ ¬(mult p z).Coprime (mult q z))) :
    4*a n ≤ 5*a (n-2)+4 := by
  by_contra! hj
  have := hu.2.2.2.2
  rcases (two_base_previous hn hu hd (by omega) hs h).2.2.2 with ht|⟨ht,he⟩
  · omega
  exact hh.elim (by omega) (fun hh => hh.2 ht)

theorem twenty_five_bound (hu : Bad n) (hd : 6∣a n) (hl : n-1 ≤ 2^128)
    (hq : q.Prime) (hs : n-1=25*q) : 4*a n ≤ 5*a (n-2)+4 := by
  have h₀ : 5000000 < n := lt_of_not_ge fun hh => bounded n hh hu
  have h₁ : TwoBases 5 q 5 := by
    refine ⟨by decide,hq,by decide,fun r hr hr' => .inl ?_⟩
    exact (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp hr'
  apply two_base_bound (by omega) hu hd (by omega : n-1=5*q*5) h₁
  have h₂ := forty_three (show 200 ≤ q*5 by omega) (by omega)
  have h₃ := h₂.trans_lt (increasing (show 4*(q*5)<5*(q*5) by omega))
  rw [mult_eq 5 (q*5)] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right h₃
  exact .inl (lt_trans (by decide +kernel : mult 5 5 < 43) h₄)

end A211384Edge
#print axioms A211384Edge.two_base_previous
#print axioms A211384Edge.two_base_bound
#print axioms A211384Edge.twenty_five_bound
