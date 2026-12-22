import A211384Track22FinitePowerSquareUpper

/-!
# Comparing against the jump at p+1

The estimate holds for composite X. It suffices to have
coprimality at s-1 and a small gap to s. When X is a prime
power and the gap is smaller than the base minus one, both
coprimalities follow.
-/

namespace A211384Rounding.PowerLoss

variable {p s i r k : ℕ}

theorem stride_forced (hp : p.Prime) (he : a (p^2) = a p^2) (hs : s.Prime)
    (hs₃ : 3 ≤ s) (hl : s < p) (ha : a p+1 < 2*a s)
    (hc : (a (s-1)).Coprime (a p)) (hd : a p-a s ≤ freePart p s) :
    stride p ∣ a p-a s := by
  obtain ⟨h₁,h₂⟩ := forced_pair he hs hs₃ hl ha hc hd
  have h₃ := plateau_neighbor hs hs₃ hl ha h₁ h₂
  have h₄ := Nat.dvd_sub (stride_prime hp (by omega) he) (stride_dvd hs hs₃ h₁ h₃ hp.pos)
  have h₅ := prime_step (prime_iff.mpr hs) hs₃
  have h₆ := strict_index hl
  rwa [show a p-1-a (s-1)=a p-a s by omega] at h₄

theorem next_not_one (hp : p.Prime) (hl : 11 ≤ p) (hn : ¬Earlier (p^2)) :
    a p+1 < a (p+1) := by
  have := increases p
  by_contra! hh
  have hd := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hnp : ¬(p+1).Prime := by
    intro h
    exact (by omega : p+1 ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp
      (by omega)).symm
  apply hn
  refine ⟨p+1,by nlinarith,by omega,hnp,by omega,by omega,?_⟩
  simpa only [a_eq,Nat.add_sub_cancel] using (show a (p+1) = a p+1 by omega)

theorem small_gap_bound (hp : p.Prime) (he : a (p^2) = a p^2) (hs : s.Prime)
    (hs₃ : 3 ≤ s) (hl : s < p) (ha : a p+1 < 2*a s)
    (hc : (a (s-1)).Coprime (a p)) (hd : (a p-a s)^2 ≤ a s)
    (hu : 11 ≤ p) (hn : ¬Earlier (p^2)) :
    a (p+1) ≤ (a p-a s)*(a (p+1)-(a p+1)) := by
  have hv := stride_forced hp he hs hs₃ hl ha hc (free_small hs.pos hl hd)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt (strict_index hl))
    (Nat.sub_pos_of_lt (next_not_one hp hu hn))) (stride_product hv)

theorem close_coprime (hr : r.Prime) (hx : a p = r^k) (hl : i < p)
    (hd : a p-a i < r) : (a i).Coprime (a p) := by
  by_cases he : k=0
  · rw [hx,he,pow_zero];exact Nat.coprime_one_right _
  have hp : r ∣ a p := by rw [hx];exact dvd_pow_self _ he
  have hc := hr.coprime_iff_not_dvd.mpr
    (fun ht => Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (strict_index hl)) hd
      (Nat.dvd_sub hp ht))
  rw [hx]
  exact hc.symm.pow_right _

theorem base_gap (hp : p.Prime) (he : a (p^2) = a p^2) (hs : s.Prime)
    (hs₃ : 3 ≤ s) (hl : s < p) (ha : a p+1 < 2*a s)
    (hr : r.Prime) (hx : a p = r^k) (hd : a p-a s+1 < r) :
    stride p ∣ a p-a s := by
  have h := prime_step (prime_iff.mpr hs) hs₃
  have h₀ := strict_index hl
  have h₁ := close_coprime hr hx (show s-1 < p by omega) (by omega)
  have h₂ := close_coprime hr hx hl (by omega)
  apply stride_forced hp he hs hs₃ hl ha h₁
  rw [freePart,h₂.gcd_eq_one,Nat.div_one]
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.small_gap_bound
#print axioms A211384Rounding.PowerLoss.base_gap
