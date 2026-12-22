import A211384Track22FinitePowerAll
import A211384Track22FinitePowerSplit
import A211384Track22FinitePowerGeometric

/-!
# The remaining exponent at an odd prime power

The conclusion uses the original array sequence. Both extra
bounds refer to the actual square jump, without guessing its value.
-/

namespace A211384Rounding.PowerLoss

variable {p r t s m i k x n g d e b u z : ℕ}

theorem even_descent (hp : p.Prime) (hp₇ : 7 ≤ p)
    (hr : r.Prime) (hs : a (p^k) = r^s)
    (hu : a (p^k) = a (p^k-1)+1) (hk : 2 < k) (he : 2 ∣ k) :
    Earlier (p^k) := by
  have h₀ := divides (Nat.pow_dvd_pow p hk.le)
  have h₁ := divides (Nat.pow_dvd_pow p (show 1 ≤ k by omega))
  rw [pow_one] at h₁
  rw [hs] at h₀ h₁
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp h₁
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hr).mp h₀
  obtain ⟨g,m,hg,hd,_,ha,hb⟩ := square_gap hp (by omega) hr ht hv
  have hv₁ := divides (Nat.pow_sub_one_dvd_pow_sub_one p he)
  have hd₁ := Nat.dvd_trans (show g ∣ a (p^2-1) from ⟨_,hb⟩) hv₁
  have hd₂ := Nat.dvd_trans hd (divides (dvd_pow_self p (by omega : k ≠ 0)))
  rw [hu] at hd₂
  have h := Nat.dvd_one.mp ((Nat.dvd_add_iff_right hd₁).mpr hd₂)
  rw [h,Nat.one_mul] at ha hb
  have := positive (Nat.pow_pos (n:=2) hp.pos)
  exact earlier_square hp₇ (Nat.pow_lt_pow_right hp.one_lt hk) (by omega)

theorem first_power (hp : p.Prime) (hp₇ : 7 ≤ p) (hk : 3 ≤ k)
    (hr : r.Prime) (hs : a (p^k) = r^s)
    (hu : a (p^k) = a (p^k-1)+1) (hn : ¬ Earlier (p^k)) :
    ∃ i m g z : ℕ, k=2*i+1 ∧ 2 ≤ m ∧ 1 < g ∧ g ∣ a p ∧
      a (p^2) = g * a p^m ∧ a (p^2) = a (p^2-1)+g ∧
      a (p^k) = a p^z ∧ m*i+2 ≤ z ∧
      (5 ≤ k → g = a p → m*i+3 ≤ z) ∧
      (¬ k.Prime → a p < g^2 → m*i+3 ≤ z) := by
  have hodd : ¬ 2 ∣ k := fun h => hn (even_descent hp hp₇ hr hs hu hk h)
  obtain ⟨i,hi,he⟩ : ∃ i, 1 ≤ i ∧ k=2*i+1 := ⟨k/2,by omega,by omega⟩
  have h₀ := divides (Nat.pow_dvd_pow p (by omega : 2 ≤ k))
  have h₁ := divides (dvd_pow_self p (by omega : k ≠ 0))
  rw [hs] at h₀ h₁
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp h₁
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hr).mp h₀
  obtain ⟨g,m,hg,hd,hm,ha,hb⟩ := square_gap hp (by omega) hr ht hv
  have hj : a (p^2) = a (p^2-1)+g := by
    rw [hb,Nat.mul_sub,Nat.mul_one,← ha]
    have := Nat.le_mul_of_pos_right g (Nat.pow_pos (n:=m) (positive hp.pos))
    omega
  have hg₁ : 1 < g := by
    by_contra! h
    exact hn (earlier_square hp₇ (Nat.pow_lt_pow_right hp.one_lt (by omega)) (by omega))
  obtain ⟨z,hz⟩ := power_at_unit hp (by omega) hr ht hs hu
  refine ⟨i,m,g,z,he,hm,hg₁,hd,ha,hj,hz,?_⟩
  subst k
  have hl (w : ℕ) (h : a p^w ≤ a (p^(2*i+1))) : w ≤ z :=
    (Nat.pow_le_pow_iff_right (hp.one_lt.trans (above hp.one_lt))).mp (h.trans_eq hz)
  refine ⟨hl _ (odd_gain hp hp₇ hr ht hg hm hd ha hb hi hs hu hn),?_,?_⟩
  · intro hk' he'
    exact hl _ (odd_full_gain hp (by omega) hr ht hg hm hd ha hb (by omega) hs hu he')
  · intro hc hl'
    exact hl _ (extra_gain hp (by omega) hr ht hg hm hd ha hb hi hs hu hc hl')

theorem first_power_original (hp : p.Prime) (hp₇ : 7 ≤ p) (hk : 3 ≤ k)
    (hr : r.Prime) (hs : OMA.S_oeis_a211384.a (p^k) = r^s)
    (hu : OMA.S_oeis_a211384.a (p^k) = OMA.S_oeis_a211384.a (p^k-1)+1) :
    Earlier (p^k) ∨ ∃ i m g z : ℕ, k=2*i+1 ∧ 2 ≤ m ∧ 1 < g ∧
      g ∣ OMA.S_oeis_a211384.a p ∧
      OMA.S_oeis_a211384.a (p^2) = g * OMA.S_oeis_a211384.a p^m ∧
      OMA.S_oeis_a211384.a (p^2) = OMA.S_oeis_a211384.a (p^2-1)+g ∧
      OMA.S_oeis_a211384.a (p^k) = OMA.S_oeis_a211384.a p^z ∧ m*i+2 ≤ z ∧
      (5 ≤ k → g = OMA.S_oeis_a211384.a p → m*i+3 ≤ z) ∧
      (¬ k.Prime → OMA.S_oeis_a211384.a p < g^2 → m*i+3 ≤ z) := by
  by_cases hn : Earlier (p^k)
  · exact Or.inl hn
  simp only [← a_eq] at hs hu ⊢
  exact Or.inr (first_power hp hp₇ hk hr hs hu hn)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.first_power_original
