import A211384Track22FinitePowerHalfGain

/-!
# Splitting an odd exponent at a proper divisor

Write X = a(p) and a(p²) = g X^m. A divisor of the odd exponent
aligns the predecessor on one side of the split. Hence the square's
factor g can be counted twice without losing an X^m.
-/

namespace A211384Rounding.PowerLoss

variable {p r t s m i j l b k v u x d g R : ℕ}

theorem odd_raw (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (ht₀ : 0 < t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1)) (hi : 1 ≤ i)
    (hs : a (p^(2*i+1)) ∣ r^s) :
    g * a p^(m*i+1) ≤ a (p^(2*i+1)) := by
  have hx' := Nat.dvd_trans (divides (Nat.pow_dvd_pow p
    (show 2*i ≤ 2*i+1 by omega))) hs
  have h₀ := even_gain hp hr ht ht₀ hg hm hg' ha hb hi hx'
  have h₁ := single_gain hp hp₃ hr ht ht₀ (Nat.pow_pos hp.pos) hx'
  have h₂ := (Nat.mul_le_mul_right (a p) h₀).trans h₁
  rw [← pow_succ p, Nat.mul_assoc,← pow_succ] at h₂
  exact h₂

theorem aligned_split (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hr : r.Prime) (hs : a (p^k) = r^s)
    (hu : a (p^k) = a (p^k-1)+1)
    (hb : 0 < b) (hd : b ∣ k) (he : l+b = k) :
    a (p^l) * a (p^b) ≤ a (p^k) := by
  have h₀ : p^l * p^b = p^k := by rw [← pow_add,he]
  have h₁ : 3 ≤ p^b := hp₃.trans (Nat.le_pow hb)
  have h₂ := aligned_test (Nat.pow_pos (n:=l) hp.pos) h₁ hr
    (h₀ ▸ hs : a (p^l * p^b) = r^s) (dvd_of_eq h₀)
    (Nat.pow_sub_one_dvd_pow_sub_one p hd) hu
  rw [h₀] at h₂
  exact Nat.le_of_dvd (positive (Nat.pow_pos hp.pos)) h₂

theorem split_gain (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (ht₀ : 0 < t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1))
    (hs : a (p^(2*i+1)) = r^s)
    (hu : a (p^(2*i+1)) = a (p^(2*i+1)-1)+1)
    (hj : 1 ≤ j) (hj' : j < i) (hd : 2*j+1 ∣ 2*i+1) :
    g^2 * a p^(m*i+1) ≤ a (p^(2*i+1)) := by
  let c := i-j
  have hc : c+j = i := Nat.sub_add_cancel hj'.le
  have hc₀ : 1 ≤ c := by omega
  have h₀ (e : ℕ) (h : e ≤ 2*i+1) : a (p^e) ∣ r^s := by
    rw [← hs]
    exact divides (Nat.pow_dvd_pow _ h)
  have hl := even_gain hp hr ht ht₀ hg hm hg' ha hb hc₀ (h₀ _ (by omega))
  have hh := odd_raw hp hp₃ hr ht ht₀ hg hm hg' ha hb hj (h₀ _ (by omega))
  have hv := aligned_split hp hp₃ hr hs hu (by omega) hd (show 2*c+(2*j+1)=2*i+1 by omega)
  have hw := (Nat.mul_le_mul hl hh).trans hv
  rw [Nat.mul_mul_mul_comm,← sq,← pow_add,← Nat.add_assoc,← Nat.mul_add,hc] at hw
  exact hw

theorem odd_divisor (hi : 1 ≤ i) (hc : ¬ (2*i+1).Prime) :
    ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ 2*j+1 ∣ 2*i+1 := by
  obtain ⟨d,hd,h₁,h₂⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hc
  have h₃ : ¬ 2 ∣ d := fun h => (show ¬ 2 ∣ 2*i+1 by omega) (Nat.dvd_trans h hd)
  exact ⟨d/2,by omega,by omega,by rwa [show 2*(d/2)+1=d by omega]⟩

theorem extra_gain (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1)) (hi : 1 ≤ i)
    (hs : a (p^(2*i+1)) = r^s)
    (hu : a (p^(2*i+1)) = a (p^(2*i+1)-1)+1)
    (hc : ¬ (2*i+1).Prime) (hlarge : a p < g^2) :
    a p^(m*i+3) ≤ a (p^(2*i+1)) := by
  have ht₀ : 0 < t := by
    have := above hp.one_lt
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  obtain ⟨j,hj,hj',hd⟩ := odd_divisor hi hc
  have h₀ := split_gain hp hp₃ hr ht ht₀ hg hm hg' ha hb hs hu hj hj' hd
  have h₁ := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlarge
    (Nat.pow_pos (positive hp.pos))) h₀
  rw [← pow_succ'] at h₁
  obtain ⟨z,hz⟩ := power_at_unit hp hp₃ hr ht hs hu
  have hz₁ := (Nat.pow_lt_pow_iff_right (hp.one_lt.trans (above hp.one_lt))).mp
    (h₁.trans_eq hz)
  rw [hz]
  exact Nat.pow_le_pow_right (positive hp.pos) hz₁

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.split_gain
#print axioms A211384Rounding.PowerLoss.extra_gain
