import A211384Descent

/-!
# Adjacent exact products along the multiples of a prime in A211384

If a(i p) = a(i) a(p) at an odd prime i < p and the previous
multiple is at least its product, there is only one multiple of
a(i−1) strictly between the terms at i(p−1) and i p.
When i−1 divides p−1, this forces a unit step at i p. When i is
large compared to p, it forces a divisibility involving a(p+1).
-/

namespace A211384SquareRatios
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1000000

private theorem left {i p : ℕ} (hp : p.Prime) (hi : i.Prime)
    (h3 : 3 ≤ i) (hlt : i < p)
    (hprev : a (i-1)*a p ≤ a ((i-1)*p))
    (hupper : a (i*p) ≤ a i*a p) :
    a (i*(p-1)) = a i*a (p-1) := by
  have hq := OMA.A211384.prime_increment p (by omega) hp
  have ht := OMA.A211384.prime_increment i h3 hi
  have hi' : i < p-1 := by
    have h₁ := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have h₂ := Nat.odd_iff.mp (hi.odd_of_ne_two (by omega))
    omega
  have h₀ := increasing hi'
  have h₁ := hprev.trans_lt (increasing (show (i-1)*p < i*(p-1) by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
    have : p ≤ i*p := Nat.le_mul_of_pos_left _ hi.pos
    omega))
  have h₂ := (increasing (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hi.pos)).trans_le hupper
  obtain ⟨k,hk⟩ := term_dvd (dvd_mul_left (p-1) i)
  have h₃ := Nat.lt_of_mul_lt_mul_left (show a (p-1)*a (i-1) < a (p-1)*k by
    rw [← hk,mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : a (p-1) ≤ a p)).trans_lt h₁)
  have h₄ := Nat.lt_of_mul_lt_mul_left (show a (p-1)*k < a (p-1)*(a i+1) by
    rw [← hk]
    apply h₂.trans
    rw [hq,mul_add,mul_add,mul_one,mul_one,mul_comm (a i)]
    omega)
  rw [hk,show k = a i by omega,mul_comm]

private theorem unique {w Y b : ℕ} (hw : 0 < w)
    (hl : (w+1)*Y < b) (hu : b < (w+1)*(Y+1)) (hd : w ∣ b) :
    b = w*(Y+1+Y/w) := by
  obtain ⟨k,hk⟩ := hd
  rw [add_mul,one_mul,hk] at hl
  rw [mul_add,mul_one,add_mul,one_mul,hk] at hu
  have ht := Nat.div_add_mod Y w
  have hm := Nat.mod_lt Y hw
  have h₁ := Nat.lt_of_mul_lt_mul_left (show w*(Y+Y/w) < w*k by rw [mul_add]; omega)
  have h₂ := Nat.lt_of_mul_lt_mul_left
    (show w*k < w*(Y+1+Y/w+1) by simp only [mul_add,mul_one]; omega)
  rw [hk,show k=Y+1+Y/w by omega]

theorem forced {i p n : ℕ} (hp : p.Prime) (hi : i.Prime)
    (h3 : 3 ≤ i) (hlt : i < p)
    (hprev : a (i-1)*a p ≤ a ((i-1)*p))
    (hupper : a (i*p) ≤ a i*a p)
    (hl : i*(p-1) < n) (hu : n < i*p) (hd : i-1 ∣ n) :
    a n = a (i-1)*(a p+a (p-1)/a (i-1)) := by
  have hl' := increasing hl
  rw [left hp hi h3 hlt hprev hupper] at hl'
  have hu' := (increasing hu).trans_le hupper
  rw [OMA.A211384.prime_increment i h3 hi] at hl' hu'
  rw [OMA.A211384.prime_increment p (by omega) hp] at hu' ⊢
  exact unique (positive _ (by omega)) hl' hu' (term_dvd hd)

theorem descent {i p : ℕ} (hp : p.Prime) (hi : i.Prime)
    (h3 : 3 ≤ i) (hlt : i < p)
    (hprev : a (i-1)*a p ≤ a ((i-1)*p))
    (he : a (i*p) = a i*a p) (hd : i-1 ∣ p-1) :
    a (i*p) = a (i*p-1)+1 := by
  have h₁ : i*p-1 = (i-1)*p + (p-1) := by
    rw [Nat.sub_mul,one_mul]
    have : p ≤ i*p := Nat.le_mul_of_pos_left _ hi.pos
    omega
  have h₂ : i-1 ∣ i*p-1 := by rw [h₁]; exact dvd_add (dvd_mul_right ..) hd
  have h₃ : i*(p-1) < i*p-1 := by
    rw [Nat.mul_sub,mul_one]
    have : i ≤ i*p := Nat.le_mul_of_pos_right _ hp.pos
    omega
  have h₄ : i*p-1 < i*p := by have := Nat.mul_pos hi.pos hp.pos; omega
  rw [forced hp hi h3 hlt hprev he.le h₃ h₄ h₂,he,OMA.A211384.prime_increment i h3 hi,
    mul_add,Nat.mul_div_cancel' (term_dvd hd),add_mul,one_mul]
  have := OMA.A211384.prime_increment p (by omega) hp
  omega

theorem successor {i p : ℕ} (hp : p.Prime) (hi : i.Prime)
    (h3 : 3 ≤ i) (hlt : i < p)
    (hprev : a (i-1)*a p ≤ a ((i-1)*p))
    (hupper : a (i*p) ≤ a i*a p) (hhalf : p+1 < 2*i) :
    a ((i-1)*(p+1)) = a (i-1)*(a p+a (p-1)/a (i-1)) ∧
    a (p+1) ∣ a (i-1)*(a p+a (p-1)/a (i-1)) := by
  have h₁ : (i-1)*(p+1) = i*p-p+(i-1) := by
    rw [mul_add,mul_one,Nat.sub_mul,one_mul]
  have h₂ : i*(p-1) < (i-1)*(p+1) := by
    rw [h₁,Nat.mul_sub,mul_one]
    have : p ≤ i*p := Nat.le_mul_of_pos_left _ hi.pos
    omega
  have h₃ : (i-1)*(p+1) < i*p := by
    have : p ≤ i*p := Nat.le_mul_of_pos_left _ hi.pos
    omega
  have h := forced hp hi h3 hlt hprev hupper h₂ h₃ (dvd_mul_right ..)
  exact ⟨h,h ▸ term_dvd (dvd_mul_left (p+1) (i-1))⟩

/-- For a prime value at p the lower product bound holds for every k < p. -/
theorem product_dvd {k p : ℕ} (hk : 0 < k) (hlt : k < p) (hx : (a p).Prime) :
    a k*a p ∣ a (k*p) := by
  have hc := hx.coprime_iff_not_dvd.mpr
    (show ¬ a p ∣ a k from fun h => (increasing hlt).not_ge (Nat.le_of_dvd (positive k hk) h))
  exact hc.symm.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))

/-- Exact equality at p(p−1) propagates to all k whose values lie
in the top half of the prefix through p−1, regardless of large jumps. -/
theorem propagate {k p : ℕ} (hp : p.Prime) (hx : (a p).Prime)
    (hc : a (p*(p-1)) = a (p-1)*a p)
    (hk : 0 < k) (hlt : k < p) (hs : a (p-1) ≤ 2*a k) :
    a (k*p) = a k*a p := by
  rcases eq_or_lt_of_le (show k ≤ p-1 by omega) with he|ht
  · rw [he,mul_comm (p-1)]
    exact hc
  obtain ⟨r,hr⟩ := product_dvd hk hlt hx
  have hv := increasing (Nat.mul_lt_mul_of_pos_right ht hp.pos)
  rw [hr,mul_comm (p-1),hc] at hv
  have hu := hv.trans_le (Nat.mul_le_mul_right (a p) hs)
  rw [mul_assoc 2,mul_comm 2] at hu
  have hr2 := Nat.lt_of_mul_lt_mul_left hu
  have hr0 := positive (k*p) (Nat.mul_pos hk hp.pos)
  rw [hr] at hr0
  have hr1 := Nat.pos_of_mul_pos_left hr0
  rwa [show r = 1 by omega,mul_one] at hr

theorem smaller {i p : ℕ} (hp : p.Prime) (hx : (a p).Prime)
    (hc : a (p*(p-1)) = a (p-1)*a p)
    (hi : i.Prime) (h3 : 3 ≤ i) (hlt : i < p)
    (hs : a (p-1) ≤ 2*a i) (hd : i-1 ∣ p-1) :
    a (i*p) = a (i*p-1)+1 := by
  have hprev := Nat.le_of_dvd
    (positive _ (Nat.mul_pos (by omega : 0 < i-1) hp.pos))
    (product_dvd (by omega) (by omega) hx)
  exact descent hp hi h3 hlt hprev (propagate hp hx hc hi.pos hlt hs) hd

theorem failure {i p : ℕ} (hp : p.Prime) (hx : (a p).Prime)
    (hc : a (p*(p-1)) = a (p-1)*a p)
    (hi : i.Prime) (h3 : 3 ≤ i) (hlt : i < p)
    (hs : a (p-1) < 2*a (i-1)) :
    a ((i-1)*(p+1)) = a (i-1)*(a p+1) ∧
    a ((i-1)*(p+1)) < a (i-1)*a (p+1) ∧
    a (p+1) ∣ a (i-1)*(a p+1) := by
  have hw := positive (i-1) (by omega)
  have hhalf : p+1 < 2*i := by
    by_contra! h
    have hd := term_dvd (dvd_mul_left (i-1) 2)
    obtain ⟨r,hr⟩ := hd
    have h₁ := increasing (show i-1 < 2*(i-1) by omega)
    have h₂ := increasing.monotone (show 2*(i-1) ≤ p-1 by omega)
    rw [hr] at h₁ h₂
    have hr' := Nat.lt_of_mul_lt_mul_left (show a (i-1)*1 < a (i-1)*r by omega)
    have := Nat.mul_le_mul_left (a (i-1)) (show 2 ≤ r by omega)
    omega
  have hprev := Nat.le_of_dvd
    (positive _ (Nat.mul_pos (by omega : 0 < i-1) hp.pos))
    (product_dvd (by omega) (by omega) hx)
  have hs' : a (p-1) ≤ 2*a i := by have := increasing (show i-1 < i by omega); omega
  obtain ⟨he,hd⟩ := successor hp hi h3 hlt hprev (propagate hp hx hc hi.pos hlt hs').le hhalf
  have hv : a (p-1)/a (i-1) = 1 := by
    have h₁ := (Nat.le_div_iff_mul_le hw).mpr
      (show 1*a (i-1) ≤ a (p-1) by rw [one_mul]; exact (increasing (by omega)).le)
    have h₂ := (Nat.div_lt_iff_lt_mul hw).mpr hs
    omega
  rw [hv] at he hd
  have ho : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
  have hne := OMA.A211384.even_after_prime (p+1) (by omega) ho (by simpa using hp)
  rw [Nat.add_sub_cancel] at hne
  have hh := increasing (show p < p+1 by omega)
  exact ⟨he,he.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hw),hd⟩

end A211384SquareRatios
