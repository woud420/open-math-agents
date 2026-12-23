import A211384Track22RecoverScaleTwin

/-!
# A reset above twice the preceding term needs at least three prime factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.product_below (h : FirstTie n z x y)
    (hp : p.Prime) (hq : q.Prime) (hl : p*q < n) (hr : 300 ≤ p*q) :
    a p*a q ≤ 2*a (p*q-1) := by
  wlog hh : p ≤ q generalizing p q
  · rw [Nat.mul_comm,Nat.mul_comm p]
    exact this hq hp (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm]) (by omega)
  have hp₀ := hp.two_le
  have hq₀ := hq.two_le
  have ht : 2*q ≤ p*q := Nat.mul_le_mul_right q hp₀
  by_cases he : p=2
  · subst p
    have hv := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 50)
      (by omega : 3*50 ≤ q) hl
    have hg := binary_at_fifty
    have ha := Nat.mul_le_mul_right (a q) (by omega : 6 ≤ Q 2 q)
    rw [quot] at ha
    rw [show a 2=3 by decide]
    have hm := semi_mod twoPrime (prime_iff.mpr hq)
    rw [show a 2=3 by decide] at hm
    have hi := step_le (show 3 ≤ 2*q by omega)
    omega
  by_cases hd : p=3
  · subst p
    have hv := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 3)
      (by omega : 3*3 ≤ q) (by omega)
    have ha := Nat.mul_le_mul_right (a q) (by rw [show Q 2 3=3 by decide] at hv;omega : 4 ≤ Q 2 q)
    rw [quot] at ha
    rw [show a 3=4 by decide]
    have := term_mono (show 2*q ≤ 3*q-1 by omega)
    omega
  have h₀ : 6 ≤ q := by
    by_contra! hh'
    have := Nat.mul_le_mul (show p ≤ 5 by omega) (show q ≤ 5 by omega);omega
  have hv := Nat.Prime.eq_two_or_odd hp
  have hv' := Nat.Prime.eq_two_or_odd hq
  have odd : Odd (p*q) := (Nat.odd_iff.mpr (hv.resolve_left he)).mul (Nat.odd_iff.mpr (hv'.resolve_left (by omega)))
  obtain ⟨k,hk⟩ := odd
  have hb := (h.previous (by decide : 1 < 2) (by omega : 2*2 ≤ p)
    (by omega : 3*2 ≤ q) (by omega : k < n)
    (by rw [Nat.add_mul,Nat.one_mul];omega)).resolve_right (by omega)
  rw [show a 2=3 by decide] at hb
  have hu := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 3)
    (show 3*3 ≤ k by omega) (by omega)
  rw [show Q 2 3=3 by decide] at hu
  have ha := Nat.mul_le_mul_right (a k) hu
  rw [quot] at ha
  rw [show p*q-1=2*k by omega]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.product_below
