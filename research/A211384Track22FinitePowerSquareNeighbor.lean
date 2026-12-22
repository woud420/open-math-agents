import A211384Track22FinitePowerSquarePlateau

/-!
# Simultaneous common divisors

For every s in the upper half (including p), the term
at s-1 is a multiple of both Q(2,p) and the part of
a(2(p+1)) left after cancellation with X+1.
-/

namespace A211384Rounding.PowerLoss

variable {p i s t X : ℕ}

def neighbor (p : ℕ) : ℕ :=
  a (2*(p+1)) / Nat.gcd (a (2*(p+1))) (a p+1)

def stride (p : ℕ) : ℕ := Nat.lcm (Q 2 p) (neighbor p)

theorem square_endpoints (hp : p.Prime) (hl : 3 ≤ p) (he : a (p^2) = a p^2) :
    a ((p-1)*p) = a (p-1)*a p ∧ a ((p-1)*(p+1)) = a (p-1)*(a p+1) := by
  have ha := prime_step (prime_iff.mpr hp) hl
  have h₁ : (a p).Coprime (a (p-1)) := by
    rw [ha]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  refine ⟨prev_exact hp hl hp.pos h₁ (by rw [← sq,he,sq]),?_⟩
  have h₂ := sq_step (g:=1) (R:=a p) hp.one_lt (by decide)
    (hp.one_lt.trans (above hp.one_lt)) (by rw [Nat.one_mul])
    (by rw [Nat.one_mul,ha,Nat.add_sub_cancel]) (by rw [Nat.one_mul,he])
  rw [Nat.one_mul] at h₂
  have h₃ : (p-1)*(p+1) = p^2-1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,sq];omega
  rw [h₃,h₂,ha]
  simp only [sq,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem stride_dvd (hs : s.Prime) (hs₃ : 3 ≤ s)
    (h₁ : a ((s-1)*p) = a (s-1)*a p)
    (h₂ : a ((s-1)*(p+1)) = a (s-1)*(a p+1))
    (hp : 0 < p) : stride p ∣ a (s-1) := by
  have hd := orbit_even_pred (prime_iff.mpr hs) hs₃
  have ha := divides (Nat.mul_dvd_mul hd (dvd_refl p))
  have hb := divides (Nat.mul_dvd_mul hd (dvd_refl (p+1)))
  rw [h₁,← quot 2 p] at ha
  rw [h₂] at hb
  exact Nat.lcm_dvd (Nat.dvd_of_mul_dvd_mul_right (positive hp) ha)
    (reduced_dvd (by omega : 0 < a p+1) hb)

theorem stride_prime (hp : p.Prime) (hl : 3 ≤ p) (he : a (p^2) = a p^2) :
    stride p ∣ a p-1 := by
  obtain ⟨h₁,h₂⟩ := square_endpoints hp hl he
  rw [prime_step (prime_iff.mpr hp) hl,Nat.add_sub_cancel]
  exact stride_dvd hp hl h₁ h₂ hp.pos

theorem stride_common (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : a p+1 < 2*a s) : stride p ∣ a s-1 := by
  have h₁ := (plateau_start hx he hs hs₃ hl ha).1
  have h₂ := plateau_above hx he hs hs₃ hl ha
  rw [prime_step (prime_iff.mpr hs) hs₃,Nat.add_sub_cancel]
  exact stride_dvd hs hs₃ h₁ h₂ (by omega)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.stride_common
