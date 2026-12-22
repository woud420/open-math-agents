import A211384Track22FinitePowerOmitted

/-!
# A common divisor and a lower bound without exact products

For a general block, remove the common factor of Q c x with
a(p-1). The remaining quotient must divide the multiplier at
(p-1)x, even if the right endpoint is far above its lower bound.
-/

namespace A211384Rounding.PowerLoss

variable {p q n x y d w c : ℕ}

theorem ExactFactors.universal (h : ExactFactors n)
    (hp : p.Prime) (hd : p ∣ n) (hl : p < n)
    (hq : q.Prime) (he : q ∣ n) : Q 2 p ∣ a (q-1) := by
  by_cases hh : p = q
  · subst q
    have ht := h.double hd hl
    rwa [prime_step (prime_iff.mpr hp) (h.large hp hd),Nat.add_sub_cancel] at ht
  have hc := (hp.coprime_iff_not_dvd.mpr (by
    intro hdiv
    exact hh ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv))).symm
  have hq₃ := h.large hq he
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
  exact h.missing hq (hc.mul_dvd_of_dvd_of_dvd he hd) ⟨t,by omega⟩

theorem ExactFactors.row (h : ExactFactors n) (hp : p.Prime) (hd : p*x ∣ n)
    (hc : c ∣ p-1) : a c ∣ Q c x ∧ Q c x ∣ a (p-1) := by
  have h₁ := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  have h₂ := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have ht := divides (Nat.dvd_mul_right c x)
  rw [← quot c x] at ht
  exact ⟨(prev_coprime h.unit h₁ (Nat.dvd_trans hc (h.align p hp h₂))).symm.dvd_of_dvd_mul_right ht,
    h.missing hp hd hc⟩

theorem reduced_dvd (hy : 0 < y) (hd : x ∣ w*y) :
    x / Nat.gcd x y ∣ w := by
  have hg := Nat.gcd_pos_of_pos_right x hy
  have hc := Nat.coprime_div_gcd_div_gcd hg
  apply hc.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  exact hd

def residueFactor (p c x : ℕ) := Q c x / Nat.gcd (Q c x) (a (p-1))

theorem independent_cost (hp : p.Prime) (hp₃ : 3 ≤ p) (hx : 0 < x)
    (hc : (a x).Coprime (a (p-1))) (hd : c ∣ p-1) :
    residueFactor p c x * (a p-1) + 1 ≤ Q p x := by
  obtain ⟨w,hw,ht,hu⟩ := prev_defect hp hp₃ hx hc hd
  have hl := Nat.le_of_dvd hw (reduced_dvd (positive (by omega : 0 < p-1)) ht)
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1) hu

theorem independent_double (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hx : 0 < x) (hc : (a x).Coprime (a (p-1)))
    (hd : c ∣ p-1) (hn : ¬Q c x ∣ a (p-1)) :
    2 * (a p-1) + 1 ≤ Q p x := by
  obtain ⟨w,hw,ht,hu⟩ := prev_defect hp hp₃ hx hc hd
  have h₁ : w ≠ 1 := by intro he;rw [he,Nat.one_mul] at ht;exact hn ht
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show 2 ≤ w by omega)) 1) hu

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.ExactFactors.universal
#print axioms A211384Rounding.PowerLoss.independent_cost
