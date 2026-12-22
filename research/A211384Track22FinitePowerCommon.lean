import A211384Track22FinitePowerCrossings

/-!
# Quotients constrained by a missing prime

If p*x divides n, the block from (p-1)x to px starts at a multiple
of a(p-1)a(x) when p-1 divides n-1 and n has a unit step.
If the right endpoint is exactly a(p)a(x), the left endpoint
must also be exact. This controls every Q c x with c dividing p-1.
-/

namespace A211384Rounding.PowerLoss

variable {p x n c z t : ℕ}

theorem prev_coprime (h : a n = a (n-1)+1)
    (hx : x ∣ n) (hz : z ∣ n-1) : (a x).Coprime (a z) := by
  have hc : (a n).Coprime (a (n-1)) := by
    rw [h]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact (hc.of_dvd_left (divides hx)).of_dvd_right (divides hz)

theorem prev_exact (hp : p.Prime) (hp₃ : 3 ≤ p) (hx : 0 < x)
    (hc : (a x).Coprime (a (p-1))) (he : a (p*x) = a p * a x) :
    a ((p-1)*x) = a (p-1) * a x := by
  have hs : a (p-1) = a p - 1 := by rw [prime_step (prime_iff.mpr hp) hp₃];omega
  have hl := (lower (g:=1) (R:=a p) (t:=a x) hp.one_lt hx (by decide)
    (by rw [Nat.one_mul, ← hs]) (by rw [Nat.one_mul]) (by rw [← hs];exact hc)).2
    (by rw [Nat.mul_comm x,he,Nat.mul_comm])
  rw [← hs] at hl
  rw [Nat.mul_comm (p-1),hl,Nat.mul_comm]

theorem prev_quot (hp : p.Prime) (hp₃ : 3 ≤ p) (hx : 0 < x)
    (hc : (a x).Coprime (a (p-1))) (he : a (p*x) = a p * a x)
    (hd : c ∣ p-1) : Q c x ∣ a (p-1) := by
  have h := divides (Nat.mul_dvd_mul hd (dvd_refl x))
  rw [← quot c x,prev_exact hp hp₃ hx hc he] at h
  exact Nat.dvd_of_mul_dvd_mul_right (positive hx) h

theorem prev_chain (hx : x ∣ z)
    (hc : (Q c x).Coprime (a z)) : Q c x ∣ Q c z := by
  have h := divides (Nat.mul_dvd_mul_left c hx)
  rw [← quot c x, ← quot c z] at h
  exact hc.dvd_of_dvd_mul_right (Nat.dvd_trans (Nat.dvd_mul_right ..) h)

theorem prev_defect (hp : p.Prime) (hp₃ : 3 ≤ p) (hx : 0 < x)
    (hc : (a x).Coprime (a (p-1))) (hd : c ∣ p-1) :
    ∃ w, 0 < w ∧ Q c x ∣ w * a (p-1) ∧
      w * (a p-1) + 1 ≤ Q p x := by
  obtain ⟨w,hw⟩ := hc.symm.mul_dvd_of_dvd_of_dvd
    (divides (Nat.dvd_mul_right (p-1) x)) (divides (Nat.dvd_mul_left x (p-1)))
  rw [Nat.mul_comm _ w,← Nat.mul_assoc] at hw
  have hl := strict_index (Nat.mul_lt_mul_of_pos_right (show p-1 < p by omega) hx)
  have h := divides (Nat.mul_dvd_mul hd (dvd_refl x))
  have hw' := positive (Nat.mul_pos (show 0 < p-1 by omega) hx)
  rw [hw] at h hl hw'
  rw [← quot c x] at h
  rw [← quot p x] at hl
  refine ⟨w, Nat.pos_of_ne_zero (by intro he; simp [he] at hw'),
    Nat.dvd_of_mul_dvd_mul_right (positive hx) h, ?_⟩
  rw [prime_step (prime_iff.mpr hp) hp₃,Nat.add_sub_cancel]
  exact Nat.lt_of_mul_lt_mul_right hl

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.prev_quot
#print axioms A211384Rounding.PowerLoss.prev_defect
