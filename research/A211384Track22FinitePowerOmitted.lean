import A211384Track22FinitePowerCommon

/-!
# Cancelling all omitted prime factors

The conclusion Q c x ∣ a(x)-1 uses exact products on the divisor
lattice. It does not need a prime-power condition on a(n).
-/

namespace A211384Rounding.PowerLoss

variable {n x y c z p d m : ℕ}

structure ExactFactors (n : ℕ) : Prop where
  pos : 0 < n
  odd : ¬2 ∣ n
  unit : a n = a (n-1)+1
  align : ∀ p, p.Prime → p ∣ n → p-1 ∣ n-1
  mul : ∀ x y, x*y ∣ n → a (x*y) = a x * a y

namespace ExactFactors

theorem large (h : ExactFactors n) (hp : p.Prime) (hd : p ∣ n) :
    3 ≤ p := by
  have ht : p ≠ 2 := by intro he;rw [he] at hd; exact h.odd hd
  have := hp.two_le
  omega

theorem missing (h : ExactFactors n) (hp : p.Prime) (hd : p*x ∣ n)
    (hc : c ∣ p-1) : Q c x ∣ a (p-1) := by
  have hp' := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hx := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  exact prev_quot hp (h.large hp hp') (Nat.pos_of_dvd_of_pos hx h.pos)
    (prev_coprime h.unit hx (h.align p hp hp')) (h.mul _ _ hd) hc

theorem before (h : ExactFactors n) (hp : p.Prime) (hd : p*x ∣ n)
    (hc : c ∣ p-1) : Q c x ∣ a (n-1) := by
  exact Nat.dvd_trans (h.missing hp hd hc) (divides
    (h.align p hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)))

theorem chain (h : ExactFactors n) (hp : p.Prime) (hd : p*x ∣ n)
    (hc : c ∣ p-1) (hz : z ∣ n) (hx : x ∣ z) : Q c x ∣ Q c z :=
  prev_chain hx (((prev_coprime h.unit hz (dvd_refl _)).of_dvd_right
    (h.before hp hd hc)).symm)

theorem product (h : ExactFactors n) (hy : y ∣ n)
    (hall : ∀ p, p.Prime → p ∣ y → 1 ≡ a p [MOD d]) : 1 ≡ a y [MOD d] := by
  induction y using Nat.recOnMul with
  | zero => exact False.elim ((Nat.ne_of_gt h.pos) (zero_dvd_iff.mp hy))
  | one => rw [show a 1 = 1 by rfl]
  | prime p hp => exact hall p hp (dvd_refl _)
  | mul i j hi hj =>
    have hl := Nat.dvd_mul_right i j
    have hr := Nat.dvd_mul_left j i
    have ht := (hi (Nat.dvd_trans hl hy) (fun p hp hd => hall p hp (Nat.dvd_trans hd hl))).mul
      (hj (Nat.dvd_trans hr hy) (fun p hp hd => hall p hp (Nat.dvd_trans hd hr)))
    rw [h.mul _ _ hy]
    rwa [Nat.one_mul] at ht

theorem omitted (h : ExactFactors n) (he : n = x*y) (hy : 1 < y)
    (hc : ∀ p, p.Prime → p ∣ y → c ∣ p-1) : Q c x ∣ a x-1 := by
  have hd : x*y ∣ n := dvd_of_eq he.symm
  have hd' : ∀ p, p ∣ y → p*x ∣ n := by
    intro p hp
    rw [he,Nat.mul_comm x]
    exact Nat.mul_dvd_mul hp (dvd_refl _)
  have ha := h.product (d:=Q c x) (Nat.dvd_trans (Nat.dvd_mul_left ..) hd) (by
    intro p hp hpy
    rw [prime_step (prime_iff.mpr hp) (h.large hp
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (hd' p hpy)))]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr
      (by rw [Nat.add_sub_cancel];exact h.missing hp (hd' p hpy) (hc p hp hpy)))
  obtain ⟨p,hp,hpy⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hy)
  have hb : 1 ≡ a n [MOD Q c x] := by
    rw [h.unit]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr
      (by rw [Nat.add_sub_cancel];exact h.before hp (hd' p hpy) (hc p hp hpy))
  have ht := ha.mul_left (a x)
  rw [Nat.mul_one,← h.mul _ _ hd,← he] at ht
  exact (Nat.modEq_iff_dvd' (positive (Nat.pos_of_dvd_of_pos
    (Nat.dvd_trans (Nat.dvd_mul_right ..) hd) h.pos))).mp (hb.trans ht.symm)

theorem double (h : ExactFactors n) (hd : x ∣ n) (hl : x < n) :
    Q 2 x ∣ a x - 1 := by
  obtain ⟨y,he⟩ := hd
  refine h.omitted he (by
    by_contra ht
    have := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega) ?_
  intro p hp hpy
  have hp₂ : p ≠ 2 := by
    intro ht
    rw [ht] at hpy
    exact h.odd (he.symm ▸ (Nat.dvd_trans hpy (Nat.dvd_mul_left y x)) : 2 ∣ n)
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp₂
  exact ⟨v, by omega⟩

end ExactFactors

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.ExactFactors.double
#print axioms A211384Rounding.PowerLoss.ExactFactors.chain
