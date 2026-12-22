import A211384Track22FinitePowerUniversal

/-!
# Separation of divisors under exact products

The larger divisor need only have a term divisible by the smaller
term. First remove the gcd of the indices. The doubling quotient
at the smaller index divides the difference of both terms and,
after cancellation, the difference of their ratio from one.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {p n x y c r s t k : ℕ}

theorem disjoint (h : ExactFactors n) (hd : x*y ∣ n)
    (hc : ∀ p, p.Prime → p ∣ y → c ∣ p-1) : 1 ≡ a y [MOD Q c x] := by
  refine h.product (Nat.dvd_trans (Nat.dvd_mul_left ..) hd) ?_
  intro p hp he
  have hs : p*x ∣ n := by
    rw [Nat.mul_comm] at hd
    exact Nat.dvd_trans (Nat.mul_dvd_mul he (dvd_refl _)) hd
  rw [prime_step (prime_iff.mpr hp) (h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hs))]
  exact (Nat.modEq_iff_dvd' (by omega)).mpr
    (by rw [Nat.add_sub_cancel];exact h.missing hp hs (hc p hp he))

theorem ratio (hl : x < y) (he : a y = a x*k)
    (h₁ : 1 ≡ a x [MOD t]) (h₂ : 1 ≡ a y [MOD t]) : t < k := by
  have hk : 1 < k := by
    have hg := strict_index hl
    rw [he] at hg
    exact Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_one] : a x*1 < a x*k)
  have ht := h₁.mul_right k
  rw [Nat.one_mul,← he] at ht
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hk)
    ((Nat.modEq_iff_dvd' hk.le).mp (h₂.trans ht.symm))
  omega

theorem even_prev (h : ExactFactors n) (hp : p.Prime) (hd : p ∣ n) : 2 ∣ p-1 := by
  have := h.large hp hd
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨t,by omega⟩

theorem disjoint_double (h : ExactFactors n) (hd : x*y ∣ n) :
    1 ≡ a y [MOD Q 2 x] := by
  apply h.disjoint hd
  exact fun _ hp he => h.even_prev hp (Nat.dvd_trans he
    (Nat.dvd_trans (Nat.dvd_mul_left ..) hd))

theorem double_ratio (h : ExactFactors n) (hd : x*y ∣ n)
    (hl : x < y) (he : a y = a x*k) :
    Q 2 x < k ∧ (1 < x → Q 2 y < k) := by
  have hm := Nat.pos_of_dvd_of_pos hd h.pos
  have hx := Nat.pos_of_mul_pos_right hm
  have hy := Nat.pos_of_mul_pos_left hm
  have hb := Nat.le_of_dvd h.pos hd
  have h₁ : x < n := lt_of_lt_of_le hl (le_trans (Nat.le_mul_of_pos_left _ hx) hb)
  refine ⟨ratio hl he ((Nat.modEq_iff_dvd' (positive hx)).mpr
    (h.double (Nat.dvd_trans (Nat.dvd_mul_right ..) hd) h₁)) (h.disjoint_double hd),?_⟩
  intro hg
  have h₂ := Nat.mul_lt_mul_of_pos_right hg hy
  rw [Nat.one_mul] at h₂
  exact ratio hl he (h.disjoint_double (by rwa [Nat.mul_comm]))
    ((Nat.modEq_iff_dvd' (positive hy)).mpr
      (h.double (Nat.dvd_trans (Nat.dvd_mul_left ..) hd) (by omega)))

theorem separate (h : ExactFactors n) (hd : x*y ∣ n)
    (hl : x < y) (he : a x ∣ a y) : 2*x < y := by
  obtain ⟨k,hk⟩ := he
  have h₁ := (h.double_ratio hd hl hk).1
  have hx := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos hd h.pos)
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (positive hx)
  rw [quot,Nat.mul_comm k,← hk] at h₂
  exact lt_of_not_ge (fun hb => h₂.not_ge (term_mono hb))

theorem spacing (h : ExactFactors n) (hx : x ∣ n) (hy : y ∣ n)
    (hl : x < y) (he : a x ∣ a y) : 2*x < y := by
  let g := Nat.gcd x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hx h.pos)
  have he₁ : g*(x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have he₂ : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hd := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) hx)
    (Nat.dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)) hy)
  have ht := h.mul g (x/g) (by rwa [he₁])
  have ht' := h.mul g (y/g) (by rwa [he₂])
  rw [he₁] at ht
  rw [he₂] at ht'
  rw [ht,ht'] at he
  have hw := h.separate hd (Nat.lt_of_mul_lt_mul_left
    (by rwa [he₁,he₂] : g*(x/g) < g*(y/g))) (Nat.dvd_of_mul_dvd_mul_left (positive hg) he)
  have := Nat.mul_lt_mul_of_pos_left hw hg
  rwa [Nat.mul_left_comm,he₁,he₂] at this

theorem power_spacing (h : ExactFactors n) (hr : r.Prime) (hs : a n = r^s)
    (hx : x ∣ n) (hy : y ∣ n) (hl : x < y) : 2*x < y :=
  h.spacing hx hy hl (ordered_dvd hr hs hx hy hl.le)

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.double_ratio
#print axioms A211384Rounding.PowerLoss.ExactFactors.power_spacing
