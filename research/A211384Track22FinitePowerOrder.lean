import A211384Track22FinitePowerCarry

/-!
# Comparing locations at a common end point

Let n = p*q*y with p < q prime, write a(n)=r^s, a(p)=r^e,
a(q)=r^f. The step over the last (q mod (p-1))*y positions is
r^(s-e*(f/e+1)). Thus ordering any two such lengths in reverse
orders the associated exponents e*(f/e+1).
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n p q r s e f y u v i j k l : ℕ}

structure Mark (n r s i j : ℕ) : Prop where
  short : i < n
  le : j ≤ s
  eq : a n = a (n-i) + r^(s-j)

theorem location (h : ExactFactors n) (hp : p.Prime) (hq : q.Prime)
    (hl : p < q) (hd : n = p*q*y) (hr : 1 < r) (hs : a n = r^s)
    (he : a p = r^e) (hf : a q = r^f) (hn : ¬e ∣ f) :
    Mark n r s (q%(p-1)*y) (e*(f/e+1)) := by
  have hm := h.lift_location hp hq hl (dvd_of_eq hd.symm) hr he hf hn
  have hi := Nat.dvd_trans (Nat.dvd_mul_right ..) (dvd_of_eq hd.symm)
  have hb := h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hi)
  have hy := Nat.pos_of_mul_pos_left (hd ▸ h.pos : 0 < p*q*y)
  have ha : r^s = r^(e+f) * a y := by
    rw [← hs,hd,h.mul _ _ (dvd_of_eq hd.symm),h.mul _ _ hi,he,hf,pow_add]
  have ht : e+f = e*(f/e+1)+f%e := by
    have := Nat.mod_add_div f e
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [ht,pow_add,Nat.mul_assoc] at ha
  have hw := (Nat.pow_dvd_pow_iff_le_right hr).mp
    (show r^(e*(f/e+1)) ∣ r^s from ⟨_,ha⟩)
  have hu : r^(s-e*(f/e+1)) = r^(f%e)*a y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < r by omega) (n:=e*(f/e+1)))
    rw [← pow_add,Nat.add_sub_of_le hw]
    exact ha
  have hl' := (pair_remainder hp hb hq hl).2.1
  have hl'' := Nat.le_mul_of_pos_right p hq.pos
  exact ⟨by rw [hd];exact Nat.mul_lt_mul_of_pos_right (by omega) hy,hw,by rw [hd,hu];exact hm⟩

theorem block (h : ExactFactors n) (hp : p.Prime)
    (hd : n = p*y) (hr : 1 < r) (hs : a n = r^s) (he : a p = r^e) :
    Mark n r s y e := by
  have hy := Nat.pos_of_mul_pos_left (hd ▸ h.pos : 0 < p*y)
  have ht := h.mul p y (dvd_of_eq hd.symm)
  have hc := prime_step (prime_iff.mpr hp)
    (h.large hp (Nat.dvd_trans (Nat.dvd_mul_right ..) (dvd_of_eq hd.symm)))
  have hw : r^s = r^e * a y := by rw [← hs,hd,ht,he]
  have hk := (Nat.pow_dvd_pow_iff_le_right hr).mp (show r^e ∣ r^s from ⟨_,hw⟩)
  have hu : r^(s-e) = a y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < r by omega) (n:=e))
    rw [← pow_add,Nat.add_sub_of_le hk]
    exact hw
  have ht' := h.edge hp (dvd_of_eq hd.symm)
  rw [Nat.sub_mul,Nat.one_mul] at ht'
  refine ⟨by rw [hd];exact lt_index hp.one_lt hy,hk,?_⟩
  rw [hd,ht,hc,Nat.add_mul,Nat.one_mul,ht',hu]

theorem Mark.order (hr : 1 < r) (h₁ : Mark n r s i j) (h₂ : Mark n r s k l) :
    i < k ↔ l < j := by
  have hi := h₁.short
  have hk := h₂.short
  have hj := h₁.le
  have hl := h₂.le
  have hu := h₁.eq
  have hv := h₂.eq
  constructor
  · intro h
    have := strict_index (show n-k < n-i by omega)
    have := (Nat.pow_lt_pow_iff_right hr).mp (show r^(s-j) < r^(s-l) by omega)
    omega
  intro h
  have hh := (Nat.pow_lt_pow_iff_right hr).mpr (show s-j < s-l by omega)
  by_contra! ht
  have := term_mono (show n-i ≤ n-k by omega)
  omega

theorem Mark.unique (hr : 1 < r) (h₁ : Mark n r s i j) (h₂ : Mark n r s k l) :
    i = k ↔ j = l := by
  have := Mark.order hr h₁ h₂
  have := Mark.order hr h₂ h₁
  omega

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.location
#print axioms A211384Rounding.PowerLoss.ExactFactors.Mark.order
