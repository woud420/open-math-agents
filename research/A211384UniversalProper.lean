import A211384UniversalLattice

/-!
# A compulsory proper divisor at every factorization of the first failure

For x=m*d, y=k*e let U=Q_m(d)Q_k(e), V=Q_(mk)(de) and H be the product
quotient over the lcm. Besides V<U one has V | HU. The complementary
factor R=HU/V must exceed H. Thus V is a proper fraction with bounded
denominator of U. This also applies when x and y are coprime.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y m d k e r j P U H V : ℕ}

theorem proper_floor (hh : 0<H) (hl : V<U) (hd : V∣H*U) :
    (H+1)*V ≤ H*U := by
  obtain ⟨w,hw⟩ := hd
  rw [mul_comm V] at hw
  have h₀ := Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left hl hh).trans_eq hw)
  rw [hw]
  exact Nat.mul_le_mul_right _ h₀

theorem Threshold.proper_floor (h : Threshold x y P)
    (hd : x=m*d) (he : y=k*e) (hm : 1 < m*k) :
    (excess x y+1)*mult (m*k) (d*e) ≤ excess x y*(mult m d*mult k e) := by
  exact A211384Global.proper_floor (excess_pos h.left h.right)
    (h.both_drop hd he hm) (excess_cross h.left h.right hd he)

theorem Threshold.factor_floor (h : Threshold x y P)
    (hd : x=m*d) (hm : 2 ≤ m) :
    (excess x y+1)*mult m (d*y) ≤ excess x y*mult m d := by
  exact A211384Global.proper_floor (excess_pos h.left h.right)
    (h.drop hd hm) (excess_factor h.left h.right hd)

theorem Threshold.no_unit_gap (h : Threshold x y P)
    (hd : x=m*d) (hm : 2 ≤ m) (hh : excess x y < m) :
    m+2 ≤ mult m d := by
  have hd₀ := Nat.pos_of_mul_pos_left (hd ▸ h.left : 0 < m*d)
  have h₀ := (Nat.mul_le_mul_left _ (mult_lower (Nat.mul_pos hd₀ h.right) m)).trans
    (h.factor_floor hd hm)
  by_contra! h₁
  have h₂ := h₀.trans (Nat.mul_le_mul_left _ (show mult m d ≤ m+1 by omega))
  rw [add_mul,one_mul,mul_add,mul_one] at h₂
  omega

theorem Threshold.prime_floor (h : Threshold x y P)
    (hd : x=m*d) (hm : 2 ≤ m) (hq : (mult m d).Prime):
    mult m (d*y) ∣ excess x y ∧ P*m < (a x).gcd (a y) := by
  have hd₀ := Nat.pos_of_mul_pos_left (hd ▸ h.left : 0 < m*d)
  have h₀ := mult_lower (Nat.mul_pos hd₀ h.right) m
  have h₁ : ¬mult m d ∣ mult m (d*y) := fun hl =>
    (h.drop hd hm).not_ge (Nat.le_of_dvd (by omega) hl)
  have h₂ := (hq.coprime_iff_not_dvd.mpr h₁).symm.dvd_of_dvd_mul_right
    (excess_factor h.left h.right hd)
  exact ⟨h₂,(Nat.mul_le_mul_left _ (h₀.trans (Nat.le_of_dvd
    (excess_pos h.left h.right) h₂))).trans_lt h.excess_bound⟩

theorem Threshold.prime_exclude (h : Threshold x y P)
    (hd : x=m*d) (hm : 2 ≤ m) (hq : (mult m d).Prime)
    (he : 200 ≤ d*y) (hr : r*10^j ≤ m) :
    P*(r*81^j)<(a x).gcd (a y) ∧ P*(r*81^j)≤a x-1 := by
  have h₁ := (h.prime_floor hd hm hq).1
  have h₂ := (decade_mult he hr).trans (Nat.le_of_dvd (excess_pos h.left h.right) h₁)
  have h₃ := (Nat.mul_le_mul_left _ h₂).trans_lt h.excess_bound
  have := h₃.trans_le (Nat.gcd_le_left _ (pos _ h.left))
  exact ⟨h₃,by omega⟩

theorem Threshold.small_overlap (h : Threshold x y P)
    (hc : (a x).gcd (a y) ≤ 2*P) :
    x.Coprime y ∧ excess x y=1 ∧
    ∀ m d, x=m*d → 2 ≤ m → mult m (d*y)∣mult m d ∧
        2*m ≤ mult m d ∧ ¬(mult m d).Prime := by
  have h₀ := h.excess_bound.trans_le hc
  rw [mul_comm 2] at h₀
  have h₁ := Nat.lt_of_mul_lt_mul_left h₀
  have h₂ := excess_pos h.left h.right
  have h₃ := excess_gcd h.left h.right
  have h₄ := Nat.gcd_pos_of_pos_left y h.left
  have hh : excess x y=1 := by omega
  refine ⟨Nat.coprime_iff_gcd_eq_one.mpr (by omega),hh,?_⟩
  intro m d hd hm
  have hd₀ := Nat.pos_of_mul_pos_left (hd ▸ h.left : 0 < m*d)
  have h₅ := excess_factor h.left h.right hd
  have h₆ := h.factor_floor hd hm
  rw [hh,one_mul] at h₅ h₆
  refine ⟨h₅,(Nat.mul_le_mul_left _ (mult_lower (Nat.mul_pos hd₀ h.right) m)).trans h₆,?_⟩
  intro hq
  exact (h.prime_floor hd hm hq).2.not_ge (by
    rw [mul_comm P]
    exact hc.trans (Nat.mul_le_mul_right _ hm))

end A211384Global
#print axioms A211384Global.Threshold.proper_floor
#print axioms A211384Global.Threshold.no_unit_gap
#print axioms A211384Global.Threshold.prime_floor
#print axioms A211384Global.Threshold.prime_exclude
#print axioms A211384Global.Threshold.small_overlap
