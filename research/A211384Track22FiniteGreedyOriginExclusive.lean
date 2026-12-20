import A211384Track22FiniteGreedyOriginApart

/-!
# Every contributing index carries all powers of all the other selected deleted primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem OriginAnchor.retain (h : OriginAnchor p q z d i b t w u v)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hb : 0<b)
    (hj : PrimeCut z j) (hd : originFoot p q z j∣d) :
    ¬z/j∣z/u ∧ ∀ n,(z/j)^n∣z → (z/j)^n∣u := by
  have hu := h.2.2.2.2.2.2.1.1
  have hh : ¬z/j∣z/u := by
    intro ht
    apply h.outside hp hq hz hb hj.1 hd
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.zero_lt_of_lt hj.2.large)
    rw [Nat.div_mul_cancel hj.1.2.2]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right ht _) (by rw [Nat.div_mul_cancel hu.2.2])
  exact ⟨hh,fun _ =>tie_row_power hj.2 hu.2.2 hh⟩

theorem OriginAnchor.factor (h : OriginAnchor p q z d i b t w u v)
    (hp : 0<p) (hq : 0<q) (hi : PrimeCut z i) :
    t^w∣residual (spanRisePart p z (z/i)) d := by
  have h₁ := h.2.2.2.2.2.2.1.1
  have h₂ := h.2.2.2.2.2.2.2.1
  have hu : cornerRaw p q z u v∣spanRisePart p z (z/i) := by
    rw [spanRisePart,hi.joint.2]
    apply Nat.dvd_trans (corner_net_direct hp hq h₁.1 h₂)
    apply Nat.dvd_trans (residual_dvd ..)
    exact corner_restrict (positive (Nat.mul_pos hp h₁.1))
      (positive (Nat.mul_pos hp hi.1.1)) (divides (Nat.mul_dvd_mul_left _ h.2.2.2.2.1))
      (Nat.dvd_refl _)
  have hv : 0<spanRisePart p z (z/i) := by
    rw [spanRisePart,hi.joint.2]
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hp hi.1.1))
  exact Nat.dvd_trans h.2.2.2.2.2.1 (corner_restrict (Nat.pos_of_dvd_of_pos hu hv) hv hu
    (Nat.dvd_refl _))

def OriginExclusive (p q z d b i t u : Nat) (l : Finset Nat) :=
  ∃ v w, OriginAnchor p q z (originBill p q z d i l) i b t w u v ∧
    t^w∣residual (spanRisePart p z (z/i)) (originBill p q z d i l) ∧
    t^w∣originBid p q z d i l ∧ ∀ j∈l,j≠i →
    ¬u∣j ∧ ¬z/j∣z/u ∧ (∀ n,(z/j)^n∣z → (z/j)^n∣u) ∧
    t^w∣(residual (a (p*u)) (a (p*j)))^(if p=q then 2 else 1)

theorem OriginAnchor.exclusive (h : OriginAnchor p q z (originBill p q z d i l) i b t w u v)
    (hf : OriginFamily p q z d k m l) (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hb : 0<b) (hi : i∈l) :
    OriginExclusive p q z d b i t u l := by
  have hi' := (prime_rows_iff hz).mp (hf.rows hi)
  refine ⟨v,w,h,h.factor hp hq hi',h.part hp hq hz hi'.1.1,?_⟩
  intro j hj hn
  have hj' := (prime_rows_iff hz).mp (hf.rows hj)
  have hh := hf.bill_other hp hq hz hj hn
  obtain ⟨h₁,h₂⟩ := h.retain hp hq hz hb hj' hh
  exact ⟨h.outside hp hq hz hb hj'.1 hh,h₁,h₂,h.opposed hp hq hz hj'.1 hh⟩

end A211384Rounding
#print axioms A211384Rounding.OriginAnchor.retain
#print axioms A211384Rounding.OriginAnchor.factor
#print axioms A211384Rounding.OriginAnchor.exclusive
