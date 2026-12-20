import A211384Track22FiniteGreedyOriginCharge

/-!
# Descent or a fixed-power exceptional multiplier at a bounded complementary divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginHighCharge (p q z c s : Nat) :=
  ∃ i x, CornerIndex z i ∧ z/i<originRadius p s ∧ ¬p∣z/i ∧
    a (z-1)<x^originExponent p s ∧
    x∣residual (multiplier (p*i)) (originCommon z) ∧
    x∣residual (requirement p q z) (c*originCommon z) ∧
    ∀ r∈(z/i).primeFactors,
      x∣residual (spanRisePart p z r) (originCancel p q z c*originCommon z)

theorem Peak.origin_spill (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : OriginThin p z (originCancel p q z c) (originCommon z) s) :
    OriginHighCharge p q z c s := by
  obtain ⟨i,hi,he'⟩ := h.origin_large hz hs hf hh hn hu hc he ho
  have hp := h.pair.left.large
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hi' := origin_close_row hz' hi
  have hd := origin_active_no_cover hp' hz' (Finset.mem_filter.mp hi).2.1
  refine ⟨i,_,hi',?_,?_,he',(origin_extra_source hp' hi'.1 _ _ _).2,
    origin_extra_required hp hq' hi' c _,fun _ hr=>origin_extra_charge hp' hi' hr _ _⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=i)
    rw [hi'.complement.2.2]
    exact (Finset.mem_filter.mp hi).2.2
  intro hv
  apply hd
  exact Nat.dvd_mul_right_of_dvd (divides (by
    simpa only [hi'.complement.2.2] using Nat.mul_dvd_mul_right hv i)) _

theorem Peak.origin_spill_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : ¬OriginWide p z (originSmall z) s) (hv : ¬OriginHighCharge p q z c s) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hn (fun hf=>hv (h.origin_spill hz hs hf hh hn hu hc he
    (origin_thin (Nat.zero_lt_of_lt h.pair.left.large) (by omega) ho _)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_spill
#print axioms A211384Rounding.Peak.origin_spill_descent
