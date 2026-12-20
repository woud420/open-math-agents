import A211384Track22FiniteSpanRisePower

/-!
# A common multiple covering all but one prime deletion
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanBucket (u d b : Nat) :=
  ∀ j y, IsPrime j → j≠u → d=j*y → a y∣b

theorem SpanBucket.down {b : Nat} (h : SpanBucket u (u*d) b) : SpanBucket u d b := by
  intro j y hj hu he
  exact Nat.dvd_trans (divides (Nat.dvd_mul_left y u))
    (h _ _ hj hu (by rw [he,Nat.mul_left_comm]))

theorem SpanBucket.close {b : Nat} (h : SpanBucket u d b)
    (hu : ∀ y, d=u*y → a y∣v*b) : modulus d∣v*b := by
  apply Classical.byContradiction
  intro he
  obtain ⟨j,y,hj,hy,hh⟩ := missing_modulus he
  apply hh
  by_cases hi : j=u
  · subst j;exact hu y hy
  exact Nat.dvd_trans (h j y hj hi hy) (Nat.dvd_mul_left ..)

theorem SpanBucket.single {b : Nat} (h : SpanBucket u (u*d) b)
    (hu : 0<u) (hd : 0<d) (hv : ∀ y, d=u*y → a y∣v*b) :
    modulus (u*d)∣multiplier d*v*b := by
  apply h.close
  intro y hy
  rw [←Nat.mul_left_cancel hu hy,←multiplier_eq hd,Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ (h.down.close hv)

theorem span_bucket (hp : IsPrime p) (hc : SpanFive p r s t u x) :
    SpanBucket u (p*(r*(s*(t*(u*x))))) (spanFee p r s t (u*x)) := by
  intro j y hj hu he
  have hp' := hp.large
  have hj' := hj.large
  unfold spanFee
  by_cases hi : j=p
  · subst j
    rw [←Nat.mul_left_cancel (by omega : 0<p) he]
    exact Nat.dvd_mul_left ..
  have hjp := hj.coprime_of_not_dvd fun hd => hi ((hp.factors j hd).resolve_left (by omega))
  obtain ⟨z,hz⟩ := hjp.dvd_of_dvd_mul_left
    (show j∣p*(r*(s*(t*(u*x)))) from ⟨y,he⟩)
  have hid := he
  rw [hz,Nat.mul_left_comm p j] at hid
  rw [←Nat.mul_left_cancel (by omega : 0<j) hid,←quot p z]
  apply Nat.mul_dvd_mul _ (divides ⟨j,by rw [hz,Nat.mul_comm]⟩)
  rcases hc j hj hi ⟨z,hz⟩ with rfl|rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<j) hz]
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm r j] at hz
    rw [←Nat.mul_left_cancel (by omega : 0<j) hz]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  · rw [Nat.mul_left_comm s j,Nat.mul_left_comm r j] at hz
    rw [←Nat.mul_left_cancel (by omega : 0<j) hz]
    exact Nat.dvd_mul_left ..
  contradiction

end A211384Rounding
#print axioms A211384Rounding.SpanBucket.down
#print axioms A211384Rounding.SpanBucket.close
#print axioms A211384Rounding.SpanBucket.single
#print axioms A211384Rounding.span_bucket
