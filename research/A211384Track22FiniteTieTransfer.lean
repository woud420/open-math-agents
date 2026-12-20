import A211384Track22FiniteTieTriple
import A211384Track22FiniteSpanBucketAll

/-!
# A bound for a doubled reset using the multipliers on one prime-power chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_multiplier (hm : a (2*z)=modulus (2*z)) (hz : 0<z)
    (hr : IsPrime r) (hx : 0<x) (hd : z=r^k*x) (ho : ¬r∣2*x)
    (hb : 0<b) (hs : ∀ j y, IsPrime j → j≠2 → j≠r → z=j*y → Q 2 y∣b) :
    Q 2 z ≤ spanBucketCost r (2*x) k*b := by
  have hh : SpanBucket r (2*z) (b*a z) := by
    intro j y hj he hy
    by_cases hi : j=2
    · subst j
      rw [←Nat.mul_left_cancel (by decide : 0<2) hy]
      exact Nat.dvd_mul_left ..
    have ha := hj.large
    have hn : ¬j∣2 := fun hl=>hi ((twoPrime.factors j hl).resolve_left (by omega))
    obtain ⟨v,hv⟩ := (hj.coprime_of_not_dvd hn).dvd_of_dvd_mul_left (show j∣2*z from ⟨y,hy⟩)
    rw [hv,Nat.mul_left_comm] at hy
    rw [←Nat.mul_left_cancel (by omega : 0<j) hy,←quot]
    exact Nat.mul_dvd_mul (hs _ _ hj hi he hv) (divides ⟨j,by rw [hv,Nat.mul_comm]⟩)
  have h₁ : 2*z=r^k*(2*x) := by rw [hd,Nat.mul_left_comm]
  have h₂ := hr.large
  have h₃ := span_bucket_cost_pos (by omega : 0<r) (by omega : 0<2*x) (k:=k)
  apply Nat.le_of_dvd (Nat.mul_pos h₃ hb)
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  rw [quot,hm,Nat.mul_assoc,h₁]
  rw [h₁] at hh
  exact hh.all (by omega) (by omega) ho

theorem tie_multiplier_cost (hm : a (2*z)=modulus (2*z)) (hz : 0<z)
    (hr : IsPrime r) (hx : 0<x) (hd : z=r^k*x) (ho : ¬r∣2*x)
    (hb : 0<b) (hs : ∀ j y, IsPrime j → j≠2 → j≠r → z=j*y → Q 2 y∣Q 2 b)
    (hl : 2*b<z) (hu : a (z-1)<2*Q 2 z) : a b<2*spanBucketCost r (2*x) k := by
  have h₁ := tie_multiplier hm hz hr hx hd ho (q_pos (by decide) hb) hs
  have h₂ := Nat.lt_of_le_of_lt (term_mono (by omega : 2*b≤z-1))
    (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left 2 h₁))
  rw [←quot,←Nat.mul_assoc,Nat.mul_comm (Q ..)] at h₂
  exact Nat.lt_of_mul_lt_mul_right h₂

end A211384Rounding
#print axioms A211384Rounding.tie_multiplier
#print axioms A211384Rounding.tie_multiplier_cost
