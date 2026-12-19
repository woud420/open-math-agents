import A211384Track22SpanUniversal
import A211384Track22FiniteSpan

/-!
# Descent tests on minimal divisors and on prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ShortCondition (z : Nat) :=
  DeletionDrop z ∧ (ThreeDistinct z ∨ ShortDrop z) ∧
    ∀ r t k, IsPrime r → IsPrime t → 0<k → z=t*r^(k+1) → t≠2 →
      ∃ d, (r-1)*d=r^(k+1)-1 ∧ r^k<d ∧ (r-1)*(d-r^k)=r^k-1 ∧
        (r-1)*2*a (r^k)<r*a d ∧ Q t d<Q t (r^k)

theorem Prior.short_condition (h : Prior n) (hz : 3≤z) (hn : z<n)
    (hh : 2*a (z-1)<a z) : ShortCondition z := by
  refine ⟨h.deletion_drop hz hn hh,Classical.or_iff_not_imp_left.mpr
    (h.short_drop hz hn hh),?_⟩
  rintro r t k hr ht hk rfl ho
  exact h.power_interval hr ht hk (.inl ho) hn hh

theorem Peak.earlier_deletion (h : Peak p q z) (hi : 26 ≤ i) (hl : i ≤ z)
    (hc : ¬Nat.Prime i) (hd : d ∣ a i) (hs : (test p q z).oneSided (proposal a i d z))
    (ht : ¬(ShortCondition z ∧ ShortCondition (p*z) ∧ ShortCondition (q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.step_earlier hi hl hc hd hs
  rintro ⟨h₁,h₂,h₃,_⟩
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hu := lt_index hp (by omega : 0<z)
  have hv := lt_index hq (by omega : 0<z)
  have hw := lt_index hp (by omega : 0<q*z)
  have hx := lt_index hq (by omega : 0<p*z)
  rw [←Nat.mul_assoc] at hw
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hx
  exact ht ⟨h.before.short_condition (by omega) (by omega) h₁,
    h.before.short_condition (by omega) hx h₂,h.before.short_condition (by omega) hw h₃⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.short_condition
#print axioms A211384Rounding.Peak.earlier_deletion
