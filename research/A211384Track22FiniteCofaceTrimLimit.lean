import A211384Track22FiniteCofaceTrimFuel
import A211384Track22FiniteInterp

/-!
# A descent test on the multipliers outside one chosen exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TrimLimit (p z : Nat) :=
  ∃ r x k, IsPrime r ∧ 3≤r ∧ p≠r ∧ 1<x ∧ z=r*x ∧ 2^(k+2)-2<r ∧
    (7*trimFuel p z x)^(k+1)≤a (z-1)^k*G p r x^(k+1)*a x

theorem Prior.trim_fuel_large (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (ho : 3≤r) (hne : p≠r) (hx : 1<x) (hn : p*(r*x)≤n)
    (ha : TallJump p (r*x)) (he : a (p*(r*x))=modulus (p*(r*x)))
    (hk : 2^(k+2)-2<r) :
    a (r*x-1)^k*G p r x^(k+1)*a x<(7*trimFuel p (r*x) x)^(k+1) := by
  have hz := Nat.mul_pos (Nat.zero_lt_of_lt hr.large) (by omega : 0<x)
  have hh := Nat.le_of_dvd (trim_fuel_pos (Nat.zero_lt_of_lt hp.large))
    (trim_fuel_div hp hz (Nat.dvd_mul_left x r) he)
  exact Nat.lt_of_lt_of_le (h.tall_power hp hr ho hne hx hn ha he hk)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _)

theorem TrimLimit.short (ht : TrimLimit p z) (h : Prior n) (hp : IsPrime p)
    (hn : p*z≤n) (he : a (p*z)=modulus (p*z)) : ¬TallJump p z := by
  obtain ⟨r,x,k,hr,ho,hne,hx,rfl,hk,hh⟩ := ht
  exact fun ha=>Nat.not_lt_of_ge hh (h.trim_fuel_large hp hr ho hne hx hn ha he hk)

theorem Peak.trim_limit_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : TrimLimit p z) (hq : TrimLimit q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  exact (h.tall_either hz hs hf hh).elim
    (hp.short h.before h.pair.left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq')) h₁)
    (hq.short h.before h.pair.right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hp')) h₂)

end A211384Rounding
#print axioms A211384Rounding.Prior.trim_fuel_large
#print axioms A211384Rounding.TrimLimit.short
#print axioms A211384Rounding.Peak.trim_limit_descent
