import A211384Track22Weak

/-!
# Before the first nonincrease, every contributing deletion is proper
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem tiny_common (h : Pair p r) (hx : 1<x) (hl : p*r*x≤12) :
    ¬Nat.Coprime (Q p x) (Q r x) := by
  obtain ⟨rfl,hh⟩ := tiny h hx hl
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem residual_strict (h : Pair p r) (hx : 1<x) (hb : StrictBefore n) (hl : p*r*x<n) :
    residual (Q p x) (Q r x) < Q p (r*x) := by
  have hh := Nat.div_le_self (Q p x) (Nat.gcd (Q p x) (Q r x))
  by_cases ht : 12<p*r*x
  · exact Nat.lt_of_le_of_lt hh (hb p r x h hx ht hl)
  have hg : 1<Nat.gcd (Q p x) (Q r x) := by
    have hv := Nat.gcd_pos_of_pos_left (Q r x)
      (q_pos (by have := h.left.large;omega : 0<p) (by omega : 0<x))
    have hn : Nat.gcd (Q p x) (Q r x)≠1 := tiny_common h hx (by omega)
    omega
  exact Nat.lt_of_lt_of_le (Nat.div_lt_self (q_pos (by have := h.left.large;omega) (by omega)) hg)
    (hb.prior p r x h hx hl)

theorem StrictBefore.no_reset (h : StrictBefore n) (hp : IsPrime p) (hz : 1<z)
    (hc : ¬IsPrime z) (hl : p*z<n) (hu : hasPower (Q p z)) :
    a (p*z)≠modulus (p*z) := by
  intro hm
  have he := reset_quotient hm
  rw [he] at hu
  obtain ⟨r,x,hr,hn,hz',hk⟩ := power_attained hp (by omega) hu
  subst z
  have hh := residual_strict (p:=p) (r:=r) ⟨hp,hr,by omega⟩ (prime_complement hr hc hz)
    h (by rwa [Nat.mul_assoc])
  omega

theorem FirstWeak.no_reset (h : FirstWeak p q z) (hc : ¬IsPrime z)
    (hu : hasPower (Q p z)) : a (p*z)≠modulus (p*z) := by
  have hp := h.pair.left.large
  have hz := h.base
  have hl := lt_index h.pair.right.large (Nat.mul_pos (by omega : 0<p) (by omega : 0<z))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc] at hl
  exact h.before.no_reset h.pair.left hz hc hl hu

end A211384Rounding
#print axioms A211384Rounding.tiny_common
#print axioms A211384Rounding.residual_strict
#print axioms A211384Rounding.StrictBefore.no_reset
#print axioms A211384Rounding.FirstWeak.no_reset
