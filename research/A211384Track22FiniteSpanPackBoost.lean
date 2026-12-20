import A211384Track22FiniteSpanPackPrice

/-!
# Absorb the base term without an ordering assumption on the larger prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b c : Nat}

def spanBoostCost (z : Nat) := (4*Nat.log 2 z-1)*(Nat.log 2 z+2)

theorem Peak.span_pack_top (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : q≤z) :
    a (2*q*z) ≤ Q 2 z*a (2*z)^(4*Nat.log 2 z-1) := by
  rw [Nat.mul_assoc,←quot]
  exact Nat.mul_le_mul h.loss.le (h.span_pack_log hz hc hs hf hq)

theorem Peak.span_pack_absorb (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : q≤z) (hw : TieFlight b k u) (hb : 0<b)
    (hr : 3≤r) (ho : ¬2∣r) (he : z=r*u)
    (hp : z≤q*b) (hk : 2*spanBoostCost z≤2^k) :
    a (2*q*z) ≤ Q 2 z^(2+4*spanBoostCost z) := by
  have hq' := h.pair.right.large
  obtain ⟨x,hx,_,hu⟩ := h.tie_flight hw hb hr ho he (Nat.mul_le_mul_left 2 hp)
  have h₀ := Nat.mul_le_mul_right (q*u) hr
  have h₁ : 2*x≤2*q*z := by rw [he,Nat.mul_assoc,Nat.mul_left_comm q];omega
  have h₂ : 2*z≤2^(Nat.log 2 z+2) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le
  have h₃ : 2≤Q 2 z := by
    have := quotient_spacing (by omega : 0<z) (by decide : 0<1) (by decide : 1≤2)
    have := q_pos (by decide : 0<1) (by omega : 0<z)
    omega
  rw [Nat.pow_add]
  exact hu.absorb h.before h₃ (by omega) h₁ h₂ (h.span_pack_top hz hc hs hf hq) (by positivity) hk

theorem Peak.span_pack_limit (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : q≤z) (hw : TieFlight b k u) (hb : 0<b)
    (hr : 3≤r) (ho : ¬2∣r) (he : z=r*u)
    (hp : z≤q*b) (hk : 2+4*spanBoostCost z≤2^k)
    (hd : d≤2*(q*b)) (hl : 1<d) : Q 2 d≤Q 2 z^3 := by
  have hq' := h.pair.right.large
  obtain ⟨x,hx,_,hu⟩ := h.tie_flight hw hb hr ho he hd
  have h₀ := Nat.mul_le_mul_right (q*u) hr
  have h₁ : 2*x≤2*q*z := by rw [he,Nat.mul_assoc,Nat.mul_left_comm q];omega
  have h₂ := h.span_pack_absorb hz hc hs hf hq hw hb hr ho he hp (by omega)
  have h₃ := q_pos (by decide : 0<2) (by omega : 0<z)
  have h₄ := hu.root h.before hl h₃ le_rfl h₁
  apply (Nat.pow_le_pow_iff_left (Nat.two_pow_pos k).ne').mp
  rw [Nat.pow_succ, Nat.mul_pow]
  exact Nat.le_trans h₄ (Nat.mul_le_mul_left _
    (Nat.le_trans h₂ (Nat.pow_le_pow_right h₃ hk)))

end A211384Rounding
#print axioms A211384Rounding.Peak.span_pack_absorb
#print axioms A211384Rounding.Peak.span_pack_limit
