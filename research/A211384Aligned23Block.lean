import A211384Aligned23Final

/-!
# The quotient of the common predecessor block divides the whole prime-pair gap
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

/-- At the common predecessor, divide out both consecutive quotients.
The remaining factor is a divisor of the gap, even when neither
quotient is prime. -/
theorem block_gap (h : Aligned n p q l V) (hc : c∣q-p)
    (hx : (V+1)*V*x∣a ((l+1)*l*c)) : x∣a q-a p := by
  have hv : 0<V := by
    rw [←h.quotients.2.1]
    exact h.size.trans (mult_lower h.right.pos _)
  have h₀ := hx.trans (term_dvd (Nat.mul_dvd_mul_left ((l+1)*l) hc))
  rw [mul_assoc (l+1) l,←h.cofactor.1,mult_eq (l+1),h.quotients.2.2.1,
    ←h.width.1,←mul_assoc] at h₀
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by omega) hv) h₀

theorem double_gap (h : Aligned n p q l V) (hx : (V+1)*V*x∣a ((l+1)*l*2)) :
    x∣a q-a p := by
  have hp := h.left.eq_two_or_odd.resolve_left (by have := h.odd;omega)
  have hq := h.right.eq_two_or_odd.resolve_left (by have := h.odd;have := h.order;omega)
  exact h.block_gap (show 2∣q-p by omega) hx

/-- When the first prime carries a power of the upper quotient,
each modulus coming from this block gives an order condition. -/
theorem block_order (h : Aligned n p q l V) (hc : c∣q-p)
    (hx : (V+1)*x∣a ((l+1)*l*c)) (ha : a p=(V+1)^k) :
    (V+1)^k ≡ 1 [MOD x] := by
  have h₀ := hx.trans (term_dvd (Nat.mul_dvd_mul_left ((l+1)*l) hc))
  rw [mul_assoc (l+1) l,←h.cofactor.1,mult_eq (l+1),h.quotients.2.2.1] at h₀
  have h₁ := Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos V) h₀
  rw [←ha,OMA.A211384.prime_increment _ h.odd h.left]
  exact ((Nat.modEq_iff_dvd' (by omega : 1≤a (p-1)+1)).mpr
    (by rw [Nat.add_sub_cancel];exact h₁)).symm

theorem period (hx : 0<x) (hh : r^k ≡ 1 [MOD y]) (hu : r^x ≡ 1 [MOD y])
    (ht : ∀ i : Fin x, r^i.val%y=1%y → i.val=0) : x∣k := by
  have h₀ := hu.pow (k/x)
  rw [one_pow,←pow_mul] at h₀
  have h₁ := h₀.mul_left (r^(k%x))
  rw [←pow_add,Nat.mod_add_div,mul_one] at h₁
  exact Nat.dvd_of_mod_eq_zero (ht ⟨k%x,Nat.mod_lt k hx⟩ (h₁.symm.trans hh))

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.block_gap
#print axioms A211384Reflect19.Aligned.double_gap
#print axioms A211384Reflect19.Aligned.block_order
#print axioms A211384Reflect19.Aligned.period
