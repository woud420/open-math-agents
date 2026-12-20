import A211384Track22FiniteCofaceTrimLimit

/-!
# Any deletion, including two, can be tested at the cost of the side predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TrimBoth (p z : Nat) :=
  ∃ r x k, IsPrime r ∧ 1<x ∧ z=r*x ∧ 3^(k+1)<p*r ∧
    (7*trimFuel p z x)^(k+1)*a (p*z-1) ≤ (a (z-1)*G p r x)^(k+1)*a x

theorem trim_reset (hp : IsPrime p) (hr : IsPrime r) (hx : 0<x)
    (he : a (p*(r*x))=modulus (p*(r*x))) :
    C p r x=faceTrim p (r*x) x := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hz := Nat.mul_pos hr' hx
  apply Nat.eq_of_mul_eq_mul_right (pair_pos hp' hr' hx)
  rw [face_pair_mul hp.large hr.large hx,←he,←quot p (r*x),L,
    ←rise_residual_lcm (positive (Nat.mul_pos hp' hx)),←Nat.mul_assoc]
  exact congrArg (· * a (r*x)) (face_trim_mul hp' hz (Nat.dvd_mul_left x r)).symm

theorem TrimBoth.short (ht : TrimBoth p z) (h : Prior n) (hp : IsPrime p)
    (hn : p*z≤n) (he : a (p*z)=modulus (p*z)) : ¬TallJump p z := by
  obtain ⟨r,x,k,hr,hx,rfl,hk,hh⟩ := ht
  intro ha
  have hv := h.pair_power_price hp hr.large hx hn ha hk (by omega)
  rw [trim_reset hp hr (by omega) he] at hv
  have hz := Nat.mul_pos (Nat.zero_lt_of_lt hr.large) (by omega : 0<x)
  have ht := Nat.le_of_dvd (trim_fuel_pos (Nat.zero_lt_of_lt hp.large))
    (trim_fuel_div hp hz (Nat.dvd_mul_left x r) he)
  exact Nat.not_le_of_lt hv (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 7 ht) _)) hh)

end A211384Rounding
#print axioms A211384Rounding.trim_reset
#print axioms A211384Rounding.TrimBoth.short
