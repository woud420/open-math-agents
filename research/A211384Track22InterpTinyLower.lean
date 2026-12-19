import A211384Track22InterpTinyRow

/-!
# A bound using the smaller quotient after the decrease
-/
namespace A211384Rounding

variable {s x q : Nat}

theorem Prior.interp_tiny_lower (h : Prior (2*q*(2*(s*x)))) (hq : 3≤q) (hl : q≤s)
    (ho : ¬2∣q) (hx : 1<x)
    (h₁ : Q 2 (s*x)=Q 2 x) (h₂ : Q 2 (s*(q*x))=Q 2 (q*x))
    (he : q=s ∨ 2*q<s ∨ q<s ∧ 2*s≤3*q) :
    a (2*(s*x))≤Q 2 (q*(2*(s*x)))*a (2*(s*x)-1) := by
  have ht := Nat.mul_le_mul_right x hq
  rw [Nat.mul_left_comm s q] at h₂
  rcases he with he|he|⟨hu,hv⟩
  · subst s
    apply h.interp_tiny_row hq hl ho hx hx (by omega : 0<2*q+1) (by omega)
      _ _ (h₂.trans h₁)
    · rw [Nat.succ_mul (2*q) x,Nat.mul_assoc]
      omega
    rw [Nat.succ_mul (2*q) x,Nat.mul_assoc,Nat.sub_mul,Nat.mul_assoc]
    omega
  · let k := (2*s+q-1)/(2*q)
    have hk := Nat.div_add_mod (2*s+q-1) (2*q)
    have hk' := Nat.mod_lt (2*s+q-1) (by omega : 0<2*q)
    have hk₁ : 2*s≤q*(2*k+1) ∧ q*(2*k+1)≤3*s-2 := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,←Nat.mul_assoc 2 q]
      unfold k
      omega
    apply h.interp_tiny_row hq hl ho hx (by omega : 1<q*x) (by omega : 0<2*k+1)
      (by omega) _ _ h₂
    · rw [←Nat.mul_assoc (2*k+1),Nat.mul_comm _ q,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right x hk₁.1
    rw [←Nat.mul_assoc (2*k+1),Nat.mul_comm _ q,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right x (by omega)
  apply h.interp_tiny_row hq hl ho hx (by omega : 1<q*x) (by decide : 0<3)
    (by decide) _ _ h₂
  · rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right x hv
  rw [←Nat.mul_assoc 3,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right x (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_tiny_lower
