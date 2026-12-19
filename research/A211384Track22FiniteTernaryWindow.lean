import A211384Track22FiniteThirdDown

/-!
# Strict decrease for the three unresolved odd supports containing three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def SmallerFour (n d b : Nat) :=
  ∃ j u v, d≤900*j ∧ 13*j≤d ∧ j≤3*u ∧ 7*j≤10*v ∧ (j≤2*u ∨ 5*j≤6*v) ∧
    u<n ∧ v<n ∧ SmallFour j ∧ a u*a v<b*modulus j

theorem Prior.tail_window (h : Prior n) (hx : 0<x) (hc : SpanSupport 3 5 7 t x)
    (hd : 105*(t*x)≤2*u) (he : 5*(105*(t*x))≤6*v) (hn : v<n)
    (ht : t=11 ∨ t=13) (hu : a u*a v<b*modulus (105*(t*x)))
    (hw : ThirdRange n (105*(t*x)) (b^2*(105*(t*x))^3) 900) :
    SmallerFour n (105*(t*x)) (b^2*(105*(t*x))^3) := by
  have hh : 11*x≤t*x ∧ t*x≤13*x := by rcases ht with rfl|rfl <;> omega
  have ha := (hw.self (by decide)).1.1 (35*x) (by
    have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 5≤2*(35*x))
      (by omega : 7≤2*(35*x))) (by omega : 39*x≤2*(35*x))
    rw [Nat.pow_succ,Nat.pow_two]
    omega) (by omega)
  have hb : 6*b≤a (35*x) := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.le_trans (by omega) (Nat.le_self_pow (by decide) _))) ha
  obtain ⟨j,hj,hj',hj'',hf⟩ := h.ternary_tail_step hx hc hd he hn ht hu hb
  have h₁ : b*j*j^2≤b^2*(105*(t*x))^3 := by
    rw [Nat.mul_assoc,Nat.mul_comm j (j^2),←Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_left (by omega) _)
  have h₂ := hw.step (by omega : 105*(t*x)≤15*j) (by omega : j≤105*(t*x)) (m:=60)
  obtain ⟨i,y,z,hi,hi',hd',he',ha',hy,hz,ho,hp⟩ := h.third_down (by omega) (by omega)
    (by omega) (by omega) (by omega) (h₂.weaken h₁ (Nat.le_refl _)) hf
  exact ⟨i,y,z,by omega,by omega,hd',he',ha',hy,hz,ho,
    Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_right _ h₁)⟩

theorem Prior.eleven_window (h : Prior n) (hx : 0<x) (hc : SpanSupport 3 5 11 13 x)
    (hd : 2145*x≤2*u) (he : 5*(2145*x)≤6*v) (hn : v<n)
    (hu : a u*a v<b*modulus (2145*x)) (hw : ThirdRange n (2145*x) (b^2*(2145*x)^3) 900) :
    SmallerFour n (2145*x) (b^2*(2145*x)^3) := by
  have hh := h.ternary_eleven hx hc hd he hn hu
  have h₁ := (hw.self (by decide)).1.1 (74*x) (by
    have ha := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 5≤2*(74*x))
      (by omega : 11≤2*(74*x))) (by omega : 39*x≤2*(74*x))
    rw [Nat.pow_succ,Nat.pow_two]
    omega) (by omega)
  have h₂ := Nat.le_self_pow (by decide : 3≠0) (2145*x)
  have hb : 6*b^2≤a (74*x) := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) h₁
  obtain ⟨j,y,z,hj,hj',hi,hl,hy,hz,hp⟩ := ternary_split hx hh hb
  have hc' := Nat.mul_le_mul_left (b^2) (by omega : j≤(2145*x)^3)
  have hv := Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_right _ hc')
  have hf := h.ratio_four (by omega) hi hl (by omega) (hw j (by omega) (by omega)).1 hv
  exact ⟨j,y,z,by omega,by omega,by omega,by omega,.inl hi,by omega,by omega,hf,hv⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_window
#print axioms A211384Rounding.Prior.eleven_window
