import A211384Track22FiniteSpanSeven

/-!
# Eliminating the support 2, 3, 5 with a fractional shift
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_tenths (h : Prior n) (hi : 91≤d)
    (hd : d≤2*u) (he : 7*d≤10*v) (hn : v<n) (hn' : u<n) (hb : ThirdPay n d w)
    (hu : a u*a v<w*modulus d) : SmallFour d := by
  rcases h.tenths_outcome (by omega) hd he hn hn' hb hu with hh|⟨x,rfl,hx,hc⟩
  · exact hh
  let m := (10*x+2)/3
  have hm : 10*x≤3*m ∧ 6*m≤21*x ∧ m≤5*x := by unfold m;omega
  have hv := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<m)
    (.inr (by decide)) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul
    (term_mono (by omega : 2*(3*x)≤2*m)) (term_mono (by omega : 2*(5*x)≤3*m)))
    (Nat.le_trans hv (Nat.mul_le_mul (term_mono (by omega : 2*(3*m)≤v)) (term_mono hm.2.2)))
  have hw := small_mod_three twoPrime threePrime fivePrime hx hc
  have hh := hb.lower (by omega : 2≤3*x) (by omega) (by omega)
  apply False.elim
  apply Nat.not_lt_of_ge _ hu
  rw [Nat.mul_comm w,show 30*x=2*(3*(5*x)) by omega]
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*x))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
  rw [Nat.mul_assoc (a (3*(5*x)))] at hw
  rw [Nat.mul_assoc (a u)]
  exact Nat.le_trans hw (Nat.mul_le_mul (term_mono (by omega)) ha)

theorem span_tenths_uniform (w k : Nat) :
    ∃ m, ∀ n d u v, Prior n → m≤d → d≤2*u → 7*d≤10*v → v<n → u<n →
      a u*a v<w*d^k*modulus d → SmallFour d := by
  obtain ⟨m,hm⟩ := third_pay_uniform w k
  exact ⟨m+91,fun n d u v h hi hd he hn hn' hu=>
    h.span_tenths (by omega) hd he hn hn' (hm n d h (by omega)) hu⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_tenths
#print axioms A211384Rounding.span_tenths_uniform
