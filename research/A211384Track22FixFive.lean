import A211384Track22FixGap

/-!
# Five copies of a doubling quotient fit inside scale twenty-two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_gain_five (h : Prior n) (hd : 1<d) (hx : 1000*d≤x)
    (hn : 22*x<n) (hc : Q 2 x≤b) : Q 2 d^5≤b^2*Q 22 x := by
  let u := (7*x+9)/10
  have hu : 7*x≤10*u ∧ 10*u≤7*x+9 := by unfold u;omega
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hs := h.straddle_three hd (by omega : u+2*d≤x) (by omega) (by omega) hc
  have ht := h.scale twoPrime hd hi (.inr ho) (by omega)
  have hv := h.scale threePrime (by omega : 1<u) (by decide : 0<3)
    (.inl (by decide)) (by omega)
  have ha := Nat.mul_le_mul ht (term_mono h₁)
  rw [quot] at ha
  have hw := Nat.le_trans hs (Nat.mul_le_mul_left b hv)
  have hb := Nat.pow_le_pow_left hw 2
  rw [Nat.mul_pow b,←Nat.pow_two (Q 2 d),←Nat.pow_mul] at hb
  have hj := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<3*u)
    (by decide : 0<1) (m:=2) (by rw [Nat.one_mul, show (3:Nat)^2=9 by decide];omega)
  rw [Nat.one_mul,show (3:Nat)^2=9 by decide] at hj
  have he := Nat.mul_le_mul hb (Nat.le_trans ha
    (term_mono (by omega : 2*(i*d)≤3*u)))
  rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.mul_assoc (b^2)] at he
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.mul_assoc (b^2),quot]
  exact Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.le_trans hj (term_mono (by omega))))

theorem fix_short_chain (hq : 1<q) (hr : r≤4*q) (hl : 11*q≤4*r)
    (h₁ : Q 2 q≤b) (h₂ : Q 2 r≤b) (h₃ : Q 2 (2*q)≤d) (h₄ : Q 2 (2*r)≤d) :
    Q 11 q≤b^2*d^2 := by
  have hi := low_chain (by omega) (by omega : 2*q≤2*q) (by omega : r≤2*(2*q)) h₁ h₃
  have hj := low_chain (by omega) (by omega : 2*r≤2*r) (by omega : 11*q≤2*(2*r)) h₂ h₄
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot]
  apply Nat.le_trans (Nat.le_trans hj (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)))
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_gain_five
#print axioms A211384Rounding.fix_short_chain
