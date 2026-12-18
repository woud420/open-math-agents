import A211384Track21InteriorThreeMod

/-!
# Halving a flat odd quotient

Suppose r is odd, r≥21 and Qᵣ is flat under dilation by each i≤r.
Take odd x with r<2x≤r+3. For (r+3)m≤rj, writing F(i)=a(it)/a(t),
  F(2m) F(r) ≤ F(2m) F(2x) ≤ F(2mx) F(2) ≤ F(j) F(r) F(2).
For 3m≤r one may take j=m+1. This gives F(3)≤F(2)³ by applying
F(3)²≤F(9)≤F(10) and successively halving the argument 10, 6 and 4.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem flat_half (he : ¬Decrease n) (ht : 1<t) (hn : r*r*t<n)
    (hr : 21≤r) (ho : ¬2∣r)
    (hf : ∀ i : ℕ, 0< i → i≤r → mult r (i*t)=mult r t)
    (hm : 0< i) (hj : 0<j) (hjr : j≤r) (hh : i*(r+3)≤r*j) :
    mult (2*i) t ≤ mult j t * mult 2 t := by
  have hx : ∃ x : ℕ, ¬2∣x ∧ r<2*x ∧ 2*x≤r+3 :=
    ⟨2*(r/4)+1+2*((r%4)/3),by omega,by omega,by omega⟩
  obtain ⟨x,hx,h₁,h₂⟩ := hx
  have hw : i*x*(2*t) ≤ r*(j*t) := by
    rw [show i*x*(2*t)=i*(2*x)*t by ring,←mul_assoc r j]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left i h₂).trans hh)
  have hs := A211384GrowthTriple.super he hm (by omega : 0<x)
    (by omega : 1<2*t) (.inr hx) (hw.trans_lt
      (by rw [←mul_assoc];exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjr)).trans_lt hn))
  have h₃ := Nat.mul_le_mul_left (a (i*(2*t)))
    (increasing.monotone (show r*t≤x*(2*t) by
      rw [←mul_assoc,mul_comm x];exact Nat.mul_le_mul_right t h₁.le))
  have h₄ := h₃.trans (hs.trans (Nat.mul_le_mul_right _ (increasing.monotone hw)))
  rw [show i*(2*t)=2*i*t by ring,mult_eq (2*i),mult_eq r t,mult_eq r (j*t),
    hf j hj hjr,mult_eq j,mult_eq 2] at h₄
  have h₅ := Nat.pos_of_mul_pos_right (by rw [←mult_eq];exact pos _ (by positivity) :
    0< mult r t*a t)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h₅ (pow_pos (pos t (by omega)) 2))
  calc
    _ = mult (2*i) t*a t*(mult r t*a t) := by ring
    _ ≤ _ := h₄
    _ = _ := by ring

theorem flat_three_from_half (he : ¬Decrease n) (ht : 1<t) (hn : r*r*t<n)
    (hr : 21≤r) (ho : ¬2∣r)
    (hf : ∀ i : ℕ, 0< i → i≤r → mult r (i*t)=mult r t) :
    mult 3 t≤ mult 2 t^3 := by
  have hh (i j : ℕ) := flat_half (i:=i) (j:=j) he ht hn hr ho hf
  have h₀ := hh (i:=5) (j:=6) (by decide) (by decide) (by omega) (by omega)
  have h₁ := hh (i:=3) (j:=4) (by decide) (by decide) (by omega) (by omega)
  have h₂ := hh (i:=2) (j:=3) (by decide) (by decide) (by omega) (by omega)
  have h₃ : mult 3 t * mult 3 t ≤ mult (2*5) t := by
    have hx := mono_product he (by decide : 0<3) ht (by decide : 0<3) (.inl (by decide))
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 3≤r) (by omega : 3≤r))).trans_lt hn)
    apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<t))
    rw [mul_assoc,←mult_eq,←mult_eq]
    exact (Nat.mul_le_mul_right _ hx).trans
      (by rw [←mult_eq];exact increasing.monotone (by omega))
  have h₄ := h₀.trans (Nat.mul_le_mul_right _ (h₁.trans (Nat.mul_le_mul_right _ h₂)))
  have h₅ := Nat.pos_of_mul_pos_right (by rw [←mult_eq];exact pos _ (by omega) :
    0< mult 3 t*a t)
  apply Nat.le_of_mul_le_mul_right _ h₅
  exact h₃.trans (h₄.trans_eq (by ring))

end A211384Track20
#print axioms A211384Track20.flat_half
#print axioms A211384Track20.flat_three_from_half
