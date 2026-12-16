import A211384SuperTripleEven

/-!
# An auxiliary base close to one third of r for ten times a prime
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

private theorem five_cancel {C A B H U V W E F Z : ℕ} (hA : 0<A) (hB : 0<B)
    (hV : V≤W) (hW : C^4*U<W)
    (h₀ : H*H≤F*U) (h₁ : A*A≤E*V) (h₂ : A*E≤Z*V)
    (h₃ : A*F≤Z*W) (h₄ : B*B≤Z*H) (h₅ : Z*W≤C*(A*B)) : False := by
  have h₆ : A^3 ≤ Z*V^2 := by
    calc
      A^3 = A*(A*A) := by ring
      _ ≤ A*(E*V) := Nat.mul_le_mul_left _ h₁
      _ = A*E*V := by ring
      _ ≤ Z*V*V := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  have h₇ : A*B^4 ≤ Z^3*W*U := by
    calc
      _ = A*(B*B)^2 := by ring
      _ ≤ A*(Z*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄ _)
      _ = A*Z^2*(H*H) := by ring
      _ ≤ A*Z^2*(F*U) := Nat.mul_le_mul_left _ h₀
      _ = Z^2*(A*F)*U := by ring
      _ ≤ Z^2*(Z*W)*U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
      _ = _ := by ring
  have h₈ : (A*B)^4 * W ≤ (A*B)^4 * (C^4*U) := by
    calc
      _ = (A^3*(A*B^4))*W := by ring
      _ ≤ (Z*V^2*(Z^3*W*U))*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₆ h₇)
      _ ≤ (Z*W^2*(Z^3*W*U))*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV _)))
      _ = (Z*W)^4*U := by ring
      _ ≤ (C*(A*B))^4*U := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₅ _)
      _ = _ := by ring
  exact hW.not_ge (Nat.le_of_mul_le_mul_left h₈ (by positivity))

theorem five (hr : 30≤r) (ht : 0<t) (hb : 0<B) (ht' : t≤(r+2)/3)
    (he : ¬Large (2*(2*5*r)) t B) (h : Bound t B (2*(2*5*r)) 2 5 r 1 C)
    (hg : C^4*W t B ((r+2)/3) < W t B r) : False := by
  let u := (r+2)/3
  have hu : t≤u ∧ r≤3*u ∧ 3*u≤r+2 := by unfold u;omega
  have h₀ : W t B (5*u)*W t B (5*u) ≤ W t B (9*r)*W t B u := by
    exact (sup_product he ht hb (x:=5) (y:=5) (d:=u) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)).trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb (by omega)))
  have h₁ : W t B (2*r)*W t B (2*r) ≤ W t B (18*u)*W t B (2*u) := by
    have h' := sup_product he ht hb (x:=3) (y:=3) (d:=2*u) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    rw [show 3*3*(2*u)=18*u by omega] at h'
    exact (Nat.mul_le_mul (wmono (t:=t) hb (by omega)) (wmono (t:=t) hb (by omega))).trans h'
  have h₂ : W t B (2*r)*W t B (18*u) ≤ W t B (2*(2*5*r))*W t B (2*u) := by
    have h' := sup_product he ht hb (x:=3) (y:=9) (d:=2*u) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    rw [show 9*(2*u)=18*u by omega] at h'
    exact (Nat.mul_le_mul_right _ (wmono (t:=t) hb (by omega))).trans
      (h'.trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb (by omega))))
  have h₃ : W t B (2*r)*W t B (9*r) ≤ W t B (2*(2*5*r))*W t B r :=
    (sup_product he ht hb (x:=2) (y:=9) (d:=r) (by decide) (by decide) (by omega)
      (.inr (by decide)) (by omega)).trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb (by omega)))
  have h₄ : W t B (5*r)*W t B (5*r) ≤ W t B (2*(2*5*r))*W t B (5*u) := by
    have h' := sup_product he ht hb (x:=3) (y:=3) (d:=5*u) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    exact (Nat.mul_le_mul (wmono (t:=t) hb (by omega)) (wmono (t:=t) hb (by omega))).trans
      (h'.trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb (by omega))))
  unfold Bound at h
  rw [one_mul] at h
  exact five_cancel (wpos (t:=t) hb (by omega)) (wpos (t:=t) hb (by omega))
    (wmono hb (by omega)) hg h₀ h₁ h₂ h₃ h₄ h

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.five
