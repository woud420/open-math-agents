import A211384SuperTripleBinary
import A211384SuperTripleCells

/-!
# Comparing both prime doubling quotients with no dependence on the primes

Use the product bound at 2qr three times, and an auxiliary comparison
at each of seven earlier rows. The unrestricted ratio Q₂(q) appears
cubed on the right after cancellation.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
variable {u v w i j m n : ℕ}

private theorem link_ends {A Z U V W S D : ℕ}
    (hs : 0<S) (hd : 0<D) (ha : 0<A)
    (h : U^4*S ≤ B^4*Z) (h' : U*D ≤ B*W)
    (h₁ : W*A ≤ B*Z*S) (h₂ : A*A ≤ B*Z*D)
    (h₃ : Z ≤ G*(V*U*A)) (hu : 0<U) :
    U^2 ≤ B^7*G^3*V^3 := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<U^3*D*S*A^3)
  calc
    _ = ((U^4*S)*(U*D))*A^3 := by ring
    _ ≤ (B^4*Z*(B*W))*A^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h')
    _ = B^5*Z*((W*A)*(A*A)) := by ring
    _ ≤ B^5*Z*((B*Z*S)*(B*Z*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
    _ = B^7*Z^3*S*D := by ring
    _ ≤ B^7*(G*(V*U*A))^3*S*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ 3)))
    _ = _ := by ring

private theorem pair_step (h : Q 2 r ≤ B*Q 2 u) (hl : d ≤ u) (hu : 2*u ≤ N) :
    Q 2 r*a d ≤ B*a N := by
  calc
    _ ≤ B*Q 2 u*a u := Nat.mul_le_mul h (increasing.monotone hl)
    _ ≤ _ := by rw [mul_assoc,mul_Q];exact Nat.mul_le_mul_left _ (increasing.monotone hu)

private theorem four_steps (h₁ : Q 2 r ≤ B*Q 2 u) (h₂ : Q 2 r ≤ B*Q 2 v)
    (h₃ : Q 2 r ≤ B*Q 2 w) (h₄ : Q 2 r ≤ B*Q 2 i)
    (hlo : m ≤ u) (hu : 2*u ≤ v) (hv : 2*v ≤ w) (hw : 2*w ≤ i)
    (hi : i ≤ 2*(q*r)) :
    Q 2 r^4*a m ≤ B^4*a (4*(q*r)) := by
  have h₅ := pair_step h₁ hlo hu
  have h₆ := pair_step h₂ le_rfl hv
  have h₇ := pair_step h₃ le_rfl hw
  have h₈ := pair_step h₄ le_rfl
    (by omega : 2*i ≤ 4*(q*r))
  calc
    _ = Q 2 r^3*(Q 2 r*a m) := by ring
    _ ≤ Q 2 r^3*(B*a v) := Nat.mul_le_mul_left _ h₅
    _ = B*Q 2 r^2*(Q 2 r*a v) := by ring
    _ ≤ B*Q 2 r^2*(B*a w) := Nat.mul_le_mul_left _ h₆
    _ = B^2*Q 2 r*(Q 2 r*a w) := by ring
    _ ≤ B^2*Q 2 r*(B*a i) := Nat.mul_le_mul_left _ h₇
    _ = B^3*(Q 2 r*a i) := by ring
    _ ≤ B^3*(B*a (4*(q*r))) := Nat.mul_le_mul_left _ h₈
    _ = _ := by ring

theorem comparison (hq : q.Prime) (hr : r.Prime) (hq' : 3≤q)
    (ha : a (4*(q*r)) ≤ G*M (2*q*r))
    (h₁ : Q 2 r ≤ B*Q 2 u) (h₂ : Q 2 r ≤ B*Q 2 v)
    (h₃ : Q 2 r ≤ B*Q 2 w) (h₄ : Q 2 r ≤ B*Q 2 i)
    (h₅ : Q 2 r ≤ B*Q 2 j)
    (h₆ : Q 3 m ≤ B*Q 3 (5*m)) (h₇ : Q 3 n ≤ B*Q 3 (3*n))
    (hlo : m ≤ u) (hu : 2*u ≤ v) (hv : 2*v ≤ w) (hw : 2*w ≤ i)
    (hi : i ≤ 2*(q*r)) (hj : n ≤ j) (hj' : 2*j ≤ 3*m)
    (hm : q*r ≤ 5*m) (hm' : 15*m ≤ 4*(q*r))
    (hn : q*r ≤ 3*n) (hn' : 9*n ≤ 4*(q*r)) :
    Q 2 r^2 ≤ B^7*G^3*Q 2 q^3 := by
  have h := Nat.mul_pos hq.pos hr.pos
  have ht := row_comparison (x:=3) (y:=5) (d:=m) h₆
  have ht' := row_comparison (x:=3) (y:=3) (d:=n) h₇
  refine link_ends (apos (by omega)) (apos (by omega)) (apos h)
    (four_steps h₁ h₂ h₃ h₄ hlo hu hv hw hi) (pair_step h₅ hj hj') ?_ ?_
    (even_total hq hr hq' ha) (by
      have := apos (Nat.mul_pos (by decide : 0<2) hr.pos)
      rw [←mul_Q] at this
      exact Nat.pos_of_mul_pos_right this)
  · exact (Nat.mul_le_mul_left _ (increasing.monotone hm)).trans
      (ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone hm'))))
  have h₀ := increasing.monotone hn
  exact (Nat.mul_le_mul h₀ h₀).trans
    (ht'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone hn'))))

def Thin (q r B : ℕ) : Prop :=
  (∀ m, 460*(q*r) ≤ 2000*m → 2000*m ≤ 465*(q*r) → B*Q 3 (5*m) < Q 3 m) ∨
  (∀ n, 667*(q*r) ≤ 2000*n → 2000*n ≤ 670*(q*r) → B*Q 3 (3*n) < Q 3 n) ∨
  ∃ i ∈ ([47,67,96,194,390] : List ℕ), ∀ d, i*(q*r) ≤ 200*d →
    200*d ≤ (i+1)*(q*r) → B*Q 2 d < Q 2 r

theorem thin_of_ratio (hq : q.Prime) (hr : r.Prime) (hq' : 3≤q)
    (ha : a (4*(q*r)) ≤ G*M (2*q*r))
    (hb : B^7*G^3*Q 2 q^3 < Q 2 r^2) :
    Thin q r B := by
  by_contra h
  unfold Thin at h
  push Not at h
  obtain ⟨⟨m,h₁,h₂,hm⟩,⟨n,h₃,h₄,hn⟩,h⟩ := h
  obtain ⟨u,h₅,h₆,hu⟩ := h 47 (by decide)
  obtain ⟨j,h₇,h₈,hj⟩ := h 67 (by decide)
  obtain ⟨v,h₉,h₁₀,hv⟩ := h 96 (by decide)
  obtain ⟨w,h₁₁,h₁₂,hw⟩ := h 194 (by decide)
  obtain ⟨i,h₁₃,h₁₄,hi⟩ := h 390 (by decide)
  apply hb.not_ge
  apply comparison hq hr hq' ha hu hv hw hi hj hm hn <;> omega

end Uniform
#print axioms SuperGrowth.Triple.Uniform.thin_of_ratio
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.comparison
