import A211384GrowthTripleCost

/-!
# Two overlapping intervals in the row of a common factor
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

variable {G C a₁ b₁ a₂ b₂ : ℕ}

/-- A division-free upper bound for the normalized product. -/
def Bound (N p q r G C : ℕ) : Prop :=
  G * (a N*a r) ≤ C * (a (p*r)*a (q*r))

theorem Bound.symm (h : Bound N p q r G C) : Bound N q p r G C := by
  unfold Bound at *
  rwa [mul_comm (a (q*r))]

theorem interval (he : ¬Decrease N) (h : Bound N p q r G C)
    (hp : 0<p) (hr : 1<r) (hl : 0<l) (hx : 0<x) (hy : 0<y)
    (ho : ¬2∣p ∨ ¬2∣l) (ho' : ¬2∣x ∨ ¬2∣y)
    (h₀ : p*l*r<N) (h₁ : x*y*l*r<N) (h₂ : q≤y*l) :
    G*a (x*l*r) ≤ C*a (p*l*r) := by
  have hz := hr.trans_le (Nat.le_mul_of_pos_left _ hl)
  have hh := super he hp hl hr ho h₀
  have hh' := super he hx hy hz ho' (by rwa [←mul_assoc])
  have hy₀ := Nat.mul_pos (Nat.mul_pos hy hl) (show 0<r by omega)
  have hy₁ := increasing.monotone (Nat.mul_le_mul_right r h₂)
  rw [←mul_assoc x l,←mul_assoc y l,←mul_assoc (x*y) l] at hh'
  have hh₁ := (hh'.trans (Nat.mul_le_mul_right _ (increasing.monotone h₁.le)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (Nat.mul_pos hp (by omega : 0<r)))
    (Nat.mul_pos (pos _ hy₀)
      (pos _ (by omega : 0<r))))
  calc
    _ = G*(a (x*l*r)*a (y*l*r))*(a (p*r)*a r) := by ring
    _ ≤ G*(a N*a (l*r))*(a (p*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh₁)
    _ = G*(a N*a r)*(a (p*r)*a (l*r)) := by ring
    _ ≤ C*(a (p*r)*a (q*r))*(a (p*l*r)*a r) := Nat.mul_le_mul h hh
    _ ≤ C*(a (p*r)*a (y*l*r))*(a (p*l*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy₁))
    _ = _ := by ring

theorem single (he : ¬Decrease N) (h : Bound N p q r G C)
    (_hp : 0<p) (hq : 0<q) (hr : 1<r) (hx : 0<x)
    (ho : ¬2∣x ∨ ¬2∣q) (h₀ : x*q*r<N) : G*a (x*r) ≤ C*a (p*r) := by
  have hh := super he hx hq hr ho h₀
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (Nat.mul_pos hq (by omega : 0<r))) (pos _ (by omega : 0<r)))
  calc
    _ = G*(a (x*r)*a (q*r))*a r := by ring
    _ ≤ G*(a N*a r)*a r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (hh.trans (Nat.mul_le_mul_right _ (increasing.monotone h₀.le))))
    _ ≤ C*(a (p*r)*a (q*r))*a r := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem overlap (he : ¬Decrease N)
    (h₁ : G*a b₁ ≤ C*a a₁) (h₂ : G*a b₂ ≤ C*a a₂)
    (ht : 500≤a₁) (hs : a₂≤b₁) (hl : 2*a₁<b₂) (hu : b₂<N) (hg : 0<G) :
    512*G^2 < C^2 := by
  have hh := Nat.mul_le_mul_right (a a₁) (double_floor (small he) ht (by omega))
  rw [←mult_eq] at hh
  have h₃ := hh.trans_lt (increasing hl)
  have h₄ := h₂.trans (Nat.mul_le_mul_left _ (increasing.monotone hs))
  apply Nat.lt_of_mul_lt_mul_right (a:=a a₁)
  calc
    _ = G*(G*(512*a a₁)) := by ring
    _ < G*(G*a b₂) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h₃ hg) hg
    _ ≤ G*(C*a b₁) := Nat.mul_le_mul_left _ h₄
    _ = C*(G*a b₁) := by ring
    _ ≤ C*(C*a a₁) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

end A211384GrowthTriple
#print axioms A211384GrowthTriple.interval
#print axioms A211384GrowthTriple.single
#print axioms A211384GrowthTriple.overlap
