import A211384SuperTripleProduct

/-!
# Using two weighted comparisons on overlapping intervals
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

def Bound (t B N p q r G C : ℕ) : Prop :=
  G * (W t B N*W t B r) ≤ C * (W t B (p*r)*W t B (q*r))

theorem Bound.symm (h : Bound t B N p q r G C) : Bound t B N q p r G C := by
  unfold Bound at *
  rwa [mul_comm (W t B (q*r))]

theorem interval (ht : 0<t) (hb : 0<B) (he : ¬Large N t B) (h : Bound t B N p q r G C)
    (hp : 0<p) (hr : t≤r) (hl : 0<l) (hx : 0<x) (hy : 0<y)
    (ho : ¬2∣p ∨ ¬2∣l) (ho' : ¬2∣x ∨ ¬2∣y)
    (h₀ : p*l*r<N) (h₁ : x*y*l*r<N) (h₂ : q≤y*l) :
    G*W t B (x*l*r) ≤ C*W t B (p*l*r) := by
  have hz := hr.trans (Nat.le_mul_of_pos_left _ hl)
  have hh := sup_product he ht hb hp hl hr ho h₀
  have hh' := sup_product he ht hb hx hy hz ho' (by rwa [←mul_assoc])
  have hy₀ := Nat.mul_pos (Nat.mul_pos hy hl) (show 0<r by omega)
  have hy₁ := wmono (t:=t) hb (Nat.mul_le_mul_right r h₂)
  rw [←mul_assoc x l,←mul_assoc y l,←mul_assoc (x*y) l] at hh'
  have hh₁ := (hh'.trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb h₁.le)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (wpos (t:=t) hb (Nat.mul_pos hp (by omega : 0<r)))
    (Nat.mul_pos (wpos (t:=t) hb hy₀)
      (wpos (t:=t) hb (by omega : 0<r))))
  calc
    _ = G*(W t B (x*l*r)*W t B (y*l*r))*(W t B (p*r)*W t B r) := by ring
    _ ≤ G*(W t B N*W t B (l*r))*(W t B (p*r)*W t B r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh₁)
    _ = G*(W t B N*W t B r)*(W t B (p*r)*W t B (l*r)) := by ring
    _ ≤ C*(W t B (p*r)*W t B (q*r))*(W t B (p*l*r)*W t B r) := Nat.mul_le_mul h hh
    _ ≤ C*(W t B (p*r)*W t B (y*l*r))*(W t B (p*l*r)*W t B r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy₁))
    _ = _ := by ring

theorem single (ht : 0<t) (hb : 0<B) (he : ¬Large N t B) (h : Bound t B N p q r G C)
    (_hp : 0<p) (hq : 0<q) (hr : t≤r) (hx : 0<x)
    (ho : ¬2∣x ∨ ¬2∣q) (h₀ : x*q*r<N) : G*W t B (x*r) ≤ C*W t B (p*r) := by
  have hh := sup_product he ht hb hx hq hr ho h₀
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (wpos (t:=t) hb (Nat.mul_pos hq (by omega : 0<r))) (wpos (t:=t) hb (by omega : 0<r)))
  calc
    _ = G*(W t B (x*r)*W t B (q*r))*W t B r := by ring
    _ ≤ G*(W t B N*W t B r)*W t B r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (hh.trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb h₀.le))))
    _ ≤ C*(W t B (p*r)*W t B (q*r))*W t B r := Nat.mul_le_mul_right _ h
    _ = _ := by ring
/-- This uniform lower bound follows from growth above the dyadic scale. -/
def Growth (N r t B C : ℕ) :=
  ∀ i j, 0 < i → 2*i < j → j*r<N → C^2*W t B (i*r)<W t B (j*r)

theorem conflict {i j m n : ℕ} (hb : 0<B) (hg : Growth N r t B C)
    (h₁ : W t B (j*r) ≤ C*W t B (i*r))
    (h₂ : W t B (n*r) ≤ C*W t B (m*r))
    (hi : 0 < i) (hs : m≤j) (hl : 2*i < n) (hu : n*r<N) : False := by
  apply (hg i n hi hl hu).not_ge
  have h₄ := h₂.trans (Nat.mul_le_mul_left _ (wmono (t:=t) hb (Nat.mul_le_mul_right _ hs)))
  rw [sq,mul_assoc]
  exact h₄.trans (Nat.mul_le_mul_left _ h₁)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.interval
#print axioms SuperGrowth.Triple.single
#print axioms SuperGrowth.Triple.conflict
