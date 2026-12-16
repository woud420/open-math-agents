import A211384SuperTripleBoundary
import A211384SuperTripleRatio

/-!
# An adjustable comparison using two prime pairs
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

def Failure (N B : ℕ) : Prop :=
  ∃ x y d : ℕ, x.Prime ∧ y.Prime ∧ (x≠2 ∨ y≠2) ∧ 1<d ∧
    x*y*d<N ∧ Loss x y B d

theorem chain (hb : 0<B) (hy : y.Prime) (ho : 2<y)
    (hd : 1<d) (hx : 0<x) (hl : y*x*d<N) (he : ¬Failure N B) :
    Q y d ≤ B^x * Q y (x*d) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x=1
    · rw [h,one_mul];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)
    obtain ⟨u,hu,v,hv⟩ := Nat.exists_prime_and_dvd h
    have hv' := Nat.pos_of_mul_pos_left (show 0<u*v by omega)
    have hv₀ : v<x := by rw [hv];simpa using Nat.mul_lt_mul_of_pos_right hu.one_lt hv'
    have h₀ := ih v hv₀ hv' ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hv₀.le)).trans_lt hl)
    have h₁ : Q y (v*d) ≤ B*Q y (u*(v*d)) := by
      by_contra! hh
      exact he ⟨y,u,v*d,hy,hu,.inl (by omega),hd.trans_le (Nat.le_mul_of_pos_left _ hv'),
        by rwa [←mul_assoc,mul_assoc y,←hv],hh⟩
    rw [←mul_assoc,←hv] at h₁
    refine h₀.trans ((Nat.mul_le_mul_left _ h₁).trans ?_)
    rw [←mul_assoc,←pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hv₀)

theorem comparison (hp : p.Prime) (hy₀ : 0<y) (hr : 1<r) (hl : l.Prime) (hl₀ : 2<l)
    (h₀ : p*l*r<2*(p*q*r)) (h₁ : x*y*l*r<2*(p*q*r)) (h₂ : q≤y*l)
    (h : a (2*(p*q*r))*a r ≤ C*(a (p*r)*a (q*r))) (he : ¬Failure (2*(p*q*r)) B)
    (hx : Q y (l*r) ≤ G*Q y (x*(l*r))) :
    a (x*l*r) ≤ G*C*B*a (p*l*r) := by
  have hv : Q p r ≤ B*Q p (l*r) :=
    le_of_not_gt fun h' => he ⟨p,l,r,hp,hl,.inr (by omega),hr,h₀,h'⟩
  have hm := row_comparison hv
  have ht := row_comparison hx
  rw [←mul_assoc y l,←mul_assoc x l,←mul_assoc (y*x),mul_comm y x] at ht
  have hu := Nat.mul_le_mul_right (a (l*r)) (Nat.mul_le_mul_left G (increasing.monotone h₁.le))
  have hr' : 0<r := by omega
  have hq := increasing.monotone (Nat.mul_le_mul_right r h₂)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (apos (Nat.mul_pos hp.pos hr'))
    (Nat.mul_pos (apos (Nat.mul_pos (Nat.mul_pos hy₀ hl.pos) hr')) (apos hr')))
  calc
    _ = a (y*l*r)*a (x*l*r)*(a (p*r)*a r) := by ring
    _ ≤ G*a (2*(p*q*r))*a (l*r)*(a (p*r)*a r) :=
      Nat.mul_le_mul_right _ (ht.trans hu)
    _ = G*(a (2*(p*q*r))*a r)*(a (p*r)*a (l*r)) := by ring
    _ ≤ G*(C*(a (p*r)*a (q*r)))*(B*a (p*l*r)*a r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h) hm
    _ ≤ G*(C*(a (p*r)*a (y*l*r)))*(B*a (p*l*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)))
    _ = _ := by ring

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.chain
#print axioms SuperGrowth.Triple.PairWindow.comparison
