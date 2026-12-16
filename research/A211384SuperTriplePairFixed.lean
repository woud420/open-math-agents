import A211384SuperTriplePairGcd

/-!
# The fixed pair argument at an arbitrary base
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

private theorem weight (hb : 0<B) (hr : 0<r)
    (h : a (2*(p*q*r))*a r ≤ C*(a (p*r)*a (q*r))) :
    Bound r B (2*(p*q*r)) p q r 1 (C*B^(2*(p*q)+1)) := by
  unfold Bound W
  rw [one_mul, Nat.div_self hr,←mul_assoc 2 (p*q),Nat.mul_div_cancel _ hr]
  calc
    _ = a (2*(p*q)*r)*a r*B^(2*(p*q)+1) := by rw [pow_add];ring
    _ ≤ C*(a (p*r)*a (q*r))*B^(2*(p*q)+1) := by rw [mul_assoc 2 (p*q)];exact Nat.mul_le_mul_right _ h
    _ = C*B^(2*(p*q)+1)*(a (p*r)*a (q*r)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)))

theorem fixed (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hb : 0<B) (C : ℕ) :
    ∀ᶠ r : ℕ in atTop, a (2*(p*q*r))*a r ≤ C*(a (p*r)*a (q*r)) →
      Failure (2*(p*q*r)) B := by
  by_cases hh : p=2 ∧ (q=5 ∨ q=7)
  · obtain ⟨rfl,hq'⟩ := hh
    obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two (B^4*C^2) 25 12 (by decide) (by decide))
    obtain ⟨k,hk⟩ := eventually_atTop.mp (above_two (B^6*C^3) 5 2 (by decide) (by decide))
    filter_upwards [eventually_ge_atTop m,eventually_ge_atTop k,eventually_ge_atTop 30]
      with r hg hg' hr hc
    rw [show 2*(2*q*r)=4*(q*r) by ring] at hc
    by_contra he
    have he' (x y d : ℕ) (hx : x.Prime) (hy : y.Prime) (ho : x≠2 ∨ y≠2)
        (hd : 1<d) (hl : x*y*d<2*(2*q*r)) : Q x d ≤ B*Q x (y*d) :=
      le_of_not_gt fun hv => he ⟨x,y,d,hx,hy,ho,hd,hl,hv⟩
    rcases hq' with rfl|rfl
    · let d := (5*r+5)/6
      have hd : 5*r≤6*d ∧ 6*d≤5*r+5 := by unfold d;omega
      exact (hm (2*r) (by omega) (5*d) (by omega)).not_ge (ten_tiny_bound hr hd.1 hd.2 hc
        (he' 2 5 d (by decide) (by decide) (by decide) (by omega) (by omega))
        (he' 2 3 r (by decide) (by decide) (by decide) (by omega) (by omega))
        (he' 3 3 (2*d) (by decide) (by decide) (by decide) (by omega) (by omega))
        (he' 2 3 (3*r) (by decide) (by decide) (by decide) (by omega) (by omega)))
    let d := (7*r+7)/8
    let s := (7*r+2)/3
    have hd : 7*r≤8*d ∧ 8*d≤7*r+7 := by unfold d;omega
    have hs : 7*r≤3*s ∧ 3*s≤7*r+2 := by unfold s;omega
    exact (hk (2*r) (by omega) (5*r) (by omega)).not_ge (fourteen_tiny_bound hr hd.1 hd.2 hs.1 hs.2 hc
      (he' 2 7 d (by decide) (by decide) (by decide) (by omega) (by omega))
      (he' 2 7 (2*d) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he' 2 3 (4*d) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he' 2 5 r (by decide) (by decide) (by decide) (by omega) (by omega))
      (he' 2 3 r (by decide) (by decide) (by decide) (by omega) (by omega))
      (he' 3 3 s (by decide) (by decide) (by decide) (by omega) (by omega)))
  filter_upwards [growth p q (C*B^(2*(p*q)+1)) hb hp.pos hq.pos,
    eventually_ge_atTop 2] with r hg hr h
  obtain ⟨x,y,d,hx,hy,ho,_,_,_,hd,hl,hf⟩ := Seven.reduction hp hq ho hh
    (show 0<r by omega) hb le_rfl (weight hb (by omega) h) (hg r)
  exact ⟨x,y,d,hx,hy,ho,by omega,hl,hf⟩

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.fixed
