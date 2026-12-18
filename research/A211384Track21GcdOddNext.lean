import A211384Track21GcdInner
import A211384Track21GcdOddMarks
import A211384GrowthTripleSmooth

/-!
# If the gap is smaller than the cofactor, any loss needs a large odd jump
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem odd_jump_price (he : ¬Decrease n) (hu : d<n)
    (hd : 2<d) (ho : ¬2∣d) (hj : 2*a (d-1)<a d) :
    5000000<d ∧ a d=M d ∧ (∀ r k : ℕ, r.Prime → d≠r^k) ∧
      (∀ r s : ℕ, r.Prime → s.Prime → d≠r*s) := by
  have hg : 3*a (d-1)<2*a d := by omega
  have hh : 5000000<d := by
    by_contra! h
    exact hg.not_ge (odd_step_bound hd h ho)
  have hm := (A211384Prong.low_multiplier hd hg).resolve_right
    (by have := greedy d hd;omega)
  refine ⟨hh,hm,A211384Prong.no_power (by omega) hg,?_⟩
  intro r s hr hs h
  rcases le_or_gt 500 s with hh'|hh'
  · have := A211384GrowthTriple.smooth he hr hs hh' (h ▸ hu)
    rw [←h] at this
    omega
  have hr' : 500≤r := by
    by_contra! hc
    have := Nat.mul_le_mul (show r≤500 by omega) (show s≤500 by omega)
    omega
  have h₁ : s*r=d := (mul_comm ..).trans h.symm
  have := A211384GrowthTriple.smooth he hs hr hr' (h₁.trans_lt hu)
  rw [h₁] at this
  omega

theorem aligned_odd_jump (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hw : q-p<l) :
    let d := q-p+1
    5000000<d ∧ a d=M d ∧ B*a (q-p)<a d ∧
    (∀ r k : ℕ, r.Prime → d≠r^k) ∧ (∀ r s : ℕ, r.Prime → s.Prime → d≠r*s) := by
  intro d
  have ht := h.grid_gap.1
  have hj := aligned_short h f he hb (d:=1) (by omega)
  have hj' := (Nat.mul_le_mul_right (a (q-p)) hb).trans_lt hj
  have hu : d<l*(l+1)*(q-p) := by
    have h₀ := Nat.le_mul_of_pos_left (l+1) h.size
    have h₁ := Nat.le_mul_of_pos_right (l*(l+1)) (show 0<q-p by omega)
    unfold d
    omega
  have ho : ¬2∣d := by
    have := h.odd
    have := h.left.eq_two_or_odd
    have := h.right.eq_two_or_odd
    unfold d
    omega
  obtain ⟨hd,hm,hp,hs⟩ := odd_jump_price he hu (by unfold d;omega) ho
    (by unfold d;rw [Nat.add_sub_cancel];exact hj')
  exact ⟨hd,hm,hj,hp,hs⟩

end A211384Track20
#print axioms A211384Track20.odd_jump_price
#print axioms A211384Track20.aligned_odd_jump
