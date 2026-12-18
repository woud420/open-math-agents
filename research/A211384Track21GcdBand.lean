import A211384Track21GcdAntitone

/-!
# Every small multiplier, including those not dividing the width

At every index x in the band lt ≤ rx ≤ (l+1)t with 0<r<l
the quotient Q_r(x) can be read off from either endpoint by division.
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

theorem aligned_band (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 0<r) (hl : r<l)
    (hx : l*(q-p)≤r*x) (hy : r*x≤(l+1)*(q-p)) :
    B*a (q-p)<a x ∧ mult r x=a ((l+1)*(q-p))/a x ∧
    mult r x=(a (l*(q-p))-1)/a x+1 := by
  have ht := h.grid_gap.1
  have hl₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hx₀ : q-p<x := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_lt_mul_of_pos_right hl (by omega : 0<q-p)).trans_le hx)
  have h₀ := grid_inner f hl₀ he ht hr hl hx₀ hx hy
  have h₁ := increasing.monotone hx
  have h₂ := increasing.monotone hy
  have h₃ : a ((l+1)*(q-p))=a (l*(q-p))+B*a (q-p) := by
    rw [mult_eq l,mult_eq (l+1),f.left,f.right,Nat.succ_mul,add_mul]
  have h₄ := pos x (by omega)
  have h₅ := pos _ (Nat.mul_pos h.size (show 0<q-p by omega))
  rw [mult_eq r x] at h₁ h₂
  refine ⟨h₀,le_antisymm ((Nat.le_div_iff_mul_le h₄).mpr h₂) ?_,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h₄).mpr (by rw [Nat.succ_mul (mult r x)];omega))
  apply le_antisymm
  · apply Nat.le_of_mul_le_mul_right _ h₄
    have h₆ := Nat.lt_mul_div_succ (a (l*(q-p))-1) h₄
    rw [mul_comm (a x)] at h₆
    have h₇ := Nat.mul_le_mul_right (a x) (show mult r x≤(a (l*(q-p))-1)/a x+1 by
      by_contra! hh
      have h₈ := Nat.mul_le_mul_right (a x) hh
      rw [Nat.succ_mul] at h₈
      omega)
    exact h₇
  exact (Nat.div_lt_iff_lt_mul h₄).mpr (by omega)

theorem aligned_all_antitone (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 0<r) (hl : r<l)
    (hx : l*(q-p)≤r*x) (hy : r*y≤(l+1)*(q-p)) (hxy : x≤y) :
    mult r y≤ mult r x := by
  have hh := Nat.mul_le_mul_left r hxy
  have h₀ := aligned_band h f he hb hr hl hx (hh.trans hy)
  have h₁ := aligned_band h f he hb hr hl (hx.trans hh) hy
  rw [h₀.2.1,h₁.2.1]
  exact Nat.div_le_div_left (increasing.monotone hxy) ((Nat.zero_le _).trans_lt h₀.1)

end A211384Track20
#print axioms A211384Track20.aligned_band
#print axioms A211384Track20.aligned_all_antitone
