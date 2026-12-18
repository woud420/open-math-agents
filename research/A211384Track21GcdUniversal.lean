import A211384Track21GcdCorner

/-!
# A localized alternative at an aligned bad step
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

theorem grid_corner (f : Aligned.Grid l t V B) (ht : 1<t)
    (he : ¬Decrease (l*(l+1)*t)) (hr : r.Prime) (hs : s.Prime)
    (hl : r*x=l) (hk : s*y=l+1) (hl₀ : 0<l) :
    let z := x*(y*t)
    upperG r s z=1 ∧ pairCarry r s z=1 ∧ B≤factorG r s z ∧
      mult r z=mult r (s*z)*factorG r s z ∧
      (1<factorG r s z → First r s z) := by
  intro z
  have ht₀ : 0<t := by omega
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hy := Nat.pos_of_mul_pos_left (by omega : 0<s*y)
  have hz : 1<z := ht.trans_le ((Nat.le_mul_of_pos_left _ hy).trans
    (Nat.le_mul_of_pos_left _ hx))
  have hz' : 0<z := by omega
  have ht₁ := grid_top_one hl₀ f ht₀ hl hk
  have ht₂ := (grid_top_exact hl₀ f ht₀ hr hs hl hk).2.1
  have h₀ := grid_corner_ratio he ht hl hk hr.one_lt hs.one_lt hx hy
    (by omega) (by rw [f.across,f.left])
  have h₁ : mult r z=mult r (s*z)*factorG r s z := reduced_top hz' hr.pos hs.pos ht₁
  have hp := hr.pos.trans_le (mult_lower (Nat.mul_pos hs.pos hz') r)
  have h₂ := Nat.le_of_mul_le_mul_left (h₀.trans_eq h₁) hp
  refine ⟨ht₁,ht₂,h₂,h₁,fun hh => ⟨hr,hs,?_,hz,?_,?_⟩⟩
  · by_contra! h
    rw [h.1] at hl
    rw [h.2] at hk
    omega
  · rw [h₁]
    simpa using Nat.mul_lt_mul_of_pos_left hh hp
  rw [show r*s*z=l*(l+1)*t by unfold z;rw [←hk,←hl];ring]
  exact he

theorem aligned_corners (h : Aligned n p q l V)
    (he : ¬Decrease (l*(l+1)*(q-p))) :
    ∃ B, a q-a p=a (q-p)*B ∧ 0<B ∧
    ∀ r s x y : ℕ, r.Prime → s.Prime → r*x=l → s*y=l+1 →
      let z := x*(y*(q-p))
      upperG r s z=1 ∧ pairCarry r s z=1 ∧ B≤factorG r s z ∧
      (1<B → First r s z) := by
  obtain ⟨B,f,hB⟩ := h.grid
  refine ⟨B,hB,f.factor,?_⟩
  intro r s x y hr hs hl hk
  obtain ⟨hu,hc,hb,_,hf⟩ := grid_corner f h.grid_gap.1 he hr hs hl hk h.size
  exact ⟨hu,hc,hb,fun hh => hf (hh.trans_le hb)⟩

end A211384Track20
#print axioms A211384Track20.grid_corner
#print axioms A211384Track20.aligned_corners
