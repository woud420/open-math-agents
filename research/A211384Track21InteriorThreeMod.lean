import A211384Track21InteriorThreeFlat

/-!
# Width residues and common odd factors
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


/-- Any odd common divisor of the width and the upper cofactor would permit
a shorter width with the same doubling quotient. -/
theorem wide_common (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤5000000) (ho : ¬2∣s) (hk : s∣l+1) (hd : s∣q-p) : s=1 := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨hu,_,_,hf,_⟩ := reduced_width h he hd ho (fun _ _ hh => hh.trans hk)
  have hm := hf 2 (by omega)
  by_contra! hh
  have hi := strict_two_large (show 8645≤d by omega)
    (by rw [hd];exact Nat.mul_le_mul_right d (show 3≤ s by omega) : 3*d≤q-p) ht
  exact hi.ne hm

theorem wide_three_mod (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) :
    (l%3=1 ∧ (q-p)%6=0) ∨ (l%3=2 ∧ (q-p)%6=2) := by
  have h₁ := h.left.eq_two_or_odd.resolve_left (by have := h.odd;omega)
  have h₂ := h.right.eq_two_or_odd.resolve_left (by have := h.odd;have := h.order;omega)
  obtain ⟨h₃,h₄⟩ := h.mod_three (by have := h.limits.1;omega)
  have h₅ := wide_three_avoid h he ht
  have h₆ : 3∣l+1 → ¬3∣q-p := by
    intro h₆ h₇
    have := wide_common h he (by omega) (by decide : ¬2∣3) h₆ h₇
    omega
  omega

theorem wide_tighten (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) : q-p≤2499998 ∧ l≤2857145 := by
  have ht' : q-p≤2499998 := by have := wide_three_mod h he ht; omega
  obtain ⟨_,_,_,hc⟩ := wide_both h he ht
  refine ⟨ht',?_⟩
  by_cases hh : 1875500≤q-p
  · have := (Nat.mul_le_mul_right l (show 14≤5000010-2*(q-p) by omega)).trans_lt (hc hh)
    omega
  rcases wide_odd_bound h he ht with h₁|h₁
  · have := (Nat.mul_le_mul_right l (show 1249000≤5000000-2*(q-p) by omega)).trans_lt h₁
    omega
  omega

end A211384Track20
#print axioms A211384Track20.wide_common
#print axioms A211384Track20.wide_three_mod
#print axioms A211384Track20.wide_tighten
