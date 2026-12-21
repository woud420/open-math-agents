import A211384Track22FiniteGreedyOriginWideFit

/-!
# A necessary covering radius for a repeated side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_wide_price (h : Prior n)
    (hz : 200≤z) (hx : z≤x) (hr : 11*x≤t) (hp : 17*z≤t) (hn : t<n)
    (ha : a (z-1)^3<36*a z) :
    a x*a (z-1)^6<36^3*a t := by
  obtain ⟨i,d,hi,ho,hd,h₁,h₂,h₃⟩ := origin_wide_fit hz hx hr hp
  have hv := h.repeat_odd (by omega : 1<d) hi ho h₃ hn
  have h₄ : a (z-1)^2<36*Q 2 d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a d)
    rw [Nat.mul_assoc,quot]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono h₁)) ?_
    rw [←Nat.pow_succ]
    exact lt_of_lt_of_le ha (Nat.mul_le_mul_left _ (term_mono hd))
  rw [show 6=2*3 by decide,Nat.pow_mul,Nat.mul_comm (a x)]
  have h₅ := Nat.pow_lt_pow_left h₄ (by decide : (3:Nat)≠0)
  rw [Nat.mul_pow] at h₅
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₅ (positive (by omega : 0<x)))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (term_mono h₂)) hv)

theorem Peak.origin_wide_price (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (he : z.primeFactors.card=7) (hp : 17≤p)
    (hc : (∏ i∈z.primeFactors,originShortTerm p z i)≤a x*a (z-1)^6) :
    p*z<11*x := by
  have hv := (h.high_slot (by omega) hs hf hh).1
  have hb := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hb
  have h₁ := le_trans (h.origin_sept_lifted hz hs hf hh) hc
  have ht := Nat.mul_le_mul_right z hp
  by_contra! hl
  have h₂ : 36^3≤a z.sqrt^(z.primeFactors.card-2) := by
    have h₀ : 36≤z.sqrt := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<z.sqrt)
    rw [he]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0<36) (by decide : 3≤7-2))
      (Nat.pow_le_pow_left (by omega) _)
  have h₃ : p*z<p*p*z := by
    rw [Nat.mul_assoc]
    exact lt_mul_of_one_lt_left (by omega) (by omega)
  have h₄ := h.before.origin_wide_price (by omega) (le_max_left z x)
    (by omega) ht h₃ hb
  rw [Nat.mul_comm (36^3)] at h₄
  exact Nat.not_le_of_gt h₄ (le_trans (Nat.mul_le_mul_left _ h₂)
    (le_trans h₁ (Nat.mul_le_mul_right _ (term_mono (le_max_right ..)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_wide_price
#print axioms A211384Rounding.Peak.origin_wide_price
