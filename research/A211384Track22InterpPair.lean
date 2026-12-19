import A211384Track22InterpWindow
import A211384Track22InterpTinyStrong

/-!
# The cost of a binary jump on a base with two distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem interp_cofactor (hr : IsPrime r) (hs : IsPrime s) (hl : r<s) (hx : 1<x)
    (hc : ¬ThreeDistinct (r*(s*x))) : r≤x := by
  rcases all_or_extra hr hs (by omega) hc x hx (Nat.dvd_mul_left ..) with hd|hd
  · exact Nat.le_of_dvd (by omega) hd
  exact Nat.le_trans (Nat.le_of_lt hl) (Nat.le_of_dvd (by omega) hd)

theorem Prior.interp_pair (h : Prior (2*(r*(s*x)))) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hx : r≤x) (ho : 3≤r ∨ 13≤s) (he : Q r (s*x)=Q r x) :
    JumpBound 2 (r*(s*x)) := by
  have hp := hr.large
  have hy := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) (by omega : 0<x))
  by_cases hi : 3≤r
  · obtain ⟨d,hd,h₁,h₂⟩ := h.interp_odd hr hs hi hl hx
    exact interp_cancel hd hy (by rw [←quot r (s*x),he]) h₁ h₂
  have hh : r=2 := by omega
  subst r
  obtain ⟨d,hd,h₁,h₂⟩ := h.interp_two (odd_prime_not_even hs (by omega)) (by omega) hx
  exact interp_cancel hd hy (by rw [←quot 2 (s*x),he]) h₁ h₂

theorem Peak.binary_window (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : 26≤z) (hc : ¬ThreeDistinct z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) :
    LossWindow 2 q z 1 ∧ (2∣z → TopWindow 2 q z 1) := by
  obtain ⟨r,s,x,hr,ht,hl,hx,rfl,_,_,he,_⟩ := h.step_nopair (by omega) (by omega) hs hf hc
  have hp := hr.large
  have hv := interp_cofactor hr ht hl hx hc
  by_cases hi : r=2
  · subst r
    obtain ⟨ha,hb,hd⟩ := h.step_resets (by omega) (by omega) hs hf
    have hj := h.interp_tiny_strong hw ht hl hx hc ha hb hd
    exact ⟨h.unit_window hz (Nat.le_trans hj (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss))) hs hf,
      fun _=>h.top_window hz hs hf (by decide) (by rwa [Nat.one_mul])⟩
  have hh : Prior (2*(r*(s*x))) := by
    have hm := lt_index h.pair.right.large (by omega : 0<2*(r*(s*x)))
    rw [Nat.mul_left_comm q 2,←Nat.mul_assoc 2 q] at hm
    exact fun p q t hk hy hn=>h.before p q t hk hy (Nat.lt_trans hn hm)
  refine ⟨h.unit_window hz (hh.interp_pair hr ht hl hv (.inl (by omega)) he) hs hf,?_⟩
  intro hd
  have hn := all_or_extra hr ht (by omega) hc
  have hd' := (twoPrime.coprime_of_not_dvd (odd_prime_not_even hr (by omega))).dvd_of_dvd_mul_left hd
  rcases hn 2 (by decide) hd' with h₁|h₁
  · have := Nat.le_of_dvd (by decide : 0<2) h₁;omega
  have := Nat.le_of_dvd (by decide : 0<2) h₁;omega

end A211384Rounding
#print axioms A211384Rounding.interp_cofactor
#print axioms A211384Rounding.Prior.interp_pair
#print axioms A211384Rounding.Peak.binary_window
