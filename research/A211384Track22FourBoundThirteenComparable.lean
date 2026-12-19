import A211384Track22FourBoundThirteenShift

/-!
# The triple estimate across low pairs of comparable size
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_thirteen_comparable (h : Prior n) (hx : 1000≤x) (hy : 1000≤y)
    (hz : 4*y+1000≤z) (hu : 2*z+1000≤13*y) (hl : 26*x≤z)
    (ht : 10000*z≤t) (hn : 26*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 (13*y)≤b) (hg : Q 2 z≤b) (hh : Q 2 (13*z)≤b)
    (hi : Q 2 t≤b) (hj : Q 2 (13*t)≤b) :
    Q 13 z*Q 13 x*Q 13 z≤b^9*Q 13 t := by
  obtain ⟨d,hd₁,hd₂,hb⟩ := h.fb_thirteen_shift hy hz hu (by omega) hf
    (h.fb_thirteen_five hx hl (by omega) hc hg) (h.fb_thirteen_five_wide hx hl (by omega) hc hg)
  have ha := h.fb_thirteen_pack (by omega : 1000≤z) (by omega) hg hh hd₁ hd₂ hb
  have hd : 8*z≤d ∧ d≤9*z := by omega
  exact h.fb_thirteen_finish (by omega) ht hn hg hi hj hd ha

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_thirteen_comparable
