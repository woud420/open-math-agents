import A211384Track22FourOddRatio

/-!
# The middle ratio and the forced lower bound on the second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem FoRules.middle_ratio (h : FoRules n b x t) (hp : Factor x p) (hq : Factor x q)
    (hr : Factor x r) (hs : Factor x s) (ht : t≤p) (hi : p<q) (hj : q<r) (hk : r<s)
    (hh : r≤6*q) : p%3=1 ∧ s%3=1 ∧ r%3=2 := by
  have hl := h.lim
  apply fo_residue hp.prime hs.prime hr.prime (by omega) (by omega) (by omega)
  · intro he
    have hv := h.pair hp hr (by omega)
    exact h.third_gap (by omega) (by omega) hr.prime hj hh hv.2.2 hv.2.1
      (h.pair hp hq hi).2.2 he (h.pairThird _ _ hp hr ht (by omega) he)
  · intro he
    have hv := h.pair hr hs hk
    have hu := h.pair hq hs (by omega)
    rw [Nat.mul_comm s r] at he
    have hy := h.pairThird _ _ hr hs (by omega) hk he
    rw [Nat.mul_comm r s] at hv he hy
    rw [Nat.mul_comm q s] at hu
    exact h.third_gap (by omega) (by omega) hr.prime hj hh hv.2.2 hv.2.1 hu.2.2 he hy
  intro he
  have hv := h.triple hp hr hs (by omega) hk
  have hu := h.triple hp hq hs hi (by omega)
  rw [Nat.mul_comm s r] at he
  have hy := h.third _ _ _ hp hr hs ht (by omega) hk he
  have hh' := Nat.le_mul_of_pos_right p (by omega : 0<s)
  rw [Nat.mul_comm r s,←Nat.mul_assoc] at hv hy he
  rw [Nat.mul_comm q s,←Nat.mul_assoc] at hu
  exact h.third_gap (by omega) (by omega) hr.prime hj hh hv.2.2 hv.2.1 hu.2.2 he hy

theorem FoRules.first_gap (h : FoRules n b x t)
    (hp : Factor x p) (hq : Factor x q) (hr : Factor x r) (hs : Factor x s)
    (ht : t≤p) (hi : p<q) (hj : q<r) (hk : r<s) :
    2*(p*(r*s))≤q*(r*s) := by
  have hl := h.lim
  obtain ⟨_,hn,hc⟩ := h.triple hq hr hs hj hk
  have hv := Nat.le_mul_of_pos_right r (by omega : 0<s)
  have hu := Nat.le_mul_of_pos_right p (by omega : 0<r*s)
  have hy := Nat.mul_le_mul_right (r*s) (show p+1≤q by omega)
  rw [Nat.add_mul,Nat.one_mul] at hy
  exact Nat.le_of_not_lt fun he => h.sep _ _ (by omega) (by omega) (by omega)
    hn (h.triple hp hr hs (by omega) hk).2.2 hc

end A211384Rounding
#print axioms A211384Rounding.FoRules.middle_ratio
#print axioms A211384Rounding.FoRules.first_gap
