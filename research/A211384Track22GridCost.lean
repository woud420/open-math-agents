import A211384Track22GridThree

/-!
# Charging three doubled deletions against the base and its predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.grid_three_cost (h : Prior n) (hr : 2≤r) (hx : 0<x)
    (hg : GridThree r s t) (hn : r*(s*(t*x))<n) :
    a (r*(s*(2*x)))*a (r*(t*(2*x)))*a (s*(t*(2*x))) ≤
      a (r*(s*(t*x))-1)*a (r*(s*(t*x)))*a (t*(2*x)) := by
  obtain ⟨w,hw,hv⟩ := hg
  have ht : r*s*t*x<n := by simpa only [Nat.mul_assoc] using hn
  have ha := h.grid_pair hw hx ht
  have hb : a (w*x)*a (2*s*t*x) ≤ a (r*s*t*x)*a (2*t*x) := by
    rcases hv with hv|hv
    · rw [Nat.mul_comm _ (a (2*s*t*x))]
      have hc := Nat.mul_le_mul_right x (Nat.mul_le_mul_right t (Nat.mul_le_mul_right s hr))
      exact Nat.mul_le_mul (term_mono hc) (term_mono (Nat.mul_le_mul_right _ hv))
    exact Nat.le_trans (h.grid_pair hv hx ht)
      (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le ..)))
  have hh := Nat.le_trans (Nat.mul_le_mul_right (a (2*s*t*x)) ha)
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hb)
  rw [show r*(s*(2*x))=2*(r*(s*x)) by ac_rfl,
    show r*(t*(2*x))=2*(r*(t*x)) by ac_rfl,
    show s*(t*(2*x))=2*(s*(t*x)) by ac_rfl,Nat.mul_left_comm t 2]
  simpa only [Nat.mul_assoc] using hh

end A211384Rounding
#print axioms A211384Rounding.Prior.grid_three_cost
