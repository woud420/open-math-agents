import A211384Track22FiniteOrbitShareWindow

/-!
# Bounding the first half of the window by the weighted deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_first_half (h : Prior n) (hw : 1<w) (hn : w<n)
    (hc : OrbitCover w t k) (ht : 0<t) (hx : x≤2*w) :
    a x^t≤a w^(k+3*t) := by
  have ha := positive (by omega : 0<w)
  by_cases h₁ : x≤w
  · exact le_trans (Nat.pow_le_pow_left (term_mono h₁) t) (Nat.pow_le_pow_right ha (by omega))
  rw [show k+3*t=k+t+2*t by omega]
  apply orbit_power_sum hw ht (by omega) (by omega) _ (by omega)
  intro d hd he
  obtain ⟨u,_,hu,h₃⟩ := h.orbit_cover_cost hw hn hc hd (by omega)
  rw [Nat.pow_add]
  exact le_trans h₃ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (term_mono (by omega)) _))

def OrbitEven (w t k : Nat) :=
  ∀ x, w<x → 2*x≤3*w → orbitWeight 2 x t≤k

theorem Prior.orbit_late (h : Prior n) (hw : 1<w) (hn : w<n)
    (hc : OrbitCover w t k) (hb : OrbitEven w t b) (ht : 0<t)
    (hd : w<d) (he : d≤3*w) : modulus d^t≤a w^(k+b+3*t) := by
  have ha := positive (by omega : 0<w)
  obtain ⟨r,x,hr,hh,ho,hv⟩ := hc d hd he
  subst d
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hh := h.orbit_weight (t:=t) hr hx hn he ho
  by_cases hl : x≤w
  · apply le_trans hh
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right ha hv)
      (Nat.pow_le_pow_left (term_mono hl) t)) ?_
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right ha (by omega)
  have h₁ := hr.large
  have h₂ : r=2 := by
    by_contra! h₁
    have := Nat.mul_le_mul_right x (by omega : 3≤r)
    omega
  subst r
  apply le_trans hh
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right ha (hb x (by omega) he))
    (h.orbit_first_half hw hn hc ht (by omega : x≤2*w))) ?_
  rw [←Nat.pow_add,show b+(k+3*t)=k+b+3*t by omega]

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_first_half
#print axioms A211384Rounding.Prior.orbit_late
