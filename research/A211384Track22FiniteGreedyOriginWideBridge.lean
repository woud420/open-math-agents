import A211384Track22FiniteGreedyOriginWideTriangleClash

/-!
# Full jumps at the scale of the upper cofaces
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_bridge (h : Peak p p z)
    (hz : 2<z) (hc : 0<c) (hk : 0<k)
    (ht : ¬2∣(c+1) ∨ ¬2∣k)
    (hu : 0<u) (hv : 0<v) (ho : ¬2∣u ∨ ¬2∣v)
    (ha : p*z≤u*((c+1)*(z-1))) (hb : p*z≤v*((c+1)*(z-1)))
    (he : c*(u*(v*((c+1)*(z-1)))+2*(k*(z-1)))≤p*p*z)
    (hl : (c+1)*(k*(z-1))<p*p*z) :
    a z*a (c*(k*(z-1)))<a (z-1)*a ((c+1)*(k*(z-1))) := by
  have ht' := Nat.le_mul_of_pos_left (z-1) hk
  have hx := Nat.le_mul_of_pos_left (z-1) (by omega : 0<c+1)
  have h₁ := h.orbit_step (by omega : 1<(c+1)*(z-1)) hu hv ho ha hb hc
    (by omega : 1<k*(z-1)) he
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (positive (by omega : 0<k*(z-1)))
  have h₃ := h.before.product (by omega : 0<c+1) hk (by omega : 1<z-1) ht hl
  rw [Nat.mul_right_comm,quot,Nat.mul_comm] at h₂
  exact lt_of_lt_of_le h₂ (le_trans h₃ (le_of_eq (by ac_rfl)))

theorem Peak.origin_wide_bridge_gain (h : Peak p p (r*x))
    (hz : 2<r*x) (hr : 1<r)
    (hc : 0<c) (hk : 0<k)
    (ht : ¬2∣(c+1) ∨ ¬2∣k)
    (hu : 0<u) (hv : 0<v) (ho : ¬2∣u ∨ ¬2∣v)
    (ha : p*(r*x)≤u*((c+1)*(r*x-1))) (hb : p*(r*x)≤v*((c+1)*(r*x-1)))
    (he : c*(u*(v*(c+1))+2*k)≤p*p)
    (hl : p*(r*x)≤c*(k*(r*x-1))) (hm : (c+1)*k*r≤p*p) :
    a (r*x)*a (p*(r*x))<a (r*x-1)*a (p*p*x) := by
  have h₁ : (c+1)*(k*(r*x-1))≤p*p*x := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))) ?_
    rw [←Nat.mul_assoc k r,←Nat.mul_assoc (c+1),←Nat.mul_assoc (c+1)]
    exact Nat.mul_le_mul_right _ hm
  have h₂ : p*p*x<p*p*(r*x) := by
    have hp := h.pair.left.large
    exact Nat.mul_lt_mul_of_pos_left (lt_index hr (Nat.pos_of_mul_pos_left (by omega : 0<r*x)))
      (by positivity)
  have h₃ := Nat.mul_le_mul he (Nat.sub_le (r*x) 1)
  rw [Nat.mul_assoc c,Nat.add_mul,Nat.mul_assoc u,Nat.mul_assoc v,Nat.mul_assoc 2] at h₃
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hl))
    (lt_of_lt_of_le (h.origin_wide_bridge hz hc hk ht hu hv ho ha hb h₃ (lt_of_le_of_lt h₁ h₂))
      (Nat.mul_le_mul_left _ (term_mono h₁)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_bridge
#print axioms A211384Rounding.Peak.origin_wide_bridge_gain
