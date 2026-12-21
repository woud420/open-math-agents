import A211384Track22FiniteOrbitWindow

/-!
# A large side prime forces a nearby integer with many distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_interval (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 26≤w) (h₀ : OrbitCount w k) (hd : Q p (w+1)*a w<6*Q p w)
    (hc : 0<c) (he : 2*(c+i)≤p) (hu : c+i≤2*c)
    (hy : 4*((c+i)*(c+i))≤q) :
    i<4*k+16 := by
  have ha := step_base_size (by omega : 26≤w+1)
  rw [Nat.add_sub_cancel] at ha
  have hc' := Nat.mul_pos hc (show 0<w by omega)
  have hu' : c*w≤q*(w+1) := by
    have := Nat.le_mul_of_pos_right (c+i) (by omega : 0<c+i)
    exact Nat.mul_le_mul (by omega) (by omega)
  have hl : 20*(c*w)≤p*q*(w+1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) hu'
  have hf := h.slow_cap hp hq (by omega) (by omega) hd
    (by have := Nat.le_mul_of_pos_left w hc;omega : 1<c*w) hl
  have hh := h.before.walk_power (by omega : 1<w) h.pair.left he hc
    (Nat.mul_le_mul hy (show w≤w+1 by omega)) (by rw [Nat.mul_assoc])
    (lt_trans (Nat.mul_lt_mul_of_pos_right h.loss (by omega)) hd)
  have ht : a ((c+i)*w)≤Q 2 (c*w)*a (c*w) := by
    rw [quot,←Nat.mul_assoc]
    exact term_mono (Nat.mul_le_mul_right _ hu)
  exact slow_count (by omega : 36≤a w) (positive hc')
    (lt_of_lt_of_le hf (Nat.mul_le_mul_left _ (orbit_three_bound (by omega) h₀)))
    (le_trans hh (Nat.mul_le_mul_left _ ht))

theorem Peak.orbit_interval_side (h : Peak p q z) (hz : 27≤z)
    (h₀ : OrbitCount (z-1) k)
    (hd : Q p z*a (z-1)<6*Q p (z-1)) :
    p<4*(4*k+16) ∨ q<16*(4*k+16)^2 := by
  by_contra! hh
  obtain ⟨hp,hq⟩ := hh
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  rw [show w.succ-1=w by omega] at hd h₀
  let i := 4*k+16
  have hi : 16≤ i := by unfold i;omega
  have hc := Nat.pow_le_pow_left hi 2
  change 16*i^2≤q at hq
  change 4*i≤p at hp
  have hh := h.orbit_interval (by omega) (by omega) (by omega) h₀ hd (by omega : 0< i)
    (by omega : 2*(i+i)≤p) (by omega) (by rw [show 4*((i+i)*(i+i))=16*i^2 by ring];exact hq)
  exact Nat.lt_irrefl i hh

theorem Peak.orbit_interval_bound (h : Peak p q z) (hz : 27≤z)
    (h₀ : OrbitCount (z-1) k)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hl : p≤q) : p<16*(4*k+16)^2 := by
  have he : 4*(4*k+16)≤16*(4*k+16)^2 := by
    have := Nat.le_self_pow (by decide : (2:Nat)≠0) (4*k+16)
    omega
  rcases h.drop_high hz hs hf hh with hd|hd
  · rcases h.orbit_interval_side hz h₀ hd with hp|hq
    · exact lt_of_lt_of_le hp he
    exact lt_of_le_of_lt hl hq
  rcases h.symm.orbit_interval_side hz h₀ hd with hq|hp
  · exact lt_of_le_of_lt hl (lt_of_lt_of_le hq he)
  exact hp

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_interval
#print axioms A211384Rounding.Peak.orbit_interval_side
#print axioms A211384Rounding.Peak.orbit_interval_bound
