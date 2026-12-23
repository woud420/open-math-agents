import A211384Track22RecoverPulseMesh

/-!
# Simultaneous arbitrarily large window growth and arbitrarily small final step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem surge_interval (hi : 1 < i) (c s d : ℕ) :
    ∃ r, d < r ∧ ∀ p, r < p → p ≤ r+s → surge i c p := by
  by_contra! hh
  obtain ⟨x,hx,hv⟩ := late_double (c^(2*i+2)) (2*i*i*(2*i+s+d+1))
  let u := x/(2*i*i)
  have hp : 0 < 2*i*i := Nat.mul_pos (by omega) (by omega)
  have hu : 2*i+s+d+1 ≤ u := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm]
    exact hx.le
  have ht := Nat.le_mul_of_pos_left u (by omega : 0 < 2*i)
  have hl := mesh_growth (i:=i) (by omega : s ≤ u)
    (fun r hr => hh r (by omega)) (2*i+2)
  obtain ⟨hm,hn⟩ := mesh_sides (by omega : 2*i ≤ u)
    (Nat.mul_div_le x (2*i*i)) (Nat.lt_mul_div_succ x hp)
  have hh' := (term_mono hn).trans (hl.trans (Nat.mul_le_mul_left _ (term_mono hm)))
  have he := Nat.mul_lt_mul_of_pos_right hv (positive (by omega : 0 < x))
  rw [quot] at he
  exact he.not_ge hh'

theorem surge_small (hi : 1 < i) (hb : 0 < b) (c d : ℕ) :
    ∃ p, d < p ∧ surge i c p ∧ ¬costly i b p := by
  obtain ⟨r,hr,h⟩ := surge_interval hi c (b*c) (d+(b*c+1)*i)
  by_contra! hh
  have he := escape_block hi hb (by omega : (b*c+1)*i ≤ r)
    (fun p hp => hh p (by omega))
  obtain ⟨p,hp,hu,hn⟩ := he
  exact hn (h p hp hu)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.surge_interval
#print axioms A211384Rounding.LastFall.surge_small
