import A211384Track22FiniteOrbitLocalTriple

/-!
# Controlling the total increase throughout the block and counting square jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_bound (h : Peak p q z) (hz : w<z) (hi : 3≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i*(z-w)≤w)
    (he : OrbitCount w k) : a z^(i+1)<a w^(i+2*k+8) := by
  have := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  rw [Nat.add_assoc i,Nat.pow_add (a w) i]
  exact lt_of_lt_of_le (h.orbit_local_triple hz hi hp hq hw)
    (Nat.mul_le_mul_left _ (orbit_three_bound (by omega) he))

theorem Peak.orbit_local_square (h : Peak p q z) (hz : w<z)
    (hp : 32*(2*k+6)^2≤p) (hq : 32*(2*k+6)^2≤q)
    (hw : 8*(2*k+6)*(z-w)≤w) (he : OrbitCount w k) :
    a z<a w^2 := by
  have ht := h.orbit_local_bound hz (by omega) hp hq hw he
  rw [show 2*k+6+2*k+8=2*(2*k+6+1) by omega,Nat.pow_mul] at ht
  exact Nat.lt_of_not_ge fun hh=>Nat.not_le_of_lt ht (Nat.pow_le_pow_left hh _)

def orbitJumps (w z : Nat) := (Finset.Ioc w z).filter (fun d=>a (d-1)^2≤a d)

theorem orbit_jumps_growth (hz : w≤z) : a w^(2^(orbitJumps w z).card)≤a z := by
  induction z,hz using Nat.le_induction with
  | base => simp [orbitJumps]
  | succ z hz ih =>
    have hs : Finset.Ioc w (z+1)=insert (z+1) (Finset.Ioc w z) := by
      ext d
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    unfold orbitJumps at *
    rw [hs,Finset.filter_insert]
    split
    · rename_i hh
      rw [Finset.card_insert_of_notMem (by simp),Nat.pow_succ, Nat.pow_mul]
      exact le_trans (Nat.pow_le_pow_left ih _) hh
    exact le_trans ih (term_mono (by omega))

theorem Peak.orbit_local_count (h : Peak p q z) (hz : w<z) (hi : 3≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i*(z-w)≤w)
    (he : OrbitCount w k) :
    2^(orbitJumps w z).card*(i+1)< i+2*k+8 := by
  have ht := h.orbit_local_bound hz hi hp hq hw he
  have hh := lt_of_le_of_lt (Nat.pow_le_pow_left (orbit_jumps_growth hz.le) _) ht
  rw [←Nat.pow_mul] at hh
  have := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  exact (Nat.pow_lt_pow_iff_right (lt_trans (by omega : 1<w) (above (by omega)))).mp hh

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_bound
#print axioms A211384Rounding.Peak.orbit_local_square
#print axioms A211384Rounding.orbit_jumps_growth
#print axioms A211384Rounding.Peak.orbit_local_count
