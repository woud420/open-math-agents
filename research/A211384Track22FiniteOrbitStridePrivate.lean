import A211384Track22FiniteOrbitStrideHigh

/-!
# Separate divisors supplying the exceptional factors of a family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_stride_private (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤z-1) (hq : 4*(p-1)*i≤q)
    (hL : ReflectFamily q p z 1 l) (hr : r∈l) (hl : 2*r<p)
    (hn : z≤2^n) (hb : 0<b) (he : b^n*a (z-1)^(l.card-1)≤a (z-1)^i) :
    ∃ u, ReflectPrivate p z b l r u := by
  let f := fun s=>Nat.gcd (z/r) (z/s)
  let m := (l.erase r).image f
  obtain ⟨hv,hd,_,_⟩ := hL.1 r hr
  have hz' : 0<z := by omega
  have hm : ∀ j∈m,0<j ∧ p*j<z := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hs
    have hd' := (hL.1 s hs).2.1
    exact ⟨Nat.gcd_pos_of_pos_right _ (Nat.div_pos (Nat.le_of_dvd hz' hd')
      (Nat.pos_of_dvd_of_pos hd' hz')),
      reflect_overlap hz' hd hd' (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
        (hL.2 r hr s hs (Ne.symm hne))⟩
  have ha : m.card≤l.card-1 :=
    le_trans Finset.card_image_le (le_of_eq (Finset.card_erase_of_mem hr))
  have ht := h.orbit_stride_high hz hs hf hh hi hp hw hq hd hl
  have hu := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (positive (by omega : 0<z-1)) ha)) (lt_of_le_of_lt he ht)
  obtain ⟨u,hu,hv',hj,ht⟩ := reflect_cut h.pair.left
    (Nat.div_pos (Nat.le_of_dvd hz' hd) (by omega)) (Nat.div_dvd_of_dvd hd)
    (lt_of_lt_of_le (Nat.div_lt_self hz' hv) hn) hb hm hu
  exact ⟨u,hu,hv',fun s hs hne h'=>hj (f s)
    (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨Ne.symm hne,hs⟩))
    (Nat.dvd_gcd hv' h'),ht⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_private
