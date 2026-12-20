import A211384Track22FiniteCofaceReflectCut

/-!
# Removing overlaps with other deletions by using their common divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_outside {l : Finset Nat} (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : 1<r) (hd : r∣z) (ho : p≠2 ∨ ¬2∣r)
    (hn : z/r<2^n) (hb : 0<b) (he : b^n≤a (z-1)^k)
    (hl : ∀ j∈l,0<j ∧ q*j<z) (hw : 0<k+l.card)
    (hu : 2^(k+l.card+1)≤u+1) (hq : 4*(u*r)≤3*q) : ReflectOutside q z r b l := by
  have hv := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hv
  have ht := h.reflect_powers (by omega) hv hr hd ho hw hu hq
  rw [Nat.pow_add] at ht
  exact reflect_cut h.pair.right
    (Nat.div_pos (Nat.le_of_dvd (by omega : 0<z) hd) (by omega)) (Nat.div_dvd_of_dvd hd)
    hn hb hl (lt_of_le_of_lt (Nat.mul_le_mul_right _ he) ht)

theorem Peak.reflect_separate {l : Finset Nat} (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : 1<r) (hd : r∣z) (ho : p≠2 ∨ ¬2∣r)
    (hn : z/r<2^n) (hb : 0<b) (he : b^n≤a (z-1)^k)
    (hl : ∀ j∈l,0<j ∧ q*Nat.gcd (z/r) j<z) (hw : 0<k)
    (hu : 2^(k+l.card+1)≤u+1) (hq : 4*(u*r)≤3*q) : ReflectOutside q z r b l := by
  let f := Nat.gcd (z/r)
  have hm : ∀ j∈l.image f,0<j ∧ q*j<z := by
    intro j hj
    obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp hj
    exact ⟨Nat.gcd_pos_of_pos_right _ (hl d hd').1,(hl d hd').2⟩
  have ha := Finset.card_image_le (f:=f) (s:=l)
  obtain ⟨i,hi,hv,hj,ht⟩ := h.reflect_outside hz hs hf hh hr hd ho hn hb he hm
    (by omega) (le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) hu) hq
  exact ⟨i,hi,hv,fun j hj' hij=>hj (f j) (Finset.mem_image_of_mem f hj')
    (Nat.dvd_gcd hv hij),ht⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_outside
#print axioms A211384Rounding.Peak.reflect_separate
