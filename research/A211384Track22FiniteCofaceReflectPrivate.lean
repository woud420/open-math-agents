import A211384Track22FiniteCofaceReflectOutside

/-!
# Assigning an exclusive greedy multiplier to each deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem reflect_overlap (hz : 0<z) (hr : r∣z) (hs : s∣z)
    (hi : i∣z/r) (hj : i∣z/s) (hh : q<Nat.lcm r s) :
    q*i<z := by
  have hi' := Nat.pos_of_dvd_of_pos hi (Nat.div_pos (Nat.le_of_dvd hz hr)
    (Nat.pos_of_dvd_of_pos hr hz))
  have hl : Nat.lcm r s*i∣z := by
    rw [←Nat.lcm_mul_right]
    apply Nat.lcm_dvd
    · exact Nat.dvd_trans (Nat.mul_dvd_mul_left r hi) (by rw [Nat.mul_div_cancel' hr])
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left s hj) (by rw [Nat.mul_div_cancel' hs])
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh hi') (Nat.le_of_dvd hz hl)

def ReflectFamily (p q z u : Nat) (l : Finset Nat) :=
  (∀ r∈l,1<r ∧ r∣z ∧ (p≠2 ∨ ¬2∣r) ∧ 4*(u*r)≤3*q) ∧
    ∀ r∈l,∀ s∈l,r≠s → q<Nat.lcm r s

def ReflectPrivate (q z b : Nat) (l : Finset Nat) (r i : Nat) :=
  0< i ∧ i∣z/r ∧ (∀ s∈l,r≠s → ¬i∣z/s) ∧ ¬originPiece q (a z) i∣b

theorem Peak.reflect_private {l : Finset Nat} (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hL : ReflectFamily p q z u l) (hr : r∈l)
    (hn : z≤2^n) (hb : 0<b) (he : b^n≤a (z-1)^k)
    (hw : 0<k) (hu : 2^(k+l.card)≤u+1) :
    ∃ i, ReflectPrivate q z b l r i := by
  let f := fun s=>z/s
  let m := (l.erase r).image f
  obtain ⟨hl,hd,ho,hq⟩ := hL.1 r hr
  have hz' : 0<z := by omega
  have hm : ∀ j∈m,0<j ∧ q*Nat.gcd (z/r) j<z := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hs
    have hd' := (hL.1 s hs).2.1
    exact ⟨Nat.div_pos (Nat.le_of_dvd hz' hd') (Nat.pos_of_dvd_of_pos hd' hz'),
      reflect_overlap hz' hd hd' (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
        (hL.2 r hr s hs (Ne.symm hne))⟩
  have ha : m.card≤l.card-1 :=
    le_trans Finset.card_image_le (le_of_eq (Finset.card_erase_of_mem hr))
  have hc := Finset.card_pos.mpr (show l.Nonempty from ⟨r,hr⟩)
  have hv := Nat.div_lt_self hz' hl
  obtain ⟨i,hi,hv,hj,ht⟩ := h.reflect_separate hz hs hf hh hl hd ho
    (by omega : z/r<2^n) hb he hm hw
    (le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) hu) hq
  exact ⟨i,hi,hv,fun s hs hne=>hj (f s)
    (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨Ne.symm hne,hs⟩)),ht⟩

end A211384Rounding
#print axioms A211384Rounding.reflect_overlap
#print axioms A211384Rounding.Peak.reflect_private
