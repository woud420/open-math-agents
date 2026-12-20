import A211384Track22FiniteCofaceWalkCut

/-!
# Distinct earlier multipliers forced by repeated growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem WalkLarge.private_factor {l : Finset Nat} (h : WalkLarge p q z) (hz : 27≤z)
    (hi : IsPrime q) (hL : ReflectFamily p q z u l) (hr : r∈l)
    (hn : z≤2^n) (hb : 0<b) (hp : 2*(2+i)≤p)
    (hu : 3*((2+i)*(2+i))≤u)
    (he : 6^(i+1)*(b^n*a (z-1)^(l.card-1))≤a (z-1)^(i+1)) :
    ∃ j, ReflectPrivate q z b l r j := by
  let f := fun s=>z/s
  let m := (l.erase r).image f
  obtain ⟨hl,hd,_,hq⟩ := hL.1 r hr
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
  have hv := Nat.div_lt_self hz' hl
  have ht := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right r hu)
  rw [Nat.mul_assoc 3,Nat.mul_left_comm 4 3] at ht
  have hg : 0<a (z-1) := positive (by omega)
  obtain ⟨i,hi,hv,hj,ht⟩ := h.cut hz' hi hl hd (by omega : z/r<2^n) hb hm hp
    (by rw [Nat.mul_assoc 4];omega) (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hg ha))) he)
  exact ⟨i,hi,hv,fun s hs hne=>hj (f s)
    (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨Ne.symm hne,hs⟩)),ht⟩

end A211384Rounding
#print axioms A211384Rounding.WalkLarge.private_factor
