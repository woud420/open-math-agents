import A211384Track22FiniteCornerThirdExact
import A211384Track22OriginCornerPower

/-!
# Raising both indices to prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def PrimeCut (z i : Nat) := CornerIndex z i ∧ IsPrime (z/i)

theorem prime_cut_of_eq (hr : IsPrime r) (he : z=r*w) (hw : CornerIndex z w) :
    PrimeCut z w := by
  refine ⟨hw,?_⟩
  rwa [he,Nat.mul_div_cancel _ hw.1]

theorem prime_cut_above (hi : CornerIndex z i) : ∃ w, PrimeCut z w ∧ i∣w := by
  obtain ⟨r,w,hr,he,hd⟩ := prime_deletion hi.2.1 hi.2.2
  have hw : 0<w := by
    by_contra! hn
    rw [show w=0 by omega,Nat.mul_zero] at he
    have := hi.2.1
    omega
  have hm : w<z := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_right hr.large hw
  exact ⟨w,prime_cut_of_eq hr he ⟨hw,hm,by rw [he];exact dvd_mul_left w r⟩,hd⟩

theorem prime_cut_raw (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    ∃ u v, PrimeCut z u ∧ PrimeCut z v ∧ cornerRaw p q z i j∣cornerRaw p q z u v := by
  obtain ⟨u,hu,hiu⟩ := prime_cut_above hi
  obtain ⟨v,hv,hjv⟩ := prime_cut_above hj
  exact ⟨u,v,hu,hv,corner_restrict
    (Nat.mul_pos (positive (Nat.mul_pos hp hi.1)) (positive (Nat.mul_pos hq hj.1)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hu.1.1)) (positive (Nat.mul_pos hq hv.1.1)))
    (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left _ hiu))
      (divides (Nat.mul_dvd_mul_left _ hjv))) (Nat.dvd_refl _)⟩

end A211384Rounding
#print axioms A211384Rounding.prime_cut_above
#print axioms A211384Rounding.prime_cut_raw
