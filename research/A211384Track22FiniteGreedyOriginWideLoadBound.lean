import A211384Track22FiniteGreedyOriginWideLoadTotal

/-!
# Subtracting the base sequence value from all charges simultaneously
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {T : Finset Nat}

theorem origin_load_contain (hz : 27≤z) (hh : originLoad z T r<a (z-1)^6)
    (hd : d∈T) (h₁ : d∣r) (h₂ : 0<d) :
    a d∣a z*originLoad z T r := by
  have h₃ := Finset.dvd_prod_of_mem (fun u=>if u∣r then originLoadPiece z u else 1) hd
  rw [if_pos h₁] at h₃
  change originLoadPiece z d∣originLoad z T r at h₃
  by_cases hl : d<z
  · rw [originLoadPiece,if_pos ⟨h₂,hl⟩] at h₃
    rw [Nat.mul_comm]
    exact (residual_spec (positive h₂)).mp h₃
  rw [originLoadPiece,if_neg (by omega)] at h₃
  exact absurd (Nat.le_of_dvd (origin_load_pos (by omega) _ _) h₃) (Nat.not_le_of_gt hh)

theorem origin_load_bits (hz : 27≤z) (hf : originLoad z T r<a (z-1)^6)
    (d : Nat) (hd : 0<d) (he : d∣r) (ha : d∣s ∨ d∈T) :
    a d∣a (Nat.gcd r s)*(a z*(originLoad z T r*originLoad z T s)) := by
  rcases ha with ha|ha
  · exact Nat.dvd_mul_right_of_dvd (divides (Nat.dvd_gcd he ha)) _
  rw [←Nat.mul_assoc (a z)]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd
    (origin_load_contain hz hf ha he hd) _) _

theorem origin_load_bound (hz : 27≤z) (hr : 0<r) (hs : 0<s) (hl : r≤n) (hm : s≤n)
    (hf : originLoad z T r<a (z-1)^6) (hg : originLoad z T s<a (z-1)^6)
    (ha : ¬OriginRowApart b T r s) :
    Nat.gcd (a r) (a s)≤a (Nat.gcd r s)*(a z*a (z-1)^12*Nat.lcmUpto b^(n.log2+1)) := by
  have h₁ := positive (Nat.gcd_pos_of_pos_left s hr)
  have h₂ := Nat.mul_pos (positive (by omega : 0<z))
    (Nat.mul_pos (origin_load_pos (by omega : 1<z) T r) (origin_load_pos (by omega : 1<z) T s))
  have h₃ := origin_row_cover hr hs hl hm (Nat.mul_pos h₁ h₂) (origin_load_bits hz hf)
    (by rw [Nat.gcd_comm r s,Nat.mul_comm (originLoad z T r)];exact origin_load_bits hz hg) ha
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos h₁ h₂)
    (Nat.pow_pos (Nat.lcmUpto_pos _))) h₃
  rw [Nat.mul_assoc _ (a z*_),Nat.mul_assoc (a z)] at h₄
  rw [Nat.mul_assoc (a z),show 12=6+6 by decide,Nat.pow_add (a (z-1))]
  exact le_trans h₄ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hf.le hg.le))))

end A211384Rounding
#print axioms A211384Rounding.origin_load_contain
#print axioms A211384Rounding.origin_load_bits
#print axioms A211384Rounding.origin_load_bound
