import A211384Track22LevelSplit

/-!
# Removing deletions which already occur in other divisor terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

def Face (r s x : Nat) := a (r*(s*x))=L r s x

theorem face_dvd (h : Face r s x) (p : Nat) :
    a (r*(s*x)) ∣ L r s (p*x) := by
  rw [h]
  unfold L
  apply Nat.lcm_dvd
  · rw [Nat.mul_left_comm r p]
    exact Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_left ..)
  rw [Nat.mul_left_comm s p]
  exact Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_right ..)

theorem face_mod (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hc : ¬ThreeDistinct (r*(s*x))) (hi : r≠s) (hf : Face r s x) :
    modulus (p*(r*(s*x)))=L r s (p*x) := by
  have h₁ := hr.large
  have h₂ := hs.large
  have h₃ := hp.large
  refine Nat.dvd_antisymm ?_ ?_
  · apply (part_spec ..).mpr
    intro i _ hl hd
    by_cases hv : i∣r*(s*x)
    · exact Nat.dvd_trans (divides hv) (face_dvd hf p)
    obtain ⟨t,d,ht,_,he,hv'⟩ := side_delete hp hl hd hv
    have hh : t=r ∨ t=s := by
      by_cases hh : t=r
      · exact .inl hh
      right
      exact Classical.byContradiction (fun hn => hc ⟨r,s,t,hr,hs,ht,hi,Ne.symm hh,
        Ne.symm hn,Nat.dvd_mul_right ..,Nat.dvd_trans (Nat.dvd_mul_right ..)
        (Nat.dvd_mul_left ..),⟨d,he⟩⟩)
    refine Nat.dvd_trans (divides hv') ?_
    rcases hh with rfl|rfl
    · rw [←Nat.mul_left_cancel (by omega : 0<t) he,Nat.mul_left_comm p s]
      exact Nat.dvd_lcm_right ..
    rw [Nat.mul_left_comm r t] at he
    rw [←Nat.mul_left_cancel (by omega : 0<t) he,Nat.mul_left_comm p r]
    exact Nat.dvd_lcm_left ..
  rw [Nat.mul_left_comm p r,Nat.mul_left_comm p s,←Nat.mul_assoc]
  exact pair_mod h₁ h₂ (Nat.mul_pos (by omega) hx)

end A211384Rounding
#print axioms A211384Rounding.face_dvd
#print axioms A211384Rounding.face_mod
