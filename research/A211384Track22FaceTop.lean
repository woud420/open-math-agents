import A211384Track22FaceLift

/-!
# The complete modulus above two propagated equalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Face.top (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hc : ¬ThreeDistinct (r*(s*x))) (hi : r≠s)
    (hf : Face r s (p*x)) (hg : Face r s (q*x)) :
    modulus (p*q*(r*(s*x)))=L r s (p*(q*x)) := by
  have h₁ := hr.large
  have h₂ := hs.large
  have h₃ := hp.large
  have h₄ := hq.large
  have he : p*q*(r*(s*x))=r*s*(p*(q*x)) := by ac_rfl
  refine Nat.dvd_antisymm ?_ (by rw [he];exact pair_mod h₁ h₂ (Nat.mul_pos
    (by omega) (Nat.mul_pos (by omega) hx)))
  apply (part_spec ..).mpr
  intro i _ hl hd
  obtain ⟨t,d,ht,ha,hv⟩ := prime_deletion hl hd
  have ht' := ht.large
  refine Nat.dvd_trans (divides hv) ?_
  by_cases htp : t=p
  · subst t
    rw [Nat.mul_assoc p q] at ha
    rw [←Nat.mul_left_cancel (by omega : 0<p) ha,Nat.mul_left_comm q r,Nat.mul_left_comm q s]
    exact face_dvd hg p
  by_cases htq : t=q
  · subst t
    rw [Nat.mul_comm p q,Nat.mul_assoc q p] at ha
    rw [←Nat.mul_left_cancel (by omega : 0<q) ha,Nat.mul_left_comm p r,Nat.mul_left_comm p s,
      Nat.mul_left_comm p q]
    exact face_dvd hf q
  have hh : t∣r*(s*x) := by
    have hu : Nat.Coprime t p := ht.coprime_of_not_dvd (fun hd =>
      htp ((hp.factors _ hd).resolve_left (by omega)))
    have hw : Nat.Coprime t q := ht.coprime_of_not_dvd (fun hd =>
      htq ((hq.factors _ hd).resolve_left (by omega)))
    exact (hu.mul_right hw).dvd_of_dvd_mul_left ⟨d,ha⟩
  rw [he] at ha
  by_cases htr : t=r
  · subst t
    rw [Nat.mul_assoc] at ha
    rw [←Nat.mul_left_cancel (by omega : 0<r) ha]
    exact Nat.dvd_lcm_right ..
  have hts : t=s := Classical.byContradiction fun hn=>hc ⟨r,s,t,hr,hs,ht,hi,Ne.symm htr,
    Ne.symm hn,Nat.dvd_mul_right ..,Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..),hh⟩
  subst t
  rw [Nat.mul_comm r s,Nat.mul_assoc] at ha
  rw [←Nat.mul_left_cancel (by omega : 0<s) ha]
  exact Nat.dvd_lcm_left ..

end A211384Rounding
#print axioms A211384Rounding.Face.top
