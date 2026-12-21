import A211384Track22FiniteCofaceMirrorPath

/-!
# Bounding the two ways of paying for a selected earlier gain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_track (hp : IsPrime p) (hr : r∈tailFront p z)
    (hs : s∈tailFront p z) (hne : r≠s) (ht : IsPrime t)
    (hm : ¬OriginAnyCollision p z b) :
    min ((riseNum p p (z/r)).factorization t) ((mirrorGain p z s).factorization t) ≤
      (riseNum p p (Nat.gcd (z/r) (z/s))).factorization t+2*mirrorLevy b t (p*p*z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hi := joint_index (Finset.mem_filter.mp hr).1
  have hj := joint_index (Finset.mem_filter.mp hs).1
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hn := Nat.mul_pos (Nat.mul_pos hp' hp') hz
  have hu := Nat.mul_dvd_mul_left (p*p) hi.2.2
  have hv := Nat.mul_dvd_mul_left (p*p) hj.2.2
  rw [Nat.mul_assoc p p (z/r)] at hu
  rw [Nat.mul_assoc p p (z/s)] at hv
  have hg := Nat.dvd_trans (Nat.mul_dvd_mul_left p (Nat.gcd_dvd_left (z/r) (z/s)))
    (Nat.dvd_trans (Nat.dvd_mul_left (p*(z/r)) p) hu)
  have hx := Nat.dvd_trans hi.2.2 (Nat.dvd_mul_left z (p*p))
  have hy := Nat.dvd_trans hj.2.2 (Nat.dvd_mul_left z (p*p))
  obtain ⟨h₁,h₂,_⟩ := mirror_intersection hp hr hs hne
  have ha := mirror_common_gain hp' hi.1 hj.1 ht (Nat.le_of_dvd hn hu) (Nat.le_of_dvd hn hv)
    h₁ h₂ (fun h=>hm (h.collision ht hn hu hv)) (fun h=>hm (h.collision ht hn hg hx))
    (fun h=>hm (h.collision ht hn hg hy))
  have hh := rise_num_pos hp' hp' hj.1
  have hd : mirrorGain p z s∣riseNum p p (z/s) := residual_dvd ..
  exact le_trans (min_le_min le_rfl (joint_value_dvd (Nat.pos_of_dvd_of_pos hd hh) hh hd t)) ha

theorem mirror_local (hp : IsPrime p) (hr : r∈tailFront p z)
    (ht : IsPrime t) (hm : ¬OriginAnyCollision p z b) :
    (riseSideCost p p z (z/r)).factorization t≤2*mirrorLevy b t (p*p*z) := by
  obtain ⟨hr',_,hne⟩ := Finset.mem_filter.mp hr
  have hi := joint_index hr'
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hn := Nat.mul_pos (Nat.mul_pos hp' hp') hz
  have hu := Nat.mul_dvd_mul_left (p*p) hi.2.2
  rw [Nat.mul_assoc p p (z/r)] at hu
  have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr').2.1
  have hv : r*(p*(z/r))∣p*p*z := by
    rw [Nat.mul_left_comm,he,Nat.mul_assoc]
    exact Nat.dvd_mul_left ..
  have ha := mirror_side hp (prime_iff.mpr (Nat.mem_primeFactors.mp hr').1) hne hi.1 ht
    (Nat.le_of_dvd hn hu) (Nat.le_of_dvd hn hv) (fun h=>hm (h.collision ht hn hu hv))
  rwa [he] at ha

end A211384Rounding
#print axioms A211384Rounding.mirror_track
#print axioms A211384Rounding.mirror_local
