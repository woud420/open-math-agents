import A211384Track22FiniteCofaceMirrorTrack

/-!
# Using a single lcm over the pair intersections
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def mirrorRefund (p z r : Nat) (l : Finset Nat) :=
  Nat.gcd (riseNum p p (z/r)) (mirrorShare p z r l)

def mirrorLayer (p z r : Nat) (l : Finset Nat) :=
  (l.erase r).lcm (fun s=>riseNum p p (Nat.gcd (z/r) (z/s)))

theorem mirror_layer_pos (hp : 0<p) (hl : l⊆tailFront p z) (hr : r∈l) :
    0<mirrorLayer p z r l := by
  apply Nat.pos_of_ne_zero
  rw [mirrorLayer,Finset.lcm_ne_zero_iff]
  exact fun _ _=>(rise_num_pos hp hp (Nat.gcd_pos_of_pos_left _
    (joint_index (Finset.mem_filter.mp (hl hr)).1).1)).ne'

theorem mirror_gain_pos (hp : 0<p) (hr : r∈tailFront p z) :
    0<mirrorGain p z r :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (rise_num_pos hp hp (joint_index (Finset.mem_filter.mp hr).1).1)

theorem mirror_layer_bound (hp : IsPrime p) (hl : l⊆tailFront p z) (hr : r∈l)
    (ht : IsPrime t) (hm : ¬OriginAnyCollision p z b) :
    min ((riseNum p p (z/r)).factorization t)
      (((l.erase r).lcm (mirrorGain p z)).factorization t)≤
      (mirrorLayer p z r l).factorization t+2*mirrorLevy b t (p*p*z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  by_contra! ha
  obtain ⟨ha,hb⟩ := lt_min_iff.mp ha
  apply Nat.not_le_of_gt hb
  apply origin_value_bound
  · exact fun _ hi=>mirror_gain_pos hp' (hl (Finset.mem_erase.mp hi).2)
  intro s hs
  obtain ⟨hne,hs'⟩ := Finset.mem_erase.mp hs
  have hx := (joint_index (Finset.mem_filter.mp (hl hr)).1).1
  have hg := rise_num_pos hp' hp' (Nat.gcd_pos_of_pos_left (z/s) hx)
  have hv := joint_value_dvd hg (mirror_layer_pos hp' hl hr)
    (Finset.dvd_lcm (f:=fun s=>riseNum p p (Nat.gcd (z/r) (z/s))) hs) t
  have hh := mirror_track hp (hl hr) (hl hs') hne.symm ht hm
  omega

end A211384Rounding
#print axioms A211384Rounding.mirror_layer_pos
#print axioms A211384Rounding.mirror_gain_pos
#print axioms A211384Rounding.mirror_layer_bound
