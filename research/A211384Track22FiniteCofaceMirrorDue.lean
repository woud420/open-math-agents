import A211384Track22FiniteCofaceMirrorPrice

/-!
# Comparing each full private factor to the new part of the gain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def mirrorShare (p z r : Nat) (l : Finset Nat) :=
  riseSideCost p p z (z/r)*(l.erase r).lcm (mirrorGain p z)

def mirrorDue (p z r : Nat) (l : Finset Nat) :=
  residual (riseNum p p (z/r)) (mirrorShare p z r l)

def mirrorBlock (p z b d : Nat) (l : Finset Nat) (r : Nat) :=
  tailBlock p p z b d l (tailFront p z) r

theorem mirror_due_pos (hp : 0<p) (hr : r∈tailFront p z) :
    0<mirrorDue p z r l :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (rise_num_pos hp hp (joint_index (Finset.mem_filter.mp hr).1).1)

theorem mirror_due_mul (hp : 0<p) (hr : r∈l) (ht : r∈tailFront p z) :
    l.lcm (mirrorGain p z)=mirrorDue p z r l*(l.erase r).lcm (mirrorGain p z) := by
  have hx := (joint_index (Finset.mem_filter.mp ht).1).1
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd (riseNum p p (z/r))
    (riseSideCost p p z (z/r))) (rise_num_pos hp hp hx)
  rw [mirrorDue,mirrorShare,residual_cancel (rise_num_pos hp hp hx),rise_residual_lcm hv]
  exact (congrArg (fun s : Finset Nat=>s.lcm (mirrorGain p z))
    (Finset.insert_erase hr)).symm.trans (Finset.lcm_insert ..)

theorem MirrorSet.due (h : MirrorSet p z b d c l) (hp : 0<p) (hr : r∈l) :
    tailWeight z r*mirrorDue p z r l<mirrorBlock p z b d l r :=
  h.2.price hr (mirror_due_mul hp hr (h.1 hr))

theorem MirrorSet.rows (h : MirrorSet p z b d c l) (hp : IsPrime p)
    (hz : 0<z) (hb : 0<b) (hd : 0<d) :
    TailRows p p z b d (tailWeight z) l (tailFront p z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  intro r hr
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (mirror_due_pos (l:=l) hp' (h.1 hr)))
      (h.due hp' hr),tail_block_div hp' h.1 hr,fun _ hs hn=>
    cut_share_coprime (tail_front_pos hp' h.1) hs hn,fun _ ht hw=>
      tail_block_pair hp hp hz hb hd h.1 (Finset.Subset.refl _) hr ht hw⟩

end A211384Rounding
#print axioms A211384Rounding.mirror_due_pos
#print axioms A211384Rounding.mirror_due_mul
#print axioms A211384Rounding.MirrorSet.due
#print axioms A211384Rounding.MirrorSet.rows
