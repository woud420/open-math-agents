import A211384Track22FiniteGreedyOriginJointSide

/-!
# Only a shallow rectangle can contribute after paying both sets of maximal deep suppliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originShallow (p q z c b s : Nat) :=
  originClose p z (originCancel p q z c) b (originRadius p s)

def originStorage (p q z c b s : Nat) :=
  originDeepCost p z (originCancel p q z c) b (originRadius p s)

def originJointPool (p q z c b s t : Nat) :=
  c*(originStorage p q z c b s*originStorage q p z c b t)

def originSurface (p q z c b s t : Nat) :=
  originShallow p q z c b s ×ˢ originShallow q p z c b t

def originCell (p q z d b : Nat) (w : Nat × Nat) :=
  residual (originJoint p q z d w.1 w.2) b

theorem origin_cell_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) (z d b : Nat) :
    0<originCell p q z d b (i,j) :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_joint_pos hp hq hi hj)

theorem origin_surface_paid (hp : 1<p) (hq : 1<q) (hz : 0<z)
    (c b s t : Nat) :
    OriginPaid p q z (originJointPool p q z c b s t) b (originSurface p q z c b s t)
      (originCell p q z (originJointPool p q z c b s t) b) := by
  intro i j hi hj
  split
  · rw [Nat.mul_comm]
    exact (residual_spec (origin_joint_pos (by omega : 0<p) (by omega : 0<q) hi.1 hj.1)).mp
      (Nat.dvd_refl _)
  rename_i hv
  rw [Nat.mul_one]
  by_cases he : i∈originShallow p q z c b s
  · rw [origin_joint_swap]
    apply origin_joint_cleared hq (by omega) hz hj hi (Nat.dvd_mul_right ..)
      (k:=originRadius q t)
    · rw [Nat.mul_comm _ c]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
    exact fun hh=>hv (Finset.mem_product.mpr ⟨he,hh⟩)
  apply origin_joint_cleared hp (by omega) hz hi hj (Nat.dvd_mul_right ..) _ he
  rw [Nat.mul_comm _ c]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right ..)

theorem origin_surface_row (hz : 0<z) (hw : (i,j)∈originSurface p q z c b s t) :
    CornerIndex z i ∧ CornerIndex z j :=
  ⟨origin_close_row hz (Finset.mem_product.mp hw).1,
    origin_close_row hz (Finset.mem_product.mp hw).2⟩

end A211384Rounding
#print axioms A211384Rounding.origin_surface_paid
#print axioms A211384Rounding.origin_surface_row
