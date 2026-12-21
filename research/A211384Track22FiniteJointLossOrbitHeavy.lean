import A211384Track22FiniteJointLossOrbitPoint

/-!
# Each long step must pay for a ternary quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_match (hd : 0<d) (hx : 0<x) (hh : 3*(x+d)≤2*y) :
    ∃ m, 0<m ∧ x≤m*d ∧ 3*(m*d)≤2*y := by
  let m := (x+d-1)/d
  have h₁ := Nat.div_mul_le_self (x+d-1) d
  have h₂ := Nat.lt_mul_div_succ (x+d-1) hd
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d] at h₂
  have h₃ : 0<m := Nat.div_pos (by omega) hd
  exact ⟨m,h₃,by unfold m;omega, by unfold m;omega⟩

theorem Peak.joint_orbit_heavy (h : Peak 2 q z)
    (hr : JointOrbitPoint z r) (hs : JointOrbitPoint z s)
    (hh : JointOrbitRise q r s) (hd : 1<d) (hl : d≤z) :
    Q 3 d*jointOrbitTerm q z r≤Q 2 z*jointOrbitTerm q z s := by
  have hm : 3*(q*(z/r)+z)≤2*(q*(z/s)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr.pos hs.pos)
    calc
      _ = 3*(q*s+r*s)*z := by
        rw [Nat.mul_assoc,Nat.add_mul,show q*(z/r)*(r*s)=q*s*(r*(z/r)) by ac_rfl,
          ←hr.ind,Nat.mul_assoc 3 (q*s+r*s),Nat.add_mul]
        ac_rfl
      _ ≤ 2*(q*r)*z := Nat.mul_le_mul_right _ hh
      _ = _ := by rw [show 2*(q*(z/s))*(r*s)=2*(q*r)*(s*(z/s)) by ac_rfl,←hs.ind]
  have hq := h.pair.right.large
  have hx := Nat.mul_pos (by omega : 0<q)
    (Nat.div_pos (Nat.le_of_dvd (by omega : 0<z) hr.1) hr.pos)
  obtain ⟨m,hm',ha,hb⟩ := joint_orbit_match (by omega : 0<d) hx
    (by omega : 3*(q*(z/r)+d)≤2*(q*(z/s)))
  have hc := h.joint_orbit_point hs
  exact le_trans (h.before.origin_join (by decide : 0<3) hd hm' (.inl (by decide)) ha hb hc.1) hc.2

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_match
#print axioms A211384Rounding.Peak.joint_orbit_heavy
