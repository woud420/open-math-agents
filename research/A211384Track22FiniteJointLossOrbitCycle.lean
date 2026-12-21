import A211384Track22FiniteJointLossOrbitHeavy

/-!
# A five-step cycle bounds every earlier ternary quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointOrbitCycle (q z : Nat) :=
  ∃ r s t u v, JointOrbitPoint z r ∧ JointOrbitPoint z s ∧ JointOrbitPoint z t ∧
    JointOrbitPoint z u ∧ JointOrbitPoint z v ∧ JointOrbitRise q r s ∧ JointOrbitRise q s t ∧
      ((JointOrbitRise q t u ∧ v≤2*u ∧ r≤2*v) ∨ (u≤2*t ∧ JointOrbitRise q u v ∧ r≤2*v))

theorem joint_orbit_cycle_aux {A H R S T U V : Nat}
    (hr : 0<R) (hs : 0<S) (ht : 0<T) (hu : 0<U) (hv : 0<V)
    (h₁ : A*R≤H*S) (h₂ : A*S≤H*T)
    (h₃ : A*T*U≤H*U*(H*V))
    (h₄ : V≤H*R) : A^3≤H^5 := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃ h₄)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hr hs)
    (Nat.mul_pos (Nat.mul_pos ht hu) hv))
  exact le_trans (le_of_eq (by ring)) (le_trans hh (le_of_eq (by ring)))

theorem Peak.joint_orbit_cycle (h : Peak 2 q z) (hc : JointOrbitCycle q z)
    (hd : 1<d) (hl : d≤z) : Q 3 d^3≤Q 2 z^5 := by
  obtain ⟨r,s,t,u,v,hr,hs,ht,hu,hv,h₁,h₂,h₃⟩ := hc
  apply joint_orbit_cycle_aux (hr.term h) (hs.term h) (ht.term h) (hu.term h) (hv.term h)
    (h.joint_orbit_heavy hr hs h₁ hd hl) (h.joint_orbit_heavy hs ht h₂ hd hl)
  · rcases h₃ with ⟨hb,ha,_⟩|⟨ha,hb,_⟩
    · exact Nat.mul_le_mul (h.joint_orbit_heavy ht hu hb hd hl) (h.joint_orbit_bridge hu hv ha)
    rw [Nat.mul_comm (Q 3 d),Nat.mul_assoc]
    exact Nat.mul_le_mul (h.joint_orbit_bridge ht hu ha) (h.joint_orbit_heavy hu hv hb hd hl)
  exact h.joint_orbit_bridge hv hr (h₃.elim (fun ha=>ha.2.2) (fun ha=>ha.2.2))

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_cycle_aux
#print axioms A211384Rounding.Peak.joint_orbit_cycle
