import A211384Track22OrbitBowDouble

/-!
# Three simultaneous divisibilities at the earlier increase
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_reduce {K F E D g T H : Nat}
    (hd : D+1=K*g) (hg : F+g=E) (hr : r*D=H*F+(H-1)*g)
    (hf : 0 < F) (ht : F*T=k*E+r) (he : 0 < g) (hh : 0 < H) :
    residual g F ∣ T+H-k ∧ residual E F ∣ T*D-1 ∧
      residual F g ∣ k*D+H-1 := by
  have h₁ : H*F+r=g*(K*r+1-H) := by
    have h₂ : r*D+r=g*(K*r) := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,hd];ac_rfl
    rw [Nat.sub_mul,Nat.one_mul] at hr
    rw [Nat.mul_sub,Nat.mul_succ,←h₂,Nat.mul_comm g H]
    have := Nat.le_mul_of_pos_left g hh
    omega
  have h₃ : g ∣ F*(T+H-k) := by
    rw [Nat.mul_sub,Nat.mul_add,ht,←hg,Nat.mul_add,Nat.mul_comm F k,Nat.mul_comm F H]
    have h₄ := Nat.dvd_add (Nat.dvd_mul_left g k) (show g ∣ H*F+r from ⟨_,h₁⟩)
    rwa [show k*F+k*g+r+H*F-k*F=k*g+(H*F+r) by omega]
  have h₅ : E ∣ F*(T*D-1) := by
    rw [Nat.mul_sub,Nat.mul_one,←Nat.mul_assoc,ht,Nat.add_mul,hr]
    have h₆ := Nat.dvd_add (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left E k) D)
      (Nat.dvd_mul_left E (H-1))
    rw [←hg,Nat.mul_add (H-1),Nat.sub_mul H 1 F,Nat.one_mul] at h₆
    rw [←hg]
    have := Nat.le_mul_of_pos_left F hh
    rwa [show k*(F+g)*D+(H*F+(H-1)*g)-F=k*(F+g)*D+(H*F-F+(H-1)*g) by omega]
  have h₇ : F ∣ g*(k*D+H-1) := by
    have h₈ := congrArg (fun z => z*D) ht
    change F*T*D=(k*E+r)*D at h₈
    rw [Nat.add_mul,hr,←hg,Nat.mul_add,Nat.add_mul] at h₈
    have h₉ := Nat.dvd_sub (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right F T) D)
      (Nat.dvd_add (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left F k) D) (Nat.dvd_mul_left F H))
    rw [show F*T*D-(k*F*D+H*F)=k*g*D+(H-1)*g by omega] at h₉
    rw [show k*D+H-1=k*D+(H-1) by omega,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm g (H-1),←Nat.mul_assoc]
    exact h₉
  exact ⟨(residual_spec he).mpr (by rw [Nat.mul_comm];exact h₃),
    (residual_spec (by omega : 0 < E)).mpr (by rw [Nat.mul_comm];exact h₅),
    (residual_spec hf).mpr (by rw [Nat.mul_comm];exact h₇)⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_reduce
