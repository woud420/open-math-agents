import A211384Track22FiniteJointLossMildSign

/-!
# Four simultaneous quadratic residue tests
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_sign_spine (he : z.primeFactors={5,7,11,13,17,19}) :
    7*11*13*17*19∣z/5 := by
  have h₅ := (joint_bridge_orbit he).1.1
  have hd {p : Nat} (hp : p∈z.primeFactors) (h : 5<p) : p∣z/5 := by
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hp
    rw [←Nat.mul_div_cancel' h₅] at hb
    exact (ha.dvd_mul.mp hb).resolve_left (fun hv=>by have := Nat.le_of_dvd (by decide : 0<5) hv;omega)
  exact (by decide : Nat.Coprime (7*11*13*17) 19).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime (7*11*13) 17).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime (7*11) 13).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 7 11).mul_dvd_of_dvd_of_dvd
      (hd (by rw [he];decide) (by decide)) (hd (by rw [he];decide) (by decide)))
      (hd (by rw [he];decide) (by decide))) (hd (by rw [he];decide) (by decide)))
      (hd (by rw [he];decide) (by decide))

def JointSign (d b : Nat) := ∃ p∈jointMarginSet d,jacobiSym p b = -1

theorem joint_sign_common (he : z.primeFactors={5,7,11,13,17,19})
    (ht : d<q*(z/5)) (hu : q*(z/5)≤d+3) (hd : 0<d) :
    JointSign d (11*13) ∧ JointSign d (7*17) ∧ JointSign d (7*11*19) ∧
    JointSign d (13*17*19) := by
  have hm := Nat.dvd_mul_left_of_dvd (joint_sign_spine he) q
  exact ⟨joint_sign_test ht hu hd (dvd_trans (by decide) hm)
    (by norm_num) (by norm_num) (by norm_num),
    joint_sign_test ht hu hd (dvd_trans (by decide) hm)
    (by norm_num) (by norm_num) (by norm_num),
    joint_sign_test ht hu hd (dvd_trans (by decide) hm)
    (by norm_num) (by norm_num) (by norm_num),
    joint_sign_test ht hu hd (dvd_trans (by decide) hm)
    (by norm_num) (by norm_num) (by norm_num)⟩

end A211384Rounding
#print axioms A211384Rounding.joint_sign_common
