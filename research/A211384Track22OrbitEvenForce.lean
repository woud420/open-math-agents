import A211384Track22OrbitEvenBalance

/-!
# A strict lower bound on the square scale without the width condition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_even_force (h : Prior (p*p)) (hp : IsPrime p)
    (hj : 1<j) (he : p=2*j+1) (hv : 2∣j) (hs : a (p*p)=a (p*p-1)+1)
    (hg : Q 2 j < Q 2 (p-1)) :
    ∃ T, Q p p=a (p-1)*T+1 ∧ Q (p+1) (p-1)=a p*T+1 ∧
      Q 2 (p-1)*orbitMesh p j < Q 2 j*T ∧
      orbitMesh p j + orbitMesh p j / Q 2 j + 1 ≤ T := by
  obtain ⟨T,_,_,_,_,_,_,_,hl,_⟩ := orbit_bow_square hp hj he hs
  rw [quot,show 2*j=p-1 by omega] at hl
  have hn : (p+1)*(p-1)=p*p-1 := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.succ_mul]
    omega
  have hu : Q (p+1) (p-1)=a p*T+1 := by
    apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<p-1))
    rw [quot,hn,Nat.succ_mul,Nat.mul_right_comm (a p),Nat.mul_assoc]
    have hm := quot p p
    rw [hl,hs,Nat.succ_mul,Nat.mul_comm (a (p-1)*T)] at hm
    have := prime_step hp (by omega)
    omega
  have ha := h.orbit_even_balance hj he hv
  have hd := orbit_mesh_eq hp (by omega) (show j∣p-1 by rw [show p-1=2*j by omega];exact Nat.dvd_mul_left ..)
  have hb : Q p j=orbitMesh p j*a p := by
    apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<j))
    rw [quot,Nat.mul_comm p,←quot j p,←hd,Nat.mul_right_comm]
  rw [hu,hb,Nat.mul_succ,Nat.mul_succ,←Nat.mul_assoc,Nat.mul_comm (a p),←Nat.mul_assoc] at ha
  have hc : Q 2 (p-1)*orbitMesh p j < Q 2 j*T :=
    Nat.lt_of_mul_lt_mul_right (by omega : Q 2 (p-1)*orbitMesh p j*a p < Q 2 j*T*a p)
  have hf := Nat.mul_le_mul_right (orbitMesh p j) hg
  rw [Nat.succ_mul] at hf
  have hh := Nat.div_mul_le_self (orbitMesh p j) (Q 2 j)
  rw [Nat.mul_comm] at hh
  refine ⟨T,hl,hu,hc,Nat.lt_of_mul_lt_mul_left (a:=Q 2 j) ?_⟩
  rw [Nat.mul_add]
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_even_force
