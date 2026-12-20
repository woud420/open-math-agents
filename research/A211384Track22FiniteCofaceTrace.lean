import A211384Track22FiniteCofaceOddTrace

/-!
# Varying the cancelled power locates a greedy step at every depth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FaceMark (p z t n i : Nat) :=
  CornerIndex z i ∧ (faceTrim p z i).factorization t≤n ∧
    ∀ j, CornerIndex z j → j< i → n<(faceTrim p z j).factorization t

theorem FaceMark.order (h : FaceMark p z t n i) (h' : FaceMark p z t k j)
    (hl : n≤k) : j≤ i :=
  Nat.le_of_not_gt fun hh=>Nat.not_le_of_gt (h'.2.2 i h.1 hh) (Nat.le_trans h.2.1 hl)

theorem FaceMark.unique (h : FaceMark p z t n i) (h' : FaceMark p z t n j) :
    i=j :=
  Nat.le_antisymm (h'.order h (Nat.le_refl _)) (h.order h' (Nat.le_refl _))

theorem face_trace (hp : IsPrime p) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z))
    (ht : IsPrime t) (hn : 2*n<(requirement p p z).factorization t) :
    ∃ i, FaceMark p z t n i ∧ t∣multiplier (p*i) ∧
      t^((requirement p p z).factorization t-2*n)∣lossDiv p p i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  have hv : 0<requirement p p z := by
    rw [need_eq hp.large hp' hz']
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp' hz')
  let k := (requirement p p z).factorization t-(2*n+1)
  have hk : 0<t^k := Nat.pow_pos (Nat.zero_lt_of_lt ht.large)
  have hh : (residual (requirement p p z) (t^k)).factorization t=2*n+1 := by
    rw [joint_value_residual hv hk,Nat.factorization_pow_self (prime_iff.mp ht)]
    unfold k
    omega
  obtain ⟨i,hi,hd,hl,hw,ha'⟩ := face_odd_trace hp hz hk he ha ht hh
  refine ⟨i,⟨hi,hw,ha'⟩,hd,?_⟩
  have hu := loss_pos (q:=p) hp' hi.1
  have hj := Nat.pos_of_dvd_of_pos (residual_dvd _ (t^k)) hu
  have hx := (prime_iff.mp ht).factorization_pos_of_dvd hj.ne' hl
  rw [joint_value_residual hu hk,Nat.factorization_pow_self (prime_iff.mp ht)] at hx
  apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization hu.ne').mpr
  unfold k at hx
  omega

end A211384Rounding
#print axioms A211384Rounding.FaceMark.order
#print axioms A211384Rounding.FaceMark.unique
#print axioms A211384Rounding.face_trace
