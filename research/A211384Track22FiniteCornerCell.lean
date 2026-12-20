import A211384Track22FiniteCornerFund

/-!
# Each new payment is sufficient at its pair of earlier indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_cell (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hb : ∀ u, 0<u → u< i → u∣i → CornerCovered p q z u j b)
    (hc : ∀ v, 0<v → v<j → v∣j → CornerCovered p q z i v b) :
    CornerCovered p q z i j (cornerNew p q z i j*b) := by
  have hp' := hp.large
  have hq' := hq.large
  have hv := Nat.mul_pos (positive (Nat.mul_pos (by omega : 0<p) hi.1))
    (positive (Nat.mul_pos (by omega : 0<q) hj.1))
  have h₁ := corner_step_left hp hq' hz hi.1 hi.2.2 hj.1 hj.2.2 hb
  have h₂ := corner_step_left hq hp' hz hj.1 hj.2.2 hi.1 hi.2.2
    (fun v hu hl hd=>(hc v hu hl hd).swap)
  rw [corner_base_swap,Nat.mul_comm (modulus _)] at h₂
  rw [CornerCovered,Nat.mul_assoc]
  apply Nat.dvd_trans ((residual_spec (v:=cornerOld p q z i j) hv).mp (Nat.dvd_refl _))
  exact Nat.mul_dvd_mul_left _ (Nat.lcm_dvd (Nat.dvd_mul_left ..) (Nat.lcm_dvd h₁ h₂))

theorem corner_finish (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hh : ∀ i j, CornerIndex z i → CornerIndex z j → CornerCovered p q z i j b) :
    requirement p q z∣b := by
  have hp' := hp.large
  have hq' := hq.large
  rw [need_spec (by omega : 0<p) (by omega : 0<q) hz,ha]
  refine corner_step_left hp hq' hz hz (Nat.dvd_refl _) hz (Nat.dvd_refl _) ?_
  intro i hi hl hd
  have ht := corner_step_left hq hp' hz hz (Nat.dvd_refl _) hi hd
    (fun j hj hl' hd'=>(hh i j ⟨hi,hl,hd⟩ ⟨hj,hl',hd'⟩).swap)
  rw [←hb,Nat.mul_comm (a (q*z)),corner_base_swap] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.corner_cell
#print axioms A211384Rounding.corner_finish
