import A211384Track22FinitePowerProductSquare

/-!
# Geometric sum comparison for arbitrary powers

For z=p^k, k≥2, write T=(z−1)/(p−1), H=pT+1.
Compare the multiples of H and H−1 at pz−1 and p(z−1).
These two pairs are always separated by a factor p−1.
-/

namespace A211384Rounding.PowerLoss

variable {p m k n z H T X b v D J U : ℕ}

theorem geometric_scale (hp : 1 < p) (hz : p < z)
    (ht : (p-1)*T=z-1) (hh : H=p*T+1) :
    z < p*T ∧ (p-1)*(p*T)=p*(z-1) ∧ (p-1)*H=p*z-1 := by
  have hl : 1 < T := by
    by_contra! h
    have := Nat.mul_le_mul_left (p-1) h
    rw [Nat.mul_one] at this
    omega
  have he := ht
  rw [Nat.sub_mul,Nat.one_mul] at he
  have h₁ : (p-1)*(p*T)=p*(z-1) := by rw [Nat.mul_left_comm,ht]
  refine ⟨by omega,h₁,?_⟩
  rw [hh,Nat.mul_add,Nat.mul_one,h₁,Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right p (by omega : 0 < z)
  omega

theorem geometric_quotients (hp : 1 < p) (hz : p < z)
    (ht : (p-1)*T=z-1) (hh : H=p*T+1) (hu : a (p*z)=a (p*z-1)+1)
    (hj : a (p*z) = a (p*(z-1))+U) (hs : U ≤ a z)
    (hd : a H = a (p*T)+D) :
    ∃ b v, 0 < b ∧ b ≤ v ∧ a (p*z-1) = b*a H ∧
      a (p*(z-1)) = v*a (p*T) ∧ b*D+1=U+(v-b)*a (p*T) := by
  obtain ⟨h₀,h₁,h₂⟩ := geometric_scale hp hz ht hh
  have hb := quot (p-1) H
  have hv := quot (p-1) (p*T)
  rw [h₁] at hv
  rw [h₂] at hb
  have h₃ := hb
  rw [hd,Nat.mul_add] at h₃
  have h₄ := strict_index h₀
  have h₅ : Q (p-1) H ≤ Q (p-1) (p*T) := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (p*T)) h
    rw [Nat.succ_mul] at this
    omega
  have h₆ := Nat.mul_le_mul_right (a (p*T)) h₅
  exact ⟨_,_,q_pos (by omega : 0 < p-1) (by omega : 0 < H),
    h₅,hb.symm,hv.symm,by rw [Nat.sub_mul];omega⟩

theorem geometric_raise (hp : p.Prime) (hl : 3 ≤ p)
    (hz : p < z) (ht : (p-1)*T=z-1) (hh : H=p*T+1)
    (hu : a (p*z)=a (p*z-1)+1)
    (ha : a (p*z)=a p*a z) (hc : (a z).Coprime (a (p-1)))
    (hw : (a p+1)*(a z-a (z-1)) ≤ a z)
    (hj : a z = a (z-1)+J) (hd : a H = a (p*T)+D) (hg : 1 < J) :
    J < D ∧ ¬ H.Prime ∧ J < modulus H := by
  have h₁ := (previous_exact hp hl hz hc ha hw).1
  have hv : a (p*z)=a (p*(z-1))+a p*J := by
    rw [ha,hj,Nat.mul_add,←quot p (z-1),h₁]
  rw [show a z-a (z-1)=J by omega,Nat.add_mul,Nat.one_mul] at hw
  obtain ⟨b,v,hb,hle,_,he,hd'⟩ := geometric_quotients hp.one_lt hz ht hh hu hv (by omega) hd
  have hi := (geometric_scale hp.one_lt hz ht hh).1
  have h₂ : v < a p := Nat.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (show v*a (p*T) ≤ a p*a z by omega)
      (Nat.mul_lt_mul_of_pos_left (strict_index hi) (positive hp.pos)))
  have h₃ : J < D := by
    by_contra! h
    have := Nat.mul_le_mul_left b h
    have := Nat.mul_le_mul_right J (show b+1 ≤ a p by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  refine ⟨h₃,?_,?_⟩
  · intro h
    have h₄ := prime_step (prime_iff.mpr h) (by omega)
    rw [show H-1=p*T by omega] at h₄
    omega
  · have h₄ := step_le (by omega : 3 ≤ H)
    rw [show H-1=p*T by omega] at h₄
    omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.geometric_raise
