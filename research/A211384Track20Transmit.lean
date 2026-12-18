import A211384Track20Cascade

/-!
# Simultaneous inheritance or a large growth gap at each divisor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {K F S : ℕ}

theorem exact_divisor (ht : t∣k) (hk : 0<k) (hd : 2≤d)
    (hv : K=mult k d) (he : a (k*d)=a (k*(d-1))+K)
    (hy : K≤a (d-1)) :
    let F := mult (k/t) (t*d)
    let S := mult t d
    let U := a (t*d)-a (t*(d-1))
    let R := mult (k/t) (t*(d-1))
    F ≤ R ∧ S ≤ U ∧
      ((F=R ∧ U=S ∧ a t∣S) ∨
       (F<R ∧ S+missing (a (t*(d-1))) F≤U ∧
        a (t*(d-1))+K≤F*U)) := by
  intro F S U R
  have hh := Nat.div_mul_cancel ht
  have ht₀ := Nat.pos_of_dvd_of_pos ht hk
  have hr := Nat.pos_of_mul_pos_right (show 0<k/t*t by omega)
  have hv' : K=mult (k/t*t) d := by rw [hh,hv]
  have he' : a (k/t*t*d)=a (k/t*t*(d-1))+K := by rw [hh];exact he
  obtain ⟨h₀,h₁,_⟩ := exact_factor hr ht₀ hd (rfl : F=_) (rfl : S=_) hv'
  obtain ⟨h₂,h₃⟩ := exact_chain hr ht₀ hd (rfl : F=_) (rfl : S=_) hv' he'
  have hx := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) ht₀)
  have hU : 0<U := Nat.sub_pos_of_lt hx
  have h₄ : F*U + F*a (t*(d-1))=R*a (t*(d-1))+K := by
    rw [←mul_add,show U+a (t*(d-1))=a (t*d) by unfold U;omega]
    unfold F R
    rw [←mult_eq,←mult_eq,←mul_assoc,←mul_assoc,he']
  have h₅ := hy.trans (increasing.monotone (Nat.le_mul_of_pos_left _ ht₀))
  have h₆ : F≤R := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a (t*(d-1))) h
    rw [Nat.succ_mul] at h'
    have := Nat.mul_pos h₁ hU
    omega
  rcases h₃ with h|⟨h,_⟩|⟨h,h'⟩
  · refine ⟨h₆,h.ge,.inl ⟨(h₂.mp h).symm,h,?_⟩⟩
    rw [←h]
    exact Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_right ..))
  · exact (h₆.not_gt h).elim
  change F<R at h
  have h₇ := Nat.mul_le_mul_right (a (t*(d-1))) h
  rw [Nat.succ_mul] at h₇
  exact ⟨h₆,by omega,.inr ⟨h,h',by omega⟩⟩

end A211384Track20
#print axioms A211384Track20.exact_divisor
