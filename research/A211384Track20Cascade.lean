import A211384Track20Shared

/-!
# Inheritance of the exact interval by an inner factor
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

theorem exact_factor (hr : 0<r) (ht : 0<t) (hd : 2≤d)
    (hf : F=mult r (t*d)) (hs : S=mult t d)
    (hk : K=mult (r*t) d) :
    K=F*S ∧ 0<F ∧ 0<S := by
  have hd' : 0<d := by omega
  refine ⟨?_,by rw [hf];exact hr.trans_le (mult_lower (Nat.mul_pos ht hd') r),
    by rw [hs];exact ht.trans_le (mult_lower hd' t)⟩
  apply Nat.eq_of_mul_eq_mul_right (pos d hd')
  rw [hf,hs,hk,←mult_eq,mul_assoc (mult r (t*d)),←mult_eq,←mult_eq,mul_assoc]

theorem exact_chain (hr : 0<r) (ht : 0<t) (hd : 2≤d)
    (hf : F=mult r (t*d)) (hs : S=mult t d)
    (hk : K=mult (r*t) d)
    (he : a (r*t*d)=a (r*t*(d-1))+K) :
    let U := a (t*d)-a (t*(d-1))
    let R := mult r (t*(d-1))
    let b := missing (a (t*(d-1))) F
    (U=S ↔ R=F) ∧
    (U=S ∨ (R<F ∧ U+b≤ S) ∨ (F<R ∧ S+b≤U)) := by
  intro U R b
  obtain ⟨hK,hF,_⟩ := exact_factor hr ht hd hf hs hk
  have hm := increasing (Nat.mul_lt_mul_of_pos_left (by omega : d-1<d) ht)
  have hm' := pos _ (Nat.mul_pos ht (show 0<d-1 by omega))
  have h : F*a (t*d)=R*a (t*(d-1))+F*S := by
    rw [←hK,hf,←mult_eq,show R=mult r (t*(d-1)) from rfl,←mult_eq,←mul_assoc,
      ←mul_assoc,he]
  have hu : F*U+F*a (t*(d-1))=R*a (t*(d-1))+F*S := by
    rw [←mul_add,show U+a (t*(d-1))=a (t*d) by unfold U;omega,h]
  constructor
  · constructor
    · intro h'
      rw [h'] at hu
      exact Nat.eq_of_mul_eq_mul_right hm' (by omega)
    intro h'
    rw [h'] at hu
    exact Nat.eq_of_mul_eq_mul_left hF (by omega)
  rcases lt_trichotomy U S with h'|h'|h'
  · have h₀ := Nat.mul_lt_mul_of_pos_left h' hF
    have h₁ : b∣S-U := (lift_iff hm').mp (by
      rw [Nat.mul_sub F,show F*S-F*U=F*a (t*(d-1))-R*a (t*(d-1)) by omega]
      exact Nat.dvd_sub (dvd_mul_left ..) (dvd_mul_left ..))
    have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h') h₁
    exact .inr (.inl ⟨Nat.lt_of_mul_lt_mul_right (a:=a (t*(d-1))) (by omega),by omega⟩)
  · exact .inl h'
  have h₀ := Nat.mul_lt_mul_of_pos_left h' hF
  have h₁ : b∣U-S := (lift_iff hm').mp (by
    rw [Nat.mul_sub F,show F*U-F*S=R*a (t*(d-1))-F*a (t*(d-1)) by omega]
    exact Nat.dvd_sub (dvd_mul_left ..) (dvd_mul_left ..))
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h') h₁
  exact .inr (.inr ⟨Nat.lt_of_mul_lt_mul_right (a:=a (t*(d-1))) (by omega),by omega⟩)

end A211384Track20
#print axioms A211384Track20.exact_factor
#print axioms A211384Track20.exact_chain
