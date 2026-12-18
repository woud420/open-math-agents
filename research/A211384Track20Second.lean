import A211384Track20Nested

/-!
# A second forced drop when two exact intervals end at the same index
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
variable {K F S P R : ℕ}

theorem split_residue (hr : 2≤r) (ht : 2≤t) (hd : 26≤d)
    (hf : F=mult r (t*d)) (hs : S=mult t d)
    (hk : K=mult (r*t) d)
    (hp : P=mult r (t*d-1)) (hR : R=mult r (t*(d-1)))
    (he : a (r*t*d)=a (r*t*(d-1))+K)
    (hy : K≤a (d-1))
    (hw : a (r*(t*d)) = a (r*(t*d-1))+F)
    (hm : ¬Bad (t*d)) :
    F<P ∧ P≤R ∧ (P.gcd R)∣K-F ∧ R∣mult (r*t) (d-1) ∧
      (R∣K → P<R ∧ (P.gcd R)∣F) := by
  have hF := (exact_factor (by omega) (by omega) (by omega) hf hs hk).2.1
  have hh := nested hr ht hd hf hs hk he hy (by omega) hm
  dsimp only at hh
  rw [←hp,←hR,hw,Nat.add_sub_cancel_left] at hh
  obtain ⟨h₀,h₁,h₂,_⟩ := hh
  have h₃ : R∣mult (r*t) (d-1) := by
    refine ⟨mult t (d-1),?_⟩
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d-1))
    rw [hR,mul_assoc (mult _ _),←mult_eq,←mult_eq,←mult_eq,mul_assoc]
  have h₄ := Nat.gcd_dvd_left P R
  have h₅ := Nat.gcd_dvd_right P R
  have h₆ : P.gcd R∣K-F := by
    rw [show K-F=P*(a (t*d-1)-a (t*(d-1)))-(R-P)*a (t*(d-1)) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left h₄ _) (dvd_mul_of_dvd_left (Nat.dvd_sub h₅ h₄) _)
  refine ⟨h₀,h₁,h₆,h₃,?_⟩
  intro h
  have h₇ : F≤K := by
    rw [(exact_factor (by omega) (by omega) (by omega) hf hs hk).1]
    exact Nat.le_mul_of_pos_right _ (by rw [hs];exact (show 0<t by omega).trans_le (mult_lower (by omega) _))
  have h₈ := (Nat.dvd_sub_iff_right h₇ (h₅.trans h)).mp h₆
  refine ⟨lt_of_le_of_ne h₁ ?_,h₈⟩
  intro hz
  rw [hz,Nat.gcd_self] at h₈
  have := Nat.le_of_dvd hF h₈
  omega

theorem second_drop (hr : 2≤r) (ht : 2≤t) (hd : 26≤d)
    (hf : F=mult r (t*d))
    (hk : K=mult (r*t) d)
    (he : a (r*t*d)=a (r*t*(d-1))+K)
    (hy : K≤a (d-1))
    (hw : a (r*(t*d)) = a (r*(t*d-1))+F)
    (hm : ¬Bad (t*d)) (hu : a d=a (d-1)+1) :
    F< mult r (t*d-1) ∧ mult r (t*d-1)< mult r (t*(d-1)) ∧
      (mult r (t*d-1)).gcd (mult r (t*(d-1)))∣F := by
  obtain ⟨h₀,_,_,h₁,h₂⟩ := split_residue hr ht hd hf rfl hk rfl rfl he hy hw hm
  have h₃ : mult (r*t) (d-1)=K := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d-1))
    rw [←mult_eq]
    have h₄ := mult_eq (r*t) d
    rw [←hk,he,hu,mul_add,mul_one] at h₄
    omega
  exact ⟨h₀,h₂ (h₃ ▸ h₁)⟩

end A211384Track20
#print axioms A211384Track20.split_residue
#print axioms A211384Track20.second_drop
