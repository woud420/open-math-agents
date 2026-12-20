import A211384Track22FiniteSquareDilationCost

/-!
# An unconditional superpolynomial improvement to the doubling record
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


theorem dilation_break (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hc : BinaryCap r (2^(k+20*H+1))) :
    2^(k-24*H)<r^(20*H+1) := by
  have hp : 0<2 := by decide
  have h₂ : 2≤r := by
    have ht := hc 2 (by decide) (Nat.pow_le_pow_right hp (by omega : 1≤k+20*H+1))
    rw [show Q 2 2=2 by decide] at ht
    exact ht
  apply Nat.lt_of_not_ge
  intro hb
  have hr : Nat.log 2 r<k := by
    have hi := Nat.log_mono_right (b:=2) (Nat.le_trans (Nat.le_pow
      (by omega : 0<20*H+1)) hb)
    rw [Nat.log_pow (by decide)] at hi
    omega
  have h₀ : 2*2^(k-1)=2^k := by rw [←Nat.pow_succ',show (k-1).succ=k by omega]
  have h₁ : (2^(4*H))^2≤2^(20*H) := by
    rw [←Nat.pow_mul];exact Nat.pow_le_pow_right hp (by omega)
  have h₃ : 37≤2^(4*H) := Nat.le_trans (by decide : 37≤2^6)
    (Nat.pow_le_pow_right hp (by omega))
  have h₄ : 2^(4*H)*(12*2^(16*H))=12*2^(20*H) := by
    rw [Nat.mul_left_comm,←Nat.pow_add,show 4*H+16*H=20*H by omega]
  have h₅ : 36*(2*2^(k-1))≤2^(4*H)*(36*2^(k-4*H)) := by
    rw [Nat.mul_left_comm (2^(4*H)),←Nat.pow_add,show 4*H+(k-4*H)=k by omega,h₀]
  have h₆ : 36*2^(k-4*H)≤2*2^(k-1) := by
    rw [h₀]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 36≤2^(4*H)))
      (by rw [←Nat.pow_add,show 4*H+(k-4*H)=k by omega])
  have h₇ : 2*2^(k-1)=2^(20*H)*2^(k-20*H) := by
    rw [h₀,←Nat.pow_add,show 20*H+(k-20*H)=k by omega]
  have h₈ : 2*(2*2^(k-1))≤2^(k+20*H+1) := by
    rw [h₀,←Nat.pow_succ'];exact Nat.pow_le_pow_right hp (by omega)
  have h₉ : 2*2^(20*H)*(2*2^(k-1))≤2^(k+20*H+1) := by
    rw [h₀,←Nat.pow_succ',←Nat.pow_add,show 20*H+1+k=k+20*H+1 by omega]
  have h₁₀ := dilation_toll h₁ h₃ h₄ h₅ h₆ h₇ (Nat.pow_pos hp) h₈ h₉ hc
    (by rw [Nat.mul_left_comm,←Nat.mul_assoc];exact h₉)
    (by rw [Nat.pow_succ']) h₂ (le_refl _)
    (Nat.pow_le_pow_right hp (by omega : 2≤k-1)) h₀.le
  exact Nat.not_le_of_gt h₁₀ (dilation_cost hh hk hu hr hb)

theorem dilation_record (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k) :
    ∃ d, 1<d ∧ d≤2^(k+20*H+1) ∧ 2^(k-24*H)<Q 2 d^(20*H+1) := by
  let S := Icc 2 (2^(k+20*H+1))
  have hs : S.Nonempty := ⟨2,mem_Icc.mpr ⟨le_refl _,
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k+20*H+1)⟩⟩
  obtain ⟨d,hd,ht⟩ := S.exists_max_image (Q 2) hs
  have he := mem_Icc.mp hd
  exact ⟨d,he.1,he.2,dilation_break hh hk hu (fun i hi hu=>ht i (mem_Icc.mpr ⟨hi,hu⟩))⟩

end A211384Rounding
#print axioms A211384Rounding.dilation_break
#print axioms A211384Rounding.dilation_record
