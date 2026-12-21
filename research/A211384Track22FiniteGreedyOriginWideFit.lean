import A211384Track22FiniteGreedyOriginNineteenResult

/-!
# Placing three doubling steps above an arbitrary large deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_wide_fit (hz : 200≤z) (hx : z≤x) (hr : 11*x≤t) (hp : 17*z≤t) :
    ∃ i d, 0< i ∧ ¬2∣i ∧ z≤2*d ∧ d≤z-1 ∧ x≤ i*d ∧ 2^3*((i+1)*d)≤t+d := by
  obtain ⟨i,hi,ho,hu,hv⟩ := odd_above (by omega : 0<z-1) (by omega : 0<x)
  have hi' : 3≤ i := by
    by_contra! hc
    have : i=1 := by omega
    rw [this,Nat.one_mul] at hu
    omega
  let d := (z+1)/2
  have hd : z≤2*d ∧ 2*d≤z+1 := by unfold d;omega
  by_cases hf : x≤ i*d
  · refine ⟨i,d,hi,ho,hd.1,by omega,hf,?_⟩
    have h₀ : 2*d≤(z-1)+2 := by omega
    have h₁ := Nat.mul_le_mul_left i h₀
    rw [Nat.mul_add,Nat.mul_left_comm] at h₁
    rw [Nat.succ_mul]
    by_cases h₃ : i=3
    · rw [h₃]
      omega
    have h₄ : 4*(z-1)≤ i*(z-1) := Nat.mul_le_mul_right _ (by omega)
    have h₅ := Nat.mul_le_mul_left i (show 100≤z-1 by omega)
    omega
  obtain ⟨k,hk,ha,hb⟩ := ceil_mul hi (by omega : 0<x)
  rw [Nat.mul_comm k i] at ha hb
  have hl : d<k := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (lt_of_not_ge hf) ha)
  refine ⟨i,k,hi,ho,by omega,Nat.le_of_lt_succ ?_,ha,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=i)
    rw [Nat.mul_succ]
    omega
  have h₂ := Nat.mul_le_mul_right k hi'
  have h₃ := Nat.mul_le_mul_left i (show 100≤k by omega)
  rw [Nat.succ_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_wide_fit
