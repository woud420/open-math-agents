import A211384SuperTripleGridPower

/-!
# A sharp convexity inequality by reflection
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


theorem Profile.rise (h : Profile N D) (hD : 0<D) (hi : D≤3^i) (ht : 3^(i+j+k+1)<N) :
    R (i+j) + R (i+k) ≤ R i + R (i+j+k) := by
  have h₀ := telescope (A:=4*f (25*D)) (D:=D)
    (mul_nonneg (by norm_num) (f_nonneg (by positivity))) (pf j) (pf k) (pf 1) (pf i) (N:=N)
    (by rw [←pow_add,←pow_add,←pow_add,show j+k+1+i=i+j+k+1 by omega];exact ht)
    (fun _ _ _ _ hu hv hw hd ht => h.local_E hD hu hv hw hd ht)
  rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero,mul_zero] at h₀
  simp only [E,←pow_add] at h₀
  rw [show j+k+i=i+j+k by omega,show j+1+i=i+j+1 by omega,show k+1+i=i+k+1 by omega,
    show j+k+1+i=i+j+k+1 by omega,show j+i=i+j by omega,show k+i=i+k by omega,
    show 1+i=i+1 by omega] at h₀
  unfold R F
  linarith only [h₀]

open Finset

theorem sum_R (k m : ℕ) : ∑ i ∈ range m, R (k+i) = F (k+m)-F k := by
  simpa only [R,add_assoc,add_zero] using sum_range_sub (fun i => F (k+i)) m

theorem Profile.half (h : Profile N D) (hD : 0<D) (hd : D≤3^t)
    (hs : R t ≤ R (t+1)) (hk : t≤k) (hm : m≤k) (hu : 0<m)
    (ht : 3^(2*k+m)<N) :
    2*(F (k+m)-F k) ≤ m*(R k + R (2*k)) := by
  have h₀ : ∀ i ∈ range m, R (k+i) + R (k+(m-1-i)) ≤ R k + R (2*k) := by
    intro i hi
    have hi' := mem_range.mp hi
    have h₁ := h.rise hD (hd.trans (Nat.pow_le_pow_right (by decide) hk))
      ((Nat.pow_le_pow_right (by decide) (by omega : k+i+(m-1-i)+1≤2*k+m)).trans_lt ht)
    have h₂ := h.compare hd hs (by omega : t≤k+i+(m-1-i)) (by omega : k+i+(m-1-i)≤2*k)
      ((Nat.pow_le_pow_right (by decide) (by omega : 2*k+1≤2*k+m)).trans_lt ht)
    exact h₁.trans (add_le_add le_rfl h₂)
  have h₃ := sum_le_sum h₀
  rw [sum_add_distrib,sum_range_reflect (fun i => R (k+i)),sum_R,sum_const,card_range,
    nsmul_eq_mul] at h₃
  linarith only [h₃]

theorem Profile.whole (h : Profile N D) (hD : 0<D) (hd : D≤3^t)
    (hk : t≤k) (ht : 3^(2*k+m)<N) :
    (F (k+m)-F k) + m*(R (2*k)-R k) ≤ (F (2*k+m)-F (2*k)) := by
  have h₀ : ∀ i ∈ range m, R (k+i) + (R (2*k)-R k) ≤ R (2*k+i) := by
    intro i hi
    have hi' := mem_range.mp hi
    have h₁ := h.rise hD (hd.trans (Nat.pow_le_pow_right (by decide) hk))
      ((Nat.pow_le_pow_right (by decide) (by omega : k+k+i+1≤2*k+m)).trans_lt ht)
    rw [show k+k=2*k by omega] at h₁
    linarith only [h₁]
  have h₃ := sum_le_sum h₀
  rw [sum_add_distrib,sum_R,sum_R,sum_const,card_range,nsmul_eq_mul] at h₃
  exact h₃

theorem Profile.reflected (h : Profile N D) (hD : 0<D) (hd : D≤3^t)
    (hs : R t ≤ R (t+1)) (hk : t≤k) (hm : m≤k) (hu : 0<m)
    (ht : 3^(2*k+m)<N) :
    2*(E (3^m) (3^k) (3^k) 1 + F m) ≤ m*(3*R k - R (2*k)) := by
  have h₁ := h.half hD hd hs hk hm hu ht
  have h₂ := h.whole hD hd hk ht
  have hf : f 1=0 := by rw [f,show a 1=1 by decide];simp [L]
  simp only [E,←pow_add,mul_one,hf]
  rw [show m+k+k=2*k+m by omega,show m+k=k+m by omega,show k+k=2*k by omega]
  unfold F at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Profile.reflected
