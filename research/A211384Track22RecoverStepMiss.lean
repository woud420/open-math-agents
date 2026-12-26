import A211384Track22RecoverStepMoment

/-!
# Only a small fraction of inputs can miss every fit
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {N J D : ℕ} {α : Type} {S : Finset α} {K L : α → ℕ}

def unfitted (S : Finset α) (K L : α → ℕ) (J N : ℕ) :=
  (range N).filter fun i => hits S K L J i = 0

theorem step_variance {f : ℕ → ℕ} (hN : 0 < N) (hD : 2 ≤ D) (ht : 0 < t)
    (hf : t*(D*N) ≤ r*(∑ p ∈ range N, f p) + t*N)
    (hs : r*(∑ p ∈ range N, (f p)^2) ≤ t*(D+2)*(∑ p ∈ range N, f p)) :
    (D+2)*#((range N).filter fun p => f p = 0) ≤ 3*N := by
  let v := ∑ p ∈ range N, f p
  have hv : 0 < v := by
    by_contra! he
    have h₁ := Nat.mul_le_mul_right (t*N) hD
    have h₂ : t*(D*N)=D*(t*N) := by ac_rfl
    rw [h₂,show ∑ p ∈ range N, f p = 0 from Nat.eq_zero_of_le_zero he,Nat.mul_zero] at hf
    have := Nat.mul_pos ht hN
    omega
  let T := (range N).filter (fun p => f p ≠ 0)
  have hh : v^2 ≤ #T * ∑ p ∈ range N, (f p)^2 := by
    have hu := sum_mul_sq_le_sq_mul_sq T (fun _ => 1) f
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hu
    have he : ∑ p ∈ T, f p = v := sum_filter_ne_zero _
    rw [he] at hu
    exact hu.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  have h₁ := (Nat.mul_le_mul_left r hh).trans
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hs :
      r*(#T * ∑ p ∈ range N, (f p)^2) ≤ #T * (t*(D+2)*v))
  rw [sq,←Nat.mul_assoc,←Nat.mul_assoc] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ hv
  have h₃ : D*N ≤ (D+2)*#T + N := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [Nat.mul_add,show t*((D+2)*#T)=#T*(t*(D+2)) by ac_rfl]
    exact hf.trans (Nat.add_le_add_right h₂ _)
  have hc := card_filter_add_card_filter_not (s:=range N) (fun p => f p=0)
  rw [card_range] at hc
  have hm := congrArg (fun k => (D+2)*k) hc
  rw [Nat.mul_add,Nat.add_mul _ _ N] at hm
  change (D+2)*#((range N).filter fun p => f p=0) + (D+2)*#T = _ at hm
  omega

theorem StepFamily.misses (h : StepFamily S K L N J D) :
    (D+2)*#(unfitted S K L J N) ≤ 3*N :=
  step_variance h.size h.depth ((Nat.mul_pos (by have := h.depth;omega) h.strip).trans_le
    h.many) h.first h.second

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_variance
#print axioms A211384Rounding.LastFall.StepFamily.misses
