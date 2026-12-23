import A211384Track22RecoverTotal

/-!
# Forcing a large jump outside the two-prime family
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem outside_pigeon {S : Finset ℕ} (hw : 1 < w)
    (ht : 8*(∑ x ∈ S, modulus (2*x)) ≤ a (2*w)) (hc : 4 ≤ a w)
    (hi : a w*a w < a (2*w)) :
    ∃ j, w < j ∧ j ≤ 2*w ∧ (∀ x ∈ S, j ≠ 2*x) ∧
      a (2*w) < 2*w*(a j-a (j-1)) := by
  let f (j : ℕ) := a j-a (j-1)
  let T := Icc (w+1) (2*w)
  have hs : (∑ j ∈ T, f j) + a w = a (2*w) := by
    have hh (t : ℕ) : (∑ j ∈ Icc (w+1) (w+t), f j) + a w = a (w+t) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show Icc (w+1) (w+t.succ) = insert (w+t+1) (Icc (w+1) (w+t)) by
          ext j; simp only [mem_insert,mem_Icc];omega,
          sum_insert (by simp),Nat.add_assoc,ih,show w+t.succ=w+t+1 by omega]
        have := term_mono (show w+t ≤ w+t+1 by omega)
        unfold f
        rw [Nat.add_sub_cancel]
        omega
    unfold T
    rw [show 2*w=w+w by omega]
    exact hh w
  let B := S.image (fun x => 2*x)
  have hl : (∑ j ∈ T ∩ B, f j) ≤ ∑ x ∈ S, modulus (2*x) := by
    have hv : Set.InjOn (fun x : ℕ => 2*x) S := by
      intro x hx y hy h
      exact Nat.mul_left_cancel (by decide : 0 < 2) h
    rw [←sum_image (f:=modulus) hv]
    refine (Finset.sum_le_sum (g:=modulus) ?_).trans
      (sum_le_sum_of_subset (inter_subset_right (s₁:=T) (s₂:=B)))
    intro j hj
    have := mem_Icc.mp (mem_inter.mp hj).1
    have := step_le (by omega : 3 ≤ j)
    unfold f
    omega
  by_contra! he
  have hh : 2*w*(∑ j ∈ T \ B, f j) ≤ w*a (2*w) := by
    rw [Finset.mul_sum]
    have h₁ (j) (hj : j ∈ T \ B) : 2*w*f j ≤ a (2*w) := by
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
      have h₃ := mem_Icc.mp h₁
      exact he j h₃.1 h₃.2 (fun x hx he' => h₂ (mem_image.mpr ⟨x,hx,he'.symm⟩))
    have h₂ := sum_le_card_nsmul _ _ _ h₁
    rw [smul_eq_mul] at h₂
    exact h₂.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans
      (show T.card ≤ w by rw [show T=Icc (w+1) (2*w) from rfl,Nat.card_Icc];omega)))
  rw [Nat.mul_comm 2 w,Nat.mul_assoc] at hh
  have hh' := Nat.le_of_mul_le_mul_left hh (by omega)
  rw [Nat.mul_comm w 2] at hh'
  have hc' := Nat.mul_le_mul_right (a w) hc
  have hm := Finset.sum_inter_add_sum_sdiff T B f
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.outside_pigeon
