import A211384GreedyEndpoints

/-!
# Two short endpoint intervals separated by one large jump
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem middle_bound {p b j D X : ℕ}
    (hb : 2*b=p*(p-1)) (ht : 2*(b+j)=p^2-1)
    (hp₀ : 3≤p) (h₀ : a (p*(p-1))=a (p-1)*X)
    (h₁ : a (p^2-1)=a (p-1)*(X+1))
    (hu : mult 2 b=D+1) (hv : mult 2 (b+j)=D) (hD : 3≤D)
    {n : ℕ} (hn : b≤n) (hn' : n≤b+j) :
    (mult 2 n=D+1 ∧ a n≤a b+(a (p-1)/(D+1))) ∨
    (mult 2 n=D ∧ a (b+j)≤a n+(a (p-1)/D)) := by
  have h₂ := increasing.monotone (Nat.mul_le_mul_left 2 hn)
  have h₃ := increasing.monotone (Nat.mul_le_mul_left 2 hn')
  have h₄ : a (2*(b+j))=a (2*b)+a (p-1) := by rw [ht,hb,h₀,h₁];ring
  have h₅ : a (p-1)<a b := by
    apply increasing
    by_contra! h
    have h' : p≤2 := Nat.le_of_mul_le_mul_right (show p*(p-1)≤2*(p-1) by omega) (by omega)
    omega
  have h₆ := increasing.monotone hn
  have h₇ := increasing.monotone hn'
  rw [mult_eq 2 b,hu,mult_eq 2 (b+j),hv] at h₄
  rw [mult_eq 2 b,hu,mult_eq 2 n] at h₂
  rw [mult_eq 2 (b+j),hv,mult_eq 2 n] at h₃
  have hl : D≤mult 2 n := by
    by_contra! h
    have h' := Nat.mul_le_mul (show mult 2 n+1≤D by omega) h₇
    rw [add_mul,one_mul] at h'
    omega
  have hh : mult 2 n≤D+1 := by
    by_contra! h
    have h' := Nat.mul_le_mul (show D+1+1≤mult 2 n by omega) h₆
    rw [add_mul,one_mul] at h'
    omega
  rcases hl.eq_or_lt with h|h
  · right
    rw [←h] at h₂
    refine ⟨h.symm,Nat.sub_le_iff_le_add'.mp ((Nat.le_div_iff_mul_le (by omega : 0<D)).mpr ?_)⟩
    rw [mul_comm,Nat.mul_sub];omega
  left
  rw [show mult 2 n=D+1 by omega] at h₃
  refine ⟨by omega,Nat.sub_le_iff_le_add'.mp ((Nat.le_div_iff_mul_le (by omega : 0<D+1)).mpr ?_)⟩
  rw [mul_comm,Nat.mul_sub];omega

#print axioms middle_bound
end A211384Greedy
