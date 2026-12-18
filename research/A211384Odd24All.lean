import A211384Odd24First

namespace A211384Odd24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}
variable {K L H U V X Y Z B D j : ℕ}

/-- A common interval in which every dilation below m/99 has an adjacent fall. -/
def Falling (m k : ℕ) : Prop :=
  ∃ i, m<k*i ∧ k*i≤edge m ∧ mult k i< mult k (i-1) ∧
    a (i-1)< mult k i*(a i-a (i-1)) ∧ a (i-1)< mult k i*M i

theorem FirstHalf.every (h : FirstHalf m) (hk : 2≤k) (hl : 99*k< m) : Falling m k := by
  let x := (m-1)/k+1
  have hk' : 0<k := by omega
  have hx : 100≤x := Nat.succ_le_succ ((Nat.le_div_iff_mul_le hk').mpr (by omega))
  have h₁ : k*(x-1)< m := by
    unfold x
    rw [Nat.add_sub_cancel]
    have := Nat.mul_div_le (m-1) k
    omega
  have h₂ : m≤k*x := by
    have := Nat.mod_add_div (m-1) k
    have := Nat.mod_lt (m-1) hk'
    unfold x
    rw [Nat.mul_succ]
    omega
  have h₃ : x< m := by have := Nat.mul_le_mul_right (x-1) hk;omega
  have h₄ : k*edge x≤edge m := by
    unfold edge
    have h₅ := Nat.mul_le_mul_left k (show 2*(3*(x-1)/2)≤3*(x-1) by omega)
    rw [mul_left_comm k 2,mul_left_comm k 3] at h₅
    omega
  have h₅ := (increasing.monotone h₄).trans_lt
    (h.slow.trans_le (Nat.mul_le_mul_left 4 (increasing.monotone h₂)))
  rw [mult_eq k (edge x),mult_eq k x,mul_left_comm 4] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left _ (h.prior x hx h₃)).trans_lt h₅)
  have h₇ : ∃ i, x< i ∧ i≤edge x ∧ mult k i< mult k (i-1) := by
    by_contra! hv
    have mono (z : ℕ) (hz : x≤z) (hu : z≤edge x) : mult k x≤ mult k z := by
      induction z, hz using Nat.le_induction with
      | base => exact le_rfl
      | succ z hz ih => exact (ih (by omega)).trans (by simpa using hv (z+1) (by omega) hu)
    exact h₆.not_ge (mono _ (by unfold edge;omega) le_rfl)
  obtain ⟨i,hi,hu,hv⟩ := h₇
  have h₈ := increasing (Nat.mul_lt_mul_of_pos_left (show i-1< i by omega) hk')
  rw [mult_eq k (i-1),mult_eq k i] at h₈
  have h₉ := (Nat.mul_le_mul_right (a (i-1)) hv).trans_lt h₈
  rw [Nat.succ_mul] at h₉
  have h₁₀ : a (i-1)< mult k i*(a i-a (i-1)) := by rw [Nat.mul_sub];omega
  exact ⟨i,h₂.trans_lt (Nat.mul_lt_mul_of_pos_left hi hk'),(Nat.mul_le_mul_left k hu).trans h₄,
    hv,h₁₀,h₁₀.trans_le (Nat.mul_le_mul_left _ (greedy _ (by omega)))⟩

theorem falls (hu : Bad (2*d)) (hp : q.Prime) (hd : 2*d-1=3*q)
    (hr : mult 2 (d-1)< mult 2 d) :
    ∃ m, 1666666< m ∧ m<q ∧ ¬ m.Prime ∧ FirstHalf m ∧
      ∀ k, 2≤k → 99*k< m → Falling m k := by
  have hn : 5000000<2*d := lt_of_not_ge fun h => bounded _ h hu
  have h₀ := bounds hu hp hd hr
  have h₁ := increasing (by unfold edge; omega : edge q<d)
  obtain ⟨m,hm,h⟩ := onset (by omega : 100≤q) (by omega)
  exact ⟨m,h.large,hm.lt_of_ne (by rintro rfl;exact h.composite hp),h.composite,h,
    fun _ => h.every⟩

end A211384Odd24
#print axioms A211384Odd24.FirstHalf.every
#print axioms A211384Odd24.falls
