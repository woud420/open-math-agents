import A211384GreedyEven

/-!
# Descent through an arbitrary proper divisor using a block of greedy jumps
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def cost (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => cost i l + M (i+l+1)

theorem cost_bound {i : ℕ} (hi : 2≤ i) (l : ℕ) :
    a (i+l)≤a i+cost i l := by
  induction l with
  | zero => simp [cost]
  | succ l ih =>
    have h := greedy (i+l+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    rw [cost,←Nat.add_assoc i l 1]
    omega

theorem jump_count {n i : ℕ} (hi : 26≤ i) (hmin : ¬Earlier n)
    {l : ℕ} (hl : i+l<n) :
    a i+l+((i+l)/2-i/2)≤a (i+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h₀ := ih (by omega)
    have h₁ : a (i+l)<a (i+l+1) := increasing (by omega)
    rw [←Nat.add_assoc i l 1] at hl ⊢
    by_cases h : 2∣i+l+1
    · have h₂ : a (i+l+1)≠a (i+l)+1 := by
        intro h₂
        exact hmin (earlier_even (by omega) hl h (by simpa using h₂))
      omega
    omega

theorem block_descent {d k : ℕ} (hd : 26≤d) (hk : 2≤k)
    (hc : ¬d.Prime) (hu : Bad (k*d))
    (hs : cost (k*(d-1)) (k-1)+1<2*mult k d)
    (hg : mult k d*M d ≤ a (d-1)+1) :
    Earlier (k*d) := by
  let K := mult k d
  let L := mult k (d-1)
  let Y := a (d-1)
  let G := a d-Y
  have h₀ : k*d=k*(d-1)+k := by rw [←Nat.mul_succ,show (d-1).succ=d by omega]
  have h₁ : 2≤k*(d-1) := hk.trans (Nat.le_mul_of_pos_right k (by omega))
  have h₂ := cost_bound h₁ (k-1)
  rw [show k*(d-1)+(k-1)=k*d-1 by omega] at h₂
  have h₃ := increasing (show k*(d-1)<k*d-1 by omega)
  have h₄ := increasing (show d-1<d by omega)
  have h₅ : a (k*d)=K*Y+K*G := by
    rw [mult_eq,←mul_add,show Y+G=a d from Nat.add_sub_of_le h₄.le]
  have h₆ : a (k*(d-1))=L*Y := mult_eq ..
  have h₇ := hu.2.2.2.2
  have h₈ : K*G≤a (d-1)+1 := (Nat.mul_le_mul_left K (greedy d (by omega))).trans hg
  change K*G≤Y+1 at h₈
  have h₉ : L≤K := by
    by_contra! hn
    have h₁₀ := Nat.mul_le_mul_right Y (show K+1≤L by omega)
    rw [add_mul,one_mul] at h₁₀
    omega
  have h₁₀ := Nat.mul_le_mul_right Y h₉
  have h₁₁ : G=1 := by
    have h₁₂ : 0<G := Nat.sub_pos_of_lt h₄
    by_contra! hn
    have h₁₃ := Nat.mul_le_mul_left K (show 2≤G by omega)
    rw [mul_comm _ 2] at h₁₃
    change cost _ _+1<2*K at hs
    omega
  have h₁₂ : d<k*d := by nlinarith
  unfold G Y at h₁₁
  exact ⟨d,h₁₂,by omega,hc,by omega,by omega,by omega⟩

#print axioms block_descent
#print axioms jump_count
end A211384Greedy
