import A211384Track20ExponentsTwo

/-!
# A composite exponent is necessary for an exact interval after a power of two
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
variable {j e : ℕ}

theorem exact_two (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hs : a (2*d-1)=2^k)
    (ht : A211384Direct22.rise d=mult 2 (d-1)) :
    ¬ k.Prime ∧
    ∃ e j, a p=2^e ∧ j=k%e ∧ j%2=1 ∧ 7≤j ∧ j<e ∧
      126∣k-j ∧ j∣k ∧ 6∣k/j-1 ∧ 2^j∣a (d-1) ∧
      129≤ mult 2 (d-1) ∧ 3*j≤k/e := by
  obtain ⟨e,j,he,ho,he',ha,hj,hj',hl,hv,hm,hg⟩ :=
    exact_exponent hu hp hi Nat.prime_two hs ht
  obtain ⟨f,i,_,_,_,_,_,h₇,_,h₈,h₉,h₁₀⟩ := two_shape hu hp hi hs
  rw [ht,hl] at h₉
  have hij : i=j := Nat.pow_right_injective (by decide : 2≤2)
    (by omega : 2^i=2^j)
  rw [hij] at h₇ h₈ h₁₀
  have h₀ : j<e := hj.trans_lt (Nat.mod_lt k he)
  have h₁ : ¬ k.Prime := fun hx => ((Nat.dvd_prime hx).mp hv).elim (by omega) (by omega)
  let g := j.gcd e
  have h₂ : 0<g := Nat.gcd_pos_of_pos_right _ he
  have h₃ : g%2=1 := by
    have h : ¬2∣g := fun h => by have := h.trans (Nat.gcd_dvd_left j e);omega
    omega
  have h₄ : 3∣2^g+1 := (lift_plus (by decide : 0<2) h₃ (v:=1)
    (by decide : 2*1∣2) (one_dvd _)).1
  have h₅ : 6∣k/j-1 := (Nat.mul_dvd_mul_left 2 h₄).trans hm
  have h₆ : 2^j∣a (d-1) := by
    rw [hl] at h₁₀
    exact (show (2^j).Coprime (2^j+1) by simp).dvd_of_dvd_mul_right h₁₀
  have h₁₁ : 3*g≤2^g+1 := by
    have aux (z : ℕ) (hz : 3≤z) : 3*z≤2^z+1 := by
      induction z,hz using Nat.le_induction with
      | base => decide
      | succ z hz ih => rw [pow_succ];omega
    rcases (show g=1 ∨ 3≤g by omega) with h|h
    · rw [h];decide
    exact aux g h
  have h₁₂ := Nat.mul_le_mul_left (j/g) h₁₁
  rw [mul_left_comm,mul_comm (j/g),Nat.mul_div_cancel' (show g∣j from Nat.gcd_dvd_left j e)] at h₁₂
  have h₁₃ := Nat.div_pos (by omega : e≤k) he
  have := Nat.pow_le_pow_right (by decide : 0<2) h₇
  exact ⟨h₁,e,j,ha,hj,hj',h₇,h₀,h₈,hv,h₅,h₆,by omega,h₁₂.trans (Nat.le_of_dvd h₁₃ hg)⟩

end A211384Track20
#print axioms A211384Track20.exact_two
