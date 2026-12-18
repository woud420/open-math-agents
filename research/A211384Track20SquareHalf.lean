import A211384Track20BlockMod

/-!
# Divisibility of the exponent quotient at a prime-square predecessor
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
variable {j e L : ℕ}

theorem flat_test (hp : p.Prime) (hp₀ : 3≤p) (hx : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (p^2)=r^k) (hu : Bad (2*d))
    (hl : mult 2 (d-1)*(a d-a (d-1))≤a d) (hd : 10≤d) :
    ∃ e j, 2∣e ∧ 0<e ∧ 2*e<k ∧ a p=r^e ∧ j=k%e ∧ j%2=1 ∧
    mult 2 (d-1)=mult 2 d ∧ mult 2 d*(a d-a (d-1))=r^j+1 ∧
    mult 2 d∣∑ b ∈ range (k/e), (r^e)^b ∧
    r+1∣(a d-a (d-1))*(k/e) ∧
    ∀ v, 2*v∣e → v∣j → r^v+1∣(a d-a (d-1))*(k/e) := by
  obtain ⟨_,hk,e,j,he,he',he₀,ha,hj,hj',_,hf⟩ :=
    before_square hp hp₀ hx hr hs hu.2.2.2.2
  have h₀ := half_control hd hr (show a (2*d-1)=r^k by rw [hx,hs])
  obtain ⟨h₁,h₂⟩ := A211384Direct22.exact_rise (by omega) hu h₀ hl
  have h₃ : mult 2 (d-1)*(a d-a (d-1))=r^j+1 := by
    rw [←h₂,A211384Direct22.rise,←hu.2.2.2.2,hf,Nat.add_sub_cancel_left]
  have h₄ := block_divisor hp hp₀ hx hr hs he he' ha hk
    (by rw [←hj,←h₃];exact dvd_mul_right ..)
  have h₅ := quotient_test hr hj' h₄ h₃
  refine ⟨e,j,he',he,he₀,ha,hj,hj',h₁,h₁ ▸ h₃,h₁ ▸ h₄,?_,h₅⟩
  simpa using h₅ 1 (by simpa using he') (one_dvd _)

theorem odd_exponent_dvd (hr : r.Prime) (hj : j%2=1) (hk : k%2=1)
    (hv : r^j+1∣r^k+1) : j∣k := by
  have h₀ := minus_plus (i:=j) hr.pos hk
    (show r^j+1∣r^(2*j)-1 by
      rw [mul_comm,pow_mul,show (r^j)^2-1=(r^j+1)*(r^j-1) by
        simpa using Nat.pow_two_sub_pow_two (r^j) 1]
      exact dvd_mul_right ..) hv
  have h₁ := Nat.le_of_dvd (Nat.succ_pos _) h₀
  have h₂ := (Nat.pow_le_pow_iff_right hr.one_lt).mp (Nat.le_of_succ_le_succ h₁)
  have h₃ := Nat.gcd_dvd_right j k
  rwa [le_antisymm (Nat.gcd_le_left _ (by omega : 0<j)) h₂] at h₃

end A211384Track20
#print axioms A211384Track20.flat_test
#print axioms A211384Track20.odd_exponent_dvd
