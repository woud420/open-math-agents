import A211384Track20BlockThree

/-!
# Every shared quotient factor satisfies two exponent tests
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
variable {j e L K : ℕ}

theorem common_test (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e)
    (hl : x∣mult 2 (d-1)) (hk : x∣mult 2 d) :
    0<e ∧ 2∣e ∧ 2*e<k ∧ k%2=1 ∧
    x∣r^(k%e)+1 ∧ x∣series (r^e) (k/e) ∧
    x∣r^((k%e).gcd k)+1 ∧ x.gcd (r^e-1)∣k/e := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ : 3≤p := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show p≤2 by omega) 2
    omega
  have hs' : a (p^2)=r^k := by rwa [←hi]
  obtain ⟨_,ho,f,i,hf,he,h₀,ha',hi',_,_,hw⟩ :=
    before_square hp hp₀ hi hr hs' hu.2.2.2.2
  have hef : e=f := (pow_right_strictMono₀ hr.one_lt).injective (ha.symm.trans ha')
  subst f
  have h₁ : x∣a (2*d) := by rw [mult_eq]; exact dvd_mul_of_dvd_left hk _
  have h₂ : x∣a (2*(d-1)) := by rw [mult_eq]; exact dvd_mul_of_dvd_left hl _
  have h₃ : x∣r^(k%e)+1 := by
    rw [hi'] at hw
    rw [hw] at h₁
    exact (Nat.dvd_add_right h₂).mp h₁
  obtain ⟨B,_,_,_,_,hb⟩ := block_data hu hp hi hr hs ha (j:=k%e) rfl
  have h₄ : x.Coprime (r^(k%e)) := Nat.Coprime.of_dvd_left h₃
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  have h₅ : x∣series (r^e) (k/e) := h₄.dvd_of_dvd_mul_left
    (by rw [←hb];exact dvd_mul_of_dvd_left hl _)
  have h₆ : x∣r^(2*(k%e))-1 := by
    rw [mul_comm,pow_mul,show (r^(k%e))^2-1=(r^(k%e)+1)*(r^(k%e)-1) by
      simpa using Nat.pow_two_sub_pow_two (r^(k%e)) 1]
    exact dvd_mul_of_dvd_left h₃ _
  rw [hu.2.2.2.2,hs] at h₁
  exact ⟨hf,he,h₀,ho,h₃,h₅,minus_plus hr.pos ho h₆ h₁,geometric_mod hr h₅⟩

end A211384Track20
#print axioms A211384Track20.common_test
