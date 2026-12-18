import A211384GreedyReader
import A211384Edge18Sparse

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 60000000
set_option maxRecDepth 120000
variable {d p q r t k x y z i u v m n : ℕ}

/-- A certified odd seed for powering the no-loss inequality. -/
theorem seed : 9*2302501^29 ≤ mult 2 2302501 := by
  have hm : 9*2302501^29*a 2302501 ≤ a (2*2302501) := by
    rw [←table_eq 2302501 (by decide) (by decide),
      ←readTerm_eq (n:=2*2302501) (by decide) (by decide) (by decide +kernel)]
    decide +kernel
  rw [mult_eq] at hm
  exact Nat.le_of_mul_le_mul_right hm (pos _ (by decide))

/-- Obtain an odd scale k satisfying the lower bound within a fixed factor
of any desired gap. -/
theorem scaled (hb : ¬BinaryLoss (2*d)) (hl : 8≤n) (hu : n≤d) :
    ∃ k, 0<k ∧ ¬2∣k ∧ 8*k≤n ∧ n<18420008*k ∧ 3*k^29 ≤ mult 2 k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : n<18420008
    · exact ⟨1,by decide,by decide,by omega,by omega,by decide +kernel⟩
    obtain ⟨k,hk,ho,h₁,h₂,h₃⟩ := ih (n/2302501) (by omega) (by omega) (by omega)
    refine ⟨2302501*k,by omega,by omega,by omega,by omega,?_⟩
    by_cases he : k=1
    · rw [he,mul_one]
      have := seed
      omega
    have hm := binary_bound (by decide : 1<2302501) (by omega : 1<k) (by decide) ho
      (by omega) hb
    have hv := (Nat.mul_le_mul seed h₃).trans hm
    rw [mul_pow]
    rw [mul_mul_mul_comm,←mul_assoc] at hv
    omega

theorem density (hb : ¬BinaryLoss (2*d)) (hy : 8≤y) (ho : ¬2∣y)
    (hk : 0<k) (ho' : ¬2∣k) (hd : k*y<d) (hs : 3*k^29≤ mult 2 k) :
    2*k^29 ≤ 3*mult 2 (k*y) := by
  by_cases he : k=1
  · rw [he,one_mul,one_pow]
    have := mult_lower (show 0<y by omega) 2
    omega
  have hh := binary_bound (by omega : 1<k) (by omega : 1<y) ho' ho hd hb
  have hu := (Nat.mul_le_mul hs (mult_lower (by omega : 0<y) 2)).trans hh
  omega

theorem spread (hb : ¬BinaryLoss (2*d)) (hx : 8≤z-x) (hz : z≤d) (hl : z≤2*x) :
    2*(z-x)^29 < (3*18420008^29)*(mult 2 z * mult 2 x) := by
  obtain ⟨k,hk,ho,h₁,h₂,h₃⟩ := scaled hb hx (by omega)
  obtain ⟨y,hy,hy',ha,hb'⟩ := odd_between hk (by omega : 8*k≤x) (by omega : x+2*k<z)
  have h₄ := density hb hy hy' hk ho (hb'.trans_le hz) h₃
  have h₅ := bracket ha.le hb' hl
  have h₆ := Nat.pow_lt_pow_left h₂ (by decide : 29≠0)
  rw [mul_pow] at h₆
  calc
    _ < 2*(18420008^29*k^29) := Nat.mul_lt_mul_of_pos_left h₆ (by decide)
    _ = 18420008^29*(2*k^29) := by rw [mul_left_comm]
    _ ≤ 18420008^29*(3*(mult 2 z * mult 2 x)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_left_comm,mul_assoc]

end A211384Odd20
#print axioms A211384Odd20.spread
