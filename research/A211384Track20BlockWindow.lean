import A211384Track20BlockSuccessor

/-!
# A lower bound on the exponent quotient from the earlier modulus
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
variable {e : ℕ}

theorem power_window (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e) :
    a p≤(a (p+1)-a p)^(k/e+1) ∧ a p≤M (p+1)^(k/e+1) := by
  obtain ⟨hd,ht,_,hev,hod⟩ := block_successor hu hp hi hr hs ha
  let D := a (p+1)-a p
  let t := k/e
  have h₀ : a p+D=a (p+1) := by
    unfold D
    have := increasing (show p<p+1 by omega)
    omega
  have h₁ : 1<D^t := one_lt_pow₀ (by omega : 1<D) (by omega : t≠0)
  have h₂ : a p≤D^(t+1) := by
    rcases Nat.even_or_odd t with h|h
    · have h₃ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<D)
        (by omega : 0<D^t-1)) (hev h)
      rw [Nat.mul_sub,mul_one,←pow_succ'] at h₃
      omega
    have h₃ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<D) (Nat.succ_pos _)) (hod h)
    change a (p+1)≤D*(D^t+1) at h₃
    rw [mul_add,mul_one,←pow_succ'] at h₃
    omega
  have hp₀ := hp.two_le
  have h₃ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel] at h₃
  exact ⟨h₂,h₂.trans (Nat.pow_le_pow_left h₃ _)⟩

end A211384Track20
#print axioms A211384Track20.power_window
