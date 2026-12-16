import A211384SuperTriplePairBase

/-!
# The gcd of all prime deletions is the greedy multiplier
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

def row (n p : ℕ) := M n/a (n/p)
def height (n : ℕ) := a n/M n

theorem split (hn : 3≤N) (hp : p.Prime) (hd : p∣N) :
    row N p*a (N/p) = M N ∧ Q p (N/p) = height N * row N p := by
  have ht : a (N/p) ∣ M N := Finset.dvd_lcm (f:=a)
    (Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self (by omega) hp.one_lt⟩)
  have hl : row N p*a (N/p) = M N := Nat.div_mul_cancel ht
  refine ⟨hl,Nat.eq_of_mul_eq_mul_right (apos (Nat.div_pos
    (Nat.le_of_dvd (by omega) hd) hp.pos)) ?_⟩
  have h₁ : M N ∣ a N := by
    rw [show a N=(a (N-1)/M N+1)*M N from recurrence _ hn]
    exact dvd_mul_left ..
  rw [mul_Q,Nat.mul_div_cancel' hd,mul_assoc,hl,height,Nat.div_mul_cancel h₁]

theorem all_divide (hn : 3≤N) (h : ∀ p, Nat.Prime p → p∣N → C∣row N p) :
    C=1 := by
  have hm : 0<M N := by
    have h₀ := apos (show 0<N by omega)
    rw [show a N=(a (N-1)/M N+1)*M N from recurrence _ hn] at h₀
    exact Nat.pos_of_mul_pos_left h₀
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd (by omega : N≠1)
  have hd : C∣M N := (h p hp hdp).trans ((dvd_mul_right ..).trans
    (dvd_of_eq (split hn hp hdp).1))
  have hz := Nat.pos_of_dvd_of_pos hd hm
  have hc : C*M N ∣ M N := by
    conv_rhs => rw [←Nat.mul_div_cancel' hd]
    apply Nat.mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro d hd₁
    obtain ⟨⟨m,hm⟩,hl⟩ := Nat.mem_properDivisors.mp hd₁
    obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (show m≠1 by rintro rfl;omega)
    have hs : N=p*(d*t) := by rw [hm,ht];ring
    have hd' : p∣N := ⟨_,hs⟩
    have hv : a d ∣ a (N/p) := term_dvd (by rw [hs,Nat.mul_div_cancel_left _ hp.pos];exact dvd_mul_right ..)
    apply Nat.dvd_of_mul_dvd_mul_left hz
    rw [Nat.mul_div_cancel' hd]
    exact (Nat.mul_dvd_mul (h p hp hd') hv).trans (dvd_of_eq (split hn hp hd').1)
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_right hm (by rwa [one_mul]))

theorem small_height (hn : 3≤N) (hv : Q 2 N=2) (hw : 2<Q 2 (N-1)) : height N≤2 := by
  have hs := two_m hn hv hw
  rw [←mul_Q,hv] at hs
  by_cases h : M N=0
  · simp [height,h]
  exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0<M N)).mpr (by omega)

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.split
#print axioms SuperGrowth.Triple.PairWindow.all_divide
#print axioms SuperGrowth.Triple.PairWindow.small_height
