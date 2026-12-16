import A211384ShortExactCut

/-!
# Exact recovery for arbitrary jump sizes and arbitrary dilation
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace AnyJump

variable {p q m j b k R V : ℕ}

/-- Remove the overlap with the other row, then the factors covered by
a quotient at the smaller index. -/
def residual (p q x k V R j : ℕ) : ℕ :=
  missing (missing (mult p x) (mult q x)) (missing (mult k (p*x)) (V*R) ^ j)

def lowerTerms (p m k V R j : ℕ) : ℕ :=
  (m.primeFactors.erase p).lcm (fun q => residual p q (m/q) k V R j)

theorem lower_pos (hp : p.Prime) (hm : 0 < m) (j : ℕ) : 0<lowerTerms p m k V R j := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
  have hx := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  exact (missing_pos _ (missing_pos _ (hp.pos.trans_le (mult_lower hx p)))).ne'

theorem lower_cut (hp : p.Prime) (hm : 0 < m) (j : ℕ) :
    Cut p k m R V (lowerTerms p m k V R j) := by
  intro q hq hne
  have h₀ : residual p q (m/q) k V R j ∣ lowerTerms p m k V R j :=
    Finset.dvd_lcm (f:=fun q => residual p q (m/q) k V R j) (Finset.mem_erase.mpr ⟨hne,hq⟩)
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hx := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  have hy := hp.pos.trans_le (mult_lower hx p)
  have h₁ := (lift_iff (missing_pos (mult q (m/q)) hy)).mpr h₀
  have h₂ := (lift_iff hy).mpr h₁
  refine ⟨j,?_⟩
  have h₃ := Nat.mul_dvd_mul_right h₂ (a (m/q))
  rw [←mult_eq p] at h₃
  calc
    _ ∣ _ := h₃
    _ = mult q (m/q)*a (m/q)*lowerTerms p m k V R j*missing (mult k (p*(m/q))) (V*R)^j := by
      ring
    _ = _ := by rw [←mult_eq q,Nat.mul_div_cancel' hd]

theorem lower_divides (hp : p.Prime) (hm : 0 < m) (j : ℕ) :
    a m*lowerTerms p m k V R j ∣ M (p*m) := by
  have hp' := hp.two_le
  have ht : m < p*m := by
    have := Nat.mul_le_mul_right m hp'
    omega
  obtain ⟨c,hc⟩ : a m ∣ M (p*m) :=
    Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,ht⟩)
  rw [hc]
  refine Nat.mul_dvd_mul_left _ ?_
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
  have hx := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  have hm' : q*(m/q)=m := Nat.mul_div_cancel' hd
  have hl : m/q < m := by
    have := Nat.mul_le_mul_right (m/q) hq.two_le
    omega
  have hu : a (p*(m/q)) ∣ M (p*m) := Finset.dvd_lcm (f:=a)
    (Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd),
      Nat.mul_lt_mul_of_pos_left hl hp.pos⟩)
  rw [hc,mult_eq p (m/q)] at hu
  have hu' : mult p (m/q) ∣ mult q (m/q)*c := by
    apply Nat.dvd_of_mul_dvd_mul_right (pos _ hx)
    rwa [mul_right_comm,←mult_eq q (m/q),hm']
  have hy := hp.pos.trans_le (mult_lower hx p)
  have hh := (lift_iff hy).mp hu'
  exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hh


theorem recover (hp : p.Prime) (hd : 3 ≤ p*m) (hk : 0 < k)
    (ha : a (p*m)=R*M (p*m)) (hv : mult k (p*m)=V) (j : ℕ) :
    M (p*m)=a m*lowerTerms p m k V R j := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  exact Nat.dvd_antisymm ((lower_cut hp hm j).bound hp hm hd hk (lower_pos hp hm j) ha hv)
    (lower_divides hp hm j)

theorem jump_eq (hp : p.Prime) (hd : 3 ≤ p*m) (hk : 0 < k)
    (ha : a (p*m)=R*M (p*m)) (hv : mult k (p*m)=V) (j : ℕ) :
    mult p m = R*lowerTerms p m k V R j := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  apply Nat.eq_of_mul_eq_mul_right (pos m hm)
  rw [←mult_eq p,ha,recover hp hd hk ha hv j]
  ring

theorem descent (hp : p.Prime) (hd : 7 ≤ p*m) (hk : 0 < k)
    (ha : a (p*m)=R*M (p*m)) (hv : mult k (p*m)=V) (hu : mult 2 (p*m)=2)
    (hl : R*lowerTerms p m k V R j ≤ 2*p^2) : Earlier (2*(p*m)) := by
  by_contra he
  rw [←jump_eq hp (by omega) hk ha hv] at hl
  exact (every_prime hp hd hu he).not_ge hl

/-- The factor here uses only proper divisors and the predecessor. -/
def greedyStep (n : ℕ) := a (n-1)/M n+1

theorem arbitrary_dilation (hp : p.Prime) (hm : 600 ≤ m) (hp' : 20 ≤ p)
    (hk : 2 ≤ k) (hv : mult k (p*m)=V)
    (hl : greedyStep (p*m)*lowerTerms p m k V (greedyStep (p*m)) j ≤ p^2) :
    Earlier (k*(p*m)) := by
  by_contra he
  have hd : 3 ≤ p*m := by
    have := Nat.mul_le_mul_right m hp'
    omega
  have ha : a (p*m)=greedyStep (p*m)*M (p*m) := recurrence _ hd
  have hu : p*m ≤ k*(p*m) := by
    have := Nat.mul_le_mul_right (p*m) hk
    omega
  rw [←jump_eq hp hd (by omega : 0 < k) ha hv] at hl
  exact (square_all hm hp' hu he).not_ge hl

theorem arbitrary_loss (hp : p.Prime) (hd : 3 ≤ p*m) (hk : 0 < k)
    (hv : mult k (p*m)=V) (j : ℕ) :
    lowerTerms p m k V (greedyStep (p*m)) j =
      lowerTerms p m k V (greedyStep (p*m)) 0 := by
  have ha : a (p*m)=greedyStep (p*m)*M (p*m) := recurrence _ hd
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  exact Nat.eq_of_mul_eq_mul_left (pos _ hm)
    ((recover hp hd hk ha hv j).symm.trans (recover hp hd hk ha hv 0))

theorem witness (hp : p.Prime) (hm : 600 ≤ m) (hp' : 20 ≤ p)
    (hk : 2 ≤ k) (hv : mult k (p*m)=V) (he : ¬Earlier (k*(p*m)))
    (hb : 0 < b) (hs : greedyStep (p*m)*b ≤ p^2) (j : ℕ) :
    ∃ q ∈ m.primeFactors, q ≠ p ∧
      ¬ residual p q (m/q) k V (greedyStep (p*m)) j ∣ b := by
  by_contra hx
  have h : lowerTerms p m k V (greedyStep (p*m)) j ∣ b := by
    apply Finset.lcm_dvd
    intro q hq
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    exact Classical.byContradiction fun hd => hx ⟨q,hq,hne,hd⟩
  exact he (arbitrary_dilation (j:=j) hp hm hp' hk hv
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hb h)).trans hs))

end AnyJump

end A211384Short
#print axioms A211384Short.AnyJump.arbitrary_dilation
#print axioms A211384Short.AnyJump.arbitrary_loss
#print axioms A211384Short.AnyJump.witness
#print axioms A211384Short.AnyJump.recover
#print axioms A211384Short.AnyJump.jump_eq
#print axioms A211384Short.AnyJump.descent
