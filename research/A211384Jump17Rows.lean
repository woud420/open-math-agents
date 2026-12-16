import A211384Jump17Top
import A211384Jump17Fifth

/-!
# Uniform effective gcd and quotient constraints at every distinct prime pair
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m t : ℕ}

theorem increased (hp : p.Prime) (hq : q.Prime) (ho : p≠q) (hd : 1<d)
    (hm : 2500000<p*q*d) (he : ¬Decrease (2*(p*q*d)))
    (hs : a (2*(p*q*d)-2)<2*a (p*q*d)) :
    262143*common p q d < 2*top p q d ∧
    262143*mult p d < 2*mult p (q*d) := by
  apply scale_bound hp.pos hq.pos (by omega) hs
  rcases ho.lt_or_gt with h|h
  · exact effective hp hq h hd hm he
  rw [mul_comm (a (p*d)),mul_comm p q]
  exact effective hq hp h hd (by rwa [mul_comm q p]) (by rwa [mul_comm q p])

theorem rows (hp : p.Prime) (hq : q.Prime) (ho : p≠q) (hd : 1<d)
    (hv : mult 2 (p*q*d)=2) (he : ¬Decrease (2*(p*q*d))) :
    262143*common p q d < 2*top p q d ∧
    262143*mult p d < 2*mult p (q*d) := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hd
  have hn := low_double (by omega) hv
  have hs := increasing (show 2*(p*q*d)-2<2*(p*q*d) by omega)
  rw [mult_eq 2,hv] at hs
  exact increased hp hq ho hd hn he hs

theorem First.rows (hp : p.Prime) (hq : q.Prime) (ho : p≠q) (hd : 1<d)
    (hf : First (p*q*d)) (he : ¬Decrease (2*(p*q*d))) :
    262143*common p q d < 2*top p q d ∧
    262143*mult p d < 2*mult p (q*d) :=
  increased hp hq ho hd hf.large he hf.short

theorem all_scales (hn : 2500000<n) (h₀ : a (2*n-2)<2*a n)
    (he : ¬Decrease (2*n)) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (ho : p≠q) :
    131072 ≤ (mult p (n/p)).gcd (mult q (n/q)) := by
  obtain ⟨hp',hp₀,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq',hq₀,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨d,rfl⟩ := (Nat.coprime_primes hp' hq').mpr ho |>.mul_dvd_of_dvd_of_dvd hp₀ hq₀
  have hd : 1<d := by
    by_contra! hh
    interval_cases d
    · omega
    rw [mul_one] at hn he h₀
    have hl : p*q<2*(p*q) := by omega
    have hs := Nat.mul_le_mul_right (a (p*q-1))
      (high_double he (n:=p*q-1) (by omega) (by omega))
    rw [←mult_eq,show 2*(p*q-1)=2*(p*q)-2 by omega] at hs
    have ht := pos _ (show 0<p*q-1 by omega)
    by_cases hl' : 500≤q
    · have := smooth he hp' hq' hl' hl
      omega
    have hp'₀ : 500≤p := by
      by_contra! h
      have := Nat.mul_le_mul h.le (show q≤500 by omega)
      omega
    have h := smooth he hq' hp' hp'₀ (by rwa [mul_comm])
    rw [mul_comm q p] at h
    omega
  have h := (increased hp' hq' ho hd hn he h₀).1
  have h₁ := common_pos hp'.pos q (show 0<d by omega)
  unfold top at h
  rw [show p*q*d/p=q*d by rw [mul_assoc, Nat.mul_div_cancel_left _ hp'.pos],
    show p*q*d/q=p*d by rw [mul_right_comm, Nat.mul_div_cancel _ hq'.pos]]
  omega

end A211384Jump17
#print axioms A211384Jump17.increased
#print axioms A211384Jump17.rows
#print axioms A211384Jump17.First.rows
#print axioms A211384Jump17.all_scales
