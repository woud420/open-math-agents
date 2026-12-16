import A211384Jump17Greedy
import A211384GrowthTripleSmooth
import A211384GrowthTripleIntervals

/-!
# Comparing proper divisors at the earliest shortened interval
All the comparable indices with a common cofactor greater than one
already lie below 2m−1. This gives bounds without knowing Q₂(m).
-/

namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m : ℕ}

theorem First.reset (hf : First m) (he : ¬Decrease (2*m)) :
    a m=M m ∧ 2^35*a (m-1)<a m := by
  have hm := hf.large
  have h := Nat.mul_le_mul_right (a (m-1)) (high_double he (n:=m-1) (by omega) (by omega))
  rw [←mult_eq,show 2*(m-1)=2*m-2 by omega] at h
  have := hf.short
  have := greedy m (by omega)
  rcases hf.jump.2 with h'|h' <;> omega

theorem First.no_semi (hf : First (p*q)) (he : ¬Decrease (2*(p*q)))
    (hp : p.Prime) (hq : q.Prime) : False := by
  have hm := hf.large
  have hn : p*q<2*(p*q) := by omega
  have hs := hf.jump.1
  by_cases hl : 500≤q
  · have := smooth he hp hq hl hn
    omega
  have hh : 500≤p := by
    by_contra! hh
    have := Nat.mul_le_mul hh.le (show q≤500 by omega)
    omega
  have h := smooth he hq hp hh (by rwa [mul_comm q p])
  rw [mul_comm q p] at h
  omega

def Cap (p q r K : ℕ) : Prop := a (2*(p*q*r)-2)*a r ≤ K*(a (p*r)*a (q*r))

theorem no_other (hf : First (p*q*r)) (he : ¬Decrease (2*(p*q*r)))
    (hp : p.Prime) (hq : q.Prime) (hr : 0<r)
    (h : ∀ t ∈ (p*q*r).primeFactors, t=p ∨ t=q) : Cap p q r 2 := by
  have hh : M (p*q*r) ∣ (a (p*r)).lcm (a (q*r)) := by
    apply A211384Drop.from_cofactors (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr)
    intro t ht
    rcases h t ht with rfl|rfl
    · rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      exact Nat.dvd_lcm_right ..
    rw [mul_right_comm, Nat.mul_div_cancel _ hq.pos]
    exact Nat.dvd_lcm_left ..
  have hc : a r ∣ (a (p*r)).gcd (a (q*r)) :=
    Nat.dvd_gcd (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_left ..))
  have hd := Nat.mul_dvd_mul hc hh
  rw [Nat.gcd_mul_lcm] at hd
  have hu := Nat.le_of_dvd (Nat.mul_pos (pos _ (Nat.mul_pos hp.pos hr))
    (pos _ (Nat.mul_pos hq.pos hr))) hd
  rw [mul_comm (a r),←(hf.reset he).1] at hu
  exact (Nat.mul_le_mul_right _ hf.short.le).trans
    (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hu)

theorem Cap.swap (hc : Cap p q r K) : Cap q p r K := by
  unfold Cap at *
  rwa [mul_comm q p, mul_comm (a (q*r))]

theorem interior (hr : 1<r) (h : x*r<2*(p*q*r)) :
    x*r≤2*(p*q*r)-2 := by
  rw [←mul_assoc] at h ⊢
  have h' := Nat.lt_of_mul_lt_mul_right h
  have := Nat.mul_le_mul_right r h'
  rw [Nat.succ_mul] at this
  omega

theorem interval (he : ¬Decrease (2*(p*q*r))) (hc : Cap p q r K)
    (hp : 0<p) (hr : 1<r) (hl : 0<l) (hx : 0<x) (hy : 0<y)
    (ho : ¬2∣p ∨ ¬2∣l) (ho' : ¬2∣x ∨ ¬2∣y)
    (h₀ : p*l*r<2*(p*q*r)) (h₁ : x*y*l*r<2*(p*q*r)) (h₂ : q≤y*l) :
    a (x*l*r) ≤ K*a (p*l*r) := by
  have hz := hr.trans_le (Nat.le_mul_of_pos_left _ hl)
  have hh := super he hp hl hr ho h₀
  have hh' := super he hx hy hz ho' (by rwa [←mul_assoc])
  have hy₀ := Nat.mul_pos (Nat.mul_pos hy hl) (show 0<r by omega)
  have hy₁ := increasing.monotone (Nat.mul_le_mul_right r h₂)
  rw [←mul_assoc x l,←mul_assoc y l,←mul_assoc (x*y) l] at hh'
  have hh₁ := hh'.trans (Nat.mul_le_mul_right _ (increasing.monotone (interior hr h₁)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (Nat.mul_pos hp (by omega : 0<r)))
    (Nat.mul_pos (pos _ hy₀) (pos _ (by omega : 0<r))))
  calc
    _ = (a (x*l*r)*a (y*l*r))*(a (p*r)*a r) := by ring
    _ ≤ (a (2*(p*q*r)-2)*a (l*r))*(a (p*r)*a r) := Nat.mul_le_mul_right _ hh₁
    _ = (a (2*(p*q*r)-2)*a r)*(a (p*r)*a (l*r)) := by ring
    _ ≤ K*(a (p*r)*a (q*r))*(a (p*l*r)*a r) := Nat.mul_le_mul hc hh
    _ ≤ K*(a (p*r)*a (y*l*r))*(a (p*l*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy₁))
    _ = _ := by ring

theorem single (he : ¬Decrease (2*(p*q*r))) (hc : Cap p q r K)
    (hp : 0<p) (hq : 0<q) (hr : 1<r) (hx : 0<x)
    (ho : ¬2∣x ∨ ¬2∣q) (h₀ : x*q*r<2*(p*q*r)) :
    a (x*r) ≤ K*a (p*r) := by
  have ht := A211384Jump17.interval he hc hp hr (l:=1) (by decide)
    hx hq (.inr (by decide)) ho (by
      rw [mul_one]
      have h := Nat.le_mul_of_pos_right p hq
      have := Nat.mul_le_mul_right r h
      have := Nat.mul_pos hp (show 0<r by omega)
      omega) (by simpa) (by simp)
  simpa using ht

theorem clash (he : ¬Decrease N) (h₁ : a x ≤ 262143*a p) (h₂ : a y ≤ 262143*a q)
    (hp : 12000≤p) (hq : q≤x) (hy : 2*p≤y) (hu : y<N) : False := by
  have h := Nat.mul_le_mul_right (a p) (high_double he hp (by omega))
  rw [←mult_eq] at h
  have := increasing.monotone hq
  have := increasing.monotone hy
  have := pos p (by omega)
  omega

end A211384Jump17
#print axioms A211384Jump17.First.reset
#print axioms A211384Jump17.First.no_semi
#print axioms A211384Jump17.no_other
#print axioms A211384Jump17.interior
#print axioms A211384Jump17.interval
#print axioms A211384Jump17.single
#print axioms A211384Jump17.clash
