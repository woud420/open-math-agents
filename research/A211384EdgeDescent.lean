import A211384EdgePairLarge

/-!
# Consequences at a least bad multiple

The exceptional doubling edge cannot have both m and 2m−1 prime powers.
If 2m−1 is prime then every prime factor through 772 of m belongs to a
fixed list, and m also has a larger prime factor.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
open A211384GreedyTable.Fifth
set_option maxHeartbeats 2000000

theorem least_edge {k d : ℕ} (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hv : mult 2 d=2)
    (hs : rise k d≤2) (hl : 2*a d≤5*a (d-1)) (hn : ¬Earlier (k*d)) :
    ∃ m, d=2*m ∧ 14≤ m ∧ ¬2∣m ∧ ¬3∣m ∧
      (∀ r s i j : ℕ, r.Prime → s.Prime → m=r^i → 2*m-1≠s^j) ∧
      ((d-1).Prime → Large 772 m ∧
        (∀ p : ℕ, p.Prime → p∣m → p≤772 → p∈candidates)) := by
  obtain ⟨_,ha,hM,hw,_⟩ := double_edge hk hd hc hu he hv hs hl hn
  obtain ⟨m,h⟩ := (at_double_drop hk hd hc hu he hn hv (by omega)).1
  subst d
  have hm : 14≤ m := by
    by_contra! h
    rw [show m=13 by omega] at ha
    exact (by decide +kernel : a (2*13)≠2*a (2*13-1)+1) ha
  obtain ⟨h₀,h₁,_⟩ := half_facts (by omega) ha
  refine ⟨m,rfl,hm,h₀,h₁,fun r s i j hr hs hmi hsj =>
    power_pair hm hr hs hmi hsj ha hM,?_⟩
  intro hp
  refine ⟨prime_large hm hp ha hM hw hv,?_⟩
  intro p hr hd' hp'
  exact small_primes ⟨p,Nat.lt_succ_of_le hp'⟩ hr
    (passes_all (by omega) hp ha hw hv hd' (by omega))

theorem smooth_descent {k m : ℕ} (hk : 2≤k) (hm : 13≤ m)
    (hu : Bad (k*(2*m))) (he : 2*m-1∣k*(2*m)-1) (hv : mult 2 (2*m)=2)
    (hs : rise k (2*m)≤2) (hl : 2*a (2*m)≤5*a (2*m-1))
    (hp : (2*m-1).Prime) (hf : Smooth 772 m) : Earlier (k*(2*m)) := by
  by_contra hn
  have hc : ¬(2*m).Prime := fun h =>
    ((Nat.dvd_prime h).mp (dvd_mul_right 2 m)).elim (by omega) (by omega)
  obtain ⟨s,h,_,_,_,_,hp'⟩ := least_edge hk (by omega) hc hu he hv hs hl hn
  rw [show s=m by omega] at hp'
  exact large_iff.mp (hp' hp).1 hf

#print axioms least_edge
#print axioms smooth_descent
end A211384Edge
