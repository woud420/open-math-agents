import A211384Track22OrbitDirectBudget

/-!
# A full-term test at every consecutive pair, without an assumption at the prime predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_step (hd : d ∣ n) (hi : j+1 ∣ n-1)
    (hn : 1 < n) (hj : 2 ≤ j) (hs : a n=a (n-1)+1)
    (hk : 0 < k) (hc : c ≤ k) (he : a d=k*a j+c)
    (hm : Nat.gcd (a (j+1)) k*modulus (j+1) ≤ a (j+1)) :
    a (j+1) ∣ (k-c)*Q (n/d) d+1 ↔ a (j+1)=a j+1 := by
  rw [orbit_direct_full hd hi hn (by omega) hs hk hc he]
  have hg := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at hg
  constructor
  · intro hv
    exact orbit_direct_budget (increases j) hv hg hm
  intro hv
  rw [hv,Nat.add_sub_cancel_left,Nat.sub_self]
  exact Nat.dvd_zero _

theorem orbit_direct_obstruction (hd : d ∣ n) (hi : j+1 ∣ n-1)
    (hn : 1 < n) (hj : 2 ≤ j) (hs : a n=a (n-1)+1)
    (hk : 0 < k) (hc : c ≤ k) (he : a d=k*a j+c)
    (ht : a (j+1) ∣ (k-c)*Q (n/d) d+1) (hb : a (j+1)≠a j+1) :
    a (j+1) ≤ Nat.gcd (a (j+1)) k*(modulus (j+1)-1) ∧
    Nat.gcd (a (j+1)) (a j) ∣ k := by
  have hg := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at hg
  exact orbit_direct_fail (increases j)
    ((orbit_direct_full hd hi hn (by omega) hs hk hc he).mp ht) hg hb

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_step
#print axioms A211384Rounding.orbit_direct_obstruction
