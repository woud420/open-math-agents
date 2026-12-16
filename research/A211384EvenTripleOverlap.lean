import A211384EvenTripleRows

/-!
# Divisibility and overlap at an even three-prime index

At n=2pq the terms at 2q and pq both divide M(n). Their least
common multiple already contains a(2p) when p=3. More generally
multiply that lcm by exactly its missing factor from a(2p).
-/
namespace A211384EvenTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong A211384Short
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {p q m k h i b T R j z : ℕ}


variable {r s u v : ℕ}
open A211384Drop

def core (p q : ℕ) := (a (2*q)).lcm (a (p*q))
def outside (p q : ℕ) := missing (a (2*p)) (core p q)
def common (p q : ℕ) := (mult 2 q).gcd (mult p q)

theorem core_pos (hp : 0 < p) (hq : 0 < q) : 0 < core p q :=
  Nat.lcm_pos (pos _ (by omega)) (pos _ (Nat.mul_pos hp hq))

theorem outside_pos (hp : 0 < p) (q : ℕ) : 0 < outside p q :=
  missing_pos _ (pos _ (by omega))

theorem exact (hp : p.Prime) (hq : q.Prime) :
    M (2*(p*q)) = core p q * outside p q := by
  have hp' := hp.two_le
  have hq' := hq.two_le
  have hm := Nat.mul_pos hp.pos hq.pos
  have hl : a (2*p) ∣ M (2*(p*q)) :=
    Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_left _ (dvd_mul_right ..),
        Nat.mul_lt_mul_of_pos_left (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos) (by decide)⟩)
  have hr : a (2*q) ∣ M (2*(p*q)) :=
    Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_left _ (dvd_mul_left ..),
        Nat.mul_lt_mul_of_pos_left (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos) (by decide)⟩)
  have hs : a (p*q) ∣ M (2*(p*q)) :=
    Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩)
  have hc : core p q ∣ core p q * outside p q := dvd_mul_right ..
  apply Nat.dvd_antisymm
  · apply from_cofactors (by omega)
    intro t ht
    obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp ht
    rcases ht.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact (Nat.dvd_lcm_right ..).trans hc
    rw [Nat.mul_div_assoc _ h]
    rcases ht.dvd_mul.mp h with h'|h'
    · rw [(Nat.prime_dvd_prime_iff_eq ht hp).mp h', Nat.mul_div_cancel_left _ hp.pos]
      exact (Nat.dvd_lcm_left ..).trans hc
    rw [(Nat.prime_dvd_prime_iff_eq ht hq).mp h',Nat.mul_div_cancel _ hq.pos]
    exact (lift_iff (pos _ (by omega : 0 < 2*p))).mpr (dvd_refl _)
  obtain ⟨z,hz⟩ : core p q ∣ M (2*(p*q)) := Nat.lcm_dvd hr hs
  rw [hz] at hl ⊢
  exact Nat.mul_dvd_mul_left _ ((lift_iff (pos _ (by omega : 0 < 2*p))).mp hl)

theorem density (hp : p.Prime) (hq : q.Prime) :
    M (2*(p*q)) * common p q =
    outside p q * mult 2 q * mult p q * a q := by
  rw [exact hp hq,core,common,mult_eq 2 q,mult_eq p q,Nat.lcm_mul_right]
  have := Nat.gcd_mul_lcm (mult 2 q) (mult p q)
  linear_combination (a q*outside p q)*this

theorem third_outside (q : ℕ) : outside 3 q=1 := by
  have h₃ : 3 ∣ core 3 q := ((by decide : 3∣a 2).trans
    (term_dvd (dvd_mul_right 2 q))).trans (Nat.dvd_lcm_left ..)
  have h₄ : 4 ∣ core 3 q := ((by decide : 4∣a 3).trans
    (term_dvd (dvd_mul_right 3 q))).trans (Nat.dvd_lcm_right ..)
  have hh : a (2*3) ∣ core 3 q := by rw [show a (2*3)=12 by decide];omega
  have hx := (lift_iff (pos (2*3) (by decide))).mp
    (show a (2*3) ∣ core 3 q*1 by simpa)
  exact Nat.eq_one_of_dvd_one hx

theorem earlier_lcm (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    a (u*r)*a (v*r) ≤ a (u*v*r)*a r*((mult u r).gcd (mult v r)) := by
  have hh : (a (u*r)).lcm (a (v*r)) ∣ a (u*v*r) := by
    rw [mul_assoc]
    exact Nat.lcm_dvd (term_dvd (by rw [mul_left_comm]; exact dvd_mul_left ..))
      (term_dvd (dvd_mul_left ..))
  have h := Nat.le_of_dvd (pos _ (Nat.mul_pos (Nat.mul_pos hu hv) hr)) hh
  rw [←Nat.gcd_mul_lcm,mult_eq u r,mult_eq v r,Nat.gcd_mul_right]
  rw [mult_eq u r,mult_eq v r] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

theorem overlap (hp : p.Prime) (hq : q.Prime) (hr : 0 < r)
    (ha : a (2*(p*q))=R*M (2*(p*q))) (hd : mult 2 (2*(p*q))=2)
    (hu : 0 < u) (hv : 0 < v) (hl : u*v*r < 4*p*q)
    (hu' : i*q ≤ u*r) (hv' : j*q ≤ v*r) :
    mult i q * mult j q * a q * common p q <
      2*R * outside p q * mult 2 q * mult p q * a r * (mult u r).gcd (mult v r) := by
  have hh := (Nat.mul_le_mul (increasing.monotone hu') (increasing.monotone hv')).trans
    (earlier_lcm hr hu hv)
  have hl' := increasing (show u*v*r < 2*(2*(p*q)) by rw [show 2*(2*(p*q))=4*p*q by ring]; exact hl)
  have hg := Nat.gcd_pos_of_pos_left (mult v r) (hu.trans_le (mult_lower hr u))
  have hc : 0 < common p q := Nat.gcd_pos_of_pos_left _
    ((by decide : 0 < 2).trans_le (mult_lower hq.pos _))
  have hs := Nat.mul_lt_mul_of_pos_right (hh.trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hl' (pos _ hr)) hg)) hc
  rw [mult_eq i q,mult_eq j q,mult_eq 2 (2*(p*q)),hd,ha] at hs
  apply Nat.lt_of_mul_lt_mul_right (a:=a q)
  calc
    _ = _ := by ring
    _ < _ := hs
    _ = 2*R*(M (2*(p*q))*common p q)*a r*(mult u r).gcd (mult v r) := by ring
    _ = _ := by rw [density hp hq];ring

end A211384EvenTriple
#print axioms A211384EvenTriple.exact
#print axioms A211384EvenTriple.density
#print axioms A211384EvenTriple.third_outside
#print axioms A211384EvenTriple.earlier_lcm
#print axioms A211384EvenTriple.overlap
