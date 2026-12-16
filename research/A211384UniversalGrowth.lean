import A211384UniversalDynamic
import A211384UniversalCovered
import A211384EdgeEighty
import A211384EdgeHalfGrowth

/-!
# Effective growth and drops to two

The 150 primes are all below 5m/3. Their jumps finish by 10m/3.
For u=3, 149 remaining jumps after the first prime give a factor
above 292. For an endpoint with Q₂=2, using u=216 instead forces
a factor above 216 over the shorter interval ending at that endpoint.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n i z x d k : ℕ}

private theorem price3 : Price 3 149 2928 10 := by
  have h : ∀ r : Fin 150, 2928*(3+3*r.val-1)^(149-r.val) ≤
      10*(3+3*r.val)^(149-r.val+1) := by decide +kernel
  exact fun r hr => h ⟨r,by omega⟩

private theorem price216 : Price 216 150 433 1 := by
  have h : ∀ r : Fin 151, 433*(216+3*r.val-1)^(150-r.val) ≤
      1*(216+3*r.val)^(150-r.val+1) := by decide +kernel
  exact fun r hr => h ⟨r,by omega⟩

theorem room_floor (hm : 2 ≤ m) (hs : Room 150 m z) : 2928*a m < 10*a z := by
  by_cases h : 560*a m < a z
  · omega
  obtain ⟨ts,hlen,hs⟩ := hs
  have hl := links hm (not_lt.mp h) hs
  cases ts with
  | nil => simp at hlen
  | cons t ts =>
    rw [List.length_cons] at hlen
    rw [Links] at hl
    obtain ⟨hi,hv,_,ht⟩ := hl
    have hx : 3*a t ≤ a (2*t) := by
      rw [mult_eq]
      have := mult_lower (show 0<t by omega) 2
      exact Nat.mul_le_mul_right _ (by omega)
    have h₁ := dynamic_floor (c:=2928) (b:=10) ht (by decide) dvd_rfl hx
      (by rw [show ts.length=149 by omega];exact price3)
    have := increasing hi
    omega

theorem interval (hl : 2500000 ≤ m) (hu : m ≤ 2^128) (hz : 10*m ≤ 3*z+6) :
    2928*a m < 10*a z := by
  obtain ⟨ts,ht,hs⟩ := covered hl hu
  exact room_floor (by omega) ⟨ts,ht,widen hs le_rfl (by omega)⟩

theorem drop (hn : 2 ≤ m) (hs : Room 150 m (2*n)) (hl : n≤2*m)
    (hv : mult 2 n=2) (hp : 0<n) : 216*a m < a n := by
  by_contra! h
  obtain ⟨ts,ht,hs⟩ := hs
  have h₀ : a (2*n)=2*a n := by rw [mult_eq,hv]
  have hz : a (2*n) ≤ 560*a m := by omega
  have h₁ := dynamic (c:=433) (b:=1) (links hn hz hs) (by decide) (by decide)
    (increasing.monotone hl) h (by rw [ht];exact price216)
  have := pos n hp
  omega

set_option maxHeartbeats 100000000 in
theorem initial (hl : 600 ≤ m) (hu : m ≤ 2500000) :
    480*a m < a (2*m-1) :=
  sampleCover_sound (δ:=1) (xs:=[679,759,863,1035,1259,1749,2435,2939,4661,7685,12809,
    22259,35489,67829,113819,210209,376739,727319,1381250,2500000])
    (by decide +kernel) hl hu

theorem drop_bound (hn : 7 ≤ n) (hu : n ≤ 2^129) (hv : mult 2 n=2) :
    216*a ((n+1)/2) < a n := by
  have h := low_double hn hv
  let m := (n+1)/2
  by_cases hl : m<2500000
  · have h₁ := initial (m:=m) (by unfold m;omega) hl.le
    have h₂ := increasing.monotone (show 2*m-1≤n by unfold m;omega)
    change 216*a m<a n
    omega
  obtain ⟨ts,ht,hs⟩ := covered (not_lt.mp hl) (by unfold m;omega)
  exact drop (m:=m) (by omega) ⟨ts,ht,widen hs le_rfl (by unfold m;omega)⟩
    (by unfold m;omega) hv (by omega)

theorem interior (hn : 2 ≤ m) (hs : Room 150 m z)
    (hl : x = a (2*m)) (hz : 2*a z ≤ 3*x) (hx : 0<x) : 369*a m < x := by
  by_contra! h
  obtain ⟨ts,ht,hs⟩ := hs
  have hlk := links hn (by omega : a z≤560*a m) hs
  have h₁ := chain (by decide : 3≤369) (by decide) (by decide) (by rwa [←hl]) (by omega) hlk
  rw [ht] at h₁
  omega

theorem effective (hl : 600 ≤ m) (hu : m ≤ 2^128) (hz : 10*m ≤ 3*z+6) :
    2928*a m < 10*a z := by
  by_cases h : 2500000 ≤ m
  · exact interval h hu hz
  have h₁ := initial hl (by omega)
  have h₂ := increasing.monotone (show 2*m-1≤z by omega)
  omega

theorem edge (hm : 13 ≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (hu : m ≤ 2^128) :
    371 ≤ mult 2 m ∧ 372 ≤ mult 3 m := by
  have hd : 5000000 < 2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  obtain ⟨ts,ht,hs⟩ := covered (by omega : 2500000 ≤ m) hu
  have hz : 2*a (2*(2*m-1)) ≤ 3*a (2*m) := by rw [mult_eq 2 (2*m-1),hw];omega
  have h₀ := interior (m:=m) (by omega) ⟨ts,ht,widen hs le_rfl (by omega)⟩
    rfl hz (pos _ (by omega))
  rw [mult_eq] at h₀
  have h₁ := Nat.lt_of_mul_lt_mul_right h₀
  have h₂ := (half_facts hm ha).2.2.1
  obtain ⟨_,_,_⟩ := triple_between hm ha hw
  omega

end A211384Universal.Budget
#print axioms A211384Universal.Budget.drop_bound
#print axioms A211384Universal.Budget.effective
#print axioms A211384Universal.Budget.edge
#print axioms A211384Universal.Budget.interval
#print axioms A211384Universal.Budget.drop
