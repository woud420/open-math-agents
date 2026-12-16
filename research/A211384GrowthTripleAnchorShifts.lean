import A211384GrowthTripleAnchorFour

/-!
# A small prime divisor of each of three shifts
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

def Anchored (x H : ℕ) := ∃ d, 1<d ∧ d<x ∧ ¬2∣d ∧ d∣x ∧ mult 2 d≤H

theorem anchor_third (hq : 46≤q) (hr : 1119≤r) (he : ¬Decrease N) (hl : 2*r<N) :
    ∃ t, ¬q∣t ∧ ¬2∣t ∧ r≤3*t ∧ 20*t≤7*r ∧ 408< mult 2 t ∧ Anchored t 3 := by
  let u := 6*((7*r-60)/120)+3
  have h₀ : 386≤u ∧ r≤3*(u-6) ∧ 20*u≤7*r ∧ u%6=3 := by unfold u;omega
  obtain ⟨t,h₁,h₂⟩ : ∃ t, (t=u ∨ t=u-6) ∧ ¬q∣t := by
    by_cases h : q∣u
    · refine ⟨u-6,.inr rfl,fun h' => ?_⟩
      have h₃ : q∣6 := by simpa [show u-(u-6)=6 by omega] using Nat.dvd_sub h h'
      have := Nat.le_of_dvd (by decide) h₃
      omega
    exact ⟨u,.inl rfl,h⟩
  have ht : 380≤t ∧ t%6=3 := by omega
  refine ⟨t,h₂,by omega,by omega,by omega,?_,3,by decide,by omega,by decide,by omega,
    by decide +kernel⟩
  by_cases h : 500≤t
  · have := double_floor (small he) h (show 2*t<N by omega)
    omega
  have hv : ∀ i : Fin 500, 380≤ i.val → i.val%6=3 → 408*table5 i.val<table5 (2*i.val) := by
    decide +kernel
  have hw : 408*a t<a (2*t) := by
    rw [←table_eq t (by omega) (by omega),←table_eq (2*t) (by omega) (by omega)]
    exact hv ⟨t,by omega⟩ ht.1 ht.2
  rw [mult_eq] at hw
  exact Nat.lt_of_mul_lt_mul_right hw

private theorem large_anchors (he : ¬Decrease N) (hl : 2*q<N) (hq : 200000≤q) :
    ∃ s, ¬2∣s ∧ 7*q≤10*s ∧ 2*s+1<2*q ∧ a (2*s+1)≤2*a (2*s) ∧
      Anchored s 3 ∧ Anchored (2*s+1) 51 := by
  obtain ⟨m,hm,ho,h₁,h₂⟩ := anchor_four hq
  have hm' : 500≤ m := by omega
  have h₃ : ¬3∣m := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hm).mp h
    omega
  obtain ⟨p,hp,hj⟩ : ∃ p, (p=97 ∨ p=101) ∧ 3∣p*m-1 := by
    by_cases h : m%3=1
    · exact ⟨97,.inl rfl,by omega⟩
    exact ⟨101,.inr rfl,by omega⟩
  have hp' : p.Prime ∧ a p≤512^2 ∧ mult 2 p≤51 := by
    rcases hp with rfl|rfl <;> decide +kernel
  have hk : 7*q≤5*(p*m-1) ∧ p*m<2*q ∧ (p*m)%4=3 := by
    rcases hp with rfl|rfl <;> omega
  let s := (p*m-1)/2
  have hs : 2*s+1=p*m := by unfold s;omega
  refine ⟨s,by omega,by omega,by omega,?_,
    ⟨3,by decide,by omega,by decide,by omega,by decide +kernel⟩,p,by omega,by omega,by omega,?_,
    hp'.2.2⟩
  · rw [hs,show 2*s=p*m-1 by omega]
    exact semiprime_smooth he hp'.1 hm (by omega) hp'.2.1 hm' (by omega)
  rw [hs];exact dvd_mul_right ..

private def mini (i top : ℕ) : List ℕ → Bool
  | [] => decide (top < i)
  | y::ys =>
    let s := (y-1)/2
    decide (y≤2500000 ∧ y%4=3 ∧ 21<y ∧ y<2*i ∧
      (3∣y ∨ 5∣y ∨ 7∣y) ∧ (3∣s ∨ 5∣s ∨ 7∣s) ∧ table5 y≤2*table5 (y-1)) &&
    mini ((y-1)*5/7+1) top ys

private theorem mini_anchor (hx : 7<x) (hd : 3∣x ∨ 5∣x ∨ 7∣x) (hH : 3≤d) :
    Anchored x d := by
  rcases hd with h|h|h
  · exact ⟨3,by decide,by omega,by decide,h,(show mult 2 3≤3 by decide +kernel).trans hH⟩
  · exact ⟨5,by decide,by omega,by decide,h,(show mult 2 5≤3 by decide +kernel).trans hH⟩
  exact ⟨7,by decide,by omega,by decide,h,(show mult 2 7≤3 by decide +kernel).trans hH⟩

private theorem mini_sound {i top : ℕ} {ys : List ℕ}
    (hc : mini i top ys=true) (hl : i ≤ q) (hu : q ≤ top) :
    ∃ s, ¬2∣s ∧ 7*q≤10*s ∧ 2*s+1<2*q ∧ a (2*s+1)≤2*a (2*s) ∧
      Anchored s 3 ∧ Anchored (2*s+1) 51 := by
  induction ys generalizing i with
  | nil => have := of_decide_eq_true (show decide (top < i)=true from hc);omega
  | cons y ys ih =>
    simp only [mini,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩,hc⟩ := hc
    by_cases h : 7*q≤5*(y-1)
    · let s := (y-1)/2
      have hs : 2*s+1=y := by unfold s;omega
      refine ⟨s,by omega,by omega,by omega,?_,mini_anchor (by omega) h₅ (by decide),?_⟩
      · rw [hs,show 2*s=y-1 by omega,←table_eq y (by omega) (by omega),
          ←table_eq (y-1) (by omega) (by omega)]
        exact h₆
      rw [hs];exact mini_anchor (by omega) h₄ (by decide)
    exact ih hc (by omega)

set_option maxHeartbeats 24000000 in
theorem anchor_half (he : ¬Decrease N) (hl : 2*q<N) (hq : 46≤q) :
    ∃ s, ¬2∣s ∧ 7*q≤10*s ∧ 2*s+1<2*q ∧ a (2*s+1)≤2*a (2*s) ∧
      Anchored s 3 ∧ Anchored (2*s+1) 51 := by
  by_cases hu : q≤200000
  · exact mini_sound
      (ys:=[91,115,155,183,259,355,475,655,931,1315,1863,2635,3731,5307,7575,10795,15415,
        22015,31435,44891,64107,91575,130803,186851,266883,381235]) (by decide +kernel) hq hu
  exact large_anchors he hl (by omega)

end A211384GrowthTriple
#print axioms A211384GrowthTriple.anchor_third
#print axioms A211384GrowthTriple.anchor_half
