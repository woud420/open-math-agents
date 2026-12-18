import A211384Odd22Pair

namespace A211384Odd23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}

/-- The modulus at a semiprime is at most the product of its two prime terms. -/
theorem modulus (hp : p.Prime) (hq : q.Prime) : M (p*q)≤a p*a q := by
  exact Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos))
    ((semi_upper hp hq).trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)))

set_option maxHeartbeats 80000000 in
theorem short (hp : p.Prime) (hq : q.Prime) (hp' : 5≤p) (ho : p≤q) (hs : q≤40)
    (hd : 2*d-1=p*q) : M (p*q)+1<a d := by
  have h₀ := hp.eq_two_or_odd
  have h₁ := hq.eq_two_or_odd
  have h₂ : 0<p*q := Nat.mul_pos hp.pos hq.pos
  have h₃ := Nat.mul_le_mul (ho.trans hs) hs
  have h₄ : (p*q+1)/2=d := by omega
  by_cases h : p=q
  · subst p
    have h₅ : M (q*q)≤a q :=
      Nat.le_of_dvd (pos _ hq.pos) ((semi_upper hq hq).trans (Nat.lcm_dvd dvd_rfl dvd_rfl))
    have := Nat.mul_le_mul_right q hp'
    have := increasing (by omega : q<d-1)
    have := increasing (by omega : d-1<d)
    omega
  have hv : ∀ i j : Fin 41, 5≤ i.val → i.val%2=1 → i.val<j.val → j.val%2=1 →
      table5 i.val*table5 j.val+1<table5 ((i.val*j.val+1)/2) := by
    decide +kernel
  have h₅ := hv ⟨p,by omega⟩ ⟨q,by omega⟩ hp' (by change p%2=1;omega)
    (by change p<q;omega) (by change q%2=1;omega)
  change table5 p*table5 q+1<table5 ((p*q+1)/2) at h₅
  rw [h₄,table_eq p (by omega) (by omega),table_eq q (by omega) (by omega),
    table_eq d (by omega) (by omega)] at h₅
  exact (Nat.add_le_add_right (modulus hp hq) _).trans_lt h₅

set_option maxHeartbeats 80000000 in
theorem eight (he : x>499 → SmallDrop n → False) (hx : 26≤x) (hl : 2*x<n) :
    8≤ mult 2 x := by
  by_cases hu : x≤499
  · have h : 7*a x<a (2*x) := sampleCover_sound (δ:=0)
      (xs:=[27,33,38,55,71,109,141,211,323,499]) (by decide +kernel) hx hu
    rw [mult_eq] at h
    exact Nat.lt_of_mul_lt_mul_right h
  exact (show 8≤512 by decide).trans (double_floor (he (by omega)) (by omega) hl)

set_option maxHeartbeats 80000000 in
theorem fourteen (he : x>499 → SmallDrop n → False) (hx : 40≤x) (hl : 2*x<n) :
    14≤ mult 2 x := by
  by_cases hu : x≤499
  · have h : 13*a x<a (2*x) := sampleCover_sound (δ:=0)
      (xs:=[50,55,62,71,99,129,157,217,309,443,499]) (by decide +kernel) hx hu
    rw [mult_eq] at h
    exact Nat.lt_of_mul_lt_mul_right h
  exact (show 14≤512 by decide).trans (double_floor (he (by omega)) (by omega) hl)

end A211384Odd23
#print axioms A211384Odd23.modulus
#print axioms A211384Odd23.short
#print axioms A211384Odd23.eight
#print axioms A211384Odd23.fourteen
