import A211384Edge18Ratio
import A211384ShortInterior

/-!
# A simultaneous sample at all nine rows strengthens the fivefold descent test
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem no_thirty (g : Grid t 4) (hr : t%3=2) (h₂ : mult 2 t=6)
    (h₄ : mult 4 t=30) : False := by
  have ht := (show 100≤2^128 by decide).trans g.1
  have h₀ := interior_ratio g (by omega) (by decide : 1≤2) (by decide : 1≤2)
    (by decide) (by omega : 2*(t-1)<2*t-1) (by omega) (k:=5) (by omega)
  have h₁ := (by decide : 4∣a 3).trans (term_dvd (show 3∣2*t-1 by omega))
  have h₃ := (by decide : 3∣a 2).trans (term_dvd (dvd_mul_right 2 (2*t-1)))
  rw [mult_eq 2 (2*t-1),h₀] at h₃
  have h₅ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₆ := increasing (show 2*t-1<2*t by omega)
  rw [mult_eq 2 (t-1),g.2.2 2 (by decide) (by decide),h₂] at h₅
  rw [mult_eq 2 t,h₂,OMA.A211384.prime_increment t (by omega) g.2.1] at h₆
  omega

variable (h : A211384Six18.window 0 15000)
include h

theorem nine_220 (g : Grid t 9) (hr : t%3=2) (hu : 9*t≤N) (he : ¬Earlier N) :
    220≤ mult 9 t := by
  have h₀ := (show 200≤2^128 by decide).trans g.1
  have low (u : ℕ) (hu' : 4*u≤N) (hum : 200≤u) : 28*a u < a (4*u) :=
    four_prior h hum (fun ⟨i,hi,hh⟩ => he ⟨i,hi.trans_le hu',hh⟩)
  have h₁ := low t (by omega) h₀
  rw [mult_eq 4 t] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right h₁
  have h₃ := two_ninth (m:=4*t) (n:=9*t) (by have := g.1;omega) (by omega) hu he
  rw [mult_eq 4 t,mult_eq 9 t,←mul_assoc] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right h₃
  have h₅ := (g.short (by decide : 4≤9)).dvd (by decide)
  rw [show a 4=6 by decide] at h₅
  have h₆ := g.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at h₆
  have h₇ := low (2*t) (by omega) (by omega)
  have h₈ := h₇.trans (increasing (show 4*(2*t)<9*t by omega))
  rw [mult_eq 2 t,mult_eq 9 t,←mul_assoc] at h₈
  have h₉ := Nat.lt_of_mul_lt_mul_right h₈
  have ha := A211384AP.Three.double_gap (by omega) g.2.1 hr
    (g.2.2 2 (by decide) (by decide)) (by omega) he
  have hb := prime_multiple g.2.1 (by omega)
  by_contra! hx
  exact no_thirty (g.short (by decide)) hr (by omega) (by omega)

theorem ten_220 (hm : 600≤ m) (hu : 10*m≤N) (he : ¬Earlier N) :
    220*a m < a (10*m) := by
  by_contra! ha
  have h₂ : 2^128 ≤ m := by
    by_contra! hh
    have := A211384Universal.Budget.effective (m:=m) (z:=10*m) hm hh.le (by omega)
    omega
  obtain ⟨t,hp,hr,hl,ht,hs⟩ := A211384AP.MidAP.sample (m:=m) (n:=10*m) (d:=9) (H:=220)
    (by decide) (by decide) ((by decide : 2^127 ≤ 2^128).trans h₂) (by omega) ha
  have hb := increasing hl
  have hc := increasing ht
  have hd := Nat.mul_le_mul_right (a t)
    (nine_220 h ⟨h₂.trans hl.le,hp,hs⟩ hr (ht.le.trans hu) he)
  rw [←mult_eq] at hd
  omega

theorem fifth_descent (hn : 7≤n) (hv : mult 2 n=2)
    (ha : a n≤110*a (n/5)) : Earlier (2*n) := by
  by_contra he
  have h₀ := low_double hn hv
  have hu : 10*(n/5)≤2*n := by omega
  have h₁ := ten_220 h (by omega) hu he
  have h₂ := increasing.monotone hu
  rw [mult_eq 2 n,hv] at h₂
  omega

end A211384Edge18
#print axioms A211384Edge18.no_thirty
#print axioms A211384Edge18.nine_220
#print axioms A211384Edge18.ten_220
#print axioms A211384Edge18.fifth_descent
