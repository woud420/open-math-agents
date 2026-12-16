import A211384ShortFreeAnchor
import A211384ShortDescent

/-!
# Tenfold growth and descent at all small doubling quotients
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n t N : ℕ}

theorem free_modulus (g : Grid t 9) (hu : 9*t≤N) (he : ¬Earlier N)
    (ha : mult 9 t<160) : t%16380=1 := by
  have h := free_grid g hu he ha
  have h₀ := h.2.1
  have h₅ := h.mod5
  have h₇ := h.mod7
  have h₁₃ := h.mod13
  have h₉ : 16380∣t-1 := by
    have hx : 36∣t-1 := by omega
    have hy : 5∣t-1 := by omega
    have hz : 7∣t-1 := by omega
    have hu : 13∣t-1 := by omega
    exact Nat.lcm_dvd (Nat.lcm_dvd hx hy) (Nat.lcm_dvd hz hu)
  omega

theorem ten_free (hm : 600≤ m) (hu : 10*m≤N) (he : ¬Earlier N) :
    160*a m < a (10*m) := by
  by_contra! ha
  have h₂ : 2^128 ≤ m := by
    by_contra! h
    have := A211384Universal.Budget.effective (m:=m) (z:=10*m) hm h.le (by omega)
    omega
  obtain ⟨t,hp,hl,ht,hr,hs⟩ := avoids_sample (m:=m) (n:=10*m) (d:=9) (H:=160)
    (by decide) (by decide) ((by decide : 2^127 ≤ 2^128).trans h₂) (by omega) ha
  have hb := increasing hl
  have hc := increasing ht
  rw [mult_eq 9 t] at hc
  have hd := Nat.lt_of_mul_lt_mul_right (show mult 9 t*a t<160*a t by omega)
  exact hr (free_modulus ⟨h₂.trans hl.le,hp,hs⟩ (ht.le.trans hu) he hd)

theorem full_fifth (hn : 7≤n) (hv : mult 2 n=2) (he : ¬Earlier (2*n)) :
    80*a (n/5)<a n := by
  have h₀ := low_double hn hv
  have hu : 10*(n/5)≤2*n := by omega
  have h₁ := ten_free (by omega) hu he
  have h₂ := increasing.monotone hu
  rw [mult_eq 2 n,hv] at h₂
  omega

theorem full_descent (hn : 7≤n) (hv : mult 2 n=2)
    (ha : a n≤80*a (n/5)) : Earlier (2*n) :=
  Classical.byContradiction fun he => ha.not_gt (full_fifth hn hv he)

end A211384Short
#print axioms A211384Short.free_modulus
#print axioms A211384Short.ten_free
#print axioms A211384Short.full_fifth
#print axioms A211384Short.full_descent
