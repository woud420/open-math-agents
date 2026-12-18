import A211384Dyn19Five

/-!
# At most one prime with a shifted term divisible by six

The restriction is simultaneous across all residue classes.
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 4000000
variable {m t r s x y z w : ℕ}

theorem shift_rise (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1)
    (hl : r<s) (hu : s<2*m) (hp : s.Prime) (hc : 6∣a (2*s-1)) :
    mult 2 (s-1)< mult 2 s := by
  have h₀ := (by decide : 200≤2^128).trans h.large
  have h₁ := (over28 h ht hj hr).2
  have h₂ := increasing.monotone hl.le
  have h₃ := increasing (show 2*s<4*m by omega)
  rw [h.four,mult_eq 2 s] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right (show mult 2 s*a s<8*a s by omega)
  have htm := (mem_Ioc.mp (mem_filter.mp ht).1).1
  have h₅ : s-1 ≤ a (s-1) := increasing.id_le (s-1)
  have h₆ := increasing (show 2*(s-1)<2*s by omega)
  rw [mult_eq 2 (s-1),mult_eq 2 s,OMA.A211384.prime_increment s (by omega) hp,
    mul_add,mul_one] at h₆
  rcases lt_trichotomy (mult 2 (s-1)) (mult 2 s) with hh|hh|hh
  · exact hh
  · have hi := increasing (show 2*(s-1)<2*s-1 by omega)
    have hi' := increasing (show 2*s-1<2*s by omega)
    have hq := prime_multiple hp (by omega)
    have hv : mult 2 s∣a (2*s-1) := dvd_trans (by
      rcases (show mult 2 s=0 ∨ mult 2 s=3 ∨ mult 2 s=6 by omega) with h'|h'|h'
      · rw [h'] at h₆
        omega
      · rw [h'];decide
      · rw [h']) hc
    rw [mult_eq 2 (s-1),hh] at hi
    rw [mult_eq 2 s,OMA.A211384.prime_increment s (by omega) hp,mul_add,mul_one] at hi'
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) (Nat.dvd_sub hv (dvd_mul_right _ _))
    omega
  have h₇ := Nat.mul_le_mul_right (a (s-1)) hh
  rw [Nat.succ_mul] at h₇
  omega

def shifted (m r : ℕ) : Finset ℕ :=
  (Ioo r (2*m)).filter fun s => s.Prime ∧ 6∣a (2*s-1)

theorem one_shift (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1) :
    (shifted m r).card≤1 := by
  rw [Finset.card_le_one]
  have hh (x : ℕ) (hx : x∈shifted m r) :
      r<x ∧ x<2*m ∧ mult 2 (x-1)< mult 2 x := by
    obtain ⟨hi,hp,hc⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
    exact ⟨hl,hu,shift_rise h ht hj hr hl hu hp hc⟩
  intro x hx y hy
  obtain ⟨hl,hu,h₁⟩ := hh x hx
  obtain ⟨hl',hu',h₂⟩ := hh y hy
  rcases lt_trichotomy x y with hv|hv|hv
  · exact (h₂.not_ge (single_rise h ht hj hr (by omega) (by omega)
      (by omega) (by omega) hu'.le h₁)).elim
  · exact hv
  exact (h₁.not_ge (single_rise h ht hj hr (by omega) (by omega)
    (by omega) (by omega) hu.le h₂)).elim

theorem no_shifts (h : Plateau m) (ht : t∈listed m) (hj : Joint t) (hr : 2*r=3*t-1)
    (hh : 15*a m ≤ 14*a t ∨ mult 2 t=15 ∨ mult 3 t=32 ∨ mult 2 r=3) :
    shifted m r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hi,hp,hc⟩ := mem_filter.mp hs
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
  obtain ⟨_,_,_,_,h₁,h₂,h₃,_⟩ := five_six h ht hj hr hl hu hp (shift_rise h ht hj hr hl hu hp hc)
  have he : mult 2 t=15 := by omega
  have hx := (mem_Ioc.mp (mem_filter.mp ht).1).1
  have := increasing (show 2*m<2*t by omega)
  rw [h.twice,mult_eq 2 t,he] at this
  omega

end A211384Dyn19
#print axioms A211384Dyn19.no_shifts
#print axioms A211384Dyn19.shift_rise
#print axioms A211384Dyn19.one_shift
