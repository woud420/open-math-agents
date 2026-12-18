import A211384Odd21Grid

namespace A211384Odd21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned
theorem prime_at_three (hq : q.Prime) (hq' : 14≤q) (hl : 2*q<n)
    (hm : ¬Earlier n) (hv : mult 2 q=3) :
    mult 2 (q-1)=2 ∨
    (mult 2 (q-1)=3 ∧ (2*q-1).Prime ∧ 3∣q-1) := by
  have h₀ := OMA.A211384.prime_increment q (by omega) hq
  have h₁ := increasing (show 2*(q-1)<2*q-1 by omega)
  have h₂ := increasing (show 2*q-1<2*q by omega)
  rw [mult_eq 2 q,hv,h₀] at h₂
  rw [mult_eq 2 (q-1)] at h₁
  have h₃ := mult_lower (show 0<q-1 by omega) 2
  by_cases h₄ : mult 2 (q-1)=2
  · exact .inl h₄
  have h₅ : mult 2 (q-1)=3 := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (q-1)) (show 4≤ mult 2 (q-1) by omega)
    have hy := increasing.monotone (show 2≤q-1 by omega)
    rw [show a 2=3 by decide] at hy
    omega
  rw [h₅] at h₁
  have ht : (2*q-1).Prime := by
    by_contra h
    by_cases hh : a (2*q-1)=3*a (q-1)+1
    · apply hm
      refine ⟨2*q-1,by omega,by omega,h,by omega,by omega,?_⟩
      rw [show 2*q-1-1=2*(q-1) by omega,mult_eq 2 (q-1),h₅,hh]
    apply hm
    refine ⟨2*q,hl,by omega,?_,by omega,by omega,?_⟩
    · intro hh
      exact ((Nat.dvd_prime hh).mp (dvd_mul_right 2 q)).elim (by omega) (by omega)
    rw [mult_eq 2 q,hv,h₀]
    omega
  have hq₃ : ¬3∣q := by
    intro hh
    exact ((Nat.dvd_prime hq).mp hh).elim (by omega) (by omega)
  have ht₃ : ¬3∣2*q-1 := by
    intro hh
    exact ((Nat.dvd_prime ht).mp hh).elim (by omega) (by omega)
  have h₇ : q%3=0 ∨ q%3=1 ∨ q%3=2 := by omega
  rcases h₇ with h|h|h <;> first | omega | exact .inr ⟨h₅,ht,by omega⟩

theorem third_gain (hp : 102≤p) : a 3*a p<a (3*p) := by
  by_cases h : 600≤p
  · exact small_growth (by decide) (by decide) h
  have h₀ : ∀ i : Fin 600, 102≤ i.val → table5 3*table5 i.val < table5 (3*i.val) := by
    decide +kernel
  have h₁ := h₀ ⟨p,by omega⟩ hp
  change table5 3*table5 p<table5 (3*p) at h₁
  rwa [table_eq 3 (by decide) (by decide),table_eq p (by omega) (by omega),
    table_eq (3*p) (by omega) (by omega)] at h₁

private theorem fourth_gain (hp : 102≤p) : a 4*a p<a (4*p) := by
  exact (Nat.mul_lt_mul_of_pos_right (by decide +kernel : a 4<30)
    (pos _ (by omega : 0<p))).trans_le (A211384Bit19.thirty (by omega))

theorem tight_pairs (hu : Tight n) (hm : ¬Earlier n) (hp : p.Prime) (hq : q.Prime)
    (hd : p*q∣n) :
    Cross q ((p-1)/2) 2 ∨ Cross p ((q-1)/3) 3 ∨
      Cross p ((q-1)/4) 4 ∨
      (mult 2 q=3 ∧ mult 2 (q-1)=2 ∧ 2500000<q-1 ∧ q%12=11 ∧
        15≤ mult 2 ((q-1)/2) ∧ 147≤ mult 2 (2*(q-1))) := by
  have hp' := tight_rough hu hp ((dvd_mul_right ..).trans hd)
  have hq₀ := tight_rough hu hq ((dvd_mul_left ..).trans hd)
  by_cases h₃ : 3∣q-1
  · exact .inr (.inl (tight_cross hu hq (by rwa [mul_comm]) hp.pos (by decide)
      h₃ (third_gain hp')))
  by_cases h₄ : 4∣q-1
  · exact .inr (.inr (.inl (tight_cross hu hq (by rwa [mul_comm]) hp.pos (by decide)
      h₄ (fourth_gain hp'))))
  rcases at_two hu hp hd hq.pos with h|h
  · have hl := (Nat.mul_lt_mul_of_pos_right (show 2<p by omega) hq.pos).trans_le
      (Nat.le_of_dvd (by have := hu.bad.1; omega) hd)
    rcases prime_at_three hq (by omega) hl hm h with hh|hh
    · have hx := low_double (by omega) hh
      have hq₃ : ¬3∣q := by
        intro hf
        exact ((Nat.dvd_prime hq).mp hf).elim (by omega) (by omega)
      have hq₂ := hq.eq_two_or_odd
      have hf := A211384Bit19.after_small (by omega : 600≤q-1) (by omega)
      rw [hh] at hf
      refine .inr (.inr (.inr ⟨h,hh,hx,?_,?_,by omega⟩))
      · have hv : q%12<12 := Nat.mod_lt _ (by decide)
        interval_cases hu : q%12 <;> omega
      apply A211384Bit19.preceding A211384Bit19.four (by omega)
      rwa [show 2*((q-1)/2)=q-1 by omega]
    exact (h₃ hh.2.2).elim
  exact .inl h

end A211384Odd21
#print axioms A211384Odd21.prime_at_three
#print axioms A211384Odd21.tight_pairs
