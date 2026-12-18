import A211384Odd21Large
import A211384ProngClimb

namespace A211384Odd21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Tri
set_option maxHeartbeats 80000000 in
theorem floor8 (he : ¬Decrease n) (hx : 26≤x) (hl : 2*x<n) : 8≤ mult 2 x := by
  by_cases hu : x≤499
  · have h : 7*a x<a (2*x) := sampleCover_sound (δ:=0)
      (xs:=[27,33,38,55,71,109,141,211,323,499]) (by decide +kernel) hx hu
    rw [mult_eq] at h
    exact Nat.lt_of_mul_lt_mul_right h
  exact (show 8≤512 by decide).trans (double_floor (small he) (by omega) hl)

set_option maxHeartbeats 80000000 in
private theorem tiny_ratios (hx : 3≤x) (ho : ¬2∣x) (hu : x≤625) :
    2*a x≤3*a (x-1) := by
  have h : ∀ i : Fin 626, 3≤ i.val → ¬2∣i.val → 2*table5 i.val≤3*table5 (i.val-1) := by
    decide +kernel
  have h₀ := h ⟨x,by omega⟩ hx ho
  change 2*table5 x≤3*table5 (x-1) at h₀
  rwa [table_eq x (by omega) (by omega),table_eq (x-1) (by omega) (by omega)] at h₀

theorem weight_three (he : ¬Decrease n) (hp : p.Prime) (hq : q.Prime)
    (hp' : 26≤p) (hq' : 3≤q) (hl : p*q≤n) : 3≤weight (p*q) := by
  have h₀ := weight_gain he hp hq (by omega) hq' hl
  have h₁ := Nat.le_mul_of_pos_right (mult 2 p)
    (Nat.gcd_pos_of_pos_left (a q) (pos _ hp.pos))
  have h₂ := Nat.mul_lt_mul_of_pos_right (show 2<q by omega) hp.pos
  rw [mul_comm q p] at h₂
  have h₃ := floor8 he hp' (h₂.trans_le hl)
  omega

theorem ratio_from_weight (hx : 3≤x) (hw : 3≤weight x) : 2*a x≤3*a (x-1) := by
  have h₀ := greedy x hx
  have h₁ := Nat.mul_le_mul_left (M x) hw
  rw [weight_eq hx] at h₁
  omega

theorem semi_ratio (he : ¬Decrease n) (hp : p.Prime) (hq : q.Prime)
    (hp' : 3≤p) (hq' : 3≤q) (hl : p*q≤n) : 2*a (p*q)≤3*a (p*q-1) := by
  have hv : 3≤p*q := hp'.trans (Nat.le_mul_of_pos_right _ hq.pos)
  by_cases h : 26≤p
  · exact ratio_from_weight hv (weight_three he hp hq h hq' hl)
  by_cases h' : 26≤q
  · apply ratio_from_weight hv
    rw [mul_comm p q]
    exact weight_three he hq hp h' hp' (by rwa [mul_comm])
  have ho : ¬2∣p*q := by
    have hp₀ := hp.eq_two_or_odd
    have hq₀ := hq.eq_two_or_odd
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h|h <;> omega
  exact tiny_ratios hv ho (Nat.mul_le_mul (by omega : p≤25) (by omega : q≤25))

theorem endpoint (he : ¬Decrease n) (hx : 0<x) (ho : ¬2∣x)
    (hy : 3≤y) (ho' : ¬2∣y) (hl : x*y≤n) (hw : 2*a y≤3*a (y-1)) :
    2*a (2*x)*a y < 9*a (x*y) := by
  have h₀ : x*(y-1)<x*y := Nat.mul_lt_mul_of_pos_left (by omega) hx
  have h₁ := even_row he hx ho (d:=y-1) (by omega) (by omega) (h₀.trans_le hl)
  rw [←mul_assoc,←mult_eq] at h₁
  have h₂ := increasing h₀
  have h₃ := Nat.mul_le_mul_left (a (2*x)) hw
  rw [mul_left_comm,mul_left_comm _ 3,←mul_assoc 2] at h₃
  omega

theorem endpoint_cases (he : ¬Decrease n) (hx : 0<x) (ho : ¬2∣x)
    (hy : 3≤y) (ho' : ¬2∣y) (hl : x*y≤n) (h :
        3≤weight y ∨ (∃ p k : ℕ, p.Prime ∧ y=p^k) ∨
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y=p*q)) :
    2*a (2*x)*a y < 9*a (x*y) := by
  apply endpoint he hx ho hy ho' hl
  rcases h with hw|⟨p,k,hp,h⟩|⟨p,q,hp,hq,h⟩
  · exact ratio_from_weight hy hw
  · by_cases h₀ : 8≤y
    · exact le_of_not_gt fun h₁ => A211384Prong.no_power h₀ h₁ p k hp h
    exact tiny_ratios hy ho' (by omega)
  subst y
  have hp₀ : p≠2 := by rintro rfl;exact ho' (dvd_mul_right ..)
  have hq₀ : q≠2 := by rintro rfl;exact ho' (dvd_mul_left ..)
  exact semi_ratio he hp hq (by have := hp.two_le; omega) (by have := hq.two_le; omega)
    ((Nat.le_mul_of_pos_left _ hx).trans hl)

end A211384Odd21
#print axioms A211384Odd21.semi_ratio
#print axioms A211384Odd21.endpoint_cases
