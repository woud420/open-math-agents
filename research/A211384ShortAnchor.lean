import A211384ShortResidueNine

/-!
# Four forced divisibilities on a steady grid before a drop
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m t i : ℕ}

theorem nine_four_bound (g : Grid t 9) (hh : mult 9 t≤120) :
    mult 4 t<40 := by
  have h := raw_double (m:=4*t) (n:=9*t) (by have := g.1;norm_num at *;omega) (by omega)
  rw [mult_eq 4 t,mult_eq 9 t,←mul_assoc] at h
  have := Nat.lt_of_mul_lt_mul_right h
  omega

theorem nine_ranges (g : Grid t 9) (hl : m < 5*t) (hu : 9*t<2*m)
    (hh : mult 2 m=2) (hw : 4*a (m-1)≤3*a m) (ha : a (2*m)≤140*a (m/5))
    (he : ¬Earlier (2*m)) :
    mult 9 t≤120 ∧ mult 3 t≤24 ∧ mult 4 t<40 ∧
    (mult 6 t=48 ∨ 63 < mult 6 t) := by
  have h₀ := (g.short (by decide : 6≤9)).lt (by decide : 5<6)
  have h₁ : mult 9 t≤120 ∧ mult 3 t≤24 ∧ (mult 6 t=48 ∨ 63 < mult 6 t) := by
    rcases nine_split g hl hu hh hw ha with ⟨hb,_,hc,hd⟩|⟨hb,_,hc⟩
    · obtain ⟨h,_,h',_⟩ := low_exact g hl hu hb hc hd he
      omega
    have := high_triple g hu hb hc he
    omega
  exact ⟨h₁.1,h₁.2.1,nine_four_bound g h₁.1,h₁.2.2⟩

theorem row_floor (g : Grid t 9) (hr : t%36=1) (hi : 1 ≤ i) (hu : i≤9) :
    a (i*36) ∣ mult i t * a (t-1) := by
  have h : 36∣t-1 := by omega
  rw [←g.2.2 i hi hu,←mult_eq]
  exact term_dvd (Nat.mul_dvd_mul_left i h)

theorem table_floor : 8640∣a (2*36) ∧ 13∣a (3*36) ∧ 7∣a (4*36) ∧ 25∣a (6*36) := by
  rw [←table_eq (2*36) (by decide) (by decide),←table_eq (3*36) (by decide) (by decide),
    ←table_eq (4*36) (by decide) (by decide),←table_eq (6*36) (by decide) (by decide)]
  decide +kernel

end A211384Short
#print axioms A211384Short.nine_ranges
#print axioms A211384Short.row_floor
#print axioms A211384Short.table_floor
