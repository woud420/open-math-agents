import A211384ShortFreeResidue

/-!
# Recovering the anchor through indices divisible by 210
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 1500000
set_option maxRecDepth 48000

variable {t N : ℕ}

private theorem light_block {i j d b : ℕ} (g : Grid t 9) (ha : 131040∣a (t-1))
    (ht : Blocked i j d b) (hc : b∣131040) (hb : mult i t≤b) (hd : d∣i*t-j) : False := by
  obtain ⟨hi,hi',hj,hj',hd₀,hd',_,hb'⟩ := ht
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := Nat.le_mul_of_pos_right i (show 0<t by omega)
  have h₂ := increasing (show i*(t-1) < i*t-j by rw [Nat.mul_sub,mul_one];omega)
  have h₃ := increasing (show i*t-j < i*t by omega)
  have h₄ := OMA.A211384.prime_increment t (by omega) g.2.1
  rw [table_eq _ hd₀ hd'] at hb'
  have h₅ := hb'.trans (term_dvd hd)
  have h₆ := dvd_mul_of_dvd_right (hc.trans ha) (mult i t)
  rw [mult_eq i (t-1),g.2.2 i hi hi'] at h₂
  rw [mult_eq i t,h₄,mul_add,mul_one] at h₃
  have h₇ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub h₅ h₆)
  omega

private theorem basic {x : ℕ} (h : 8640∣3*x ∨ 8640∣6*x)
    (h₃ : 13∣12*x) (h₄ : 7∣18*x) : 131040∣x := by
  have hd : 1440∣x := by clear h₃ h₄;omega
  have he := ((show Nat.Prime 13 by decide).dvd_mul.mp h₃).resolve_left (by decide)
  have hf := ((show Nat.Prime 7 by decide).dvd_mul.mp h₄).resolve_left (by decide)
  have hg := Nat.lcm_dvd hd (Nat.lcm_dvd he hf)
  rw [show Nat.lcm 1440 (Nat.lcm 13 7)=131040 by decide] at hg
  exact hg

theorem free_anchor (g : Grid t 9) (hu : 9*t≤N) (he : ¬Earlier N)
    (ha : mult 9 t<160) : 131040∣a (t-1) := by
  obtain ⟨_,h₄,h₃,h₂⟩ := free_nine g hu he ha
  have hr := free_thirty_six g hu he ha
  obtain ⟨ha₂,ha₃,ha₄,_⟩ := table_floor
  have hl₂ := ha₂.trans (row_floor g hr (by decide) (by decide))
  have hl₃ := ha₃.trans (row_floor g hr (by decide) (by decide))
  have hl₄ := ha₄.trans (row_floor g hr (by decide) (by decide))
  rw [h₃] at hl₃
  rw [h₄] at hl₄
  refine basic ?_ hl₃ hl₄
  rcases h₂ with e|e
  · exact .inl (by rwa [e] at hl₂)
  exact .inr (by rwa [e] at hl₂)

theorem free_grid (g : Grid t 9) (hu : 9*t≤N) (he : ¬Earlier N)
    (ha : mult 9 t<160) : ShortGrid t := by
  obtain ⟨hb,h₄,h₃,h₂⟩ := free_nine g hu he ha
  have hr := free_thirty_six g hu he ha
  have hx := free_anchor g hu he ha
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have hd : mult 2 t≤6 := by omega
  have small {i : ℕ} (hi : i≤9) : mult i t ≤ 120 := by
    rcases hi.eq_or_lt with e|e
    · exact e.symm ▸ hb.le
    exact (g.lt e).le.trans hb.le
  have h5 : t%5=1 := by
    have h₁ : ¬5∣t := fun hh => ((Nat.dvd_prime g.2.1).mp hh).elim (by omega) (by omega)
    have hi : t%5 = 1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 := by omega
    rcases hi with e|e|e|e
    · exact e
    · exact (light_block g hx (show Blocked 6 2 20 126 by unfold Blocked;decide +kernel) (by decide)
        ((small (by decide)).trans (by decide)) (by omega)).elim
    · exact (light_block g hx (show Blocked 2 1 5 7 by unfold Blocked;decide +kernel) (by decide)
        (by omega) (by omega)).elim
    · exact (light_block g hx (show Blocked 4 1 15 56 by unfold Blocked;decide +kernel) (by decide)
        (by omega) (by omega)).elim
  have h7 : t%7=1 := by
    have h₁ : ¬7∣t := fun hh => ((Nat.dvd_prime g.2.1).mp hh).elim (by omega) (by omega)
    have hi : t%7 = 1 ∨ t%7=2 ∨ t%7=3 ∨ t%7=4 ∨ t%7=5 ∨ t%7=6 := by omega
    rcases hi with e|e|e|e|e|e
    · exact e
    · exact (light_block g hx (show Blocked 4 1 21 156 by unfold Blocked;decide +kernel) (by decide)
        ((small (by decide)).trans (by decide)) (by omega)).elim
    · exact (light_block g hx (show Blocked 9 6 21 156 by unfold Blocked;decide +kernel) (by decide)
        ((small (by decide)).trans (by decide)) (by omega)).elim
    · exact (light_block g hx (show Blocked 2 1 7 13 by unfold Blocked;decide +kernel) (by decide)
        (by omega) (by omega)).elim
    · exact (light_block g hx (show Blocked 3 1 14 39 by unfold Blocked;decide +kernel) (by decide)
        (by omega) (by omega)).elim
    · exact (light_block g hx (show Blocked 5 2 21 156 by unfold Blocked;decide +kernel) (by decide)
        ((small (by decide)).trans (by decide)) (by omega)).elim
  have ht : 210 ∣ t-1 := Nat.lcm_dvd (show 6∣t-1 by omega)
    (Nat.lcm_dvd (show 5∣t-1 by omega) (show 7∣t-1 by omega))
  have hy := (show 655200∣a 210 by
    rw [←table_eq 210 (by decide) (by decide)]
    decide +kernel).trans (term_dvd ht)
  exact ⟨g,hr,hy,hd,by omega,by omega,hb.le⟩

end A211384Short
#print axioms A211384Short.free_anchor
#print axioms A211384Short.free_grid
