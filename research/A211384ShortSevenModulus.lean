import A211384ShortSevenThirtySix

/-!
# Every steady prime with a low twelfth quotient is one modulo 16380
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t : ℕ}

theorem seven_grid (g : Grid t 12) (he : ¬Earlier (12*t)) (hb : mult 12 t≤200) :
    ShortGrid t := by
  have hr := seven_36 g he hb
  obtain ⟨h₂,h₄,h₁₂,h₉⟩ := seven_nine g he hb
  have h₃ : mult 3 t = 8 ∨ mult 3 t=12 ∨ mult 3 t=16 := by omega
  have h₆ := g.transfer (by decide : 6∣12)
  rw [h₁₂] at h₆
  have hg := g.short (by decide : 9≤12)
  refine ⟨hg,hr,?_,by omega,by omega,by omega,by omega⟩
  obtain ⟨ha₂,ha₃,ha₄,ha₆⟩ := table_floor
  have hl₂ := ha₂.trans (row_floor hg hr (by decide) (by decide))
  have hl₃ := ha₃.trans (row_floor hg hr (by decide) (by decide))
  have hl₄ := ha₄.trans (row_floor hg hr (by decide) (by decide))
  have hl₆ := ha₆.trans (row_floor hg hr (by decide) (by decide))
  rw [h₂] at hl₂
  rw [h₄] at hl₄
  have h₀ : 1440∣a (t-1) := by clear * - hl₂; omega
  have h₁ : 13∣a (t-1) := by
    apply ((by decide : Nat.Prime 13).dvd_mul.mp hl₃).resolve_left
    clear * - h₃
    omega
  have h₅ : 7∣a (t-1) := by clear * - hl₄; omega
  have h₇ : 25∣a (t-1) := by
    have hc : ¬5∣mult 6 t := fun h => (by decide : ¬5∣144) (h.trans h₆)
    exact (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hc).pow_left 2).dvd_of_dvd_mul_left hl₆
  exact (show 655200=Nat.lcm (Nat.lcm 1440 13) (Nat.lcm 7 25) by decide) ▸
    Nat.lcm_dvd (Nat.lcm_dvd h₀ h₁) (Nat.lcm_dvd h₅ h₇)

theorem seven_modulus (g : Grid t 12) (he : ¬Earlier (12*t)) (hb : mult 12 t≤200) :
    t%16380=1 := by
  have h := seven_grid g he hb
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

end A211384Short
#print axioms A211384Short.seven_grid
#print axioms A211384Short.seven_modulus
