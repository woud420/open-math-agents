import A211384Track22OffsetLSevColor

/-!
# Two close prime ratios would force every factor to be one modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem SeventeenTrial.clear (f : SeventeenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠17) (hj : q≠17)
    (ha : SeventeenClose p q) (he : p%3=1) :
    ∀ i, Factor x i → i≠q → i%3=1 := by
  obtain ⟨u,hu,h₁,h₂,h₃,h₄⟩ := f.color hp hq hi hj ha
  rw [Nat.mul_mod,he,Nat.mul_one,Nat.mod_mod] at h₃
  intro i hf hn
  by_cases hx : i=p
  · exact hx ▸ he
  by_cases hy : i=u
  · exact hy ▸ h₃
  exact h₄ i hf hx hn hy

theorem SeventeenTrial.apart (f : SeventeenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hr : Factor x r) (hs : Factor x s)
    (hi : p≠17) (hj : q≠17) (hk : r≠17) (hl : s≠17)
    (ha : SeventeenClose p q) (hb : SeventeenClose r s) (hc : q≤r) : False := by
  have h₀ := f.big p hp hi
  have h₁ := f.big r hr hk
  have ⟨h₂,h₃⟩ := id ha
  have ⟨h₄,h₅⟩ := id hb
  have h₆ : p%3=1 := by
    by_cases hw : w≤r
    · obtain ⟨u,hu,hu₁,hu₂,hu₃,hu₄⟩ := f.spare p r s
      have := Nat.mul_le_mul_right r (f.big u hu hu₁)
      have ht := f.scaled hr hs hk hl hb hu hu₁ hu₃ hu₄ (by omega)
      have hv := f.scaled_two hr hs hk hl hb hu hu₁ hu₃ hu₄ (by omega)
        hp (by omega) (by omega)
        ((hu.coprime hp hu₂).mul_dvd_of_dvd_of_dvd hu.dvd hp.dvd)
      rw [Nat.mul_mod,ht,Nat.mul_one,Nat.mod_mod] at hv
      exact hv
    obtain ⟨u,hu,hu'⟩ := f.large
    have := Nat.le_mul_of_pos_right u (by omega : 0<r)
    have ht := f.scaled hr hs hk hl hb hu (by omega) (by omega) (by omega) (by omega)
    have hv := f.scaled_two hr hs hk hl hb hu (by omega) (by omega) (by omega)
      (by omega) hp (by omega) (by omega)
      ((hu.coprime hp (by omega)).mul_dvd_of_dvd_of_dvd hu.dvd hp.dvd)
    rw [Nat.mul_mod,ht,Nat.mul_one,Nat.mod_mod] at hv
    exact hv
  have h₇ := f.clear hp hq hi hj ha h₆
  obtain ⟨u,hu,h₈,h₉,h₁₀,h₁₁⟩ := f.color hr hs hk hl hb
  have h₁₂ : r%3=1 := by
    by_cases he : r=q
    · rw [he] at h₈
      rw [Nat.mul_mod,h₇ u hu h₈,Nat.one_mul,Nat.mod_mod] at h₁₀
      exact h₁₀
    exact h₇ r hr he
  have h₁₃ := f.clear hr hs hk hl hb h₁₂
  have h₁₄ := fb_thirteen_prod f.pos (by
    intro i hh
    by_cases he : i=q
    · exact h₁₃ i hh (by omega)
    exact h₇ i hh he)
  have := f.residue
  omega

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.clear
#print axioms A211384Rounding.SeventeenTrial.apart
