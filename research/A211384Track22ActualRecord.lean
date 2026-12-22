import A211384Track22ActualCompare
import A211384Track22ActualRise

/-!
# Locating the first maximum using the certified values
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem initial_boxes (hk : 20 ≤ k) (hu : k ≤ 34) : mass (edge k) ≤ 8^k := by
  interval_cases k
  · rw [mass,show edge 20=288 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 21=352 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 22=416 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 23=512 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 24=576 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 25=704 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 26=832 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 27=1024 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 28=1152 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 29=1408 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 30=1664 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 31=2048 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 32=2304 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 33=2816 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel
  · rw [mass,show edge 34=3328 by decide,←table_sound _ (by decide) (by decide)]
    decide +kernel

theorem rate_at (h₁ : rank x ≤ 35)
    (hh : a x = 1190027353278187670400) : 8 ^ rank x < mass x := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 8) h₁)
  rw [mass,hh]
  decide +kernel

theorem Summit.accelerate (h : Summit n r) (hx : 257 ≤ x) (hx' : x ≤ n)
    (h₂ : 8 ^ rank x < mass x) : 8 ^ rank r < mass r := by
  apply lt_of_not_ge
  intro he
  have hs := compare_trans (rank_pos h.low) (h.dominates x hx hx')
    (by rw [Nat.pow_one]; exact he : mass r^1 ≤ 8^rank r)
  rw [Nat.pow_one] at hs
  exact h₂.not_ge hs

theorem Summit.rate (h : Summit n r) (hn : 4096 ≤ n) : 8 ^ rank r < mass r :=
  h.accelerate (by decide) hn (rate_at (rank_le (by decide : 4096 ≤ edge 35)) value_12)

theorem Summit.large (h : Summit n r) (hn : 4096 ≤ n) : 35 ≤ rank r ∧ 3328 < r := by
  have hr : 35 ≤ rank r := by
    apply Nat.le_of_not_gt
    intro hs
    exact (h.rate hn).not_ge ((mass_mono (rank_cover r)).trans
      (initial_boxes (rank_start h.low) (by omega)))
  exact ⟨hr,rank_strict (k:=34) hr⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.initial_boxes
#print axioms A211384Rounding.LastFall.Summit.rate
#print axioms A211384Rounding.LastFall.Summit.large
