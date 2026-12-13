import A211384BoxConclusion

/-!
# Translating the four prime boxes to arbitrary nearby endpoints

With k fixed, partition the shift n²−M ∈ [0,2n] into finitely many
bins of length n/(100k). For each bin select the primes with remainders
at n² in a translated rectangle. This yields the four simultaneous
witnesses for all M in [(n-1)²,n²], with no loss in the side lengths.
-/
namespace A211384Shift
open Filter A211384Box

set_option maxHeartbeats 1500000

theorem rectangle {b c l u : ℝ} (hb : 0 < b) (hc : b < c)
    (hl : 0 < l) (hu : l < u) (hsmall : u < b) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ b*n < t ∧ (t:ℝ) ≤ c*n ∧
      l*n < (n^2 % t : ℕ) ∧ ((n^2 % t : ℕ) : ℝ) < u*n := by
  let α := l/b
  let β := (l+u)/2/b
  have ha : 0 < α := div_pos hl hb
  have hab : α < β := (div_lt_div_iff_of_pos_right hb).mpr (by linarith)
  have hb' : β < 1 := (div_lt_one hb).mpr (by linarith)
  have hd : b < min c (u/β) := lt_min hc ((lt_div_iff₀ (ha.trans hab)).mpr (by
    unfold β
    field_simp
    linarith))
  filter_upwards [box A211384Vaughan.prime_cancellation hb hd ha hab hb'] with n h
  obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := h
  have h₅ : min c (u/β) * β ≤ u := (le_div_iff₀ (ha.trans hab)).mp (min_le_right ..)
  have h₆ : b * α = l := by unfold α; field_simp
  rw [h₆] at h₃
  exact ⟨t,ht,h₁,h₂.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)),h₃,
    h₄.trans_le (mul_le_mul_of_nonneg_right h₅ (by positivity))⟩

theorem bin {k B C L U j : ℕ} (hk : 4 ≤ k) (hB : 10 ≤ B) (hC : B < C)
    (hgap : L+1 < U) (hU : U ≤ 100) (hj : j ≤ 200*k) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, t.Prime ∧ B*(k*n) < 10*t ∧ 10*t ≤ C*(k*n) ∧
      (L+j+1)*n ≤ 100*(k*(n^2%t)) ∧ 100*(k*(n^2%t)) ≤ (U+j)*n := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hB' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hm : ((U:ℝ)+j) / (100*k) < (B:ℝ)*k/10 := by
    have h₀ : (4:ℝ) ≤ k := by exact_mod_cast hk
    have h₁ : (10:ℝ) ≤ B := by exact_mod_cast hB
    have h₂ : (U:ℝ)+j ≤ 300*k := by exact_mod_cast (show U+j ≤ 300*k by omega)
    apply lt_of_le_of_lt (b:=3)
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · nlinarith
  have h₀ : (B:ℝ)*k/10 < (C:ℝ)*k/10 := by gcongr
  have h₁ : ((L:ℝ)+j+1) / (100*k) < ((U:ℝ)+j) / (100*k) := by
    have h : (L:ℝ)+1 < U := by exact_mod_cast hgap
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  filter_upwards [rectangle (by positivity) h₀ (by positivity) h₁ hm] with n h
  obtain ⟨t,ht,hl,hr,h₁,h₂⟩ := h
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hl h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hr
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at h₂
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · rw [← mul_assoc,mul_comm 10]; exact_mod_cast hl
  · rw [← mul_assoc,mul_comm 10]; exact_mod_cast hr
  · rw [← mul_assoc 100,mul_comm (100*k)]; exact_mod_cast h₁.le
  · rw [← mul_assoc 100,mul_comm (100*k)]; exact_mod_cast h₂.le

theorem translated {k B C L U : ℕ} (hk : 4 ≤ k) (hB : 10 ≤ B) (hC : B < C)
    (hgap : L+1 < U) (hU : U ≤ 100) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ 2*n →
      ∃ t : ℕ, t.Prime ∧ B*(k*n) < 10*t ∧ 10*t ≤ C*(k*n) ∧
        L*n ≤ 100*(k*(n^2%t-s)) ∧ 100*(k*(n^2%t-s)) ≤ U*n ∧ s ≤ n^2%t := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (200*k+1),
      ∃ t : ℕ, t.Prime ∧ B*(k*n) < 10*t ∧ 10*t ≤ C*(k*n) ∧
      (L+j+1)*n ≤ 100*(k*(n^2%t)) ∧ 100*(k*(n^2%t)) ≤ (U+j)*n := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact bin hk hB hC hgap hU (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  filter_upwards [hh,eventually_gt_atTop 0] with n h hn s hs
  let j := 100*(k*s)/n
  have hj : j ≤ 200*k := by
    apply Nat.le_of_mul_le_mul_right _ hn
    exact (Nat.div_mul_le_self _ _).trans
      ((Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left k hs)).trans (by ring_nf; exact le_rfl))
  obtain ⟨t,ht,hl,hr,h₁,h₂⟩ := h j (Finset.mem_range.mpr (by omega))
  have h₃ : j*n ≤ 100*(k*s) := Nat.div_mul_le_self _ _
  have h₄ : 100*(k*s) < (j+1)*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  rw [add_mul,add_mul,one_mul] at h₁
  rw [add_mul] at h₂
  rw [add_mul,one_mul] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
    (by omega : 100*(k*s) < 100*(k*(n^2%t))))
  refine ⟨t,ht,hl,hr,?_,?_,h₅.le⟩ <;> rw [Nat.mul_sub,Nat.mul_sub] <;> omega

end A211384Shift
