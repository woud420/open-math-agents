import A211384Track22Four

/-!
# A uniform bound on every odd prime power of exponent at least three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem TripleGrowth.four_bound (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n x p k, Prior n → IsPrime p → 4≤k → ¬2∣x → p^k∣x →
      2*x<n → Q 2 x≤b → p^k<t := by
  obtain ⟨u,hu⟩ := hg b
  obtain ⟨v,hv⟩ := hg (b*b)
  let w := 20+u+5*v
  refine ⟨w^3,?_⟩
  intro n x p k h hpr hk ho hd hl hc
  have hh := hpr.large
  have ho' : 3≤p := by
    by_cases he : p=2
    · have ht := Nat.pow_dvd_pow p (by omega : 1≤k)
      rw [Nat.pow_one,he] at ht
      exact False.elim (ho (Nat.dvd_trans ht (he ▸ hd)))
    omega
  let j := 4*(k/4)-1
  have he : j+1=4*(k/4) := by unfold j;omega
  have hm : j+1≤k ∧ k≤j*3 := by omega
  have h₀ := Nat.pow_le_pow_of_le hh hm.2
  rw [Nat.pow_mul] at h₀
  apply Nat.lt_of_not_ge
  intro hz
  have hw : w≤p^j := Nat.le_of_not_lt fun ht =>
    Nat.not_le_of_lt (Nat.pow_lt_pow_left ht (by decide : 3≠0)) (Nat.le_trans hz h₀)
  unfold w at hw
  have hd₁ := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : j≤k)) hd
  have hd₂ := Nat.dvd_trans (Nat.pow_dvd_pow p hm.1) hd
  rw [Nat.pow_succ'] at hd₂
  have hx := Nat.le_of_dvd (by omega : 0<x) hd₂
  have hi := Nat.le_mul_of_pos_left (p^j) (by omega : 0<p)
  have ha := Nat.le_trans (h.odd_divisor (by omega : 1<p^j) ho hd₁ hl) hc
  have hb := Nat.le_trans (h.odd_divisor (by omega : 1<p*p^j) ho hd₂ hl) hc
  obtain ⟨y,hy,hg'⟩ := h.multiple_four hpr ho' he (by omega) (by omega)
    ha hb (hu _ (by omega))
  exact Nat.not_le_of_lt (hv y (by omega)) hg'

theorem TripleGrowth.power_bound (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n x p k, Prior n → IsPrime p → 3≤k → ¬2∣x → p^k∣x →
      2*x<n → Q 2 x≤b → p^k<t := by
  obtain ⟨u,hu⟩ := hg.cube_bound b
  obtain ⟨v,hv⟩ := hg.four_bound b
  refine ⟨u^3+v,?_⟩
  intro n x p k h hpr hk ho hd hl hc
  by_cases he : k=3
  · subst k
    have := Nat.pow_lt_pow_left (hu n x p h hpr ho hd hl hc) (by decide : 3≠0)
    omega
  have := hv n x p k h hpr (by omega) ho hd hl hc
  omega

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.four_bound
#print axioms A211384Rounding.TripleGrowth.power_bound
