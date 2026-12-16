import A211384SuperTriplePlateauLayer

/-!
# Growth for all exponents strictly above one, from the prime-power pullback
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {D L T : ℕ}

theorem layers (hp : Pullback) (hk : 2 ≤ k) (hi : i ≤ k) :
    ∀ᶠ m : ℕ in atTop,
      a (m^(level k i))^(expense k i+1) < a (m^(top k))^(expense k i) := by
  induction i with
  | zero => exact foundation hk
  | succ i ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hp k hk)
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (prime_cell (by decide : 0 < 1))
    filter_upwards [ih (by omega),eventually_ge_atTop N,eventually_ge_atTop J,
      eventually_ge_atTop (2^(k-1)),eventually_ge_atTop (2^(k+k.totient+3)),
      eventually_ge_atTop 1] with m hprev hn hj hm₁ hm₂ hm
    have hw := Nat.le_self_pow (by omega : 2*k+(i+1) ≠ 0) m
    obtain ⟨t,ht,hl,hu⟩ := hJ _ (hj.trans hw)
    rw [one_mul] at hl
    have hb := previous hk hm₁ hm hu
    have hc := ceiling hi hm₂ hm hu
    have hd : m^(level k (i+1)) ≤ t^k := by
      unfold level
      rw [pow_mul]
      exact Nat.pow_le_pow_left hl.le _
    rw [expense]
    apply combine (k := k+2) _ hprev (apos (pow_pos hm _))
    exact (Nat.pow_le_pow_left (increasing.monotone hd) _).trans
      ((hN t ((hn.trans hw).trans hl.le) ht).trans (Nat.mul_le_mul
        (increasing.monotone hb) (Nat.pow_le_pow_left (increasing.monotone hc) _)))

theorem interpolate (h₁ : 0 < L) (h₂ : T*D < L*(D+1))
    (h : ∀ᶠ m : ℕ in atTop, a (m^L)^(E+1) < a (m^T)^E) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, x^(D+1) ≤ y^D → a x^(E+1) < a y^E := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hhpow : 0 < (2:ℕ)^(T*D) := by positivity
  let W := N + 2^(T*D) + 1
  filter_upwards [eventually_ge_atTop (a (W^L)^(E+1)+1)] with y hy
  intro x hx
  by_cases hw : x ≤ W^L
  · have hs := hN W (by unfold W; exact Nat.le_succ_of_le (Nat.le_add_right _ _))
    have hh : 0 < E := by
      by_contra! he
      have he' : E = 0 := by omega
      rw [he', pow_zero] at hs
      have hw' : 0 < W := by unfold W; exact Nat.succ_pos _
      have := pow_pos (apos (pow_pos hw' L)) (0+1)
      omega
    exact ((Nat.pow_le_pow_left (increasing.monotone hw) (E+1)).trans_lt hy).trans_le
      ((increasing.id_le y).trans (Nat.le_self_pow hh.ne' _))
  have hex : ∃ m : ℕ, x ≤ m^L := ⟨x,Nat.le_self_pow h₁.ne' _⟩
  let m := Nat.find hex
  have hl : x ≤ m^L := Nat.find_spec hex
  have hm : W < m := lt_of_not_ge fun hmw => hw (hl.trans (Nat.pow_le_pow_left hmw _))
  have hn : N ≤ m := (Nat.le_succ_of_le (Nat.le_add_right N _)).trans hm.le
  have ht : 2^(T*D) ≤ m-1 := by unfold W at hm; omega
  have hm' : 0 < m-1 := hhpow.trans_le ht
  have hs : (m-1)^L < x := lt_of_not_ge (Nat.find_min hex (by change m-1<m; omega))
  have hmd : m^T ≤ y := by
    by_cases hd : D = 0
    · rw [hd,pow_zero] at hx
      simp only [zero_add,pow_one] at hx
      have := pow_pos hm' L
      omega
    apply le_of_not_gt
    intro hy'
    apply (Nat.pow_lt_pow_left hy' hd).not_ge
    refine le_trans ?_ hx
    calc
      _ = m^(T*D) := by rw [pow_mul]
      _ ≤ (2*(m-1))^(T*D) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m-1)^(T*D+1) := by
        rw [mul_pow,pow_succ']
        exact Nat.mul_le_mul_right _ ht
      _ ≤ (m-1)^(L*(D+1)) := Nat.pow_le_pow_right hm' h₂
      _ ≤ x^(D+1) := by rw [pow_mul]; exact Nat.pow_le_pow_left hs.le _
  exact ((Nat.pow_le_pow_left (increasing.monotone hl) _).trans_lt (hN _ hn)).trans_le
    (Nat.pow_le_pow_left (increasing.monotone hmd) _)

theorem scales (hp : Pullback) (hd : DenseIndices) (D : ℕ) :
    ∃ E : ℕ, 0 < E ∧
      ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, x^(D+1) ≤ y^D → a x^(E+1) < a y^E := by
  obtain ⟨k,hk,ht⟩ := hd (5*D)
  refine ⟨expense k k,expense_pos k k,?_⟩
  exact interpolate (by unfold level; positivity) (room hk ht) (layers hp hk (le_refl k))

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.layers
#print axioms SuperGrowth.Triple.Plateau.scales
