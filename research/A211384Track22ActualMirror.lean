import A211384Track22ActualTest
import A211384Track22ActualShort
import Mathlib.Data.Nat.Find

/-!
# Small products force a first failure of normalized growth
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure FirstSlow (b c d i j : ℕ) : Prop where
  base : 1 < b
  factor : 0 < c
  shift : 2 ≤ d
  start : d < i
  late : i < j
  rising : Rising b c d i j
  slow : R b j^(j-d) < weight b c j

theorem Rising.bound (h : Rising b c d i r) (hd : d < i)
    (hk : i ≤ k) (hl : k ≤ l) (hr : l < r) :
    weight b c k ≤ R b l ^ (k-d) := by
  have ht := (h.order hd hk hl hr.le).trans
    (Nat.pow_le_pow_left (h l (by omega) hr) (k-d))
  rw [←Nat.pow_mul,Nat.mul_comm (l-d),Nat.pow_mul] at ht
  exact (Nat.pow_le_pow_iff_left (by omega : l-d ≠ 0)).mp ht

theorem first_slow (hb : 1 < b) (hd : 2 ≤ d) (hi : d < i)
    (hx : b^i ≤ x) (hy : x ≤ y)
    (hv : weight b c i ≤ R b i^(i-d)) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ j, FirstSlow b c d i j ∧ j < Nat.log b x + Nat.log b y ∧ b^(j+1) ≤ x*y := by
  obtain ⟨hl,h₁,h₂⟩ := power_window hb hx
  obtain ⟨hr,h₃,h₄⟩ := power_window hb (h₁.trans hy)
  have hz := (Nat.pow_pos (show 0 < b by omega)).trans_le hx
  have hc : 0 < c := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    ((positive (Nat.mul_pos hz (hz.trans_le hy))).trans_le hs))
  obtain ⟨k,hk,hk',ha⟩ := low_power hb (by omega) h₁ h₃ h₄ hs
  have hg : ∃ m, i ≤ m ∧ m ≤ k ∧ R b m^(m-d) < weight b c m := by
    by_contra! hh
    have hu : Rising b c d i (k+1) := fun j hj hu => hh j hj (by omega)
    have hp := hu.bound hi (show i ≤ Nat.log b x+1 by omega) (show Nat.log b x+1 ≤ k by omega) (Nat.lt_succ_self _)
    have hy' := Nat.pow_le_pow_right (R_pos (show 0 < b by omega) k)
      (show Nat.log b x+1-d ≤ Nat.log b x-1 by omega)
    exact ha.not_ge (((Nat.mul_le_mul_left _ (term_mono h₂.le)).trans hp).trans hy')
  let m := Nat.find hg
  obtain ⟨hm,hm',hu⟩ := Nat.find_spec hg
  change i ≤ m at hm
  change m ≤ k at hm'
  change R b m ^ (m-d) < weight b c m at hu
  have he : i ≠ m := by intro e; rw [←e] at hu; exact hu.not_ge hv
  have ht : Rising b c d i m := by
    intro t hti htm
    exact le_of_not_gt fun ht => Nat.find_min hg htm ⟨hti,by omega,ht⟩
  refine ⟨m,⟨hb,hc,hd,hi,by omega,ht,hu⟩,by omega,?_⟩
  have hh := Nat.pow_le_pow_right (show 0 < b by omega)
    (show m+1 ≤ Nat.log b x + Nat.log b y by omega)
  rw [Nat.pow_add b (Nat.log b x)] at hh
  exact hh.trans (Nat.mul_le_mul h₁ h₃)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Rising.bound
#print axioms A211384Rounding.LastFall.first_slow
