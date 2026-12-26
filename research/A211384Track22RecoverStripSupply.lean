import A211384Track22RecoverStripPrice

/-!
# A sufficiently large family with polynomial block size
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {K L : ℕ}

theorem strip_pool_size (hl : 12 ≤ L) :
    (16*L)*(2*2^(2*L)*2^(8*L)+2^(2*L)*2^(8*L)) ≤ 2^(16*L-1) := by
  rw [Nat.mul_assoc 2 _ _,←Nat.pow_add]
  have hh : 16*L ≤ 2^(4+L) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
  refine (Nat.mul_le_mul hh (show 2*2^(2*L+8*L)+2^(2*L+8*L) ≤ 2^(2+(2*L+8*L)) by
    rw [Nat.pow_add 2 2];omega)).trans ?_
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem strip_supply (hl : 12 ≤ L) (hk : scaleReady (50*L)) :
    ∃ P f, ScaleCover P f (50*L) (2^(2*L)) (2^(8*L)) (2^(16*L)) (2^(36*L)) := by
  have h₀ : 0 < 2 := by decide
  have h₁ : 2 ≤ 2^(2*L) := Nat.pow_le_pow_right h₀ (by omega : 1 ≤ 2*L)
  have h₂ : 100 ≤ 2^(8*L) := (by decide : 100 ≤ 2^7).trans
    (Nat.pow_le_pow_right h₀ (by omega))
  have ht := Nat.mul_le_mul (show 2 ≤ 2*2^(2*L) by omega) h₂
  have hh := strip_pool_size hl
  obtain ⟨P,hp,he⟩ := step_pool (by omega : 12 ≤ 2*2^(2*L)*2^(8*L))
    (by omega : 2 ≤ 16*L-1) (n:=2^(2*L)*2^(8*L))
    (by rwa [show 16*L-1+1=16*L by omega])
  rw [show 16*L-1+1=16*L by omega] at hp
  have hw : 4*2^(2*L)*2^(16*L)*2^(16*L) ≤ 2^(36*L) := by
    rw [show 4=2^2 by decide,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right h₀ (by omega)
  have hf : 4*2^(36*L)*2^(8*L) ≤ 2^(50*L) := by
    rw [show 4=2^2 by decide,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right h₀ (by omega)
  exact ⟨P,scale_cover hk h₁ h₂ (Nat.two_pow_pos _) hp he hw hf⟩

theorem strip_budget (hl : 12 ≤ L) (hh : 80001*L ≤ K) (hw : 2^K ≤ w)
    (hc : ScaleCap 3 (2^(K-80000*L)) (2*w)) :
    ScaleBudget (2^(36000*L)) (2*2^(K-37000*L)) w (2^(K-80000*L)) := by
  refine ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,?_,?_,fun p i hp he hi hm =>
    hc p i hp he hi (by omega)⟩
  · intro p hp hd
    have := hp.dvd_of_dvd_pow hd
    exact (Nat.le_of_dvd (by decide : 0 < 2) this).trans (by decide)
  refine le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 18 ≤ 2^5))) (le_trans ?_ hw)
  rw [←Nat.pow_add,←Nat.pow_succ',←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strip_pool_size
#print axioms A211384Rounding.LastFall.strip_supply
#print axioms A211384Rounding.LastFall.strip_budget
