import A211384Track22RecoverDownRow

/-!
# Eight distinct falls outside all prime powers or one jump on at least three primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

noncomputable def otherFalls (p u v : ℕ) : Finset ℕ := by
  classical
  exact (downSet p u v).filter fun i => ¬ PurePower i

theorem otherFalls_iff : i ∈ otherFalls p u v ↔ i ∈ downSet p u v ∧ ¬ PurePower i := by
  classical
  rw [otherFalls,mem_filter]

theorem FirstTie.down_other (h : FirstTie n z x y)
    (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n) (ht : v ≤ 3*u) (hl : u ≤ v)
    (hh : ∀ i ∈ otherFalls p u v, Q p (i-1) ≤ 2*Q p i) :
    3*Q p u ≤ 4*2^(otherFalls p u v).card*Q p v := by
  classical
  let S := (Ioc u v).filter PurePower
  have hg : downSet p u v \ S = otherFalls p u v := by
    ext i
    simp only [mem_sdiff,otherFalls_iff,downSet_mem,S,mem_filter,mem_Ioc]
    tauto
  have hw := h.down_total (S:=S) hp hu hv ht hl (fun _ hi => (mem_filter.mp hi).2)
  have hs := down_cost (S:=S) hl (p:=p) (by rw [hg];exact hh)
  rw [downLevel,downScale,hg] at hs
  rw [Nat.mul_assoc]
  omega

theorem FirstTie.tri_other (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838 ≤ z) (hu : 4*z ≤ 3*q) :
    8 ≤ (otherFalls 2 z q).card ∨
    ∃ i ∈ otherFalls 2 z q, 2*Q 2 i < Q 2 (i-1) ∧ 2*a (i-1) < a i ∧
      a i = modulus i ∧ 3 ≤ i.primeFactors.card := by
  have hn := h.binary.1
  have hc := h.box.2
  have hh := (h.tri_paid hp hz hu).1.trans_le h.binary.2
  by_cases h₁ : 8 ≤ (otherFalls 2 z q).card
  · exact .inl h₁
  right
  by_contra! he
  have hb (i) (hi : i ∈ otherFalls 2 z q) : Q 2 (i-1) ≤ 2*Q 2 i := by
    obtain ⟨hl,ht,_⟩ := downSet_mem.mp (otherFalls_iff.mp hi).1
    by_contra! hx
    have hg : 2*a (i-1) < a i := by
      by_contra! h'
      have hv := down_prev (p:=2) (by omega : 2 ≤ i)
        (by simpa only [Nat.one_mul] using h' : 1*a i ≤ 2*a (i-1))
      omega
    have hw := he i hi hx hg (reset_large (by omega) hg)
    exact hw.not_ge (h.three_primes (by omega) (by omega) hg)
  have ht := h.down_other (by decide) hz (by omega) (by omega) (by omega) hb
  have hv := Nat.mul_le_mul_right (Q 2 q) (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (otherFalls 2 z q).card ≤ 7)))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.otherFalls_iff
#print axioms A211384Rounding.LastFall.FirstTie.down_other
#print axioms A211384Rounding.LastFall.FirstTie.tri_other
