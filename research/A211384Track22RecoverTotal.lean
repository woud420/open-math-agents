import A211384Track22RecoverColumn

/-!
# All moduli at even indices with exactly two odd prime divisors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem HighRatio.twin_sum {S : Finset ℕ} (h : HighRatio w) (ha : Prior n) (hn : w < n)
    (hk : 18 ≤ k) (hw : 2^(k-1) ≤ w.log2) (hu : w.log2 < 2^k)
    (hl : ∀ x ∈ S, ∃ r s, x ≤ w ∧ Twin x s r) :
    8*(∑ x ∈ S, modulus (2*x)) ≤ a (2*w) := by
  classical
  choose! f hf using hl
  have hm (x) (hx : x ∈ S) : f x ∈ Icc 2 w := by
    obtain ⟨s,hx,ht⟩ := hf x hx
    have hd := Nat.mem_primeFactors.mp ht.contains.1
    exact mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 5) ht.contains.2.2,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2.2) hd.2.1).trans hx⟩
  have hp : 0 < w := by
    by_contra! hh
    rw [show w=0 by omega] at hw
    exact (Nat.pow_pos (n:=k-1) (by decide : 0 < 2)).not_ge hw
  rw [←sum_fiberwise_of_maps_to hm]
  apply ledger_total hp
  intro r hr _
  apply h.row_sum ha hn hk hw hu hr
  intro x hx
  obtain ⟨hh,he⟩ := mem_filter.mp hx
  rw [←he]
  exact hf x hh

theorem HighRatio.dual {S : Finset ℕ} (h : HighRatio w) (ha : Prior n)
    (hn : w < n) (hw : 2^17 ≤ w.log2)
    (hl : ∀ x ∈ S, x ≤ w ∧ (x.primeFactors.erase 2).card = 2) :
    8*(∑ x ∈ S, modulus (2*x)) ≤ a (2*w) := by
  have hh := (Nat.le_log2 (by omega : w.log2 ≠ 0)).mpr hw
  have hg := (Nat.le_log2 (by omega : w.log2 ≠ 0)).mp (le_refl _)
  apply h.twin_sum ha hn (by omega : 18 ≤ w.log2.log2 + 1)
    (by rwa [Nat.add_sub_cancel]) Nat.lt_log2_self
  intro x hx
  obtain ⟨he,hc⟩ := hl x hx
  obtain ⟨r,s,hr,hs⟩ := Finset.card_eq_two.mp hc
  have ho (t : ℕ) (ht : t ∈ x.primeFactors.erase 2) : 2 < t := by
    obtain ⟨hm,hd⟩ := mem_erase.mp ht
    have := (Nat.mem_primeFactors.mp hd).1.two_le
    omega
  rcases lt_or_gt_of_ne hr with ht|ht
  · exact ⟨s,r,he,ho r (by rw [hs];simp),ht,hs.trans (pair_comm ..)⟩
  exact ⟨r,s,he,ho s (by rw [hs];simp),ht,hs⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.HighRatio.twin_sum
#print axioms A211384Rounding.LastFall.HighRatio.dual
