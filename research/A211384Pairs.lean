import A211384Range
import A211384Blocks
import A211384Count

/-!
# A211384 prime pairs through 250000

For p = 2*b+1 the prime increment forces a b to divide 4^j-1.
The verified computation through b = 125000 tests this obstruction
for all the remaining pairs without needing a table up to p.
-/

namespace A211384Pairs
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Certificate A211384Table
set_option maxRecDepth 8000

theorem prefix_exact (n : ℕ) (hn : 0 < n) (hu : n ≤ 62500) :
    lookup n = a n ∧ (50000 < n → Good n) := by
  refine prefix_sound ?_ prefix25 n hn hu
  intro m hm hm'
  rw [lookup,if_pos hm']
  exact A211384Fifty.exact_lookup _ hm hm'

theorem checked : seed 125 = a 125000 ∧ ∀ n, 50000 < n → n ≤ 125000 → Good n := by
  have hf : ∀ n, 0 < n → n ≤ 62500 → lookup n = a n :=
    fun n hn hu => (prefix_exact n hn hu).1
  have hs := sequence_sound hf (seed_zero.trans (hf 62500 (by decide) le_rfl))
    (by decide : 125 ≤ 125) segment25
  refine ⟨hs.1,fun n hn hu => ?_⟩
  rcases le_or_gt n 62500 with h|h
  · exact (prefix_exact n (by omega) h).2 hn
  · exact hs.2 n h hu

theorem bounded {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hl : n ≤ 125000) :
    a n = a (n-1)+1 ↔ n = 10 ∨ n = 25 := by
  by_cases h : n ≤ 50000
  · exact A211384Fifty.bounded hn hc h
  exact ⟨fun hu => (hc ((checked.2 n (by omega) hl).2 hu)).elim,by omega⟩

theorem eliminate {p : ℕ} (h : ∃ i ∈ candidates 12497, p = 100043 + 12*i)
    (j : ℕ) : a p ≠ 4^j := by
  intro he
  obtain ⟨hl,hu,hr,hp,hb⟩ := mem_iff.mp h
  have hj := A211384Range.exponent hp.two_le hu he
  have hj0 : 0 < j := by
    have h : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! hz
    rw [show j = 0 by omega,pow_zero] at he
    omega
  let b := (p-1)/2
  have hbl : 50000 < b := by unfold b; omega
  have hbu : b ≤ 125000 := by unfold b; omega
  have hd : a b ∣ 4^j-1 := by
    rw [← he,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    exact term_dvd ⟨2,by unfold b; omega⟩
  have hodd : a b % 2 ≠ 0 := by
    intro ht
    have := (Nat.dvd_of_mod_eq_zero ht).trans hd
    have ht' : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ hj0.ne')
    have := Nat.one_le_pow j 4 (by decide)
    omega
  have hrun := (checked.2 b hbl hbu).1
  have hbt : prime b = true := (prime_iff (by omega)).mpr hb
  have hpt : prime p = true := (prime_iff hu).mpr hp
  have heq : 2*b+1 = p := by unfold b; omega
  have hmod : b%6 = 5 := by unfold b; omega
  simp [passes,hmod,hbt,heq,hpt,hodd] at hrun
  exact A211384Stride.sound hrun hj0 (by omega)
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd).symm

theorem prime_lower {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    250007 ≤ p := by
  have h := A211384Range.prime_lower hp hr he
  by_contra! hlt
  have hu : p ≤ 250000 := by omega
  exact eliminate (mem_iff.mpr ⟨h,hu,hr,hp,A211384Range.prime_half hp hr he hu⟩) j he

theorem lower {n : ℕ} (hn : 26 ≤ n) (h3 : 3 ∣ n) (hodd : ¬ 2 ∣ n)
    (hu : a n = a (n-1) + 1) (hp : IsPrimePow (a n)) : 187510500147 ≤ n :=
  A211384Research.index_lower (B:=250007)
    (fun _ hq hr h _ he => h.not_ge (prime_lower hq hr he)) hn h3 hodd hu hp

end A211384Pairs
