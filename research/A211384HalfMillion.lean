import A211384StreamBound
import A211384StreamSound
import A211384StreamBlocks
import A211384Floor

/-!
# Finite exclusion of A211384 prime candidates through 500000

The range of the original unit-increment conjecture is 250000.
The larger range for prime powers of four only needs the half-index
term, so it requires no recurrence evaluations above 250000.
-/

namespace A211384Stream
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxRecDepth 12000

theorem prefix_exact (n : ℕ) (hn : 0 < n) (hu : n ≤ 125000) :
    lookup n = a n ∧ (62500 < n → Good n) := by
  refine prefix_sound ?_ prefix125 n hn hu
  intro m hm hm'
  rw [lookup,if_pos hm']
  exact (A211384Pairs.prefix_exact _ hm hm').1

theorem checked : seed 250 = a 250000 ∧ ∀ n, 62500 < n → n ≤ 250000 → Good n := by
  have hf : ∀ n, 0 < n → n ≤ 125000 → lookup n = a n :=
    fun n hn hu => (prefix_exact n hn hu).1
  have hs := sequence_sound hf (seed_zero.trans (hf 125000 (by decide) le_rfl))
    (by decide : 250 ≤ 250) segment50
  refine ⟨hs.1,fun n hn hu => ?_⟩
  rcases le_or_gt n 125000 with h|h
  · exact (prefix_exact n (by omega) h).2 hn
  · exact hs.2 n h hu

theorem bounded {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hl : n ≤ 250000) :
    a n = a (n-1)+1 ↔ n = 10 ∨ n = 25 := by
  by_cases h : n ≤ 125000
  · exact A211384Pairs.bounded hn hc h
  exact ⟨fun hu => (hc ((checked.2 n (by omega) hl).2 hu)).elim,by omega⟩

theorem no_prime {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (hu : p ≤ 500000) :
    a p ≠ 4^j := by
  intro he
  have hl := A211384Pairs.prime_lower hp hr he
  have hj := exponent hp.two_le hu he
  have hj0 : 0 < j := lt_of_lt_of_le (by decide : 0 < 230) (A211384Floor.exponent hp hr he)
  let b := (p-1)/2
  have hbl : 125000 < b := by unfold b; omega
  have hbu : b ≤ 250000 := by unfold b; omega
  have hd : a b ∣ 4^j-1 := by
    rw [← he,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    exact term_dvd ⟨2,by unfold b; omega⟩
  have hodd : a b % 2 ≠ 0 := by
    intro ht
    have := (Nat.dvd_of_mod_eq_zero ht).trans hd
    have ht' : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ hj0.ne')
    have := Nat.one_le_pow j 4 (by decide)
    omega
  have hrun := (checked.2 b (by omega) hbu).1
  have hpt : A211384Certificate.prime p = true := prime_passes hp (by omega)
  have heq : 2*b+1 = p := by unfold b; omega
  have hmod : b%6 = 5 := by unfold b; omega
  simp [passes,hmod,heq,hpt,hodd,show ¬ b ≤ 125000 by omega] at hrun
  exact A211384Stride.sound hrun hj0 (by omega)
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd).symm

theorem prime_lower {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    500111 ≤ p := by
  by_contra! hlt
  have hl : 500000 < p := lt_of_not_ge (fun h => no_prime hp hr h he)
  have ht : ∀ i : Fin 9, Nat.gcd (500003+12*i.val) (Nat.factorial 708) ≠ 1 := by
    decide +kernel
  let i := (p-500003)/12
  have hi : i < 9 := by unfold i; omega
  have h := ht ⟨i,hi⟩
  change Nat.gcd (500003+12*i) (Nat.factorial 708) ≠ 1 at h
  rw [show 500003+12*i=p by unfold i; omega] at h
  exact h (hp.coprime_iff_not_dvd.mpr (fun hh => (hp.dvd_factorial.mp hh).not_gt
    (by omega))).gcd_eq_one

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

private theorem earlier (n : ℕ) (hn : 0 < n) (hu : n ≤ 125000) : lookup n = a n :=
  (prefix_exact n hn hu).1

private theorem seed_eq {i : ℕ} (hi : i ≤ 250) : seed i = a (125000+500*i) := by
  have cut (m : ℕ) (hm : i ≤ m) (h : A211384Stream.sequence hint lookup seed 0 m = true) :
      A211384Stream.sequence hint lookup seed 0 i = true := by
    induction m with
    | zero => rwa [show i = 0 by omega]
    | succ m ih =>
      by_cases he : i = m+1
      · rwa [he]
      rw [A211384Stream.sequence,Bool.and_eq_true] at h
      exact ih (by omega) h.1
  exact (sequence_sound earlier (seed_zero.trans (earlier _ (by decide) le_rfl))
    hi (cut 250 hi segment50)).1

private def entry (i k : ℕ) : ℕ := advance hint lookup (125000+500*i) (seed i) k

private theorem entry_eq {i k : ℕ} (hi : i < 250) (hk : k ≤ 500) (h : entry i k ≠ 0) :
    entry i k = a (125000+500*i+k) :=
  (advance_sound earlier (by omega) (by omega) (seed_eq (by omega : i ≤ 250)) h).1

private def combined (u v w x y z : ℕ) : ℕ :=
  Nat.lcm u (Nat.lcm v (Nat.lcm w (Nat.lcm x (Nat.lcm y z))))

private theorem jump : 4^322 < a 495690 := by
  have h : 4^322 < combined (entry 245 345) (entry 80 230)
      (lookup 99138) (lookup 38130) (lookup 15990) (lookup 12090) := by decide +kernel
  rw [entry_eq (by decide : 245 < 250) (by decide : 345 ≤ 500) (by decide +kernel),
      entry_eq (by decide : 80 < 250) (by decide : 230 ≤ 500) (by decide +kernel),
      earlier 99138 (by decide) (by decide), earlier 38130 (by decide) (by decide),
      earlier 15990 (by decide) (by decide), earlier 12090 (by decide) (by decide)] at h
  refine h.trans_le (Nat.le_of_dvd (A211384Research.positive _ (by decide)) ?_)
  unfold combined
  exact Nat.lcm_dvd (term_dvd (by decide)) (Nat.lcm_dvd (term_dvd (by decide)) (Nat.lcm_dvd (term_dvd (by decide))
    (Nat.lcm_dvd (term_dvd (by decide)) (Nat.lcm_dvd (term_dvd (by decide)) (term_dvd (by decide))))))

theorem floor {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    323 ≤ j := by
  have h := prime_lower hp hr he
  have hl := jump.trans (A211384Prefix.increasing (show 495690 < p by omega))
  rw [he] at hl
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (4:ℕ))).mp hl

end A211384Stream
