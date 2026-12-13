import A211384ExtChecked

/-!
# Infinite exclusions from small prime powers

If p^j | n and p−1 | n−1, then a(p^j) must be coprime to a(p−1)
at a unit step. The checked table through 2250000 eliminates all odd
prime powers with base below 47 except 5². It also leaves only
57 odd bases through 1500 for arbitrary exponents at least three.
-/

namespace A211384CompositeExtended
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Extended

set_option maxHeartbeats 32250000
set_option maxRecDepth 45000

variable {p j k n d : ℕ}

theorem obstruction (hd : d∣n-1) (hp : p∣n) (hp₀ : 0<p) (hp' : p≤2250000)
    (hd₀ : 0<d) (hd' : d≤2250000) (hu : a n=a (n-1)+1) :
    (lookup p).gcd (lookup d)=1 := by
  rw [exact_table p hp₀ hp',exact_table d hd₀ hd']
  have h : (a n).Coprime (a (n-1)) := by
    rw [hu,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  exact ((h.of_dvd_left (term_dvd hp)).of_dvd_right (term_dvd hd)).gcd_eq_one

def survivors : List ℕ :=
  [47,59,83,107,179,193,197,229,233,263,283,359,383,419,431,479,
    503,569,587,599,677,683,719,733,739,743,751,839,857,863,883,887,907,
    967,977,983,1013,1019,1033,1061,1087,1103,1151,1187,1201,1231,1249,
    1259,1283,1291,1297,1307,1367,1381,1483,1489,1493]

def depth (p : ℕ) : ℕ := if p≤37 then 4 else if p≤131 then 3 else 2

private def row (p : ℕ) : Bool :=
  p<3 || !prime p || survivors.contains p ||
    (p^(depth p) ≤ 2250000 && Nat.gcd (lookup (p^(depth p))) (lookup (p-1)) != 1)

private def test : ℕ → Bool
  | 0 => true
  | m+1 => row (m+1) && test m

private theorem test_elim {m p : ℕ} (hm : test m = true) (hp : 0<p) (hle : p ≤ m) :
    row p = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [test,Bool.and_eq_true] at hm
    rcases eq_or_lt_of_le hle with h|h
    · exact h.symm ▸ hm.1
    exact ih hm.2 (by omega)

private theorem all_rows : test 1500 = true := by decide +kernel

theorem aligned (hp : p.Prime) (hp₃ : 3≤p) (hp' : p≤1500)
    (hd : p-1 ∣ n-1) (hn : p^(depth p)∣n)
    (hu : a n=a (n-1)+1) : p ∈ survivors := by
  have h := test_elim all_rows hp.pos hp'
  have hh := (prime_iff (show p≤4000000 by omega)).mpr hp
  simp only [row,hh,Bool.not_true,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne,List.contains_iff_mem] at h
  rcases h with (h|h)|h
  · omega
  · exact h
  exact (h.2 (obstruction hd hn (pow_pos hp.pos _) h.1 (by omega) (by omega) hu)).elim

theorem odd_power (hp : p.Prime) (hp₃ : 3≤p) (hk : 2≤k) (hp' : p≤1500)
    (hu : a (p^k)=a (p^k-1)+1) :
    (p=5 ∧ k=2) ∨ p∈survivors := by
  by_cases h : depth p≤k
  · apply Or.inr
    exact aligned hp hp₃ hp' (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd k))
      (pow_dvd_pow _ h) hu
  have hn : ¬(p^k).Prime := Nat.Prime.not_prime_pow hk
  have h₁ : p^k≤2250000 := by
    by_cases h₂ : p≤37
    · rw [depth,if_pos h₂] at h
      exact (Nat.pow_le_pow_left h₂ k).trans
        ((Nat.pow_le_pow_right (by decide : 0<37) (show k≤3 by omega)).trans (by decide))
    rw [depth,if_neg h₂] at h
    have hk' : k≤2 := by split at h <;> omega
    exact (Nat.pow_le_pow_left hp' k).trans
      ((Nat.pow_le_pow_right (by decide : 0<1500) hk').trans (by decide))
  have h₂ := ((checked (one_lt_pow₀ hp.one_lt (by omega)) hn h₁).mp hu)
  have h₃ := Nat.pow_le_pow_right hp.pos hk
  rcases h₂ with h₂|h₂
  · have : p≤3 := by nlinarith
    rw [show p=3 by omega] at h₂
    have := dvd_pow_self 3 (show k≠0 by omega)
    rw [h₂] at this
    omega
  have h₄ : p=5 := by
    have hd := dvd_pow_self p (show k≠0 by omega)
    rw [h₂] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (hp.dvd_of_dvd_pow (show p∣5^2 by exact hd))
  exact Or.inl ⟨h₄,(Nat.pow_right_injective hp.two_le) (by change p^k=p^2;rw [h₂,h₄])⟩

theorem small_odd (hp : p.Prime) (hp₃ : 3≤p) (hk : 2≤k) (hp' : p<47) :
    a (p^k)=a (p^k-1)+1 ↔ p=5 ∧ k=2 := by
  constructor
  · intro hu
    apply (odd_power hp hp₃ hk (by omega) hu).resolve_right
    intro h
    have hh : ∀ i∈survivors, 47 ≤ i := by decide
    exact hp'.not_ge (hh p h)
  rintro ⟨rfl,rfl⟩
  decide +kernel

end A211384CompositeExtended

#print axioms A211384CompositeExtended.odd_power
#print axioms A211384CompositeExtended.small_odd
