import A211384ABCPredecessor

/-!
# Effective ABC and the sum of forced increases near a square

This is the Lean 4.34 version of the crossing bound. For a prime power
term with small predecessor radical, ABC forces equality. The inequality
below then involves only terms through p + √p.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1000000

/-- A bound for any interval containing two multiples in the opposite
order to the prime and its predecessor. -/
private theorem interval_lower {d e t W : ℕ} (ht : t.Prime) (ht3 : 3 ≤ t)
    (hd : t ∣ d) (he : t-1 ∣ e) (hlt : d < e)
    (hw : a e ≤ a d+W) :
    a (t-1)*(a t-W) ≤ a e := by
  obtain ⟨k,hk⟩ := term_dvd hd
  obtain ⟨l,hl⟩ := term_dvd he
  have h := increasing hlt
  have ht' := OMA.A211384.prime_increment t ht3 ht
  have h₁ := Nat.lt_of_mul_lt_mul_left (show a (t-1)*k < a (t-1)*l by
    rw [← hl]
    exact (Nat.mul_le_mul_right _ (by omega : a (t-1) ≤ a t)).trans_lt (hk ▸ h))
  have h₂ := Nat.mul_le_mul_left (a (t-1)) h₁
  rw [Nat.mul_succ,← hl] at h₂
  rw [hk,ht',add_mul,one_mul] at hw
  rw [hl]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem factor (p s : ℕ) (hs : s ≤ p) :
    p^2-s^2 = (p+s)*(p-s) := by
  apply (Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left hs 2)).mpr
  rw [Nat.mul_sub,add_mul,add_mul,sq,sq,mul_comm s p]
  have h₁ := Nat.mul_le_mul_left p hs
  have h₂ := Nat.mul_le_mul_right s hs
  omega

def offsets (p : ℕ) := (Icc 2 p.sqrt).filter (fun s => (p+s).Prime)

def width (p s : ℕ) := a (p^2-(s-1)^2) - a (p^2-s^2)

private theorem crossing {p s : ℕ} (hs : s ∈ offsets p) :
    a (p+s-1)*(a (p+s)-width p s) < a (p^2) := by
  obtain ⟨hs,ht⟩ := mem_filter.mp hs
  obtain ⟨hs,hs'⟩ := mem_Icc.mp hs
  have hsp := hs'.trans (Nat.sqrt_le_self p)
  have hp2 : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have hs2 := Nat.pow_lt_pow_left (by omega : s-1 < s) (by decide : 2 ≠ 0)
  have hsp2 : s^2 ≤ p := by rw [sq]; exact Nat.le_sqrt.mp hs'
  have hde : p^2-s^2 < p^2-(s-1)^2 := by omega
  have hd : p+s ∣ p^2-s^2 := by rw [factor p s hsp]; exact dvd_mul_right ..
  have he : p+s-1 ∣ p^2-(s-1)^2 := by
    rw [factor p (s-1) (by omega),show p+s-1=p+(s-1) by omega]
    exact dvd_mul_right ..
  have hu := increasing (show p^2-(s-1)^2 < p^2 by
    have : 0 < (s-1)^2 := pow_pos (by omega) _
    omega)
  exact (interval_lower ht (by omega) hd he hde
    (W:=width p s) (by unfold width; omega)).trans_lt hu

theorem cost {p s : ℕ} (hs : s ∈ offsets p) (he : a (p^2) = (a p)^2) :
    a (p+s) - a p + 1 ≤ width p s := by
  obtain ⟨hs',_⟩ := mem_Icc.mp (mem_filter.mp hs).1
  have h := crossing hs
  have h₁ := increasing.monotone (show p ≤ p+s-1 by omega)
  have h₂ : a (p+s)-width p s < a p := by
    by_contra! h'
    have := Nat.mul_le_mul h₁ h'
    rw [← sq] at this
    omega
  have h₃ := increasing.monotone (show p ≤ p+s by omega)
  omega

private theorem telescope (p k : ℕ) (hk : 1 ≤ k) :
    (∑ s ∈ Icc 2 k, width p s) + a (p^2-k^2) = a (p^2-1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega),add_assoc,width,Nat.add_sub_cancel]
    have h := increasing.monotone (Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.le_succ k) 2) (p^2))
    rw [Nat.sub_add_cancel h]
    exact ih

/-- Total variation bound. This does not require equality or a unit step. -/
theorem total {p : ℕ} (hp : 1 < p) :
    (∑ s ∈ offsets p, width p s) + a (p*(p-1)) < a (p^2) := by
  have h₁ : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₂ : p*(p-1) ≤ p^2-p.sqrt^2 := by
    rw [Nat.mul_sub,mul_one,sq,sq]
    exact Nat.sub_le_sub_left (Nat.sqrt_le _) _
  have h₃ := Nat.add_le_add
    (sum_le_sum_of_subset (show offsets p ⊆ Icc 2 p.sqrt from filter_subset ..) (f:=width p))
    (increasing.monotone h₂)
  rw [telescope p _ h₁] at h₃
  exact h₃.trans_lt (increasing (Nat.sub_lt (pow_pos (by omega) _) (by decide)))


theorem short_interval {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) :
    a (p^2) ≤ a (p*(p-1))+a p := by
  have hc : Nat.Coprime (a p) (a (p-1)) := by
    rw [OMA.A211384.prime_increment _ hp3 hp]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hd := hc.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right p (p-1))) (term_dvd (dvd_mul_left (p-1) p))
  have hl := Nat.le_of_dvd (pos _ (Nat.mul_pos hp.pos (by omega : 0 < p-1))) hd
  calc
    _ = a p * (a (p-1)+1) := by rw [he,sq,← OMA.A211384.prime_increment _ hp3 hp]
    _ ≤ _ := by rw [Nat.mul_add,mul_one]; omega

theorem radical_crossings {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hpow : IsPrimePow (a (p^2)))
    (ht : (heightThreshold (1/6) : ℝ) ≤ L (a (p^2)))
    (hy : (radical (a (p^2-1)))^2 ≤ a (p^2-1)) :
    (∑ s ∈ offsets p, (a (p+s)-a p+1)) < a p := by
  have he := (square_shape hp3 hu hpow ht hy).2
  have h := (total hp.one_lt).trans_le (short_interval hp hp3 he)
  exact (sum_le_sum fun _ hs => cost hs he).trans_lt (by omega)

end A211384ABC
