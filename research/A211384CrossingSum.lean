import A211384TwoCrossings

/-!
# Total cost of crossings near an exact square

For 2 ≤ s ≤ √p with p+s prime, put X=a(p), Z=a(p+s−1).
At equality a(p²)=X², the variation W of a from p²−s² to
p²−(s−1)² satisfies Z·(Z+1−W) < X². Consequently
W ≥ Z+2−X, with a further gain when Z−X is large.
These intervals have disjoint interiors. The total variation
from p²−p to p² is exactly X.
-/

namespace A211384CrossingSum
open Finset OMA.S_oeis_a211384 A211384Prefix A211384Research

set_option maxHeartbeats 1000000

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
  exact (A211384Crossing.lower ht (by omega) hd he hde
    (W:=width p s) (by unfold width; omega)).trans_lt hu

/-- The quotient at the right endpoint is ≤ (a(p²)−1)/a(p+s−1). -/
theorem floor_cost {p s : ℕ} (hs : s ∈ offsets p) :
    a (p+s) - (a (p^2)-1)/a (p+s-1) ≤ width p s := by
  obtain ⟨hs',_⟩ := mem_Icc.mp (mem_filter.mp hs).1
  have h := crossing hs
  have hh : a (p+s)-width p s ≤ (a (p^2)-1)/a (p+s-1) := by
    rw [Nat.le_div_iff_mul_le (positive _ (by omega)),mul_comm]
    omega
  omega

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

theorem lower {p : ℕ} (hp : 1 < p) :
    (∑ s ∈ offsets p, (a (p+s) - (a (p^2)-1)/a (p+s-1))) + a (p*(p-1)) < a (p^2) :=
  (Nat.add_le_add_right (sum_le_sum fun _ hs => floor_cost hs) _).trans_lt (total hp)

/-- Every prime in the interval contributes. There is no hypothesis on the
factorization of a(p), nor on the number of prime crossings. -/
theorem exact_sum {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : a (p^2) = (a p)^2) :
    (∑ s ∈ offsets p, (a (p+s)-a p+1)) < a p := by
  have hh := (A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)).2
  rw [← sq,← sq,show p^2-p=p*(p-1) by rw [sq,Nat.mul_sub,mul_one]] at hh
  have hw : a (p^2) = a (p*(p-1))+a p := by
    rw [hh he.symm,he,sq,Nat.mul_sub,mul_one]
    have h := positive p hp.pos
    have : a p ≤ a p*a p := Nat.le_mul_of_pos_left _ h
    omega
  have h := total hp.one_lt
  rw [hw] at h
  exact (sum_le_sum fun _ hs => cost hs he).trans_lt (by omega)

theorem after {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : a (p^2) = (a p)^2) :
    #((offsets p).filter (fun s => k ≤ s)) * (a (p+k)-a p+1) < a p := by
  let S := (offsets p).filter (fun s => k ≤ s)
  have hl : ∑ _ ∈ S, (a (p+k)-a p+1) ≤ ∑ s ∈ S, (a (p+s)-a p+1) := by
    apply sum_le_sum
    intro s hs
    have := increasing.monotone (Nat.add_le_add_left (mem_filter.mp hs).2 p)
    omega
  rw [sum_const,smul_eq_mul] at hl
  exact (hl.trans (sum_le_sum_of_subset (filter_subset ..))).trans_lt (exact_sum hp hp3 he)

theorem successor {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : a (p^2) = (a p)^2) :
    #(offsets p) * (a (p+1)-a p+1) < a p := by
  have h := after (k:=1) hp hp3 he
  rw [filter_true_of_mem (by
    intro s hs
    have := (mem_Icc.mp (mem_filter.mp hs).1).1
    omega)] at h
  exact h

/-- A test for strictness that uses only a prefix through p+k. -/
theorem strict {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h : a p ≤ #((offsets p).filter (fun s => k ≤ s)) * (a (p+k)-a p+1)) :
    (a p)^2 < a (p^2) := by
  have hbase := (A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)).1
  rw [← sq,← sq] at hbase
  exact lt_of_le_of_ne hbase (fun he => h.not_gt (after (k:=k) hp hp3 he.symm))

open A211384TwoCrossings OMA.R_oeis_a211384_R1_H1_R1

/-- Cancel the entire common part, including repeated factors. -/
private theorem cancel {q x w : ℕ} (hq : 0 < q) (h : q ∣ w*x) :
    q / q.gcd x ∣ w := by
  have hg := Nat.gcd_pos_of_pos_left x hq
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

/-- A single explicit divisor larger than the number of crossings plus one
is common to all upper-half predecessors whenever a(p) is prime. -/
theorem common {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : a (p^2) = (a p)^2) :
    let d := a (p+1) / (a (p+1)).gcd (a p+1)
    (#(offsets p) + 1 < d) ∧ d ∣ a (p-1) ∧
      ((a p).Prime → ∀ i, Top p i → d ∣ a (i-1)) := by
  let q := a (p+1)
  let x := a p+1
  let g := q.gcd x
  let d := q/g
  let k := #(offsets p)
  obtain ⟨hc,hb,_⟩ := A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he
  have hq : 0 < q := positive _ (by omega)
  have hq' : q ∣ a (p-1)*x := by
    unfold q x
    rw [← hb]
    apply term_dvd
    rw [show p^2-1 = (p+1)*(p-1) by simpa using factor p 1 (by omega)]
    exact dvd_mul_right ..
  have hq1 : x < q := by
    have ho : 2 ∣ p+1 := by obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega); omega
    have hne := OMA.A211384.even_after_prime (p+1) (by omega) ho (by simpa using hp)
    rw [Nat.add_sub_cancel] at hne
    have hh' := increasing (show p < p+1 by omega)
    unfold q x
    omega
  have hg : g*d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hg' : g ∣ x := Nat.gcd_dvd_right ..
  have hstep : k*(q-x) < x := by
    have hu : q-x ≤ a (p+1)-a p+1 := by unfold q x; omega
    exact (Nat.mul_le_mul_left _ hu).trans_lt ((successor hp hp3 he).trans (Nat.lt_succ_self _))
  have hd : k+1 < d := by
    obtain ⟨j,hj⟩ := hg'
    have hdiv : g ∣ q-x := Nat.dvd_sub (by rw [← hg]; exact dvd_mul_right ..) ⟨j,hj⟩
    have hsmall := Nat.mul_le_mul_left k (Nat.le_of_dvd (Nat.sub_pos_of_lt hq1) hdiv)
    have hj' : k < j := Nat.lt_of_mul_lt_mul_left (show g*k < g*j by rw [mul_comm g k]; omega)
    have hd' := Nat.lt_of_mul_lt_mul_left (show g*j < g*d by omega)
    omega
  refine ⟨hd,cancel hq hq',?_⟩
  rintro hx i ⟨hi,hi3,hlt,hhalf⟩
  exact cancel hq (A211384SquareRatios.failure hp hx hc hi hi3 hlt hhalf).2.2

end A211384CrossingSum
