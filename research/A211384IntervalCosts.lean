import A211384GapDescent

/-!
# Lower bounds on the final width from earlier divisors

For arbitrary positive i<j choose finite subsets of the divisors of
p²−i and p²−j. The gcd of the corresponding lcms divides the value
distance between the two indices. Such distances add across disjoint
intervals. At a unit step a(p²)−a(p²−p) has the form X(Yr+1), with
X = a(p) and Y = X−1. A lower bound on that distance lying strictly
above X is therefore automatically amplified to at least X².
-/

namespace A211384IntervalCosts
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1000000

def cost (s t : Finset ℕ) := Nat.gcd (s.lcm a) (t.lcm a)

/-- A finite certificate need only give valid divisors, not all divisors. -/
def Valid (p i : ℕ) (s : Finset ℕ) : Prop := ∀ d ∈ s, d ∣ p^2-i

theorem valid_dvd {p i : ℕ} {s : Finset ℕ} (h : Valid p i s) :
    s.lcm a ∣ a (p^2-i) :=
  Finset.lcm_dvd (fun d hd => term_dvd (h d hd))

private theorem count {i j : ℕ} (h : i ≤ j) :
    a i + (j-i) ≤ a j := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    have := increasing (show t<t+1 by omega)
    omega

theorem pair {p i j : ℕ} {s t : Finset ℕ}
    (hij : i < j) (hjp : j ≤ p)
    (hs : Valid p i s) (ht : Valid p j t) :
    a (p^2-j) + cost s t ≤ a (p^2-i) := by
  have hp2 : p ≤ p^2 := by nlinarith
  have hlt := increasing (show p^2-j < p^2-i by omega)
  have h₁ := (Nat.gcd_dvd_left _ (t.lcm a)).trans (valid_dvd hs)
  have h₂ := (Nat.gcd_dvd_right (s.lcm a) _).trans (valid_dvd ht)
  have h₃ : cost s t ≤ a (p^2-i)-a (p^2-j) :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub h₁ h₂)
  omega

theorem chain {p b : ℕ} (f : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (hf : ∀ i, i < b → f i < f (i+1)) (hp : ∀ i, i ≤ b → f i ≤ p)
    (hs : ∀ i, i ≤ b → Valid p (f i) (S i)) :
    a (p^2-f b) + ∑ i ∈ Finset.range b, cost (S i) (S (i+1)) ≤ a (p^2-f 0) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ]
    have h₁ := ih (fun i hi => hf i (by omega)) (fun i hi => hp i (by omega))
      (fun i hi => hs i (by omega))
    have h₂ := pair (hf b (by omega)) (hp _ le_rfl)
      (hs b (by omega)) (hs _ le_rfl)
    omega

theorem budget {p b : ℕ} (f : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (hf : ∀ i, i < b → f i < f (i+1)) (hp : ∀ i, i ≤ b → f i ≤ p)
    (hs : ∀ i, i ≤ b → Valid p (f i) (S i)) :
    a (p*(p-1)) + (p-f b) + (∑ i ∈ Finset.range b, cost (S i) (S (i+1))) + f 0
      ≤ a (p^2) := by
  have hp2 : p ≤ p^2 := by nlinarith
  have h₁ := hp b le_rfl
  have h₂ := hp 0 (by omega)
  have h₃ := count (show p^2-p ≤ p^2-f b by omega)
  have h₄ := count (show p^2-f 0 ≤ p^2 by omega)
  have h₅ := chain f S hf hp hs
  rw [Nat.mul_sub,mul_one,← sq]
  omega

/-- The same certificate bounds all values of the multiplier, including
the long-interval branch. -/
theorem amplify {p m w : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hw : a (p*(p-1)) + w ≤ a (p^2))
    (hm : a p * (a (p-1)*m+1) < w) :
    a (p*(p-1)) + a p*(a (p-1)*(m+1)+1) ≤ a (p^2) := by
  obtain ⟨_,r,_,_,_,ha,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have hr : m < r := by
    by_contra! hr
    have h := Nat.mul_le_mul_left (a p)
      (Nat.add_le_add_right (Nat.mul_le_mul_left (a (p-1)) hr) 1)
    omega
  rw [ha]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)) _

theorem long {p i j : ℕ} {s t : Finset ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hij : i < j) (hjp : j ≤ p)
    (hs : Valid p i s) (ht : Valid p j t)
    (hc : a p < p-j+cost s t+i) :
    a (p*(p-1)) + (a p)^2 ≤ a (p^2) := by
  have hp2 : p ≤ p^2 := by nlinarith
  have h₁ := pair hij hjp hs ht
  have h₂ := count (show p^2-p ≤ p^2-j by omega)
  have h₃ := count (show p^2-i ≤ p^2 by omega)
  apply (A211384SquareInterval.dichotomy hp hp3 hu).resolve_left
  rintro ⟨he,_⟩
  rw [Nat.mul_sub,mul_one,← sq] at he
  omega

end A211384IntervalCosts
