import A211384GreedyGrowth

/-!
# Separation of the adjacent rounding constraints at a counterexample
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem modulus_dvd {n : ℕ} (hn : 3≤n) : M n ∣ a n := by
  rw [recurrence _ hn]
  exact dvd_mul_left ..

theorem modulus_pos {n : ℕ} (hn : 3≤n) : 0<M n :=
  Nat.pos_of_dvd_of_pos (modulus_dvd hn) (pos n (by omega))

theorem unit_coprime {n : ℕ} (hn : 4≤n) (hu : Bad n) :
    (M n).Coprime (M (n-1)) := by
  have h : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
  exact (h.of_dvd_left (modulus_dvd (by omega))).of_dvd_right (modulus_dvd (by omega))

def meets (n x : ℕ) : Prop := M n ∣ x ∧ x ≡ 1 [MOD M (n-1)]

theorem meeting {n : ℕ} (hn : 4≤n) (hu : Bad n) : meets n (a n) := by
  refine ⟨modulus_dvd (by omega),?_⟩
  rw [hu.2.2.2.2]
  simpa using (modulus_dvd (show 3≤n-1 by omega)).modEq_zero_nat.add_right 1

theorem separation {n x y : ℕ} (hc : (M n).Coprime (M (n-1)))
    (hx : meets n x) (hy : meets n y) (hl : x<y) :
    x+M n*M (n-1)≤y := by
  have h := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hy.1 hx.1)
    ((Nat.modEq_iff_dvd' hl.le).mp (hx.2.trans hy.2.symm))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) h
  omega

theorem pin_meeting {n x L U : ℕ} (hn : 4≤n) (hu : Bad n)
    (hx : meets n x) (hl : L≤a n) (hr : a n≤U)
    (h₀ : x<L+M n*M (n-1)) (h₁ : U<x+M n*M (n-1)) : a n=x := by
  have h := meeting hn hu
  have hc := unit_coprime hn hu
  rcases lt_trichotomy (a n) x with h'|h'|h'
  · have := separation hc h hx h'
    omega
  · exact h'
  have := separation hc hx h h'
  omega

theorem greedy_ceiling {n i : ℕ} (hi : 2≤ i) (hl : i < n) (hu : Bad n) :
    a n ≤ a i + cost i (n-1-i) + 1 := by
  have h := cost_bound hi (n-1-i)
  rw [show i+(n-1-i)=n-1 by omega] at h
  rw [hu.2.2.2.2]
  omega

#print axioms separation
#print axioms pin_meeting
end A211384Greedy
