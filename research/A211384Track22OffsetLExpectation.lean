import A211384Track22OffsetLCounts

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

abbrev SetP := Finset ℕ

def Good (M : ℕ) (P : SetP) := ∀ p ∈ P, p.Prime ∧ M.Coprime p

theorem Good.sub {M : ℕ} {S P : SetP} (h : Good M P) (hs : S ⊆ P) : Good M S :=
  fun p hp => h p (hs hp)

def avg (p : ℕ) (f : ℝ → ℝ) := f 0 + (f 1-f 0)/p
def costA (_p : ℕ) (f : ℝ → ℝ) := |f 0| + |f 1-f 0|

theorem bit_prod {p d : ℕ} (h : p.Coprime d) (n : ℕ) :
    bit (p*d) n = bit d n * bit p n := by
  have hh : p*d ∣ n ↔ d∣n ∧ p∣n :=
    ⟨fun hd => ⟨dvd_trans (dvd_mul_left ..) hd,dvd_trans (dvd_mul_right ..) hd⟩,
     fun ⟨hd,hp⟩ => h.mul_dvd_of_dvd_of_dvd hp hd⟩
  simp only [bit,hh]
  split_ifs <;> simp_all

theorem eval_step (a b u v x X d p C : ℝ) (hp : 0<p) (hd : 0<d)
    (hu : |u - X/d*x| ≤ C) (hv : |v - X/(p*d)*x| ≤ C) :
    |a*u+(b-a)*v-X/d*((a+(b-a)/p)*x)| ≤ (|a|+|b-a|)*C := by
  rw [show a*u+(b-a)*v-X/d*((a+(b-a)/p)*x) =
      a*(u-X/d*x)+(b-a)*(v-X/(p*d)*x) by field_simp;ring,add_mul]
  refine le_trans (abs_add_le ..) ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem ap_prod {M : ℕ} (hM : 0<M) (N : ℕ) {P : SetP} (h : Good M P)
    (g : ℕ → ℝ → ℝ) {d : ℕ} (hd : 0<d) (hc : M.Coprime d)
    (hh : ∀ p ∈ P, p.Coprime d) :
    |(∑ n ∈ range N, ap M n * bit d n * ∏ p ∈ P, g p (bit p n)) -
      (N : ℝ)/M/d * ∏ p ∈ P, avg p (g p)| ≤ ∏ p ∈ P, costA p (g p) := by
  induction P using Finset.induction_on generalizing d with
  | empty => simpa using ap_count hM hd hc N
  | @insert p S hp ih =>
    have ⟨h₁,h₂⟩ := h p (mem_insert_self ..)
    have hS : Good M S := h.sub (subset_insert ..)
    have h₃ := hh p (mem_insert_self ..)
    have hu := ih hS hd hc (fun r hr => hh r (mem_insert_of_mem hr))
    have hv := ih hS (Nat.mul_pos h₁.pos hd) (h₂.mul_right hc)
      (fun r hr => Nat.Coprime.mul_right
         ((Nat.coprime_primes (hS r hr).1 h₁).mpr (by rintro rfl;contradiction))
         (hh r (mem_insert_of_mem hr)))
    have he (n : ℕ) : ap M n * bit d n * (∏ r ∈ insert p S, g r (bit r n)) =
        g p 0 * (ap M n * bit d n * ∏ r ∈ S, g r (bit r n)) +
        (g p 1-g p 0) * (ap M n * bit (p*d) n * ∏ r ∈ S, g r (bit r n)) := by
      rw [prod_insert hp,bit_prod h₃]
      by_cases hpn : p∣n
      · rw [show bit p n=1 by simp [bit,hpn]]
        ring
      rw [show bit p n=0 by simp [bit,hpn]]
      ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,prod_insert hp,prod_insert hp]
    rw [Nat.cast_mul] at hv
    exact eval_step _ _ _ _ _ _ _ _ _ (by exact_mod_cast h₁.pos) (by positivity) hu hv


end
end OffsetSieve
