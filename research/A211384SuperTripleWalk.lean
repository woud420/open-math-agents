import A211384SuperTriplePlateauCube

/-!
# Growth forced by a chain of common multiples
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Walk

variable {k m n u v w H L A D : ℕ}

/-- Adjacent indices in the list have a common multiple at most H.
The vertices after the first are all at least L. -/
inductive Route (L H : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (u : ℕ) : Route L H u u 0
  | cons {u v w j k : ℕ} (h₁ : u ∣ j) (h₂ : v ∣ j) (hj : 0 < j)
      (hh : j ≤ H) (hl : L ≤ v) (e : Route L H v w k) :
      Route L H u w (k+1)

theorem step (hu : 0<u) (hv : 0<v) (h₁ : u ∣ m) (h₂ : v ∣ m)
    (hm : 0 < m) (hh : m ≤ H) :
    (a u).gcd A * a v ≤ (a v).gcd A * a H := by
  have h := Plateau.overlap A (a v) (a u)
  rw [Nat.gcd_comm A (a u), Nat.gcd_comm (a v) (a u), Nat.gcd_comm A (a v)] at h
  have hh' := (Nat.le_of_dvd (apos hm)
    (Nat.lcm_dvd (term_dvd h₁) (term_dvd h₂))).trans (increasing.monotone hh)
  have hg := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left A (apos hv)) (apos hu)) h
  apply Nat.le_of_mul_le_mul_right _ (apos hu)
  calc
    _ = (a u).gcd A * (a u * a v) := by ring
    _ = ((a u).gcd A * (a u).gcd (a v)) * (a u).lcm (a v) := by
      rw [mul_assoc, Nat.gcd_mul_lcm]
    _ ≤ ((a v).gcd A * a u) * a H := Nat.mul_le_mul hg hh'
    _ = _ := by ring

theorem Route.bound (hr : Route L H u w k) (hl : 0 < L) (hu : 0<u) (A : ℕ) :
    (a u).gcd A * a L ^ k ≤ (a w).gcd A * a H ^ k := by
  induction hr with
  | nil => simp
  | @cons u v w j k h₁ h₂ hj hh h₀ e ih =>
    have hv := hl.trans_le h₀
    have ht := (Nat.mul_le_mul_left _ (increasing.monotone h₀)).trans
      (step (A:=A) hu hv h₁ h₂ hj hh)
    calc
      _ = ((a u).gcd A * a L) * a L ^ k := by rw [pow_succ',mul_assoc]
      _ ≤ ((a v).gcd A * a H) * a L ^ k := Nat.mul_le_mul_right _ ht
      _ = ((a v).gcd A * a L ^ k) * a H := by ring
      _ ≤ ((a w).gcd A * a H ^ k) * a H := Nat.mul_le_mul_right _ (ih hv)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem Route.adjacent (hr : Route L H n (n-1) k) (hl : 0<L) (hn : 3≤n) :
    a n * a L ^ k ≤ (a n - a (n-1)) * a H ^ k ∧
    a n * a L ^ k ≤ M n * a H ^ k := by
  have h := hr.bound hl (by omega) (a n)
  rw [Nat.gcd_self,Nat.gcd_comm] at h
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing (by omega : n-1<n)))
    (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
  have h₁ := h.trans (Nat.mul_le_mul_right _ hg)
  refine ⟨h₁,h₁.trans (Nat.mul_le_mul_right _ ?_)⟩
  have h₂ : a n = (a (n-1)/M n+1)*M n := recurrence n hn
  rw [add_mul,one_mul] at h₂
  have := Nat.div_mul_le_self (a (n-1)) (M n)
  omega

end Walk

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Walk.Route.bound
#print axioms SuperGrowth.Triple.Walk.Route.adjacent
