import A211384Track22RecoverStepPair

/-!
# Summing the pair estimate and including diagonal terms
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {N J D : ℕ} {α : Type} {S : Finset α} {K L : α → ℕ}

structure StepFamily (S : Finset α) (K L : α → ℕ) (N J D : ℕ) : Prop where
  size : 0 < N
  strip : 0 < J
  many : D*J ≤ #S
  depth : 2 ≤ D
  period : ∀ i ∈ S, 12*L i ∣ N
  own : ∀ i ∈ S, Spaced (K i) (L i) 1 (D*J)
  pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Spaced (K j) (L j) (12*L i) (D*J)

def hits (S : Finset α) (K L : α → ℕ) (J p : ℕ) :=
  ∑ i ∈ S, hit (K i) (L i) J p

theorem StepFamily.first (h : StepFamily S K L N J D) :
    #S*(D*N) ≤ D*J*(∑ p ∈ range N, hits S K L J p) + #S*N := by
  have hh := sum_le_sum (s:=S) fun i hi =>
    (h.own i hi).single h.size (h.period i hi) h.strip
  rw [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,sum_comm,sum_const,smul_eq_mul] at hh
  exact hh

theorem StepFamily.row (h : StepFamily S K L N J D) (a : α) (ha : a ∈ S) :
    D*J*(∑ p ∈ range N, hit (K a) (L a) J p * hits S K L J p) ≤
      #S*(D+2)*(∑ p ∈ range N, hit (K a) (L a) J p) := by
  classical
  let f := hit (K a) (L a) J
  let T := ∑ p ∈ range N, f p
  have hh (j) (hj : j ∈ S) :
      D*J*(∑ p ∈ range N, f p * hit (K j) (L j) J p) ≤
        (D+1)*T + if a=j then #S*T else 0 := by
    by_cases he : a=j
    · subst j
      rw [if_pos rfl]
      exact (Nat.mul_le_mul h.many (sum_le_sum (fun p _ =>
        (Nat.mul_le_mul_left (f p) (hit_le (K a) (L a) J p)).trans_eq (Nat.mul_one _)))).trans
          (Nat.le_add_left _ _)
    rw [if_neg he,Nat.add_zero]
    exact (h.pair a ha j hj he).pair h.size (h.period j hj) (h.period a ha) h.strip
  have hv := sum_le_sum hh
  rw [←mul_sum,sum_comm,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,if_pos ha] at hv
  simp_rw [←mul_sum] at hv
  exact hv.trans_eq (by rw [show D+2=D+1+1 by omega,Nat.mul_add _ (D+1),Nat.mul_one,
    Nat.add_mul (#S*(D+1)), Nat.mul_assoc _ (D+1)])

theorem StepFamily.second (h : StepFamily S K L N J D) :
    D*J*(∑ p ∈ range N, (hits S K L J p)^2) ≤
      #S*(D+2)*(∑ p ∈ range N, hits S K L J p) := by
  have hu := sum_le_sum (s:=S) fun i hi => h.row i hi
  rw [←mul_sum,←mul_sum,sum_comm,sum_comm (s:=S)] at hu
  simp_rw [←sum_mul] at hu
  simpa only [sq,hits] using hu

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepFamily.first
#print axioms A211384Rounding.LastFall.StepFamily.row
#print axioms A211384Rounding.LastFall.StepFamily.second
