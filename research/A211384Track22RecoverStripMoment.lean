import A211384Track22RecoverStripError

/-!
# Second moment over a finite block with independently shifted residues
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {A U : ℕ → ℕ} {B D J : ℕ} {S : Finset ℕ}

structure StripFamily (S : Finset ℕ) (A U : ℕ → ℕ) (D J B : ℕ) : Prop where
  size : 0 < B
  depth : 2 ≤ D
  strip : 0 < J
  many : D*J ≤ #S
  own : ∀ b ∈ S, b.Prime ∧ b.Coprime (A b) ∧ 2*D*J ≤ b ∧ 2*D*b ≤ B
  pair : ∀ b ∈ S, ∀ d ∈ S, 4*D*b*d ≤ B

def stripTotal (S : Finset ℕ) (A U : ℕ → ℕ) (J x : ℕ) :=
  ∑ b ∈ S, stripIndicator (A b) b J (U b) x

theorem StripFamily.first (h : StripFamily S A U D J B) :
    #S*(D*B) ≤ D*J*(∑ p ∈ range B, stripTotal S A U J p) + #S*B := by
  have hh := sum_le_sum (s:=S) fun i hi =>
    strip_first (h.own i hi).1.pos h.strip (h.own i hi).2.1 (h.own i hi).2.2.1
      (h.own i hi).2.2.2 (U i)
  rw [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,sum_comm,sum_const,smul_eq_mul] at hh
  exact hh

theorem StripFamily.row (h : StripFamily S A U D J B) (a : ℕ) (ha : a ∈ S) :
    D*J*(∑ p ∈ range B, stripIndicator (A a) a J (U a) p * stripTotal S A U J p) ≤
      #S*(D+2)*(∑ p ∈ range B, stripIndicator (A a) a J (U a) p) := by
  let f := stripIndicator (A a) a J (U a)
  let T := ∑ p ∈ range B, f p
  have hh (j) (hj : j ∈ S) :
      D*J*(∑ p ∈ range B, f p * stripIndicator (A j) j J (U j) p) ≤
        (D+1)*T + if a=j then #S*T else 0 := by
    by_cases he : a=j
    · subst j
      rw [if_pos rfl]
      have hh (p) : f p ≤ 1 := by unfold f stripIndicator;split <;> omega
      exact (Nat.mul_le_mul h.many (sum_le_sum (fun p _ =>
        (Nat.mul_le_mul_left (f p) (hh p)).trans_eq (Nat.mul_one _)))).trans
          (Nat.le_add_left _ _)
    rw [if_neg he,Nat.add_zero]
    obtain ⟨hp,hc,_⟩ := h.own a ha
    obtain ⟨hq,hd,_⟩ := h.own j hj
    exact strip_pair hp.pos hq.pos hc hd ((Nat.coprime_primes hp hq).mpr he)
      (h.pair a ha j hj) J (U a) (U j)
  have hv := sum_le_sum hh
  rw [←mul_sum,sum_comm,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,if_pos ha] at hv
  simp_rw [←mul_sum] at hv
  exact hv.trans_eq (by rw [show D+2=D+1+1 by omega,Nat.mul_add _ (D+1),Nat.mul_one,
    Nat.add_mul (#S*(D+1)), Nat.mul_assoc _ (D+1)])

theorem StripFamily.miss (h : StripFamily S A U D J B) :
    (D+2)*#((range B).filter fun p => stripTotal S A U J p = 0) ≤ 3*B := by
  refine step_variance h.size h.depth ((Nat.mul_pos (by have := h.depth;omega) h.strip).trans_le
    h.many) h.first ?_
  have hu := sum_le_sum (s:=S) fun i hi => h.row i hi
  rw [←mul_sum,←mul_sum,sum_comm,sum_comm (s:=S)] at hu
  simp_rw [←sum_mul] at hu
  simpa only [sq,stripTotal] using hu

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StripFamily.first
#print axioms A211384Rounding.LastFall.StripFamily.row
#print axioms A211384Rounding.LastFall.StripFamily.miss
