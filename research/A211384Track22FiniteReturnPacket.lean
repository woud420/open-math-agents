import A211384Track22FiniteReturnGapWindow
import A211384Track22FiniteShareBinary

/-!
# Two prime removals that can be separated by an admissible multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnEdge (p r s : Nat) :=
  (∃ m, 0<m ∧ (¬2∣p ∨ ¬2∣m) ∧ p*r≤m*s ∧ p*m<r) ∨
  (∃ m, 0<m ∧ (¬2∣p ∨ ¬2∣m) ∧ p*s≤m*r ∧ p*m<s)

theorem Prior.return_two_rises (h : Prior n) (hz : 27≤z) (hc : ¬Nat.Prime z) (hn : z≤n)
    (hp : 1<p) (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hi : b≤a (z/r)) (hj : b≤a (z/s)) (hl : ReturnEdge p r s) :
    b*(Q p (z/r)*Q p (z/s))≤a (z-1) := by
  have h₀ (r : Nat) (hr : r∈z.primeFactors) : 1<z/r ∧ r*(z/r)=z := by
    obtain ⟨hm,he,_⟩ := Nat.mem_primeFactors.mp hr
    have hv := Nat.mul_div_cancel' he
    have hx := (tie_mass_div hr).1
    refine ⟨?_,hv⟩
    by_contra! ha
    rw [show z/r=1 by omega,Nat.mul_one] at hv
    exact hc (hv ▸ hm)
  have hh (r s : Nat) (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (hj : b≤a (z/s))
      (hl : ∃ m, 0<m ∧ (¬2∣p ∨ ¬2∣m) ∧ p*r≤m*s ∧ p*m<r) :
      b*(Q p (z/r)*Q p (z/s))≤a (z-1) := by
    obtain ⟨m,hm,ho,h₁,h₂⟩ := hl
    obtain ⟨hx,he⟩ := h₀ r hr
    obtain ⟨hy,hf⟩ := h₀ s hs
    have hv := Nat.mul_le_mul_right ((z/r)*(z/s)) h₁
    rw [show p*r*((z/r)*(z/s))=p*(z/s)*(r*(z/r)) by ac_rfl,
      show m*s*((z/r)*(z/s))=m*(z/r)*(s*(z/s)) by ac_rfl,he,hf] at hv
    have hw := Nat.mul_lt_mul_of_pos_right h₂ (by omega : 0<z/r)
    rw [he,Nat.mul_assoc] at hw
    rw [Nat.mul_comm b,Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj))
    rw [quot]
    exact h.origin_join (by omega) hx hm ho (Nat.le_of_mul_le_mul_right hv (by omega))
      (by omega) (by omega)
  rcases hl with hl|hl
  · exact hh r s hr hs hj hl
  rw [Nat.mul_comm (Q p (z/r))]
  exact hh s r hs hr hi hl

end A211384Rounding
#print axioms A211384Rounding.Prior.return_two_rises
