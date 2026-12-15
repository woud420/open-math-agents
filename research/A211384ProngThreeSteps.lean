import A211384ProngMirror

/-!
# Descent using three steps around the upper half-index

If the upper half index is composite, every nonconstant small-rise
configuration either gives a smaller counterexample or forces
a(j−1) ≤ (a(j+2)−a(j−1))⁴.  Only the three local greedy moduli
are needed in the sufficient condition for descent below.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem three_steps {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hq : ¬(j+1).Prime) :
    (Bad (j+1) ∧ Earlier (p^2)) ∨ a (j-1)≤(a (j+2)-a (j-1))^4 := by
  have h₀ := increasing (show j-1<j by omega)
  have h₁ := increasing (show j<j+1 by omega)
  have h₂ := increasing (show j+1<j+2 by omega)
  by_cases h : a j+scale p+2≤a (j+2)
  · exact .inr ((mirror hp (by omega) hu hj hw hne hs hs' h).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 3≤4)))
  rcases quartic hp hj₀ hu hj hw hne hs hs' hq with hd|⟨hH,hG⟩|⟨hH,hG⟩|⟨hG,hE,_⟩
  · exact .inl hd
  · omega
  · omega
  right
  let G := a (j+1)-a j
  let R := G*(G-1)
  have h₃ : R≤G^2 := by rw [sq];exact Nat.mul_le_mul_left G (Nat.sub_le G 1)
  have h₄ : 5≤G := hG
  have h₅ := Nat.le_self_pow (by decide : (2:ℕ)≠0) G
  have h₆ : R-G+3≤G^2 := by omega
  have h₇ : G≤a (j+2)-a (j-1) := by unfold G;omega
  exact (show a (j-1)≤a (j+1) by omega).trans
    (hE.trans ((Nat.mul_le_mul h₃ h₆).trans (by rw [←pow_add];exact Nat.pow_le_pow_left h₇ 4)))

theorem steps_descent {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hq : ¬(j+1).Prime)
    (hm : (M j+M (j+1)+M (j+2))^4<a (j-1)) :
    Bad (j+1) ∧ Earlier (p^2) := by
  refine (three_steps hp hj₀ hu hj hw hne hs hs' hq).resolve_right ?_
  have h₀ := greedy j (by omega)
  have h₁ := greedy (j+1) (by omega)
  have h₂ := greedy (j+2) (by omega)
  rw [Nat.add_sub_cancel] at h₁
  rw [show j+2-1=j+1 by omega] at h₂
  exact (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 4) hm).not_ge

#print axioms three_steps
#print axioms steps_descent
end A211384Prong
