import A211384GreedyJumpAlternative

/-!
# Descent or exact relative growth from bounded discrepancies
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem close_split {d q k : ℕ} (hk : 2≤k) (hd : 26≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) (hc : ¬d.Prime ∨ ¬q.Prime) :
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    U*D+1<L*G+a d → L*G<a d+k → window k d<a q+U*D+1 →
    Earlier (k*d) ∨ (L*G=U*D+1 ∧ L.gcd U=1 ∧ G < D ∧ G.Coprime D ∧
      a (q-1)*G=a (d-1)*D+(a (d-1)).gcd (a (q-1))) := by

  intro G D L U h hg hw
  rcases jump_alternative hk hd he hu hg hw with ⟨h₀,hc',_⟩|h₀
  · have h₁ := (factor_indices hk (by omega) he).2.1
    have h₂ : L*a (d-1)=U*a (q-1) := by
      rw [←show a (left k d)=L*a (d-1) from mult_eq ..,h₁];exact mult_eq ..
    have h₃ := (factor_indices hk (by omega) he).1
    have h₄ : a (q-1)*G=a (d-1)*D+(a (d-1)).gcd (a (q-1)) :=
      (gap_identity (pos _ (by omega)) (pos _ (by omega)) h₂
        hc'
        h₀).1
    exact slope_split hk hd he hu hc (show a (d-1)*D≤a (q-1)*G by omega) hg hw
  exact (h.not_ge h₀.1).elim

theorem coprime_descent {d q k : ℕ} (hk : 2≤k) (hd : 26≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) (hc : ¬d.Prime ∨ ¬q.Prime) :
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    U*D+1<L*G+a d → L*G<a d+k → window k d<a q+U*D+1 →
    (¬G.Coprime D ∨ D≤G ∨ ¬L.Coprime U ∨
      a (q-1)*G≠a (d-1)*D+(a (d-1)).gcd (a (q-1))) → Earlier (k*d) := by
  intro G D L U h hg hw h₀
  rcases close_split hk hd he hu hc h hg hw with h'|⟨_,h₁,h₂,h₃,h₄⟩
  · exact h'
  rcases h₀ with h'|h'|h'|h'
  · exact (h' h₃).elim
  · exact (h₂.not_ge h').elim
  · exact (h' h₁).elim
  exact (h' h₄).elim

#print axioms close_split
#print axioms coprime_descent
end A211384Greedy
