import A211384ProngQuartic
import A211384GreedyFive

/-!
# A uniform lower bound on the scale when the doubling estimate holds
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

open A211384GreedyTable.Fifth

theorem larger {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    a j^2<scale p*a (p-1) ∧
      (∀ t, t*a (p-1)≤a j^2 → t<scale p) := by
  obtain ⟨_,_,_,_,he⟩ := bracket hp (by omega) hu hj hw hne hs hs'
  have h := Nat.mul_lt_mul_of_pos_right
    (show a j<mult 2 j*scale p by omega) (pos _ (by omega : 0<j))
  have h₀ : a j^2<scale p*a (p-1) := by
    rw [hj,mult_eq 2 j,sq,mul_left_comm,←mul_assoc]
    exact h
  exact ⟨h₀,fun t ht => Nat.lt_of_mul_lt_mul_right (ht.trans_lt h₀)⟩

theorem ninth {p j : ℕ} (hp : p.Prime) (hj₀ : 26≤j) (hj₁ : j≤2500000)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    9≤scale p ∧ (¬(j+1).Prime →
      (Bad (j+1) ∧ Earlier (p^2)) ∨
        (5≤a (j+1)-a j ∧ a (j+1)≤M (j+1)^4)) := by
  have h₀ := (larger hp (by omega) hu hj hw hne hs hs').2 8
    (by rw [hj];exact (growth hj₀ hj₁).trans (Nat.pow_le_pow_left
      (increasing.monotone (Nat.sub_le ..)) _))
  refine ⟨h₀,fun hq => ?_⟩
  rcases quartic hp (by omega) hu hj hw hne hs hs' hq with h|h|h|h
  · exact .inl h
  · omega
  · omega
  exact .inr ⟨h.1,h.2.2⟩

#print axioms larger
#print axioms ninth
end A211384Prong
