import A211384GreedyThird

/-!
# A test at qp using only earlier terms of a least bad prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem exact_test {p q : ℕ} (hp₀ : 25≤p) (hu : Bad (p^2)) (hp : p.Prime) (hq : q.Prime)
    (he : p+1=2*q) (hmin : ¬Earlier (p^2)) (ha : a (p^2)=a p^2) :
    let K := mult 2 (q-1)
    let L := mult 2 q
    let F := a (q-1)
    let E := a q
    let Z := a (p+2)
    let D := Z-a (p+1)
    let d := missing Z F
    let g := a (q*p)-a (q*p-1)
    K≤L → K≤E →
    2≤D ∧ ∃ m l, 2≤m ∧ m<K ∧ m*E+(q-2)≤a (p-1) ∧
      a (q*p)=m*E*a p ∧ g=m+F*l ∧
      d∣m*(D-1+(L-K)*E)+l ∧ d≤m*(D-1+(L-K)*E)+l ∧
      m+F*(d-m*(D-1+(L-K)*E))≤M (q*p) := by
  intro K L F E Z D d g hKL hKE
  obtain ⟨_,_,_,h₀,_⟩ := pair_mod hp hq he (by omega)
  obtain ⟨m,z,r,hm,_,_,h₁,_,_,h₂,h₃,_⟩ := exact_double hp₀ hu hp hq he hmin ha
  have h₄ : 2≤D := by
    have := reserve_le (by omega : 26≤p+2) (by nlinarith : p+2<p^2) hmin
    rw [reserve,if_neg h₀,show p+2-1=p+1 by omega] at this
    change 2≤a (p+2)-a (p+1)
    omega
  have h₅ : E=F+1 := OMA.A211384.prime_increment q (by omega) hq
  obtain ⟨l,h₆,_⟩ := offset_gap hp hq he (by omega) (by omega : m≤a (q-1)) h₁
  obtain ⟨h₇,h₈⟩ := (pair_gap hp hq he (by omega) h₁ h₆ hKL).resolve_right
    (show D≠1 by omega)
  refine ⟨h₄,m,l,hm,h₂,h₃,h₁,h₆,h₇,h₈,?_⟩
  have h₉ : d-m*(D-1+(L-K)*E)≤l := Nat.sub_le_iff_le_add.mpr (by rw [add_comm];exact h₈)
  have h₁₀ := greedy (q*p) (by nlinarith)
  rw [h₆] at h₁₀
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left F h₉) m).trans h₁₀

#print axioms exact_test
end A211384Greedy
