import A211384ProngSixGap

/-!
# A least bad exact square requires a restricted start to the constant half interval
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem square_start {p j : ℕ} (hp : p.Prime) (hj₀ : 14≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j) (ha : a (p^2)=a p^2)
    (h : mult 2 (p*j)=mult 2 (p*j+j)) (hm : ¬Earlier (p^2)) :
    let e := p*j+j
    ∃ n, p<n ∧ n≤p*j ∧ (315000000≤e → 2*e<3*n) ∧
      3*a (n-1)<2*a n ∧ (a n=M n ∨ a n=2*M n) ∧
      (∀ r k, Nat.Prime r → n≠r^k) ∧
      (∀ r s, Nat.Prime r → Nat.Prime s → n=r*s → 2∣n) ∧
      (∀ r, Nat.Prime r → n=2*r →
        mult 2 r=6 ∧ (mult 2 (r-1)≤3 ∨ (mult 2 (r-1)=4 ∧ r%3=1 ∧
         a (4*r)-a (4*r-1)=4 ∧ a (2*r-1)-a (2*(r-1))≤2))) ∧
      (∀ t, n≤t → t≤e → mult 2 t=2 ∧ 3∣a t ∧ ¬t.Prime) := by
  intro e
  obtain ⟨n,hn,hn',hd,hl,hg,hM,hr,hs,ht⟩ := exact_drop hp (by omega) hu hj ha h
  have hn₀ : p<n := by
    by_contra! h'
    have := Nat.le_mul_of_pos_right p (by omega : 0<j)
    exact (ht p h' (by omega)).2.2 hp
  refine ⟨n,hn₀,hn',hl,hg,hM,hr,hs,?_,ht⟩
  intro r hp' he
  subst n
  obtain ⟨_,hh,_⟩ := half_indices (by omega : 3≤p) hj
  have h₁ : 4*r<p^2 := by omega
  obtain ⟨hk,ht'⟩ := limited hp' (by omega) (ht (2*r) le_rfl (by omega)).1 hd h₁ hm
  refine ⟨hk,?_⟩
  rcases ht' with h'|⟨h₁,h₂,h₃,h₄⟩
  · exact .inl h'
  exact .inr ⟨h₁,h₂,h₃,by rcases h₄ with h'|h' <;> omega⟩

#print axioms square_start
end A211384Prong
