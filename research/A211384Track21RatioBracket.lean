import A211384Track21RatioNext

/-!
# A first decrease with no descent needs large jumps at consecutive indices
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem First.bracket (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hl : 2*(z+1)≤p) (hu : z+1≤q)
    (hr : 2*upperG p q z≤factorG p q z) (hp : narrow p z) (hq : narrow q z) :
    (Bad z ∧ Earlier (p*q*z)) ∨
    (2*a (z-1)<a z ∧ 2*a z<a (z+1) ∧ a z=M z ∧ a (z+1)=M (z+1) ∧
     ∀ d : ℕ, (d=z ∨ d=z+1) → ¬2∣d →
       5000000<d ∧ (∀ r k : ℕ, r.Prime → d≠r^k) ∧
       (∀ r s : ℕ, r.Prime → s.Prime → d≠r*s)) := by
  rcases h.ratio_descent hz hc hr hp hq with hh|⟨hm,hj,_⟩
  · exact .inl hh
  obtain ⟨hk,hw⟩ := h.right_jump hl hu hr
  refine .inr ⟨hj,hk,hm,hw,?_⟩
  intro d hd ho
  have hx := (Nat.le_mul_of_pos_right p h.hq.pos).trans
    (Nat.le_mul_of_pos_right _ (show 0<z by omega))
  have hg : 2*a (d-1)<a d := by
    rcases hd with rfl|rfl
    · exact hj
    rwa [Nat.add_sub_cancel]
  obtain ⟨h₀,_,h₁,h₂⟩ := odd_jump_price h.prior (by omega : d<p*q*z)
    (by omega) ho hg
  exact ⟨h₀,h₁,h₂⟩

theorem First.bracket_descent (h : First p q z) (hz : 26≤z) (hc : ¬z.Prime)
    (hl : 2*(z+1)≤p) (hu : z+1≤q)
    (hr : 2*upperG p q z≤factorG p q z) (hp : narrow p z) (hq : narrow q z)
    (hd : d=z ∨ d=z+1) (ho : ¬2∣d)
    (hw : d≤5000000 ∨ (∃ r k : ℕ, r.Prime ∧ d=r^k) ∨
      (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ d=r*s)) :
    Bad z ∧ Earlier (p*q*z) := by
  apply (h.bracket hz hc hl hu hr hp hq).resolve_right
  intro hh
  obtain ⟨hx,hy,hk⟩ := hh.2.2.2.2 d hd ho
  rcases hw with hw|⟨r,k,hr,hk⟩|⟨r,s,hr,hs,he⟩
  · omega
  · exact hy r k hr hk
  exact hk r s hr hs he

end A211384Track20
#print axioms A211384Track20.First.bracket
#print axioms A211384Track20.First.bracket_descent
