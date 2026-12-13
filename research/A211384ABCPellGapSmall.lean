import A211384ABCPellSmall

/-!
# Cubic certificates for arbitrary increments

Set j=Gd and scale A,B and the orbit by G. Then A=Hj² and
B=A+j(H+1), without an upper bound on j. The first depth is a
cubic directly. At the fourth depth one additional specialization
H=2,j=3 requires the alternative cubic t(t²+2t−1).
-/

namespace A211384ABC
set_option maxHeartbeats 5200000
set_option maxRecDepth 2400

local macro "gap_positive " H:ident j:ident : tactic =>
  `(tactic|
    (try unfold cubicR
     try unfold cubicQ
     obtain ⟨t,ht,hT⟩ : ∃ t : ℤ, 0≤t ∧ $H=t+2 := ⟨$H-2,by omega,by omega⟩
     rw [hT]
     rcases show $j=1 ∨ 2≤$j by omega with h | h
     · rw [h]
       first | (apply ne_of_gt; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity)
     obtain ⟨v,hv,hV⟩ : ∃ v : ℤ, 0≤v ∧ $j=v+2 := ⟨$j-2,by omega,by omega⟩
     rw [hV]
     first | (apply ne_of_gt; ring_nf; positivity) | (rw [← sub_pos]; ring_nf; positivity)))

theorem gap_certificate3A {H j : ℤ} (hh : 2≤H) (hj : 0<j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 3 A B A := by
  intro A B
  have ha : 0<A := by unfold A; positivity
  have hb : 0<B := by unfold B; positivity
  refine ⟨A^2,A^2+2*A*B,B^2+2*A*B-A^2,B^2-A^2,1,by positivity,
    by positivity,?_,?_,?_,by decide,?_⟩
  · dsimp [B,A]; gap_positive H j
  · dsimp [B,A]; gap_positive H j
  · rw [← sub_pos]
    have ht : B ≠ 2*A := by
      unfold B A
      rcases show j=1 ∨ 2≤j by omega with rfl|hj'
      · nlinarith
      have h₀ := mul_le_mul_of_nonneg_left hj' (by omega : 0≤H)
      nlinarith [mul_lt_mul_of_pos_right (by nlinarith : H+1<H*j) hj]
    have hi : 0 < 108*A^8*B^2*(B-2*A)^2 := by
      have := sub_ne_zero.mpr ht
      positivity
    unfold cubicQ cubicR
    linear_combination hi
  intro P c
  refine ⟨1,0,c^2,?_,?_⟩
  · norm_num [orbitValue,orbitZ,orbitCubic]
    ring
  ring

theorem gap_certificate3B {H j : ℤ} (hh : 2≤H) (hj : 0<j) :
    let A := H*j^2
    let B := A+j*(H+1)
    OrbitCertificate 3 A B B := by
  intro A B
  have ha : 0<A := by unfold A; positivity
  have hb : 0<B := by unfold B; positivity
  refine ⟨B^2,A*B+2*B^2,A*B+B^2,A*B-A^2,1,by positivity,
    by positivity,?_,?_,?_,by decide,?_⟩
  · dsimp [B,A]; gap_positive H j
  · dsimp [B,A]; gap_positive H j
  · rw [← sub_pos]
    have h₁ : A^2-3*A*B+B^2 < 0 := by
      rcases show j=1 ∨ 2≤j by omega with h|h
      · unfold B A
        rw [h]
        nlinarith
      have h₂ := mul_le_mul_of_nonneg_left h (by omega : 0≤H)
      have h₃ : A<B := by unfold B; nlinarith
      have h₄ : B<2*A := by
        unfold B A
        nlinarith [mul_lt_mul_of_pos_right (by nlinarith : H+1<H*j) hj]
      nlinarith [mul_pos (by omega : 0<B-A) (by omega : 0<2*A-B)]
    have hi : 0 < 108*A*B^7*(A^2-3*A*B+B^2)^2 := by
      have := h₁.ne
      positivity
    unfold cubicQ cubicR
    linear_combination hi
  intro P c
  refine ⟨1,0,c^2,?_,?_⟩
  · norm_num [orbitValue,orbitZ,orbitCubic]
    ring
  ring

theorem gap_certificate4Special : OrbitCertificate 4 18 27 18 := by
  refine ⟨1,2,-1,0,441*81,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try solve | norm_num [cubicQ,cubicR]
  intro P c
  refine ⟨81*(4*P^2+12*P*c+9*c^2),81*(16*P+192*c),-4*P^2-44*P*c+49*c^2,?_,?_⟩
  · norm_num [orbitValue,orbitZ,orbitCubic]
    ring
  unfold orbitCubic
  ring

end A211384ABC

#print axioms A211384ABC.gap_certificate3A
#print axioms A211384ABC.gap_certificate3B
#print axioms A211384ABC.gap_certificate4Special
