import A211384GreedyRoots

/-!
# A bound independent of the width at 2q

The smaller root b satisfies r < bG ≤ 2r if H>2r.
For r+1 ≤ x ≤ 2r one has x² ≤ (x-r)(r+1)².
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem interval {x r : ℕ} (hr : 0<r) (hl : r<x) (hu : x≤2*r) :
    x^2≤(x-r)*(r+1)^2 := by
  have h₁ : x≤r*(r+1) := by nlinarith
  zify [hl.le]
  nlinarith only [mul_nonneg (show (0:ℤ)≤x-(r+1) by omega)
    (sub_nonneg.mpr (show (x:ℤ)≤r*(r+1) by exact_mod_cast h₁))]

theorem uniform {d t G c H r : ℕ}
    (hd : 0<d) (ht : 0<t) (hr : 0<r) (hg : 0<G)
    (hc : c∣G) (hcp : H.Coprime r)
    (he : d*(t*(G*H))=t*(r*(H+1))+c*d^2*H) (h₀ : H∣t*r) :
    H≤2*r ∨ (H*G≤r*G+(r+1)^2 ∧ G≤2*r ∧ (r<G → H≤2*r+1)) := by
  obtain ⟨b,_,hb,_,_,_,h₁,h₂⟩ := roots hd ht hr hc he
  rcases le_or_gt H (2*r) with hl|hl
  · exact .inl hl
  have hu : b*G≤2*r := by
    by_contra! hn
    nlinarith only [h₁,hl,Nat.mul_le_mul_right H (show 2*r+1≤b*G by omega)]
  refine .inr ⟨?_,(Nat.le_mul_of_pos_left _ hb).trans hu,?_⟩
  · have hlb : r<b*G := by
      by_contra! hn
      have h₃ := Nat.mul_le_mul_right (t*H) hn
      nlinarith only [h₃,h₂,Nat.mul_pos ht hr,Nat.zero_le (c*b^2*H)]
    have h₃ := Nat.le_of_dvd ht (hcp.dvd_of_dvd_mul_right h₀)
    have h₄ : b*G*H≤r*(H+1)+c*b^2 := by
      apply Nat.le_of_mul_le_mul_right _ ht
      nlinarith only [h₂,Nat.mul_le_mul_left (c*b^2) h₃]
    have h₅ : c*b^2*G≤(b*G)^2 := by
      nlinarith only [Nat.mul_le_mul_right (b^2*G) (Nat.le_of_dvd hg hc)]
    have h₆ := interval hr hlb hu
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hlb)
    have h₇ := Nat.le_mul_of_pos_left (r*G) (Nat.sub_pos_of_lt hlb)
    have h₈ := Nat.mul_le_mul_right G h₄
    zify [hlb.le] at h₆ h₇ ⊢
    zify at h₅ h₈
    nlinarith only [h₅,h₆,h₇,h₈]
  intro h
  have h₃ : b=1 := by
    by_contra! hn
    have := Nat.mul_le_mul_right G (show 2≤b by omega)
    omega
  have := bound (Nat.le_of_dvd hg hc) ht hr hcp h₂ h₀
  rw [h₃,mul_one] at this
  omega

#print axioms uniform
end A211384Greedy
