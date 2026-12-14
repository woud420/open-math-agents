import A211384GreedyLocalInverse

/-!
# Descent without assuming that the preceding indices are divisors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem local_descent {n x i y e : ℕ} (hi : i < n-1) (hi₀ : 2≤ i)
    (hy : y<x) (hy₀ : 2≤y) (hx : 26≤x) (hc' : ¬x.Prime)
    (ha : x∣n) (hb : e∣n-1) (hc : x∣ i) (hd : e∣ i) (he : e∣y)
    (hu : Bad n)
    (hs : cost y (x-y)*(cost i (n-1-i)+1)<a x*(a e+1)) :
    x=y+1 ∧ Bad x ∧ Earlier n ∧ a n=a i+a x := by
  obtain ⟨_,_,_,_,h⟩ := inverse_jump hi hy ha hb hc hd he hu
  have h₀ := cost_bound hy₀ (x-y)
  rw [Nat.add_sub_of_le hy.le] at h₀
  have h₁ := greedy_ceiling hi₀ (by omega) hu
  have h₂ := Nat.mul_le_mul (show a x-a y≤cost y (x-y) by omega)
    (show a n-a i≤cost i (n-1-i)+1 by omega)
  obtain ⟨h₃,h₄,_,h₅⟩ := h.resolve_right (fun h' => hs.not_ge (h'.trans h₂))
  have h₆ : Bad x := ⟨by omega,hc',by omega,by omega,by rwa [show x-1=y by omega]⟩
  have h₇ := Nat.le_of_dvd (by omega : 0< i) hc
  exact ⟨h₃,h₆,⟨x,by omega,h₆⟩,by omega⟩

theorem local_lower {n x i y e : ℕ} (hi : i < n-1) (hy : y<x)
    (ha : x∣n) (hb : e∣n-1) (hc : x∣ i) (hd : e∣ i) (he : e∣y)
    (hu : Bad n) (hm : ¬Earlier n)
    (h : y+1<x ∨ (26≤x ∧ x<n ∧ ¬x.Prime)) :
    a x*(a e+1)≤(a x-a y)*(a n-a i) := by
  obtain ⟨_,_,_,_,h₀⟩ := inverse_jump hi hy ha hb hc hd he hu
  apply h₀.resolve_left
  rintro ⟨h₁,h₂,_,_⟩
  obtain ⟨hx,hx',hc'⟩ := h.resolve_left (by omega)
  exact hm ⟨x,hx',by omega,hc',by omega,by omega,by rwa [show x-1=y by omega]⟩

#print axioms local_descent
#print axioms local_lower
end A211384Greedy
