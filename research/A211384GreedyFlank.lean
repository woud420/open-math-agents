import A211384GreedyCrossRight

/-!
# Descent from both sides of a unit step with no adjacency hypothesis
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem short_left {d e n i : ℕ} (hd : 26≤d) (he : 0<e) (hi : 2≤ i)
    (hl : i < n-1) (ha : d∣n) (hb : e∣n-1) (hc : d∣ i) (hf : e∣ i)
    (hu : Bad n) (h : e<d)
    (hs : (a d-a e)*(cost i (n-1-i)+1)<a d*(a e+1)) :
    d=e+1 ∧ a d=a e+1 ∧ a n=a i+a d ∧ (d.Prime ∨ Earlier n) := by
  obtain ⟨u,v,_,_,h₀,_,_,h₁⟩ := pair_left (by omega) he hl ha hb hc hf hu
  have h₂ := greedy_ceiling hi (by omega) hu
  have h₃ := Nat.mul_le_mul_left (a d-a e) (show a n-a i≤cost i (n-1-i)+1 by omega)
  obtain ⟨h₄,h₅,_,h₆⟩ := (h₁ h).resolve_right (fun h' => hs.not_ge (h'.2.2.trans h₃))
  rw [h₅,one_mul] at h₀
  refine ⟨h₄,h₆,by omega,?_⟩
  by_cases hp : d.Prime
  · exact .inl hp
  have h₇ := Nat.le_of_dvd (show 0< i by omega) hc
  exact .inr ⟨d,by omega,by omega,hp,by omega,by omega,by rwa [show d-1=e by omega]⟩

theorem short_right {d e n j : ℕ} (hd : 0<d) (he : 26≤e) (he' : e<n)
    (hl : n<j) (ha : d∣n) (hb : e∣n-1) (hc : d∣j) (hf : e∣j)
    (hu : Bad n) (h : d<e)
    (hs : (a e-a d)*(cost n (j-n)+1)<a e*(a d+1)) :
    e=d+1 ∧ a e=a d+1 ∧ a j=a n+a d ∧ (e.Prime ∨ Earlier n) := by
  obtain ⟨u,v,_,_,h₀,_,_,h₁⟩ := pair_right hd hl ha hb hc hf hu
  have h₂ := cost_bound hu.1 (j-n)
  rw [Nat.add_sub_of_le hl.le] at h₂
  have h₃ := Nat.mul_le_mul_left (a e-a d) (show a j-a n+1≤cost n (j-n)+1 by omega)
  obtain ⟨h₄,h₅,_,h₆⟩ := (h₁ h).resolve_right (fun h' => hs.not_ge (h'.2.2.trans h₃))
  rw [h₅,one_mul] at h₀
  have h₇ := increasing hl
  refine ⟨h₄,h₆,by omega,?_⟩
  by_cases hp : e.Prime
  · exact .inl hp
  exact .inr ⟨e,he',by omega,hp,by omega,by omega,by rwa [show e-1=d by omega]⟩

#print axioms short_left
#print axioms short_right
end A211384Greedy
