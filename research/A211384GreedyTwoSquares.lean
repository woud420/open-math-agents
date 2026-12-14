import A211384GreedyOverlap

/-!
# Lower bounds at the preceding square for a general bad prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem two_squares {p : ℕ} (hp : p.Prime) (hp₀ : 26≤p)
    (hu : Bad (p^2)) (hm : ¬Earlier (p^2)) :
    let X := a p
    let Y := a (p-1)
    let Z := mult 2 (p-1)
    let H := scale p
    let g := a ((p-1)^2)-a ((p-1)^2-1)
    ∃ c r s, 0<c ∧ c≤H ∧ 2≤r ∧ 0<s ∧
      a (p*(p-1))=Y*(X*c) ∧ a (p*(p-1))=a ((p-1)^2)+s*Y ∧
      a (p*(p-1))=a (p*(p-2))+r*X ∧
      Z∣s*H+c ∧ r*X=s*Y+g ∧
      (r=s ∧ g=r ∨ s<r ∧ Y+r≤g ∨ r<s ∧ Y+g≤r) := by
  intro X Y Z H g
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : 3*p≤p^2 := by nlinarith
  have h₂ : p-1∣p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_left ..
  have h₃ : p∣p^2 := dvd_pow_self _ (by decide)
  obtain ⟨u,v,r,s,_,hv,hr,hs,_,h₄,h₅,h₆,_,h₇⟩ := second_blocks (by omega) h₁ h₃ h₂ hu
  have h₈ : 2≤r := by
    by_contra! h
    apply hm (one_multiple hp₀ h₁ h₃ h₂ hu hp _)
    rw [show twiceBack (p^2) p-1=p^2-2*p from Nat.add_sub_cancel ..,show r=1 by omega,one_mul] at h₅
    have := pos _ hp.pos
    omega
  obtain ⟨h₉,_,_,h₁₀,h₁₁⟩ := overlap_indices hp (by omega)
  have h₁₂ : (a (p-1)).Coprime (a p) := by rw [h₀];simp
  obtain ⟨c,hc⟩ := h₁₂.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left (p-1) p))
    (term_dvd (dvd_mul_right p (p-1)))
  rw [mul_assoc] at hc
  have hc₀ : 0<c := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (hc ▸ pos _ (show 0<p*(p-1) from Nat.mul_pos hp.pos (by omega))))
  rw [h₁₀] at h₄ h₅ h₆
  rw [show twiceBack (p^2) p-1=p*(p-2) by rw [←h₁₁];exact Nat.add_sub_cancel ..] at h₅
  rw [h₉] at h₆ h₇
  have h₁₃ := (scale_eq hp (by omega) hu).2
  have h₁₄ : c≤H := by
    rw [h₁₃,hc,mul_comm v,←mul_add] at h₄
    have h' := Nat.eq_of_mul_eq_mul_left (pos _ (by omega : 0<p-1)) h₄
    exact Nat.le_of_mul_le_mul_left (show a p*c≤a p*scale p by omega) (pos _ hp.pos)
  refine ⟨c,r,s,hc₀,h₁₄,h₈,hs,hc,h₆,h₅,overlap_dvd hp (by omega) h₁₃ hc h₆,h₇,?_⟩
  rw [h₀,mul_add,mul_one] at h₇
  change r*Y+r=s*Y+g at h₇
  rcases lt_trichotomy r s with h|h|h
  · have := Nat.mul_le_mul_right Y (show r+1≤s by omega)
    rw [add_mul,one_mul] at this
    omega
  · rw [h] at h₇;omega
  have := Nat.mul_le_mul_right Y (show s+1≤r by omega)
  rw [add_mul,one_mul] at this
  omega

#print axioms two_squares
end A211384Greedy
