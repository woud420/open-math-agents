import A211384GreedyResidueShape

/-!
# A quantitative fourth-power bound from the residue at the square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem fourth_profile {p : ℕ} (hp : p.Prime) (hp₀ : 6≤p)
    (hu : Bad (p^4)) (hm : ¬Earlier (p^4)) :
    let X := a p
    let Y := a (p-1)
    let A := a (p^2)
    let B := a (p^2-1)
    let g := A-B
    ∃ l w, 0<l ∧ 1<g ∧ g<Y ∧ A=X*(Y*l+g) ∧ B=Y*(X*l+g) ∧
      a (p^4)=A*(B+w) ∧ B+1≤g*w ∧ g*w ≡ 1 [MOD B] ∧
      Y+X*l+2≤w ∧ A*(A+X*l+3)≤a (p^4) := by
  intro X Y A B g
  have h₀ : p^4=(p^2)^2 := by rw [←pow_mul]
  have h₁ : p^2-1∣p^4-1 := Nat.pow_sub_one_dvd_pow_sub_one p (by decide)
  obtain ⟨l,hl,hg,hg',_,_,ha,hb⟩ := gap_shape hp (by omega) hu (pow_dvd_pow p (by decide)) h₁
  obtain ⟨w,_,hw,h₅,h₆⟩ := squared_bound (by nlinarith : 26≤p^2)
    (Nat.Prime.not_prime_pow (by decide)) (h₀ ▸ hu) (h₀ ▸ hm)
  rw [←h₀] at hw
  have h₇ : 1<g := by
    by_contra! h
    have h₈ : 26≤p^2 := by nlinarith
    have h₉ := increasing (show p^2-1<p^2 by omega)
    exact hm ⟨p^2,by rw [h₀];nlinarith,by omega,Nat.Prime.not_prime_pow (by decide),
      by omega,by omega,by unfold g A B at *;omega⟩
  change g<Y at hg'
  change B=Y*(X*l+g) at hb
  change B+1≤g*w at h₅
  have h₈ : X=Y+1 := OMA.A211384.prime_increment p (by omega) hp
  have h₉ := Nat.le_mul_of_pos_right X hl
  have h₁₀ : Y+X*l+2≤w := by
    by_contra! h
    have h' := Nat.mul_le_mul_left g (show w≤Y+X*l+1 by omega)
    have h'' := Nat.mul_le_mul_right (X*l) (show g+1≤Y by omega)
    nlinarith only [h',h'',h₅,hb,h₉,h₈,hg']
  have h₁₁ : A=B+g := (Nat.add_sub_of_le (increasing
    (show p^2-1<p^2 by have := pow_pos hp.pos 2;omega)).le).symm
  change a (p^4)=A*(B+w) at hw
  exact ⟨l,w,hl,h₇,hg',ha,hb,hw,h₅,h₆,h₁₀,by rw [hw];exact Nat.mul_le_mul_left _ (by omega)⟩

#print axioms fourth_profile
end A211384Greedy
