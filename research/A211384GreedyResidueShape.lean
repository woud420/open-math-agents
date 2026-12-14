import A211384GreedyQuartic

/-!
# An exact expression for the preceding term at an aligned prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem gap_shape {p n : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hn : Bad n) (hd : p^2∣n) (he : p^2-1∣n-1) :
    let X := a p
    let Y := a (p-1)
    let A := a (p^2)
    let B := a (p^2-1)
    let g := A-B
    ∃ l, 0<l ∧ 0<g ∧ g<Y ∧ g.Coprime X ∧ g.Coprime Y ∧
      A=X*(Y*l+g) ∧ B=Y*(X*l+g) := by
  intro X Y A B g
  have h₀ : X=Y+1 := OMA.A211384.prime_increment p hp₀ hp
  have h₁ : p-1∣p^2-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2)
  have h₂ : X∣A := term_dvd (dvd_pow_self p (by decide))
  have h₃ : Y∣B := term_dvd h₁
  have h₄ : A.Coprime B := by
    have h : (a n).Coprime (a (n-1)) := by rw [hn.2.2.2.2];simp
    exact (h.of_dvd_left (term_dvd hd)).of_dvd_right (term_dvd he)
  have h₅ : B<A := increasing (by have := pow_pos hp.pos 2;omega)
  have h₆ : g<X := (aligned_gap hp hp₀ hn hd he).1
  have h₇ : B+g=A := Nat.add_sub_of_le h₅.le
  have h₈ : g.Coprime Y := by
    have h' := h₄.of_dvd_right h₃
    have hg : g.gcd Y∣A := by
      rw [←h₇]; exact dvd_add ((Nat.gcd_dvd_right ..).trans h₃) (Nat.gcd_dvd_left ..)
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd hg (Nat.gcd_dvd_right ..)).trans
      (dvd_of_eq h'.gcd_eq_one))
  have h₉ : g.Coprime X := by
    have h' := h₄.symm.of_dvd_right h₂
    have hg : g.gcd X∣B := by
      have := Nat.dvd_sub ((Nat.gcd_dvd_right g X).trans h₂) (Nat.gcd_dvd_left g X)
      rwa [show A-g=B by omega] at this
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd hg (Nat.gcd_dvd_right ..)).trans
      (dvd_of_eq h'.gcd_eq_one))
  have h₁₀ : 1<Y := (show 1<p-1 by omega).trans_le (increasing.id_le _)
  have h₁₁ : g<Y := by
    by_contra! h
    rw [show g=Y by omega] at h₈
    exact h₁₀.ne (h₈.eq_one_of_dvd dvd_rfl).symm
  obtain ⟨m,hm⟩ := h₂
  have h₁₂ : X≤m := Nat.le_of_mul_le_mul_left
    (show X*X≤X*m by rw [←hm,←sq];exact prime_square_minimum hp hp₀) (by omega)
  have h₁₃ : Y∣m-g := by
    have h' := Nat.dvd_sub h₃ (dvd_mul_right Y m)
    rw [h₀,add_mul,one_mul] at hm
    rwa [show B-Y*m=m-g by omega] at h'
  obtain ⟨l,hl⟩ := h₁₃
  have h₁₄ : 0<l := Nat.pos_of_mul_pos_left (show 0<Y*l by omega)
  have h₁₅ : m=Y*l+g := by omega
  refine ⟨l,h₁₄,by omega,h₁₁,h₉,h₈,by rw [hm,h₁₅],?_⟩
  rw [h₁₅] at hm
  nlinarith only [h₇,hm,congrArg (fun t => t*g) h₀]

#print axioms gap_shape
end A211384Greedy
