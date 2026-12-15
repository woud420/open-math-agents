import A211384ScaleDensity

/-!
# The small product forces a small increment

Let p be an odd prime and 2≤d<p. Write U=a(dp)/a(p), K=a(d),
G=a(d)−a(d−1). If U G≤K and G≥2, then the integer ratio
R=U a(d(p−1))/(K a(p−1)) is at least two and R G<U.
This gives 2 G²<K without requiring a bad index.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p r : ℕ}

theorem row_bound (hp : 3≤p) (hp' : p.Prime) (hd : 2≤d) (hl : d<p)
    (hh : 2≤a d-a (d-1)) (hg : mult d p*(a d-a (d-1))≤a d) :
    let R := rowRatio d p
    let G := a d-a (d-1)
    2≤R ∧ R*G<mult d p ∧ R*G^2<a d := by
  intro R G
  have h₀ := ratio_step hp hp' hd hg
  have h₁ := row_pos hp hp' (by omega : 0<d-1)
  change rowRatio (d-1) p<R at h₀
  have h₂ := (Nat.mul_le_mul_left (mult d p) hh).trans hg
  rw [mul_two] at h₂
  have h₃ := mult_lower hp'.pos d
  have h₄ := product_step hd hp hp' hl (by omega)
  have h₅ := Nat.mul_le_mul_left R hg
  rw [←mul_assoc,row_identity hp hp' d] at h₅
  have h₆ : R*G≤mult d (p-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<mult d p)
    rw [←mul_assoc,mul_comm (mult d p)]
    exact h₅
  have h₇ := h₆.trans_lt h₄
  refine ⟨by omega,h₇,?_⟩
  rw [sq,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h₇ (show 0<G from by unfold G;omega)).trans_le hg

theorem chain_bound (hp : 3≤p) (hp' : p.Prime) (hd : 2≤d) (hl : d<p)
    (hr : 0<r) (hr' : r≤d)
    (hs : ∀ i, r < i → i ≤ d → mult i p*(a i-a (i-1))≤a i)
    (hh : 2≤a d-a (d-1)) (hg : mult d p*(a d-a (d-1))≤a d) :
    (1+(d-r))*(a d-a (d-1))^2<a d := by
  have h₀ := row_pos hp hp' hr
  have h₁ := ratio_chain hp hp' hr hr' hs
  have h₂ := (row_bound hp hp' hd hl hh hg).2.2
  exact (Nat.mul_le_mul_right _ (show 1+(d-r)≤rowRatio d p by omega)).trans_lt h₂

theorem balance_descent (hd : 26≤d) (hc : ¬d.Prime) (hp : 3≤p) (hp' : p.Prime)
    (hl : d<p) (hg : mult d p*(a d-a (d-1))≤a d)
    (hs : a d≤2*(a d-a (d-1))^2) : Bad d ∧ Earlier (d*p) := by
  have h₀ := increasing (by omega : d-1<d)
  have h₁ : a d=a (d-1)+1 := by
    by_contra! h
    obtain ⟨h₂,_,h₃⟩ := row_bound hp hp' (by omega : 2≤d) hl (by omega) hg
    exact hs.not_gt ((Nat.mul_le_mul_right _ h₂).trans_lt h₃)
  have h₂ : Bad d := ⟨by omega,hc,by omega,by omega,h₁⟩
  have h₃ : d<d*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
  exact ⟨h₂,d,h₃,h₂⟩

end A211384Global
#print axioms A211384Global.row_bound
#print axioms A211384Global.balance_descent
