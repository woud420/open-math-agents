import A211384ProngException

/-!
# A bound for the upper half-index independent of the scale

Put G=a(j+1)−a(j) and R=G(G−1).  In the nonconstant small-rise
alternative, the upper half-index gives descent, one of the two
exceptional pairs (H,G)=(1,3),(2,4), or a(j+1) ≤ R(R−G+3).
The last option requires G≥5 and therefore M(j+1)≥5.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem bound {K F G H : ℕ} (hF : 217≤F) (hG : 3≤G) (hH : 0<H)
    (hK : 2≤K) (h : K*H=F+H+2) (hd : F+G∣K*G*(G-1))
    (he : F+G≤G*(G-1)*((G-(H+2))+(H+2-G))) :
    let R := G*(G-1)
    F+G≤R*(R-G+3) ∧ 5≤G := by
  intro R
  rw [mul_assoc] at hd
  have h₀ : F+G≤K*R := Nat.le_of_dvd (Nat.mul_pos
    (by omega) (Nat.mul_pos (by omega) (by omega))) hd
  have h₁ : 2*G≤R := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left G (by omega)
  have h₂ : F+G≤R*(R-G+3) := by
    by_cases h₃ : K≤R-G+3
    · rw [mul_comm]
      exact h₀.trans (Nat.mul_le_mul_right R h₃)
    have h₄ : H≤R := by
      by_contra! hh
      have h₅ := Nat.mul_le_mul_left (K-1) (show R+1≤H by omega)
      rw [Nat.sub_mul K 1 (R+1),Nat.sub_mul K 1 H,one_mul,one_mul,mul_add,mul_one] at h₅
      omega
    exact he.trans (Nat.mul_le_mul_left R (by omega))
  refine ⟨h₂,?_⟩
  by_contra! h₃
  unfold R at h₂
  interval_cases G <;> norm_num at h₂ <;> omega

theorem quartic {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hq : ¬(j+1).Prime) :
    let F := a j
    let E := a (j+1)
    let G := E-F
    let R := G*(G-1)
    let H := scale p
    (Bad (j+1) ∧ Earlier (p^2)) ∨
      (H=1 ∧ G=3) ∨ (H=2 ∧ G=4) ∨ (5≤G ∧ E≤R*(R-G+3) ∧ E≤M (j+1)^4) := by
  intro F E G R H
  rcases upper_gap hp hj₀ hu hj hw hne hs hs' hq with hd|⟨h₀,h₁,h₂⟩
  · exact .inl hd
  have hp₀ : 3≤p := by omega
  have h₃ : 0<H := (scale_eq hp hp₀ hu).1
  rcases h₂ with ⟨h,h'⟩|h
  · have h₄ := Nat.le_of_dvd (by decide : 0<2) h'
    unfold H G E F at *
    omega
  have h₄ : 217≤F := (show 217≤a 25 by decide +kernel).trans (increasing.monotone hj₀)
  have h₅ : F+G=E := Nat.add_sub_of_le (increasing (show j<j+1 by omega)).le
  have h₆ := (bracket hp hp₀ hu hj hw hne hs hs').2.2.2.2
  obtain ⟨h₇,h₈⟩ := bound h₄ h₁ h₃ (mult_lower (by omega : 0<j) 2) h₆
    (by rw [h₅];exact h₀) (by rw [h₅];exact h)
  rw [h₅] at h₇
  refine Or.inr (Or.inr (Or.inr ⟨h₈,h₇,?_⟩))
  have h₉ : G≤M (j+1) := by
    have h' := greedy (j+1) (by omega)
    rw [Nat.add_sub_cancel] at h'
    exact h'
  have h₁₀ : R≤G^2 := by rw [sq];exact Nat.mul_le_mul_left G (Nat.sub_le G 1)
  have hG : 5≤G := h₈
  have := Nat.le_self_pow (by decide : (2:ℕ)≠0) G
  have h₁₁ : R-G+3≤G^2 := by omega
  exact h₇.trans ((Nat.mul_le_mul h₁₀ h₁₁).trans (by
    rw [←pow_add];exact Nat.pow_le_pow_left h₉ 4))

#print axioms bound
#print axioms quartic
end A211384Prong
