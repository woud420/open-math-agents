import A211384GreedyRiseNeighbor

/-!
# An earlier width test for the exceptional square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem neighbor_width {e D : ℕ} (he : 18∣e) (he₀ : 0<e) (hd : 2≤D)
    (hb : e^2+D∣D*(2*D+e-2)) : 39*e<50*D := by
  have h₀ := twice_neighbor he he₀ hd hb
  have h₁ : D*(2*D+e-2)≤D*(2*D+e) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  by_contra! hn
  have h₂ := Nat.mul_le_mul hn (show 50*(2*D+e)≤128*e by omega)
  nlinarith only [h₀,h₁,h₂,hd]

theorem special_width {p : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (hs : special p) :
    let Y := a (p-1)
    let P := a (p+1)
    let D := P-Y
    let G := P.gcd Y
    1521*Y<2500*D^2 ∧ 39*P<128*G*D ∧ D≤M (p+1)+1 ∧ 324∣Y := by
  intro Y P D G
  obtain ⟨e,he,hy,he₀,hd,hb⟩ := special_neighbor hp hp₀ hs
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := increasing (show p<p+1 by omega)
  have h₂ : P=Y+D := by unfold D P Y;omega
  change Y=e^2 at hy
  change P∣D*(2*D+e-2) at hb
  change 2≤D at hd
  have h₃ := neighbor_width he he₀ hd (by rwa [←hy,←h₂])
  have h₅ : 0<P := by omega
  have h₆ : P∣Y*(2*D+e-2) := by
    apply (Nat.dvd_add_left hb).mp
    rw [←add_mul,←h₂];exact dvd_mul_right ..
  have h₇ : missing P Y ≤ 2*D+e-2 :=
    Nat.le_of_dvd (by omega) ((lift_iff h₅).mp h₆)
  have h₈ : G*missing P Y=P := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₉ : 0<G := Nat.gcd_pos_of_pos_left _ h₅
  have h₁₀ := Nat.mul_lt_mul_of_pos_left
    (by omega : 39*missing P Y<128*D) h₉
  have h₁₁ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel] at h₁₁
  refine ⟨?_,?_,by unfold D P Y;omega,by rw [hy];exact pow_dvd_pow_of_dvd he 2⟩
  · rw [hy]
    nlinarith only [Nat.pow_lt_pow_left h₃ (by decide : 2≠0)]
  nlinarith only [h₁₀,h₈]

theorem width_descent {p k z : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (hk : 2≤k)
    (hu : Bad (k*p^2)) (hd : p^2-1∣k*p^2-1) (hz : z^2+1<37*a p)
    (hs : cost ((k-1)*p^2) (p^2-1)+1 < (a (p-1)+a p+z+1)*a (p^2))
    (he : 2500*(M (p+1)+1)^2≤1521*a (p-1) ∨
      128*(a (p+1)).gcd (a (p-1))*(M (p+1)+1)≤39*a (p+1) ∨ ¬324∣a (p-1)) :
    Bad (p^2) ∧ Earlier (k*p^2) := by
  apply cost_square_descent hp hp₀ hk hu hd hz hs
  intro h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := special_width hp hp₀ h
  rcases he with h'|h'|h'
  · exact h₀.not_ge ((Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left h₂ 2)).trans h')
  · exact h₁.not_ge ((Nat.mul_le_mul_left _ h₂).trans h')
  exact h' h₃

#print axioms special_width
#print axioms width_descent
end A211384Greedy
