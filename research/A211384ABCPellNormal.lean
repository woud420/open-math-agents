import A211384ABCPellData
import A211384BoxDepressed

/-!
# Normalizing the cubic factors of the stopping roots

For fixed coefficients, replacing P by T=3aP+bc gives the
depressed cubic 27a²F=T³−3QT+R. The effective abc estimate
for the latter applies as P tends to infinity.
-/

namespace A211384ABC
open Filter

set_option maxHeartbeats 1800000

private theorem normal_sign {P D F Q R T Z : ℕ} {v r : ℤ}
    (hp : 3*Q+R<P) (hd : 0<D) (ht : 2*P≤T) (ht' : T≤Z*P)
    (hv : F=v.natAbs) (hr : R=r.natAbs)
    (he : (D:ℤ)*v+3*Q*T=(T:ℤ)^3+r) :
    0<F ∧ F≤2*Z^3*P^3 ∧ (D*F+3*Q*T+R=T^3 ∨ D*F+3*Q*T=T^3+R) := by
  have h₀ : 0<T := by omega
  have h₁ : 3*Q*T+R<T^3 := by
    have h₂ := Nat.mul_lt_mul_of_pos_right (hp.trans_le (show P≤T by omega)) h₀
    have h₃ := Nat.le_mul_of_pos_right R h₀
    rw [add_mul] at h₂
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right h₀ (by decide : 2≤3))
    rw [sq]
    omega
  have h₂ : (3:ℤ)*Q*T+R<T^3 := by exact_mod_cast h₁
  have h₃ : 0<v := pos_of_mul_pos_right (show 0<(D:ℤ)*v by omega) (by positivity)
  have h₄ : (F:ℤ)=v := by omega
  have h₅ : D*F+3*Q*T+R=T^3 ∨ D*F+3*Q*T=T^3+R := by
    rcases le_total r 0 with hr'|hr'
    · left
      apply Int.ofNat_inj.mp
      push_cast
      rw [h₄]
      omega
    right
    apply Int.ofNat_inj.mp
    push_cast
    rw [h₄]
    omega
  have h₆ := Nat.pow_le_pow_left ht' 3
  rw [mul_pow] at h₆
  refine ⟨by omega,(Nat.le_mul_of_pos_left F hd).trans ?_,h₅⟩
  rw [mul_assoc]
  omega

theorem normal_eventual {a b e f : ℤ} {c : ℕ} (hc : 0<c)
    (ha : 0<a) (hb : 0≤b) (hq : 0<cubicQ a b e)
    (hr : cubicR a b e f ≠ 0) (hs : cubicR a b e f ^ 2 < 4 * cubicQ a b e ^ 3) :
    ∀ᶠ P : ℕ in atTop,
      let F := (orbitCubic a b e f P c).natAbs
      0<F ∧ P^7 < mass F 1 1 ^ 8 := by
  let Q := (cubicQ a b e*(c:ℤ)^2).natAbs
  let r := cubicR a b e f*(c:ℤ)^3
  let R := r.natAbs
  let D := (27*a^2).natAbs
  let Z := 3*a.natAbs+b.natAbs*c
  have hQ₀ : 0<cubicQ a b e*(c:ℤ)^2 := by positivity
  have hQ : (Q:ℤ)=cubicQ a b e*(c:ℤ)^2 := by unfold Q; omega
  have hr₀ : r≠0 := mul_ne_zero hr (by positivity)
  have hD : (D:ℤ)=27*a^2 := by
    have : 0<27*a^2 := by positivity
    unfold D
    omega
  have hD₀ : 0<D := by unfold D; exact Int.natAbs_pos.mpr (by positivity)
  have hZ : 2≤Z := by unfold Z; omega
  have hZ' := (Nat.le_self_pow (by decide : 3≠0) Z)
  have hR : 0<R := Int.natAbs_pos.mpr hr₀
  have hne : R^2 ≠ 4*Q^3 := by
    apply ne_of_lt
    have h : (R:ℤ)^2=r^2 := by
      rcases show (R:ℤ)=r ∨ (R:ℤ) = -r by unfold R; omega with h|h
      · rw [h]
      rw [h,neg_sq]
    have hi : (R:ℤ)^2 < 4*(Q:ℤ)^3 := by
      rw [h,hQ]
      unfold r
      linear_combination (c:ℤ)^6*hs
    exact_mod_cast hi
  filter_upwards [depressed_eventual (hZ.trans hZ') (show 0<Q by omega) hR hD₀ hne,
    eventually_gt_atTop (3*Q+R)] with P h hp F
  let T := 3*a.natAbs*P+b.natAbs*c
  have ht : 2*P≤T := (Nat.mul_le_mul_right P (show 2≤3*a.natAbs by omega)).trans
    (Nat.le_add_right ..)
  have ht' : T≤Z*P := by
    unfold T Z
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
  have ht₀ : (T:ℤ)=3*a*P+b*c := by
    unfold T
    push_cast
    rw [abs_of_pos ha,abs_of_nonneg hb]
  have he : (D:ℤ)*orbitCubic a b e f P c+3*Q*T=(T:ℤ)^3+r := by
    rw [hD,hQ,ht₀]
    unfold orbitCubic r cubicQ cubicR
    ring
  obtain ⟨hf,hf',he'⟩ := normal_sign hp hD₀ ht ht' (show F = _ from rfl) rfl he
  exact ⟨hf,h F T hf hf' ht (ht'.trans (Nat.mul_le_mul_right _ hZ')) he'⟩

end A211384ABC

#print axioms A211384ABC.normal_eventual
