import A211384BridgeRelations
import A211384ABCThin

/-!
# A forbidden neighborhood of rational cubic growth

If the multiplicity-five product is small, the multiplier H is near
the cube root of X on a logarithmic scale. At the finer scale H²
the number 2X is separated from every small rational multiple of H³.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 25000

def Avoid (X H : ℕ) : Prop :=
  ∀ u v m : ℕ, 0 < u → 0 < v → u ≤ m → v ≤ m → m^100 ≤ H →
    2*v*X + m*H^2 < u*H^3 ∨ u*H^3 + m*H^2 < 2*v*X

theorem separated_cubic {X H G I D : ℕ} (hh : 2^100 ≤ H)
    (hd : 0 < D) (hd' : D^100 ≤ H) (hg : H^2-1 = G*D)
    (hi : 2*X+H=G*I+1) (hs : Separated H I) : Avoid X H := by
  intro u v m hu hv hu' hv' hm
  have hh' : 5 ≤ H := by omega
  have hg' : H^2 = G*D+1 := by
    have := Nat.pow_le_pow_left hh' 2
    omega
  have hp : 0 < G := Nat.pos_of_mul_pos_right (b:=D) (by nlinarith only [hg',hh'])
  have hb : (2*m*D)^25 ≤ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [←pow_mul,show 25*4=100 by decide,mul_pow,mul_pow]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hh hm) hd')
      (by rw [←sq,←pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have h₀ : v ≤ 2*m*D := hv'.trans ((Nat.le_mul_of_pos_left m (by decide)).trans
    (Nat.le_mul_of_pos_right _ hd))
  have h₁ : u*D ≤ 2*m*D := Nat.mul_le_mul_right D (by omega)
  by_contra! he
  obtain ⟨he₁,he₂⟩ := he
  have ht : G*(v*I)+u*H^3+v = 2*v*X + v*H + G*(u*D*H)+u*H := by
    linear_combination u*H*hg' - v*hi
  have hk : m*H^2 + m*H + m*H + m ≤ G*(2*m*D) := by
    rw [show G*(2*m*D) = 2*m*(G*D) by ring]
    have h₃ : H^2+H+H+1 ≤ 2*(G*D) := by nlinarith only [hh',hg']
    simpa only [mul_add,mul_one,mul_left_comm m 2,←mul_assoc] using Nat.mul_le_mul_left m h₃
  have h₃ : v*H ≤ m*H := Nat.mul_le_mul_right _ hv'
  have h₄ : u*H ≤ m*H := Nat.mul_le_mul_right _ hu'
  rcases le_total (u*D*H) (v*I) with h|h
  · have hl : v*I ≤ u*D*H+2*m*D := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [mul_add]
      omega
    exact hs _ _ (v*I-u*D*H) _ (Nat.mul_pos hu hd) hv h₁ h₀ (by omega) hb (.inl (by omega))
  · have hl : u*D*H ≤ v*I+2*m*D := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [mul_add]
      omega
    exact hs _ _ (u*D*H-v*I) _ (Nat.mul_pos hu hd) hv h₁ h₀ (by omega) hb (.inr (by omega))

theorem avoid_cubic :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      ∀ H : ℕ, A = X*(Y*H+1) →
        A < mass (A*B) (X*Y) 5 ^ 20000 ∨ (X^32 < H^100 ∧ H^100 < X^35 ∧ Avoid X H) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [distribution,
    h.eventually (eventually_ge_atTop (heightThreshold (1/20000) : ℝ)),
    h.eventually (eventually_ge_atTop (4*(heightThreshold (1/1000) : ℝ))),
    h.eventually (eventually_ge_atTop (50000*L 2)),eventually_ge_atTop ((2^100)^4),
    eventually_ge_atTop 3] with p hd ht ht' hl hp₀ hp3 hp hu
  intro X Y A B H ha
  by_cases hm : A < mass (A*B) (X*Y) 5 ^ 20000
  · exact Or.inl hm
  have h₅ : ¬A < mass (A*B) (X*Y) 5 ^ 1000 := fun h₅ => hm
    (h₅.trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  obtain ⟨J,g,Q,S,N,hj,hb,hr⟩ := (hd hp hu).2.2.resolve_left h₅
  have hx : 0 < X := pos _ hp.pos
  have hy : 0 < Y := pos _ (by omega)
  have he : H = J := Nat.eq_of_mul_eq_mul_left hy
    (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hx (ha.symm.trans hj)))
  subst J
  have hh : 2^100 ≤ H := by
    by_contra! he
    have hi := Nat.pow_le_pow_left (hp₀.trans (increasing.id_le p)) 32
    rw [← pow_mul] at hi
    exact hr.lower.not_ge ((Nat.pow_le_pow_left he.le _).trans
      ((Nat.pow_le_pow_right (by decide : 0 < (2^100:ℕ)) (by decide : 100 ≤ 4*32)).trans hi))
  have h₀ : L p ≤ L X := lmono hp.pos (increasing.id_le p)
  have h₁ := lmono (pow_pos hx 32) hr.lower.le
  rw [lpow,lpow] at h₁
  norm_num at h₁
  have h₂ := lpos (by decide : 1 < (2:ℕ))
  change 4*(heightThreshold (1/1000) : ℝ) ≤ L p at ht'
  change 50000*L 2 ≤ L p at hl
  obtain ⟨P,R,D,_,hR,hD,hU,hG,hS⟩ := thin_residual hr.hx hy (by omega) ha hb
    (ht.trans h₀) (hl.trans h₀) hm
  let G := radical (Nat.gcd (X*Y) ((Y*H+1)*(X*H+1)))
  have hG' : X^64 < G^100 := by
    have ht₀ : (heightThreshold (1/1000) : ℝ) ≤ L X := by linarith only [ht',hl,h₀,h₂]
    exact ((window hr.hx hy (by omega) ha hb ht₀
      (by linarith only [hl,h₀,h₂])).2.resolve_left h₅).2.2
  have h₃ : Residual X Y H G P R D := ⟨hr.hx,hr.hh,hr.lower,hr.upper,hG',
    (rad_dvd _).trans (Nat.gcd_dvd_left ..),hR,hD,hU,hG,
    (Nat.pow_le_pow_right (Nat.mul_pos hR hD) (by decide : 10 ≤ 100)).trans_lt hS⟩
  obtain ⟨_,_,_,_,I,_,_,hi,hs,_⟩ := h₃.relations (by omega)
    (by linarith only [h₀,h₁,h₂,ht',hl]) (by linarith only [h₀,h₁,h₂,hl])
  exact .inr ⟨hr.lower,hr.upper,separated_cubic hh hD
    ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D hR) 100).trans hS.le) hG hi hs⟩

#print axioms avoid_cubic

end A211384Bridge
