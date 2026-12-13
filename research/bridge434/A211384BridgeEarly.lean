import A211384BridgeWindow
import A211384ABCEarly
import A211384SixthCompare

/-!
# Earlier terms in the exceptional multiplicity-five case

A square divisor of any term inherited at p−1 consumes part of the
same bound as square divisors of the multiplier. This also holds for
their least common multiple. The multiplier determines the prime.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 30000

private theorem square_loss {u x : ℕ} (hx : 0 < x) (hu : u^2 ∣ x) :
    L u ≤ L x - L (radical x) := by
  have h₀ := loss_mono hx hu
  have h₁ : 0 < u := Nat.pos_of_ne_zero (by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0),zero_dvd_iff] at hu
    omega)
  rw [rad_pow u (by decide : 0 < 2),lpow] at h₀
  norm_num at h₀
  linarith only [h₀,rad_le h₁]

structure Early (p H : ℕ) : Prop where
  large : 200*L 2 ≤ L H
  tall : (heightThreshold (1/1000) : ℝ) ≤ L H
  lower : 332*L (a p) < 1000*L H
  upper : 999*L H < 334*L (a p)
  twist : ∃ D J K C F : ℕ, Twisted H (a p) D J K C F
  squares : ∀ u v : ℕ, u^2 ∣ a p * a (p-1) → v^2 ∣ H → (u*v)^200 < H

theorem Early.unique {p q H : ℕ} (hp : Early p H) (hq : Early q H) : p=q := by
  obtain ⟨_,_,_,_,_,t⟩ := hp.twist
  obtain ⟨_,_,_,_,_,s⟩ := hq.twist
  exact increasing.injective (t.fixed_multiplier s hp.large hp.tall)

theorem Early.inherited {p H d u v : ℕ} (h : Early p H) (hd : d ∣ p-1)
    (hu : u^2 ∣ a d) (hv : v^2 ∣ H) : (u*v)^200 < H :=
  h.squares u v ((hu.trans (term_dvd hd)).trans (dvd_mul_left ..)) hv

theorem early :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      ∀ H : ℕ, A = X*(Y*H+1) →
        A < mass (A*B) (X*Y) 5 ^ 20000 ∨ Early p H := by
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
  have hh' : 1 < H := by omega
  obtain ⟨hloss,hhi,hlo⟩ := early_loss hr.hx hy hh' ha hb (ht.trans h₀) (hl.trans h₀) hm
  refine .inr ⟨by linarith only [hl,h₀,hlo,h₂], by linarith only [ht',h₀,h₁,hl,h₂],
    hlo,hhi,?_,?_⟩
  · obtain ⟨T,Z,C,F,_,_,_,_,htz,_,hu,hv⟩ :=
      A211384Sixth.split hr.hx hh' ((rad_dvd _).trans (Nat.gcd_dvd_left ..)) hU hG
    refine ⟨D,T,Z,C,F,hh',hr.upper.le,hr.lower.le,hD,
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D hR) _).trans hS.le,
      by rw [htz]; exact hS.le,?_,?_⟩
    · change D*((X-1)*H+1) = _
      rw [show X - 1 = Y by have := hr.hx; omega, hu,mul_assoc (H-1)]
    · exact hv.trans (mul_assoc ..)
  · intro u v hu hv
    by_contra! hn
    have h₃ := lmono (by omega) hn
    have huv : 0 < u*v := Nat.pos_of_ne_zero (fun he => by
      rw [he,zero_pow (by decide : 200 ≠ 0)] at hn
      omega)
    rw [lpow,lmul (Nat.pos_of_mul_pos_right huv) (Nat.pos_of_mul_pos_left huv)] at h₃
    norm_num at h₃
    linarith only [h₃,hloss,square_loss (Nat.mul_pos hx hy) hu,square_loss (by omega) hv]

#print axioms early
#print axioms Early.inherited
#print axioms Early.unique

end A211384Bridge
