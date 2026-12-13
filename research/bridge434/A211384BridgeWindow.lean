import A211384BridgeShift
import A211384ABCResidual
import A211384SixthTwist
import A211384SixthSplit
import A211384SixthInterval

/-!
# Multiplicity five and the exceptional coefficients

At prime-square unit steps above a fixed threshold, either the product
of new primes of multiplicity at most five is large, or a pair of
sixth powers with strictly constrained coefficients occurs.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

structure Residual (X Y H G P R D : ℕ) : Prop where
  hx : X = Y+1
  hh : 3456 ≤ H
  lower : X^32 < H^100
  upper : H^100 < X^35
  common : X^64 < G^100
  dvd : G ∣ X*Y
  pos : 0 < R
  posD : 0 < D
  product : (Y*H+1)*(X*H+1) = G*P^6*R
  shared : H^2-1 = G*D
  small : (R*D)^10 < H

theorem Residual.twist {X Y H G P R D : ℕ} (h : Residual X Y H G P R D) :
    ∃ J K C F : ℕ, 0<J ∧ 0<K ∧ 0<C ∧ 0<F ∧ J*K=R*D ∧ C*F=P ∧
      D*(Y*H+1)=(H-1)*J*C^6 ∧ D*(X*H+1)=(H+1)*K*F^6 ∧
      (∀ t : ℕ, J*K ≠ t^2) ∧ (∀ t : ℕ, J^2*K ≠ t^3) := by
  obtain ⟨J,K,C,F,hJ,hK,hC,hF,hjk,hcf,hu,hv⟩ :=
    A211384Sixth.split h.hx (by have := h.hh; omega) h.dvd h.product h.shared
  exact ⟨J,K,C,F,hJ,hK,hC,hF,hjk,hcf,hu,hv,
    A211384Sixth.obstruction h.hx h.hh h.lower h.upper hJ hK h.posD
      (by rw [hjk]; exact Nat.le_mul_of_pos_left _ h.pos)
      (by rw [hjk]; exact h.small) hu hv⟩

theorem distribution :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      X^2 < A ∧ A < mass (A*B) (X*Y) 6 ^ 45 ∧
        (A < mass (A*B) (X*Y) 5 ^ 1000 ∨
         ∃ H G P R D, A = X*(Y*H+1) ∧ B = Y*(X*H+1) ∧ Residual X Y H G P R D) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [A211384Vaughan.prime_square_strict,eventual_window,
    h.eventually (eventually_ge_atTop (heightThreshold (1/1000) : ℝ)),
    h.eventually (eventually_ge_atTop (5000*L 2)),eventually_ge_atTop (3456^4),
    eventually_ge_atTop 3] with p hs hw ht hl hp₀ hp3 hp hu
  intro X Y A B
  obtain ⟨H,hH,ha,hb,h₆,h₅⟩ := hw hp hu (hs hp)
  refine ⟨hs hp,h₆,?_⟩
  by_cases hm : A < mass (A*B) (X*Y) 5 ^ 1000
  · exact Or.inl hm
  obtain ⟨h₁,h₂,h₃⟩ := h₅.resolve_left hm
  have hh : 3456 ≤ H := by
    by_contra! he
    have hi := Nat.pow_le_pow_left (hp₀.trans (increasing.id_le p)) 32
    rw [← pow_mul] at hi
    exact h₁.not_ge ((Nat.pow_le_pow_left he.le _).trans
      ((Nat.pow_le_pow_right (by decide : 0 < (3456:ℕ)) (by decide : 100 ≤ 4*32)).trans hi))
  have hx : X = Y+1 := OMA.A211384.prime_increment _ hp3 hp
  have hy : 0 < Y := pos _ (by omega)
  have h₀ := lmono hp.pos (increasing.id_le p)
  obtain ⟨P,R,D,_,hr,hd,he,hg,hm'⟩ := residual hx hy hH ha hb (ht.trans h₀) (hl.trans h₀) hm
  exact Or.inr ⟨H,_,P,R,D,ha,hb,hx,hh,h₁,h₂,h₃,(rad_dvd _).trans (Nat.gcd_dvd_left ..),
    hr,hd,he,hg,hm'⟩

theorem exceptional_count :
    ∃ p₀ : ℕ, ∀ T : ℕ, 3456 ≤ T → ∀ s : Finset ℕ,
      (∀ p ∈ s, p₀ ≤ p ∧ p.Prime ∧ a (p^2) = a (p^2-1)+1 ∧
        mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 1000 ≤ a (p^2) ∧
        ∃ H : ℕ, T < H ∧ H ≤ 2*T ∧ a (p^2) = a p*(a (p-1)*H+1)) →
      s.card^4 ≤ 8192*T := by
  obtain ⟨p₀,h₀⟩ := eventually_atTop.1 distribution
  refine ⟨p₀,?_⟩
  intro T ht s hs
  rw [← Finset.card_image_of_injective s increasing.injective]
  apply A211384Sixth.interval ht
  intro X hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hb,hp',hu,hm,H,h₁,h₂,ha⟩ := hs p hp
  obtain ⟨J,G,P,R,D,hj,_,hr⟩ := (h₀ p hb hp' hu).2.2.resolve_left hm.not_gt
  have hp₁ : 0 < a p := pos _ hp'.pos
  have hp₂ : 0 < a (p-1) := pos _ (by have := hp'.two_le; omega)
  have he : H = J := Nat.eq_of_mul_eq_mul_left hp₂
    (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hp₁ (ha.symm.trans hj)))
  subst J
  exact ⟨_,H,G,P,R,D,hr.hx,h₁,h₂,hr.lower,hr.upper,hr.dvd,hr.product,hr.shared,hr.small⟩

#print axioms exceptional_count
#print axioms Residual.twist
#print axioms distribution

end A211384Bridge
