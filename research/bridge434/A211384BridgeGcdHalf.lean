import A211384BridgeGcdFine
import A211384BridgePowerHalf
import A211384ABCFine

/-!
# A small common divisor at the upper half-index
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2300000
set_option exponentiation.threshold 10000000000000

theorem small_gcd_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q : ℕ, q.Prime → p+1=2*q →
        let X := a p
        let Y := a (p-1)
        let E := a q
        let A := a (p^2)
        let B := a (p^2-1)
        A < mass (A*B) (X*Y) 5 ^ 10000000000000 ∨
          ∃ H G P R D : ℕ, Covered p H G P R D ∧
            let c := E.gcd Y
            let g := (E/c).gcd (H+1)
            g ∣ c ∧ (c^4000≤H → E^500 < X^293*(c*g)^250) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [covered,h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2)),eventually_ge_atTop 5]
    with p hw ht hl hp₀ hp hu q hq hpq X Y E A B
  by_cases hm : A < mass (A*B) (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  have hm' : ¬large_five p := fun h' => hm (h'.trans_le
    (Nat.pow_le_pow_right (mass_pos ..) (by decide : 20000≤10000000000000)))
  obtain ⟨H,G,P,R,D,hw⟩ := (hw hp hu).resolve_left hm'
  have h₀ : L p ≤ L X := lmono hp.pos (increasing.id_le p)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy : 0<Y := A211384ABC.pos _ (by omega)
  have hq₀ : 3≤q := by omega
  obtain ⟨N,D',K,Z,_,_,hn,hn',_,hx₁,hx₂,hd,hd',_,_,_,hv,_,_⟩ :=
    fine_scale hx hy hw.hh hw.ha hw.hb (ht.trans h₀) (hl.trans h₀) hm
      (m:=1) (by rw [one_pow];exact hw.hh.le)
  have he := OMA.A211384.prime_increment q hq₀ hq
  have hy : a (q-1) < a (p-1) := increasing (by omega)
  obtain ⟨W,hK⟩ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hK
  have hK' : 1<W := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a (q-1)) hn
    rw [one_mul] at this
    omega
  have hf := term_dvd (show q ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [hw.hb] at hf
  have hE := (show 1<q by omega).trans_le (increasing.id_le q)
  have hX : a p + W=W*a q+1 := by rw [hx,hK,he];ring
  have h₁ := hw.toEarly.shared_size hw.high hK' hE hX (by rw [show a p-1=a (p-1) by omega];exact hf)
  rw [show a p-1=a (p-1) by omega] at h₁
  refine .inr ⟨H,G,P,R,D,hw,h₁.1,?_⟩
  intro hc
  have h₂ := SharedHalf.fine hw.hh hw.high hx hK' hE hX hf rfl hc hd hd' hn' hx₂
    (by rw [hv];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _) hw.avoid
  exact (h₁.2.resolve_left h₂.1.not_ge).resolve_left h₂.2.not_ge

#print axioms small_gcd_half

end A211384Bridge
