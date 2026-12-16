import A211384DilationGridCut

/-!
# Unconditional simultaneous cofactor constraints at every odd prime divisor
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384Prong A211384Edge

variable {m h b R j : ℕ}

theorem grid_descent (hp : h.Prime) (hh : 3≤h) (hd : 8≤h*m) (hv : mult 2 (h*m)=2)
    (hc : Cut h 2 m 2 2 b) (hb : 0 < b)
    (ha : a (h*m)=M (h*m) ∨ a (h*m)=2*M (h*m)) :
    3*h < 2*b ∧ (10≤h → 3*h < b) ∧
      ∀ j, 200 ≤ (2*h/19^j)*m → 217^j*(2*h/19^j) ≤ 4*b := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < h*m)
  have h₀ := drop_scale_small hh hd hv
  have h₁ : mult h m ≤ 2*b := by
    rcases ha with ha|ha
    · have ht := (hc.weaken hp (by decide) (by decide : 2*1 ∣ 2*2)).dvd
        hp hm (by omega) (by decide) hb (by simpa using ha) hv
      have := Nat.le_of_dvd (by omega : 0 < 1*b) ht
      omega
    exact Nat.le_of_dvd (by omega) (hc.dvd hp hm (by omega) (by decide) hb ha hv)
  refine ⟨by omega,fun hl => ?_,fun i hi => ?_⟩
  · have := drop_scale_six hl hd hv
    omega
  have := drop_power_floor hm hi hv
  omega

theorem grid_no_drop (hp : h.Prime) (hh : 3≤h) (hd : 8≤h*m) (hv : mult 2 (h*m)=2)
    (hc : Cut h 2 m 2 2 b) (hb : 0 < b)
    (hl : 2*b ≤ 3*h ∨ 10≤h ∧ b≤3*h ∨
      ∃ j, 200 ≤ (2*h/19^j)*m ∧ 4*b < 217^j*(2*h/19^j)) :
    mult 2 (h*m-1)=2 ∧ 2*a (h*m) ≤ 3*a (h*m-1) := by
  have ht (ha : a (h*m)=M (h*m) ∨ a (h*m)=2*M (h*m)) : False := by
    obtain ⟨h₀,h₁,h₂⟩ := grid_descent hp hh hd hv hc hb ha
    rcases hl with h|⟨h,h'⟩|⟨i,hi,hi'⟩
    · exact h₀.not_ge h
    · exact (h₁ h).not_ge h'
    exact hi'.not_ge (h₂ i hi)
  have hm := mult_lower (show 0<h*m-1 by omega) 2
  refine ⟨?_,le_of_not_gt (fun h => ht (low_multiplier (by omega) h))⟩
  by_contra! h
  exact ht (drop_two hd hv (by omega)).2.1

end A211384Global
#print axioms A211384Global.grid_descent
#print axioms A211384Global.grid_no_drop
