import A211384Track20Third

/-!
# Restrictions on every divisor of a saturated cofactor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth A211384Bit19

/-- At every divisor r of l, saturation forces Q_r(p) to lie on the
divisor lattice of a(l) and to be divisible by a(r). -/
theorem saturated_divisor (h : Aligned n p q l V) (he : V=a l)
    (hd : r∣l) : a r∣mult r p ∧ mult r p∣a l := by
  obtain ⟨s,hs⟩ := hd
  rw [mul_comm] at hs
  have hr := Nat.pos_of_dvd_of_pos (show r∣l by rw [hs];exact dvd_mul_left ..) h.size
  obtain ⟨z,_,hz,hz'⟩ := h.divisor_factor he hs hr
  rw [hz,hs,mult_eq s r,hz']
  exact ⟨dvd_mul_left ..,by rw [mul_right_comm];exact dvd_mul_right ..⟩

/-- A prime quotient along a proper split leaves no slack for growth
at the smaller scale. -/
theorem split_prime (h : Aligned n p q l V) (he : V=a l)
    (hl : l=s*r) (hs : 2≤ s) (hr : 0<r) (ht : (mult s r).Prime) :
    mult r p=a r ∧ (r≤2 ∨ 101<r) := by
  obtain ⟨z,_,hz,hz'⟩ := h.divisor_factor he hl hr
  have hb := hs.trans (mult_lower (Nat.mul_pos hr h.left.pos) s)
  have hd : mult s (r*p)∣mult s r := by rw [hz'];exact dvd_mul_left ..
  have hh := ((Nat.dvd_prime ht).mp hd).resolve_left (by omega)
  have hz₀ := Nat.eq_of_mul_eq_mul_right ht.pos (show z*mult s r=1*mult s r by
    rw [one_mul,←hh];exact hz'.symm.trans hh.symm)
  rw [hz₀,one_mul] at hz
  refine ⟨hz,?_⟩
  by_contra! hh'
  have := small_growth (show 3≤r by omega) hh'.2 (by have := h.limits.1;omega : 600≤p)
  rw [mult_eq,hz] at this
  omega

theorem split_surplus (h : Aligned n p q l V) (he : V=a l)
    (hl : l=s*r) (hs : 2≤ s) (hr : 0<r) (ht : 600≤p → a r*a p<a (r*p)) :
    ¬(mult s r).Prime := by
  intro hh
  have hx := ht (by have := h.limits.1;omega)
  rw [mult_eq,(h.split_prime he hl hs hr hh).1] at hx
  omega

/-- At any intermediate scale a small doubling forces a later jump
large enough to be seen at the saturated endpoint. -/
theorem split_binary (h : Aligned n p q l V) (he : V=a l)
    (hr : 0<r) (hx : x≤ mult r p) (hy : y*a (4*(r*p))≤a (l*p))
    (ht : a l≤y*(292*x)) : 5≤ mult 2 (r*p) := by
  by_contra! hh
  have hs := h.limits.1.trans_le (Nat.le_mul_of_pos_left p hr)
  have h₀ := after_low (show 600≤r*p by omega) (by omega)
  have h₁ := h₀.trans (increasing (show 4*(r*p)-1<4*(r*p) by omega))
  have hd := (h.saturated_divisor he (dvd_refl l)).2
  have h₂ := Nat.le_of_dvd (pos l h.size) hd
  rw [mult_eq l p] at hy
  have h₃ := (hy.trans (Nat.mul_le_mul_right _ (h₂.trans ht)))
  rw [mul_assoc y,mul_assoc 292] at h₃
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (Nat.pos_of_mul_pos_right
    (show 0<y*(292*x) from (pos _ h.size).trans_le ht))
  have h₅ := Nat.mul_le_mul_left 292 (Nat.mul_le_mul_right (a p) hx)
  rw [←mult_eq] at h₅
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.saturated_divisor
#print axioms A211384Reflect19.Aligned.split_prime
#print axioms A211384Reflect19.Aligned.split_surplus
#print axioms A211384Reflect19.Aligned.split_binary
