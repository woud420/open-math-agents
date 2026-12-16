import A211384DilationPowerGcd

/-!
# No low product from a prime two places back and predecessor of the form 2^k r through k = 4
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y q j r n : ℕ}

theorem LightPair.exclude_tail (h : LightPair x y) (ho : y≤x)
    (hy : 50 ≤ y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a x=q^j) (hp : (y-2).Prime)
    (hr : r.Prime) :
    y≠2*r+1 ∧ y≠4*r+1 ∧ y≠8*r+1 ∧ y≠16*r+1 := by
  obtain ⟨h₀,h₁⟩ := h.no_safe_tail ho (by omega) hg hq ha hp hr
  refine ⟨h₀,h₁,?_⟩
  suffices y=8*r+1 ∨ y=16*r+1 → False by exact ⟨fun h => this (.inl h),fun h => this (.inr h)⟩
  intro he
  have h₂ : ¬3∣r := fun h => ((Nat.dvd_prime hr).mp h).elim (by omega) (by omega)
  have h₃ : ¬3∣y-2 := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₄ : 3∣y := by
    have hb : ¬3∣y-1 := by
      rcases he with he|he
      · rw [he,Nat.add_sub_cancel]
        exact fun hh => h₂ ((Nat.prime_three.dvd_mul.mp hh).resolve_left (by decide))
      rw [he,Nat.add_sub_cancel]
      exact fun hh => h₂ ((Nat.prime_three.dvd_mul.mp hh).resolve_left (by decide))
    omega
  have h₅ := (h.power_four ho hg hq ha h₄ (by omega)).2
  have h₆ := (Nat.le_of_dvd (by omega : 0 < incrementAt y) h₅).trans
    (Nat.le_mul_of_pos_left _ (incrementAt_pos (show 0<x by omega)))
  rcases he with he|he
  · have hc := A211384Edge.cover_pow_prime hr 2
    rw [show 2^2=4 by decide,show mult 2 4=3 by decide] at hc
    have h₇ := (h.prime_cover ho (by omega) hg hq ha hp (by omega) (by decide : 0<3) hc).1
    omega
  have hc := A211384Edge.cover_pow_prime hr 3
  rw [show 2^3=8 by decide,show mult 2 8=4 by decide +kernel] at hc
  have h₇ := (h.prime_cover ho (by omega) hg hq ha hp (by omega) (by decide : 0<4) hc).1
  omega

theorem prime_tail_descent (hy : 50≤y) (hc : ¬y.Prime) (ho : y≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hq : q.Prime) (ha : a x=q^j) (hp : (y-2).Prime)
    (hr : r.Prime) (he : y=2*r+1 ∨ y=4*r+1 ∨ y=8*r+1 ∨ y=16*r+1) :
    Bad y ∧ Earlier n := by
  have h₀ := increasing (show y-1<y by omega)
  have h₁ : incrementAt y ≤ 1 := by
    by_contra! hg
    have h₂ := incrementAt_pos (show 0<x by omega)
    have h : LightPair x y := ⟨by omega,by omega,hg.trans_le
      (Nat.le_mul_of_pos_left _ h₂),
      (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    obtain ⟨h₃,h₄,h₅,h₆⟩ := h.exclude_tail ho hy hg hq ha hp hr
    omega
  have h₂ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₃ : y<x*y := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  exact ⟨h₂,y,h₃.trans_le hxy,h₂⟩

end A211384Global
#print axioms A211384Global.LightPair.exclude_tail
#print axioms A211384Global.prime_tail_descent
