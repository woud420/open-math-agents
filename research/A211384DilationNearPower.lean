import A211384DilationPowerOffset

/-!
# A prime predecessor forces a large complementary factor in either term
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y q j c n z : ℕ}

theorem LightPair.preceding_cofactor (h : LightPair x y) (ho : y≤x)
    (hy : 4≤y) (hg : 1 < incrementAt y) (hp : (y-1).Prime)
    (hz : z=x ∨ z=x-1) (hq : q.Prime) (ha : a z=q^j*c) :
    incrementAt x*incrementAt y ≤ c := by
  let P := incrementAt x*incrementAt y
  have h₀ : 0<c := Nat.pos_of_mul_pos_left (show 0<q^j*c by rw [←ha];exact pos _ (by omega))
  have h₁ := OMA.A211384.prime_increment (y-1) (by omega) hp
  have h₂ : a (y-1)+incrementAt y=a y := Nat.add_sub_of_le (increasing (by omega)).le
  have h₃ : incrementAt y ≤ P := Nat.le_mul_of_pos_left _ (incrementAt_pos (by omega))
  suffices ∃ i, 0 < i ∧ i < y ∧ ¬q∣a i ∧ a (y-1)≤a i+1 by
    obtain ⟨i,hi,ht,hh,he⟩ := this
    have h₄ := h.coprime_row ho hi ht hg hz hq ha h₀ hh
    change P*a i+P*(y-i+1)*c ≤ a y*c at h₄
    by_contra! hc
    change c<P at hc
    have h₆ := Nat.mul_le_mul_right c (show a y≤a i+2*P by omega)
    have h₇ := Nat.mul_le_mul_right c (Nat.mul_le_mul_left P (show 2≤y-i+1 by omega))
    have h₈ := Nat.mul_lt_mul_of_pos_right hc (pos _ hi)
    rw [add_mul,mul_comm (a i),mul_comm 2] at h₆
    omega
  by_cases hh : q∣a (y-1)
  · refine ⟨y-1-1,by omega,by omega,fun hh' => hq.not_dvd_one ?_,by omega⟩
    have := Nat.dvd_sub hh hh'
    rwa [h₁,Nat.add_sub_cancel_left] at this
  exact ⟨y-1,by omega,by omega,hh,by omega⟩

theorem near_power_descent (hy : 26≤y) (hc : ¬y.Prime) (ho : y≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hp : (y-1).Prime) (hz : z=x ∨ z=x-1) (hq : q.Prime) (ha : a z=q^j*c)
    (hh : c < incrementAt x*incrementAt y) : Bad y ∧ Earlier n := by
  have h₀ := increasing (show y-1<y by omega)
  have h₁ : incrementAt y ≤ 1 := by
    by_contra! hg
    have h₂ := incrementAt_pos (show 0<x by omega)
    have h : LightPair x y := ⟨by omega,by omega,hg.trans_le
      (Nat.le_mul_of_pos_left _ h₂),
      (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    exact hh.not_ge (h.preceding_cofactor ho (by omega) hg hp hz hq ha)
  have h₂ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₃ : y<x*y := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  exact ⟨h₂,y,h₃.trans_le hxy,h₂⟩

end A211384Global
#print axioms A211384Global.LightPair.preceding_cofactor
#print axioms A211384Global.near_power_descent
