import A211384SuperTripleShift

/-!
# Overlapping comparisons with a fixed gap beyond a factor of two
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform

private theorem between (hr : 100≤r) (ht : 0<t) (hl : t*r+2*t≤d) :
    ∃ y : ℕ, 1<y ∧ ¬2∣y ∧ t*r ≤ t*y ∧ t*y<d := by
  let y := 2*(r/2)+1
  refine ⟨y,by unfold y;omega,by unfold y;omega,Nat.mul_le_mul_left _ (by unfold y;omega),?_⟩
  have := Nat.mul_lt_mul_of_pos_left (show y<r+2 by unfold y;omega) ht
  rw [Nat.mul_add t r] at this
  omega

theorem two_shift (hp : p.Prime) (hq : q.Prime) (hp₀ : 3≤p) (h : p<q) (hr : 300≤r) :
    ∃ x y z, Window p q r 2 x y z ∧ 25*y≤36*r := by
  let x := 2*((3*p+1)/4)+1
  let y := 2*((36*r-25)/50)+1
  let z := (70*q+99)/100
  have ho := hp.eq_two_or_odd
  have ho' := hq.eq_two_or_odd
  have hx : 3*p≤2*x ∧ 5*x≤9*p := by
    by_cases hh : 7≤p
    · unfold x;omega
    unfold x
    interval_cases p <;> omega
  have hy : 143*r≤100*y ∧ 25*y<36*r := by unfold y;omega
  have hz : 70*q≤100*z ∧ z≤q := by unfold z;omega
  have h₀ : 18*(x*z) ≤ 25*(p*q) := by
    by_cases h₁ : 17≤q
    · have := Nat.mul_le_mul hx.2 (show 162*z≤125*q by unfold z;omega)
      nlinarith
    have h₂ : q=5 ∨ q=7 ∨ q=11 ∨ q=13 := by
      interval_cases q <;> first | omega | (exfalso; revert hq;decide)
    unfold z x
    rcases h₂ with rfl|rfl|rfl|rfl <;> omega
  have h₃ : x*y*z<2*(p*q*r) := by
    have := Nat.mul_lt_mul_of_pos_left hy.2 (show 0<x*z by exact Nat.mul_pos (by omega) (by omega))
    have := Nat.mul_le_mul_right r h₀
    nlinarith
  refine ⟨x,y,z,⟨by omega,by omega,by omega,by unfold x;omega,by unfold y;omega,
    by omega,hz.2,?_,?_,?_,h₃⟩,hy.2.le⟩
  · have := Nat.mul_le_mul hx.1 hy.1;nlinarith
  · have := Nat.mul_le_mul hx.1 hz.1;nlinarith
  · have := Nat.mul_le_mul hy.1 hz.1;nlinarith

theorem three_shift (hp : p.Prime) (hq : q.Prime) (hp₀ : 3≤p) (h : p<q) (hr : 300≤r)
    (h₀ : p≠3 ∨ q≠7) :
    ∃ x y z, Window p q r 3 x y z ∧ y≤2*r := by
  let x := 2*((5*p+2)/6)+1
  let z := (p*q+x-1)/x
  have ho := hp.eq_two_or_odd
  have ho' := hq.eq_two_or_odd
  have hx : 5*p≤3*x ∧ 7*x≤13*p := by
    by_cases hh : 11≤p
    · unfold x;omega
    unfold x
    interval_cases p <;> omega
  have hx' : 0<x := by omega
  have h₁ : p*q≤x*z := by
    have h₂ := Nat.mod_add_div (p*q+x-1) x
    have h₃ := Nat.mod_lt (p*q+x-1) hx'
    unfold z;omega
  have h₂ : x*z<p*q+x := by
    have h₃ := Nat.mul_div_le (p*q+x-1) x
    unfold z;omega
  have hz : 20*z≤13*q := by
    by_cases h₃ : 20≤q
    · have h₄ := Nat.mul_le_mul_right q hx.1
      nlinarith
    have h₅ : 5*z < 3*q+5 := by
      have := Nat.mul_le_mul_right z hx.1
      by_contra! ht
      have := Nat.mul_le_mul_left x ht
      nlinarith [Nat.mul_le_mul_right q hx.1]
    have h₆ : q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 := by
      interval_cases q <;> first | omega | (exfalso; revert hq;decide)
    have h₇ : q=7 → p=5 := by omega
    by_cases h₈ : q=7
    · subst q
      unfold z x
      rw [h₇ rfl]
      decide
    omega
  have hz' : 1<z := by
    have := Nat.mul_le_mul_left p (show 5≤q by omega)
    by_contra! h₃
    have := Nat.mul_le_mul_left x h₃
    nlinarith
  have hpq := Nat.mul_pos hp.pos hq.pos
  have hxz := Nat.mul_pos hx' (show 0<z by omega)
  have hb : 40*(x*z)≤50*(p*q) := by
    have := Nat.mul_le_mul hx.2 hz
    nlinarith
  let d := x*z
  let c := max (3*p*z) (q*x)
  have hc : 20*c≤39*(p*q) := by
    have h₃ := Nat.mul_le_mul_left p hz
    have h₄ := Nat.mul_le_mul_left q hx.2
    unfold c
    rcases le_total (3*p*z) (q*x) with h|h
    · rw [max_eq_right h];nlinarith
    rw [max_eq_left h];nlinarith
  have hd : 0<d := hxz
  let t := (c*r+d-1)/d
  have ht : c*r≤d*t ∧ d*t<c*r+d := by
    have h₃ := Nat.mod_add_div (c*r+d-1) d
    have h₄ := Nat.mod_lt (c*r+d-1) hd
    have h₅ := Nat.mul_div_le (c*r+d-1) d
    unfold t;omega
  have h₃ : d*r ≤ c*r := Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_left x (show z≤q by omega)).trans
      (by rw [mul_comm x];exact le_max_right ..))
  have ht' : r≤t := Nat.le_of_mul_le_mul_left (h₃.trans ht.1) hd
  have hl : d*t+2*d≤2*(p*q*r) := by
    have := Nat.mul_le_mul_right r hc
    have := Nat.mul_le_mul_left (p*q) hr
    change 40*d≤_ at hb
    nlinarith [ht.2]
  obtain ⟨y,hy,hy',h₄,h₅⟩ := between (show 100≤t by omega) hd hl
  have h₆ := ht.1.trans h₄
  have h₇ := Nat.mul_le_mul_right r (show 3*p*z≤c from le_max_left ..)
  have h₈ := Nat.mul_le_mul_right r (show q*x≤c from le_max_right ..)
  refine ⟨x,y,z,⟨by omega,hy,hz',by unfold x;omega,hy',by omega,by omega,
    ?_,h₁,?_,by unfold d at h₅; convert h₅ using 1;ring⟩,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0<z by omega)
    unfold d at h₆
    nlinarith
  · apply Nat.le_of_mul_le_mul_right _ hx'
    unfold d at h₆
    nlinarith
  · apply Nat.le_of_mul_le_mul_left _ hpq
    have := Nat.mul_le_mul_right y h₁
    unfold d at h₅
    nlinarith


end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.two_shift
#print axioms SuperGrowth.Triple.Uniform.three_shift
