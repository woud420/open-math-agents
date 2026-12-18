import A211384Dyn19Tail
import A211384Dyn19Cut

/-!
# At most one rise anywhere in the tail after a steady sample

Once the binary row has reached 28 a(m), any further rise costs
more than 14 a(m)/3. The entire remaining budget is less than 8 a(m).
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 4000000
variable {m t r s x y z w : ℕ}

theorem over28 (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1) :
    28*a m < a (2*r) ∧ 14*a m < 3*a r := by
  obtain ⟨hi,hp,hu,_⟩ := mem_filter.mp ht
  have hl := (mem_Ioc.mp hi).1
  have h₁ := increasing (show 3*(t-1)<2*r by omega)
  have h₂ := increasing.monotone (show m≤t-1 by omega)
  have h₃ := (steady_pattern h.four.le (mem_filter.mpr ⟨ht,hj.2.1⟩)).2.1
  have h₄ : 28*a m<a (2*r) := by
    rw [mult_eq 3 (t-1),hj.2.1] at h₁
    rcases h₃ with h₃|h₃ <;> rw [h₃] at h₁ <;> omega
  refine ⟨h₄,?_⟩
  rw [mult_eq 2 r] at h₄
  rcases bivalued h ht hj hr with hh|⟨hh,_⟩ <;> rw [hh] at h₄ <;> omega

theorem one_cost (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1)
    (hl : r≤x) (hxy : x≤y) (hv : mult 2 x< mult 2 y) :
    3*a (2*x)+14*a m<3*a (2*y) := by
  have h₁ := (over28 h ht hj hr).2
  have h₂ := increasing.monotone hl
  have h₃ := Nat.mul_le_mul_right (a x) hv
  have h₄ := Nat.mul_le_mul_left (mult 2 y) (increasing.monotone hxy)
  rw [Nat.succ_mul,←mult_eq] at h₃
  rw [←mult_eq 2 y] at h₄
  omega

theorem single_rise (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1)
    (hl : r≤x) (hxy : x≤y) (hyz : y≤z) (hzw : z≤w) (hw : w≤2*m)
    (hv : mult 2 x< mult 2 y) : mult 2 w≤ mult 2 z := by
  by_contra! hh
  have h₁ := one_cost h ht hj hr hl hxy hv
  have h₂ := one_cost h ht hj hr (by omega : r≤z) hzw hh
  have h₃ := (over28 h ht hj hr).1
  have h₄ := increasing.monotone (Nat.mul_le_mul_left 2 hl)
  have h₅ := increasing.monotone (Nat.mul_le_mul_left 2 hyz)
  have h₆ := increasing.monotone (show 2*w≤4*m by omega)
  rw [h.four] at h₆
  omega

theorem late_rise (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1)
    (hl : r<s) (hu : s<2*m) (hp : s.Prime) (hc : s%21=11) :
    mult 2 (s-1)< mult 2 s := by
  have h₀ := (by decide : 200≤2^128).trans h.large
  have h₁ := (over28 h ht hj hr).2
  have h₂ := increasing.monotone hl.le
  have h₃ := increasing (show 2*s<4*m by omega)
  rw [h.four,mult_eq 2 s] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_right (show mult 2 s*a s<8*a s by omega)
  have htm := (mem_Ioc.mp (mem_filter.mp ht).1).1
  have h₅ : s-1 ≤ a (s-1) := increasing.id_le (s-1)
  have h₆ := increasing (show 2*(s-1)<2*s by omega)
  rw [mult_eq 2 (s-1),mult_eq 2 s,OMA.A211384.prime_increment s (by omega) hp,
    mul_add,mul_one] at h₆
  rcases lt_trichotomy (mult 2 (s-1)) (mult 2 s) with hh|hh|hh
  · exact hh
  · have := scale21 hp hc hh
    omega
  have h₇ := Nat.mul_le_mul_right (a (s-1)) hh
  rw [Nat.succ_mul] at h₇
  omega

theorem one_prime (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1) :
    (right21 m r).card≤1 := by
  rw [Finset.card_le_one]
  have hh (x : ℕ) (hx : x∈right21 m r) :
      r<x ∧ x<2*m ∧ mult 2 (x-1)< mult 2 x := by
    obtain ⟨hi,hp,hc⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
    exact ⟨hl,hu,late_rise h ht hj hr hl hu hp hc⟩
  intro x hx y hy
  obtain ⟨hl,hu,h₁⟩ := hh x hx
  obtain ⟨hl',hu',h₂⟩ := hh y hy
  rcases lt_trichotomy x y with hv|hv|hv
  · exact (h₂.not_ge (single_rise h ht hj hr (by omega) (by omega)
      (by omega) (by omega) hu'.le h₁)).elim
  · exact hv
  exact (h₁.not_ge (single_rise h ht hj hr (by omega) (by omega)
    (by omega) (by omega) hu.le h₂)).elim

end A211384Dyn19
#print axioms A211384Dyn19.single_rise
#print axioms A211384Dyn19.one_prime
