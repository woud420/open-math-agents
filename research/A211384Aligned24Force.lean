import A211384Aligned23Bound

/-!
# Divisibility transfer from a short interval between two multiples
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

/-- If a(d) divides a(i) and the next x steps have width a(x), any
common divisor g > d−x−1 forces d itself to divide i. -/
theorem force_index (hu : a i+a x=a (i+x)) (hx : x<y)
    (hd : a y∣a i) (hi : c∣i) (hy : c∣y) (hg : y≤x+c) :
    y∣i := by
  have hy₀ : 0<y := by omega
  have hz := Nat.mod_lt i hy₀
  have hd' : c∣i%y := (Nat.dvd_mod_iff hy).mpr hi
  by_contra hh
  have hz' := Nat.le_of_dvd (show 0< i%y by
    exact Nat.pos_of_ne_zero (fun h₀ => hh (Nat.dvd_of_mod_eq_zero h₀))) hd'
  have he : y∣i+(y-i%y) := by
    refine ⟨i/y+1,?_⟩
    have := Nat.mod_add_div i y
    rw [mul_add,mul_one];omega
  have h₁ := increasing (show i< i+(y-i%y) by omega)
  have h₂ := increasing.monotone (show i+(y-i%y)≤ i+x by omega)
  have h₃ := increasing hx
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) (Nat.dvd_sub (term_dvd he) hd)
  omega

/-- Forced divisors give exact intermediate widths by rounding
strictly below twice the next scale. -/
theorem narrow (hu : a i+a x=a (i+x)) (hx : y<x) (hd : y∣i)
    (hg : a x≤2*a y) : a i+a y=a (i+y) := by
  have hy₀ := Nat.pos_of_dvd_of_pos hd
  by_cases h : i=0
  · have := pos _ (show 0<1 by decide)
    subst i
    simp at hu ⊢
    omega
  have hy := hy₀ (show 0< i by omega)
  have h₁ := increasing (show i< i+y by omega)
  have h₂ := increasing (show i+y< i+x by omega)
  have h₃ := term_dvd hd
  have h₄ := term_dvd (dvd_add hd (dvd_refl y))
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) (Nat.dvd_sub h₄ h₃)
  by_contra! hh
  have := Nat.le_of_dvd (show 0<a (i+y)-(a i+a y) by omega)
    (Nat.dvd_sub h₄ (dvd_add h₃ dvd_rfl))
  omega

theorem saturated_interval (h : Aligned n p q l V) (he : V=a l) :
    let u := (l+1)*(p-1)
    a u+a l=a (u+l) ∧ u+l=n-1 ∧ (l+1)*l*2∣u ∧ 26≤u := by
  intro u
  have hp := h.limits.1
  have hp' := h.left.eq_two_or_odd.resolve_left (by omega)
  have hq' := h.right.eq_two_or_odd.resolve_left (by have := h.order;omega)
  have ht : u=(l+1)*l*(q-p) := by rw [mul_assoc,←h.cofactor.1]
  have hx : u+l=n-1 := by
    have h₀ : n=u+(l+1) := by
      rw [h.first,show u=(l+1)*(p-1) from rfl,←Nat.mul_succ,show (p-1).succ=p by omega]
    omega
  have hu : a n=a u+(V+1) := h.unit_width.1
  have hv := h.bad.2.2.2.2
  have hl : p-1≤u := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨by rw [hx];omega,hx,by rw [ht];exact Nat.mul_dvd_mul_left _ (by omega),by omega⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.force_index
#print axioms A211384Reflect19.Aligned.narrow
#print axioms A211384Reflect19.Aligned.saturated_interval
