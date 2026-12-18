import A211384Dyn19Single

/-!
# At a prime forcing a rise, only 5 to 6 remains
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 4000000
variable {m t r s x y : ℕ}

theorem five_six (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1)
    (hl : r<s) (hu : s<2*m) (hp : s.Prime)
    (hc : mult 2 (s-1)< mult 2 s) :
    mult 2 (s-1)=5 ∧ mult 2 s=6 ∧ 28*a m<5*a (s-1) ∧ a s<6*a m ∧
    mult 2 r=6 ∧ mult 3 t=28 ∧ 14*a t<15*a m ∧
    (∀ x, r≤x → x<s → mult 2 x=5 ∨ mult 2 x=6) ∧
    (∀ x, r≤x → x<s → x.Prime → mult 2 x=6) := by
  have h₀ := (by decide : 200≤2^128).trans h.large
  have htm := (mem_Ioc.mp (mem_filter.mp ht).1).1
  obtain ⟨h₁,h₂⟩ := over28 h ht hj hr
  have h₃ := increasing.monotone hl.le
  have h₄ := increasing (show 2*s<4*m by omega)
  rw [h.four,mult_eq 2 s] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right (show mult 2 s*a s<8*a s by omega)
  have h₆ := prime_multiple hp (by omega)
  have h₇ := increasing.monotone (show 2*r≤2*(s-1) by omega)
  have h₈ := increasing (show s-1<s by omega)
  have h₉ := mult_eq 2 (s-1)
  have h₁₀ : mult 2 s=6 ∧ mult 2 (s-1)=5 := by
    rcases (show mult 2 s=3 ∨ mult 2 s=6 by omega) with hx|hx <;> rw [hx] at hc h₄
    · have hh := Nat.mul_le_mul_right (a (s-1)) (show mult 2 (s-1)≤2 by omega)
      omega
    refine ⟨hx,?_⟩
    by_contra! h'
    have hh := Nat.mul_le_mul_right (a (s-1)) (show mult 2 (s-1)≤4 by omega)
    omega
  obtain ⟨hs,hs'⟩ := h₁₀
  rw [hs] at h₄
  rw [hs'] at h₉
  rcases bivalued h ht hj hr with hh|⟨hv,hg,_,_,hh⟩
  · have := mult_eq 2 r
    rw [hh] at this
    omega
  have h₁₁ := mult_eq 3 t
  rw [hg] at h₁₁
  rw [←hr] at hh
  have hh' (x y : ℕ) (hx : r≤x) (hxy : x≤y) (hy : y<s) :
      mult 2 y≤ mult 2 x := by
    by_contra! hb
    exact hc.not_ge (single_rise h ht hj hr hx hxy (by omega) (by omega) hu.le hb)
  have hh'' (x : ℕ) (hx : r≤x) (hx' : x<s) : mult 2 x=5 ∨ mult 2 x=6 := by
    have := hh' r x le_rfl hx hx'
    have := hh' x (s-1) hx (by omega) (by omega)
    omega
  refine ⟨hs',hs,by omega,by omega,hv,hg,by omega,hh'',?_⟩
  intro x hx hx' hp'
  have := hh'' x hx hx'
  have := prime_multiple hp' (by omega)
  omega

theorem rare_prime (h : Plateau m) (ht : t∈listed m)
    (hj : Joint t) (hr : 2*r=3*t-1)
    (hs : s∈right21 m r) :
    mult 2 (s-1)=5 ∧ mult 2 s=6 ∧ 28*a m<5*a (s-1) ∧ a s<6*a m ∧
    mult 2 r=6 ∧ mult 3 t=28 ∧ 14*a t<15*a m ∧
    (∀ x, r≤x → x<s → mult 2 x=5 ∨ mult 2 x=6) ∧
    (∀ x, r≤x → x<s → x.Prime → mult 2 x=6) := by
  obtain ⟨hi,hp,hc⟩ := mem_filter.mp hs
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
  exact five_six h ht hj hr hl hu hp (late_rise h ht hj hr hl hu hp hc)

end A211384Dyn19
#print axioms A211384Dyn19.rare_prime
