import A211384Track22FiniteSquareDilationTitle

/-!
# The square exception forces a second three-prime reset at a square-root index
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

theorem DilationSmall.nested (hc : DilationSmall k H (b*r^3)) (h : Prior n)
    (hr : 2≤r) (hbr : b≤r)
    (hx : 2*(2*dilationStart k H^2+4)^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (ha : p∣x) (he : q∣x) (hp : ¬2∣p) (hq : ¬2∣q) (hl : p<q) (hu : q≤2*p) :
    p*q=x ∧ q=p+2 ∧ ∃ y, (y=p-1 ∨ y=p) ∧ a q≤r^3*a y ∧ DilationReset r b y := by
  have h₀ := hc.size
  have h₁ := Nat.le_pow (a:=2*dilationStart k H^2+4) (by decide : 0<2)
  have h₂ := Nat.le_pow (a:=dilationStart k H) (by decide : 0<2)
  obtain ⟨hd,hq'⟩ := hc.twin h (by omega) hn (Nat.le_trans hb
    (Nat.le_mul_of_pos_right b (Nat.pow_pos (by omega : 0<r)))) ha he hp hq hl hu
  have hh : 2*dilationStart k H^2+4≤p := by
    apply Nat.le_of_not_lt
    intro hv
    have ht := Nat.mul_lt_mul_of_le_of_lt (by omega : q≤2*(2*dilationStart k H^2+4))
      hv (by omega)
    rw [Nat.mul_comm q p,Nat.mul_assoc 2,←Nat.pow_two] at ht
    omega
  have ht : ¬2∣x := by
    rw [←hd]
    exact fun hi=>hq ((twoPrime.coprime_of_not_dvd hp).dvd_of_dvd_mul_left hi)
  have hp' := Nat.le_trans (h.odd_divisor (by omega : 1<p) ht ha hn) hb
  have hq'' := Nat.le_trans (h.odd_divisor (by omega : 1<q) ht he hn) hb
  have h₃ := Nat.le_of_dvd (by omega : 0<x) he
  obtain ⟨y,h₄,h₅,h₆,h₇⟩ := hc.reset h hr (by omega) (by omega) hq''
  refine ⟨hd,hq',y,?_,h₆,h₇⟩
  have h₈ := Nat.mul_le_mul_right (a p) hp'
  rw [quot] at h₈
  have h₉ : y≤p := by
    apply Nat.le_of_not_lt
    intro hv
    have hi := Nat.mul_le_mul hbr (term_mono (by omega : p≤y-1))
    have hj := term_mono (by omega : y≤2*p)
    have := h₇.1
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.nested
