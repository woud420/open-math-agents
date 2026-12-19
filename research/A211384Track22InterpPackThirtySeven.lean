import A211384Track22InterpPackEven
import A211384Track22InterpPackBound

/-!
# The doubling quotient is at least 37 from 96 onwards before a loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.pack_thirtySeven (h : Prior n) (hl : 96≤x) (hn : 2*x<n) :
    37≤Q 2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x<2388
    · exact pack_table hl hh
    apply Nat.le_of_not_lt
    intro hc
    have ht : PackLimit x := by
      intro d y hd ho he
      apply Nat.le_of_not_lt
      intro hy
      have hw := h.scale twoPrime (by omega : 1<y) (by omega : 0<d) (.inr ho)
        (by rw [←he];exact hn)
      rw [←he] at hw
      have hv := lt_index hd (by omega : 0<y)
      have := ih y (by omega) hy (by omega)
      omega
    have hm := step_small (by omega : 3≤x) (by omega : Q 2 x≤36)
      (ih (x-1) (by omega) (by omega) (by omega))
    by_cases he : 2∣x
    · obtain ⟨v,rfl⟩ := he
      have hv := ht.even (by omega)
      have hu := h.pack_quad (by omega : 1194≤v) (by omega)
      have ha := Nat.mul_le_mul_right (a (2*v)) (show Q 2 (2*v)≤36 by omega)
      rw [quot,←Nat.mul_assoc, show 2*2=4 by decide] at ha
      omega
    have hv := ht.odd (by omega) he
    have hg := term_mono (by omega : 1000≤x)
    obtain ⟨_,_,_,_,hw⟩ := pack_values
    rw [Nat.mul_assoc] at hw
    omega

theorem Peak.pack_base (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    96≤z ∧ 37≤Q 2 z := by
  have hl := h.step_strict (by omega) hb hs hf
  have ht : 96≤z := Nat.le_of_not_lt fun hi=>Nat.not_le_of_lt hl (pack_initial hz hi)
  refine ⟨ht,h.before.pack_thirtySeven ht ?_⟩
  have hh := Nat.mul_lt_mul_of_pos_left (lt_index h.pair.right.large (by omega : 0<z))
    (by decide : 0<2)
  rwa [←Nat.mul_assoc] at hh

theorem Peak.pack_small_strict (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hl : q≤23) : Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro hh
  have ho := h.pair.odd
  have hq := h.pair.right.large
  have hi : 3≤q := by omega
  have hw := pack_outer hi (odd_prime_not_even h.pair.right hi) (by omega)
  exact Nat.not_le_of_lt (h.pack_bound hz hb hs hf hh).1
    (Nat.le_trans hw (Nat.mul_le_mul_right _ (h.pack_base hz hb hs hf).2))

theorem Peak.pack_small_first (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hu : 2*Q 2 z≤a (z-1)) (hl : q≤23) :
    2*K 2 z≤(test 2 q z).first (a (z-1)+2) :=
  (h.crossing (by omega)).rounded_large hs hf hu
    (h.pack_small_strict hz (by omega) hs hf hl)

end A211384Rounding
#print axioms A211384Rounding.Prior.pack_thirtySeven
#print axioms A211384Rounding.Peak.pack_base
#print axioms A211384Rounding.Peak.pack_small_strict
#print axioms A211384Rounding.Peak.pack_small_first
