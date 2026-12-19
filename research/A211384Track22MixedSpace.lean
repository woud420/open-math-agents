import A211384Track22MixedThird

/-!
# A factor of eleven excludes every close pair with a third large factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mixed_eleven_space (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s →
      11<q → q<r → 20≤s → w≤q*s → 22*(r*s)<n →
      Q 2 (q*s)≤b → Q 2 (r*s)≤b → Q 2 (11*(q*s))≤b →
      Q 2 (11*(r*s))≤b → 22*(q*s)≤r*s := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.low_previous b
  obtain ⟨l,hl⟩ := hg.odd_pqr_predecessor b
  refine ⟨2*(u+v+l+100),?_⟩
  intro n q r s h _hq hr hs hh hi hj hw hn hf he hy hz
  apply Nat.le_of_not_lt
  intro h₂
  have h₀ := Nat.le_mul_of_pos_right q (by omega : 0<s)
  have gap (x y : Nat) (hx : u≤x) (hn : 22*y<n)
      (hy : 2*x≤y) (hl : y<22*x) (ha : Q 2 y≤b) (hb : Q 2 (11*x)≤b)
      (hg : 11*x+4≤y ∨ y+4≤11*x) : 2*y<11*x := by
    apply Nat.lt_of_not_ge
    intro hv
    rcases hg with h₃|h₃
    · exact hu n _ _ h (by omega) h₃ (by omega) (by omega) hb ha
    exact hu n _ _ h (by omega) h₃ (by omega) (by omega) ha hb
  have he₁ (x y z : Nat) (hx : 11<x) (hz : IsPrime z) (hl : 11<z) :
      11*(y*x)+4≤z*x ∨ z*x+4≤11*(y*x) := by
    have hi : z≠11*y := by
      intro hi
      rcases hz.factors 11 (by rw [hi];exact Nat.dvd_mul_right ..) with hk|hk <;> omega
    by_cases hs : 11*y<z
    · have := Nat.mul_le_mul_right x (by omega : 11*y+1≤z)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
      omega
    have := Nat.mul_le_mul_right x (by omega : z+1≤11*y)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
    omega
  have h₄ := he₁ s q r (by omega) hr (by omega)
  have hh' := Nat.mul_le_mul_right s (by omega : q+1≤r)
  rw [Nat.add_mul,Nat.one_mul] at hh'
  have hyz : 2*(q*s)<r*s := Nat.lt_of_not_ge fun h₅ =>
    hu n _ _ h (by omega) (by omega) h₅ (by omega) hf he
  have h₆ := gap (q*s) (r*s) (by omega) hn (by omega) h₂ he hy h₄
  have h₈ : r≤6*q := Nat.le_of_mul_le_mul_right
    (by rw [Nat.mul_assoc];omega : r*s≤6*q*s) (by omega)
  have h₉ := hv n _ h (by omega) (by omega) he (no_three_pair hr hs)
  have h₁₀ := Nat.le_trans (hl n _ _ _ h elevenPrime hr hs (by decide)
    (by omega) (by omega) (by omega) (by omega) hz) hz
  have ho : ¬3∣s*r := by
    intro hd
    have := prime_two_factors threePrime hs hr hd
    omega
  rw [Nat.mul_comm q s] at hf hy
  rw [Nat.mul_comm r s] at he hz hn h₉ h₁₀
  rw [Nat.mul_comm q s] at hw
  exact mixed_close (t:=u+100) (by omega) (fun _ _ ht => hu n _ _ h (by omega))
    (by omega : 20≤s) (by omega) (by omega) hr hi h₈ he hf hz hy hn h₉ h₁₀ h ho


end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_eleven_space
