import A211384Track22MixedLargest

/-!
# Bounding the two middle prime factors by comparing their scaled divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mixed_narrow (hg : AboveTwo) (hp : IsPrime p) (hi : 17≤p) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b p q r s x → w≤r →
      2*p<q ∧ 2*q<r ∧ 2*r<p*q ∧ 2*r<s := by
  obtain ⟨u,hu⟩ := hg.mixed_ratio hp hi b
  obtain ⟨w,hw⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.fb_ordered b 1000
  refine ⟨u+v+w,?_⟩
  intro n q r s x f hr
  have ha := hu _ _ _ _ _ f (by omega)
  rw [Nat.mul_assoc] at ha
  have g := hv _ _ _ _ _ _ f (by omega)
  have h₁ := g.left
  have h₂ := g.right
  have h₃ := g.final
  have h₄ := f.hk
  have h₅ : 2*q<r :=
    Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc];omega : 2*q*(s*x)<r*(s*x))
  have h₆ : 2*r<s := by
    have : q*(2*r*x)<q*(s*x) := by rw [Nat.mul_assoc,Nat.mul_left_comm q 2];omega
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left this)
  refine ⟨h₃,h₅,?_,h₆⟩
  have h₇ := Nat.le_mul_of_pos_right s f.hx
  have h₈ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<r)
  have h₉ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<q)
  have h₁₀ := Nat.le_mul_of_pos_left (q*(s*x)) (by omega : 0<p)
  have h₁₁ := Nat.le_mul_of_pos_left (r*(s*x)) (by omega : 0<p)
  have hn := f.below
  have hm := Nat.le_mul_of_pos_left (p*(r*(s*x))) (by omega : 0<q)
  rw [Nat.mul_left_comm q p] at hm
  have hh := Nat.le_mul_of_pos_left (p*(q*(s*x))) (by omega : 0<r)
  rw [Nat.mul_left_comm r p,Nat.mul_left_comm r q] at hh
  have hne : r≠p*q := by
    intro he
    have := f.hr.factors p (by rw [he];exact Nat.dvd_mul_right ..)
    omega
  by_cases hl : r<p*q
  · have := Nat.mul_le_mul_right (s*x) (by omega : r+1≤p*q)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
    have ht : 2*(r*(s*x))<p*(q*(s*x)) := Nat.lt_of_not_ge fun he =>
      hw _ _ _ f.before (by omega) (by omega) he (by omega) f.last f.pmid
    rw [←Nat.mul_assoc,←Nat.mul_assoc p] at ht
    exact Nat.lt_of_mul_lt_mul_right ht
  have := Nat.mul_le_mul_right (s*x) (by omega : p*q+1≤r)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
  have := Nat.mul_le_mul_right (s*x) (Nat.le_of_lt ha)
  rw [Nat.mul_assoc,Nat.mul_assoc] at this
  exact False.elim (hw _ _ _ f.before (by omega) (by omega) this (by omega) f.pmid f.last)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_narrow
