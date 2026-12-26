import A211384Track22RecoverStripCount

/-!
# Absorbing the two incomplete periods in each count
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {A B C J D : ℕ}

theorem strip_first (hb : 0 < b) (hj : 0 < J) (ha : b.Coprime A)
    (he : 2*D*J ≤ b) (hu : 2*D*b ≤ B) (u : ℕ) :
    D*B ≤ D*J*(∑ x ∈ range B, stripIndicator A b J u x) + B := by
  have ht := Nat.mul_le_mul_right (B/b) he
  have hh := ht.trans (Nat.mul_div_le _ _)
  have hm := Nat.lt_div_mul_add (a:=B) hb
  have hr := Nat.lt_div_mul_add (a:=b) hj
  have hf : B ≤ J*(B/b*(b/J))+J*(B/b)+b := calc
    _ ≤ B/b*b+b := hm.le
    _ ≤ B/b*(b/J*J+J)+b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hr.le) _
    _ = _ := by ring
  have hs := Nat.mul_le_mul_left D hf
  rw [Nat.mul_add,Nat.mul_add] at hs
  rw [Nat.mul_assoc 2 D J,Nat.mul_assoc 2,Nat.mul_assoc D] at hh
  have hi := Nat.mul_le_mul_left (D*J) (strip_count hb ha J u B)
  rw [Nat.mul_assoc] at hi
  rw [Nat.mul_assoc 2] at hu
  omega

theorem strip_ceil (hb : 0 < b) (hd : 0 < d) (he : 4*D*b*d ≤ B) :
    D*((B/(b*d)+1)*d) ≤ (D+1)*(B/b) := by
  have ht := Nat.div_mul_le_self B (b*d)
  have h₁ : (B/(b*d)+1)*d*b ≤ B+b*d := by
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm d b]
    exact Nat.add_le_add_right ht _
  have h₂ : D*(b*d) + (D+1)*b ≤ B ∨ D=0 := by
    by_cases hh : D=0
    · exact .inr hh
    have hg := Nat.le_mul_of_pos_right b hd
    left
    nlinarith only [he,show 1 ≤ D by omega,
      Nat.mul_le_mul_left D hg,Nat.le_mul_of_pos_left b (by omega : 0 < D)]
  rcases h₂ with hh | rfl
  · have hx := Nat.mul_le_mul_left D h₁
    have hy := Nat.mul_le_mul_left (D+1) (Nat.lt_div_mul_add (a:=B) hb).le
    apply Nat.le_of_mul_le_mul_right _ hb
    linarith only [hx,hy,hh]
  simp

theorem strip_pair (hb : 0 < b) (hd : 0 < d) (hc : b.Coprime A)
    (he : d.Coprime C) (hg : b.Coprime d) (ht : 4*D*b*d ≤ B) (J u v : ℕ) :
    D*J*(∑ x ∈ range B, stripIndicator A b J u x * stripIndicator C d J v x) ≤
      (D+1)*(∑ x ∈ range B, stripIndicator A b J u x) := by
  refine (Nat.mul_le_mul_left _ (strip_count_two hc he hg J u v B)).trans ?_
  have hl := strip_ceil hb hd ht
  calc
    _ = D*((B/(b*d)+1)*(J*(d/J)))*(b/J) := by ring
    _ ≤ D*((B/(b*d)+1)*d)*(b/J) := by gcongr;exact Nat.mul_div_le _ _
    _ ≤ (D+1)*(B/b)*(b/J) := Nat.mul_le_mul_right _ hl
    _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (strip_count hb hc J u B)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strip_first
#print axioms A211384Rounding.LastFall.strip_ceil
#print axioms A211384Rounding.LastFall.strip_pair
