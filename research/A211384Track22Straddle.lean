import A211384Track22Residues

/-!
# Transfer across a bounded doubling interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


/-- Two overlapping intervals. Their common part lies inside [x,2x]. -/
theorem overlap (hl : v≤2*x)
    (hh : x≤w) (hc : Q 2 x≤b)
    (ha : i*a u≤a v) (hb : j*a w≤a y) :
    j*i*a u≤b*a y := by
  have hm := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hm
  have hd := Nat.le_trans (term_mono hl) (Nat.le_trans hm (Nat.mul_le_mul_left b (term_mono hh)))
  rw [Nat.mul_assoc]
  have he := Nat.mul_le_mul_left j (Nat.le_trans ha hd)
  rw [Nat.mul_left_comm j b] at he
  exact Nat.le_trans he (Nat.mul_le_mul_left _ hb)

theorem Prior.straddle (h : Prior n) (hd : 1<d) (hi : 0<i) (hj : 0<j)
    (ho : ¬2∣i) (ho' : ¬2∣j)
    (h₁ : i*d≤x) (h₂ : x≤j*d) (hn : 2*(j*d)<n)
    (hc : Q 2 x≤b) : Q 2 d*Q 2 d*a (i*d)≤b*a (2*(j*d)) := by
  have hh := Nat.le_trans h₁ h₂
  have hl := Nat.mul_le_mul_right (a (i*d)) (h.scale twoPrime hd hi (.inr ho) (by omega))
  have hu := Nat.mul_le_mul_right (a (j*d)) (h.scale twoPrime hd hj (.inr ho') hn)
  rw [quot] at hl hu
  exact overlap (by omega) h₂ hc hl hu

theorem Prior.straddle_three (h : Prior n) (hd : 1<d)
    (hl : u+2*d≤x) (hu : 2*x+4*d≤3*u)
    (hn : 3*u<n) (hc : Q 2 x≤b) : Q 2 d*Q 2 d≤b*Q 3 u := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<u)
  obtain ⟨j,hj,ho',h₃,h₄⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hh := h.straddle hd hi hj ho ho' (by omega) h₃ (by omega) hc
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<u))
  rw [Nat.mul_assoc b,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁)) (Nat.le_trans hh
    (Nat.mul_le_mul_left _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.overlap
#print axioms A211384Rounding.Prior.straddle
#print axioms A211384Rounding.Prior.straddle_three
