import A211384Track22FiniteSpanWindowTailBase

/-!
# Scaling the upper endpoint over a sparse group of four deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanTailRoom (p k y : Nat) (l : List Nat) :=
  ∀ i∈l, 15≤ i ∧ 2000000*i≤y ∧ 900000*(p*(p*k))*i≤y*y

theorem SpanTailRoom.lower (h : SpanTailRoom p k y (d::l)) (hk : k<123*d) :
    p*k≤y/84 := by
  obtain ⟨hd,hd',hh⟩ := h d (.head _)
  by_contra! he
  have hf := Nat.mul_le_mul (by omega : y<84*(p*k)).le (by omega : y<84*(p*k)).le
  have hi := Nat.mul_le_mul_left (7056*(p*(p*k))) hk.le
  rw [show 84*(p*k)*(84*(p*k))=7056*(p*(p*k))*k by ring] at hf
  rw [show 7056*(p*(p*k))*(123*d)=867888*(p*(p*k)*d) by ring] at hi
  rw [Nat.mul_assoc] at hh
  have := Nat.mul_pos (by omega : 0<y) (by omega : 0<y)
  omega

theorem SpanTailRoom.shrink {tail : List Nat}
    (h : SpanTailRoom p k y (d::l))
    (ht : ∀ i∈tail, 58^4*i≤d) (hm : tail ⊆ d::l) :
    SpanTailRoom p k (y/84) tail := by
  intro i hi
  obtain ⟨hd,hd',hf⟩ := h d (.head _)
  have hu := ht i hi
  refine ⟨(h i (hm hi)).1,by omega,?_⟩
  have hw : y≤85*(y/84) := by omega
  have hz := Nat.mul_le_mul hw hw
  have hh := Nat.mul_le_mul_left (900000*(p*(p*k))) hu
  rw [show 900000*(p*(p*k))*(58^4*i)=58^4*(900000*(p*(p*k))*i) by ac_rfl] at hh
  rw [show 85*(y/84)*(85*(y/84))=7225*(y/84*(y/84)) by ring] at hz
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanTailRoom.lower
#print axioms A211384Rounding.SpanTailRoom.shrink
