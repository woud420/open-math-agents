import A211384Track22FiniteSpanSix
import A211384Track22FiniteTernaryDescent

/-!
# Packing four deletions into two rectangles
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanBox (i j d z k m : Nat) :=
  0<k ∧ 0<m ∧ (¬2∣k ∨ ¬2∣m) ∧ 1<z ∧ i≤k*z ∧ j≤m*z ∧ k*(m*z)≤d

theorem Prior.span_box (h : Prior n) {i j z : Nat} (hx : 0<x)
    (hb : SpanBox i j d z k m) (hu : d*x≤u) (hn : d*x<n) :
    a (i*x)*a (j*x)≤a u*a (z*x) := by
  obtain ⟨hk,hm,ho,hz,hi,hj,hd⟩ := hb
  have hl := Nat.lt_of_lt_of_le hz (Nat.le_mul_of_pos_right _ hx)
  have ha := Nat.mul_le_mul_right x hi
  have hh := Nat.mul_le_mul_right x hj
  have he := Nat.mul_le_mul_right x hd
  rw [Nat.mul_assoc] at ha hh
  rw [Nat.mul_assoc,Nat.mul_assoc] at he
  exact Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hh))
    (Nat.le_trans (h.product hk hm hl ho (by omega))
      (Nat.mul_le_mul_right _ (term_mono (by omega))))

def SpanTiles (p r s t : Nat) := (r*(s*t), p*(s*t), p*(r*t), p*(r*s))

def SpanLayout (p r s t l i j k m f g : Nat) :=
  let (z₁,z₂,z₃,z₄) := SpanTiles p r s t
  let (u₁,u₂,v₁,v₂) := if l=0 then (z₂,z₃,z₁,z₄)
    else if l=1 then (z₂,z₄,z₁,z₃) else (z₁,z₄,z₂,z₃)
  SpanBox u₁ u₂ ((p*(r*(s*t)))/2) i k m ∧
  SpanBox v₁ v₂ (5*(p*(r*(s*t)))/6) j f g

theorem span_lcm (hp : IsPrime p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hc : SpanSupport p r s t x) :
    modulus (p*(r*(s*(t*x))))*a ((r*s)*x)*a ((r*t)*x)*a ((s*t)*x) ≤
      a ((r*(s*t))*x)*a ((p*(s*t))*x)*a ((p*(r*t))*x)*a ((p*(r*s))*x) := by
  have hh := Nat.mul_le_mul_right (a (r*(s*x))) (span_four hp hr hs ht hx hc)
  rw [Nat.mul_assoc (_*_*_) (Q p _),quot] at hh
  simp only [Nat.mul_assoc]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_box
#print axioms A211384Rounding.span_lcm
