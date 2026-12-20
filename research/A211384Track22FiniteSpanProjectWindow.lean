import A211384Track22FiniteSpanWindowPrePeak
import A211384Track22OriginProject

/-!
# A pair of large jumps around every odd divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z i j b : Nat}

def SpanDrop (q z b : Nat) :=
  Peak 2 q z ∧ 27≤z ∧ 3*z≤q ∧ Q 2 z*b<6*Q 2 (z-1)

def SpanPoint (z i : Nat) := 0< i ∧ i<z ∧ ∃ r, 1<r ∧ ¬2∣r ∧ z=r*i

theorem SpanDrop.low (h : SpanDrop q z b) (hi : SpanPoint z i) :
    Q 2 (q*i)≤Q 2 z := by
  obtain ⟨hp,_⟩ := h
  obtain ⟨hi,_,r,hr,ho,rfl⟩ := hi
  exact hp.joint_project hr (.inr ho) hi

theorem span_point_shift (hz : 27≤z) (hq : 3*z≤q) (hi : SpanPoint z i) :
    (∃ d, 0<d ∧ ¬2∣d ∧ q*(i-1)≤d*(z-1) ∧ d*(z-1)≤q*i) ∧
    ∃ d, 0<d ∧ ¬2∣d ∧ q*i≤d*(z-1) ∧ d*(z-1)≤q*i+2*(z-1) ∧ d*(z-1)<q*z := by
  obtain ⟨hi,hj,r,hr,_,he⟩ := hi
  have h₀ := Nat.mul_le_mul_right i hr
  have h₁ := Nat.le_mul_of_pos_right q hi
  have h₂ := Nat.mul_le_mul_left q (by omega : i+1≤z)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  let a := (q*i)/(z-1)
  have ha : a*(z-1)≤q*i := Nat.div_mul_le_self ..
  have hb : q*i<(a+1)*(z-1) := by
    rw [Nat.mul_comm (a+1)]
    exact Nat.lt_mul_div_succ _ (by omega : 0<z-1)
  rw [Nat.succ_mul] at hb
  have hc : 2≤a := (Nat.le_div_iff_mul_le (by omega : 0<z-1)).mpr (by omega)
  have hd := Nat.sub_mul a 1 (z-1)
  have hf : q*(i-1)+q=q*i := by rw [←Nat.mul_succ, show (i-1).succ=i by omega]
  rw [Nat.one_mul] at hd
  by_cases ho : 2∣a
  · exact ⟨⟨a-1,by omega,by omega,by omega,by omega⟩,
      ⟨a+1,by omega,by omega,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega,
      by rw [Nat.succ_mul];omega⟩⟩
  exact ⟨⟨a,by omega,ho,by omega,ha⟩,
    ⟨a+2,by omega,by omega,by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega,
      by rw [Nat.add_mul];omega⟩⟩

theorem SpanDrop.first (h : SpanDrop q z b) (hi : SpanPoint z i) :
    b*a (q*(i-1))<6*a (q*i) := by
  obtain ⟨hp,hz,hq,hf⟩ := h
  obtain ⟨d,hd,ho,hl,hu⟩ := (span_point_shift hz hq hi).1
  obtain ⟨hi,_,r,hr,ho',rfl⟩ := hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (term_mono hl))
    (hp.project_fall hr hi (by omega) (.inr ho') hf hd (.inr ho) hu)

theorem SpanDrop.second (h : SpanDrop q z b) (hi : SpanPoint z i) :
    b*a (q*(2*i))<6*a (q*(2*i+2)) := by
  obtain ⟨hp,hz,hq,hf⟩ := h
  obtain ⟨d,hd,ho,hl,hu,hk⟩ := (span_point_shift hz hq hi).2
  obtain ⟨hi,_,r,hr,ho',rfl⟩ := hi
  have h₁ := hp.project_rise hr hi (by omega) (.inr ho') hf hd (.inr ho) hk hl
  rw [Nat.mul_left_comm q 2]
  apply Nat.lt_of_lt_of_le h₁
  apply Nat.mul_le_mul_left
  apply term_mono
  rw [Nat.mul_add, Nat.mul_left_comm q 2, Nat.mul_comm q 2]
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanDrop.low
#print axioms A211384Rounding.span_point_shift
#print axioms A211384Rounding.SpanDrop.first
#print axioms A211384Rounding.SpanDrop.second
