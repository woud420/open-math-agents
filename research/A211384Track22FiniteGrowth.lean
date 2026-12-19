import A211384Track22OffsetLCeilBox
import A211384Track22JointTailAll
import A211384Track22FourOddDistinct
import A211384Track22BoundedPart
import A211384Track22SharedPeak

/-!
# Growth above doubling in a prefix with ordered quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def dilationLimit (b v : Nat) := 8*v*recordBox (b*b)

theorem Prior.dilation (h : Prior n) (hv : 0<v) (hu : 2*v<u)
    (hx : dilationLimit b v≤x) (hy : u*x≤v*y) (hn : y≤n) : b*a x<a y := by
  have hi := Nat.mul_le_mul_right x (by omega : 2*v+1≤u)
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm 2 v] at hi
  have ht := recordBox_ge (b*b)
  unfold dilationLimit at hx
  have hh := Nat.le_mul_of_pos_left (recordBox (b*b)) (by omega : 0<8*v)
  have he := Nat.lt_of_mul_lt_mul_left
    (by omega : v*(2*x)<v*y)
  obtain ⟨d,hd,hd',hb⟩ := h.offset_double_record (by omega : recordBox (b*b)<n)
  obtain ⟨i,hi',ho,hl,hr⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have ha := Nat.mul_lt_mul_of_pos_left hr (by omega : 0<v)
  have hm := Nat.mul_le_mul_left v hd'
  rw [Nat.mul_add, Nat.mul_left_comm v 2 d] at ha
  rw [Nat.mul_comm 8 v, Nat.mul_assoc, Nat.mul_left_comm v 8] at hx
  rw [Nat.mul_left_comm v 2] at hm
  rw [Nat.mul_left_comm v 2] at hi
  have ht' : 2*(i*d)<y := Nat.lt_of_mul_lt_mul_left
    (by rw [Nat.mul_left_comm v 2];omega : v*(2*(i*d))<v*y)
  have hh' := h.row (by decide : 0<2) hi' hd (.inr ho) (by omega)
  have hv' := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hb hh')
    (positive (Nat.mul_pos hi' (by omega : 0<d)))
  rw [quot] at hv'
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hl))
    (Nat.lt_of_lt_of_le hv' (term_mono ht'.le))

theorem above_or_bounded :
    AboveTwo ∨ ∃ t, ∀ n, Prior n → n≤t := by
  by_cases hh : ∃ t, ∀ n, Prior n → n≤t
  · exact .inr hh
  left
  intro b u v hv hu
  refine ⟨dilationLimit b v,?_⟩
  intro x y hx hy
  apply Nat.lt_of_not_ge
  intro he
  exact hh ⟨y,fun n h => Nat.le_of_not_lt fun hl =>
    Nat.not_le_of_lt (h.dilation hv hu hx hy hl.le) he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.dilation
#print axioms A211384Rounding.above_or_bounded
