import A211384Track22SpanInner
import A211384Track22SpanShort

/-!
# A necessary composite decrease at a minimal two-prime divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ShortDrop (z : Nat) :=
  ∃ r t x i j, IsPrime r ∧ IsPrime t ∧ r<t ∧ 1<x ∧ r*(t*x)∣z ∧
    MinimalJump (r*(t*x)) ∧ 26≤i ∧ t*x-2≤i ∧ i<t*x ∧ ¬IsPrime i ∧
    Q r i<Q r x ∧ Q r (t*x-1)<Q r x ∧ Q r (t*x)=Q r x ∧
    Q t (r*x-1)<Q t x ∧ Q t (r*x)=Q t x ∧
    x<j ∧ j≤i ∧ Q r j<Q r x ∧ Q r x≤Q r (j-1) ∧
    (Q r x-Q r j)*multiplier j<Q r x ∧ ¬residual (Q r x) (Q r j)∣multiplier j ∧
    (j<r*x ∨ ¬IsPrime j ∧ a (j-1)+1<a j)

theorem Prior.short_drop (h : Prior n) (hz : 3≤z) (hn : z<n)
    (hh : 2*a (z-1)<a z) (hc : ¬ThreeDistinct z) : ShortDrop z := by
  obtain ⟨w,hw,hm⟩ := minimal_jump hz hh
  have hv := Nat.le_of_dvd (by omega : 0<z) hw
  have ht' := not_three_below hc hw
  obtain ⟨r,t,x,hr,ht,hl,hx,rfl,h₁,h₂,h₃,h₄⟩ := h.minimal_pair hm (by omega) ht'
  obtain ⟨i,hi,hu,hi',hx',hp,ha⟩ := minimal_composite hm hr ht ht' hl hx h₂
  obtain ⟨j,hj⟩ := first_below_paid hr.large hx hx' ha
  exact ⟨r,t,x,i,j,hr,ht,hl,hx,hw,hm,hi,hu,hi',hp,ha,h₁,h₂,h₃,h₄,hj⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.short_drop
