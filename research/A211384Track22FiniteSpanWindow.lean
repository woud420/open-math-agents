import A211384Track22FiniteSpanGroupAnyPeak

/-!
# A cumulative bound for the shifted deletion quotients
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

def SpanWindow (b x : Nat) := ∃ p r s t,
  Factor x p ∧ Factor x r ∧ Factor x s ∧ Factor x t ∧
  2<p ∧ p<r ∧ r<s ∧ s<t ∧ t<b*p

def SpanSkip (b : Nat) (l : List Nat) :=
  ∀ d∈l, ∀ i∈l, ∀ j∈l, ∀ k∈l, i<d → j< i → k<j → b*k≤d

def spanCharge (p : Nat) : List Nat → Nat
  | [] => 0
  | d::l => d+p*spanCharge p l

theorem SpanSkip.tail (h : SpanSkip b (d::l)) : SpanSkip b l :=
  fun _ hi _ hj _ hk _ hm=>h _ (.tail _ hi) _ (.tail _ hj) _ (.tail _ hk) _ (.tail _ hm)

theorem SpanFourSet.skip (hl : SpanFourSet x y l) (hy : 0<y)
    (ht : ¬SpanWindow b x) : SpanSkip b l := by
  intro d hd i hi j hj k hk h₁ h₂ h₃
  obtain ⟨p,fp,hp,ep⟩ := hl d hd
  obtain ⟨r,fr,_,er⟩ := hl i hi
  obtain ⟨s,fs,_,es⟩ := hl j hj
  obtain ⟨t,ft,_,et⟩ := hl k hk
  exact Nat.le_of_not_gt fun hh=>ht ⟨p,r,s,t,fp,fr,fs,ft,hp,span_remove_lt hy ep er h₁,
    span_remove_lt hy er es h₂,span_remove_lt hy es et h₃,
    span_remove_gap hy ep et (by omega)⟩

theorem SpanWindow.weaken {c : Nat} (h : SpanWindow b x) (hc : b≤c) :
    SpanWindow c x := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs,ht,h₁⟩ := h
  exact ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs,ht,Nat.lt_of_lt_of_le h₁
    (Nat.mul_le_mul_right _ hc)⟩

theorem SpanWindow.dense (h : SpanWindow b x) : SpanFourDense b x := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs,ht,h₁⟩ := h
  exact ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs,ht,by omega,
    Nat.lt_of_lt_of_le (by omega : s<b*p) (Nat.mul_le_mul_left _ hr.le),
    Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _ (by omega))⟩

end A211384Rounding
#print axioms A211384Rounding.SpanSkip.tail
#print axioms A211384Rounding.SpanFourSet.skip
#print axioms A211384Rounding.SpanWindow.weaken
#print axioms A211384Rounding.SpanWindow.dense
