import A211384Track22FiniteSpanProjectNeighbors

/-!
# A largest dyadic cluster of odd primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z i : Nat} {l e : Finset Nat}

def SpanPacket (z : Nat) (e : Finset Nat) :=
  (∀ r∈e, Factor z r ∧ 2<r) ∧ (∀ r∈e, ∀ s∈e,r<2*s)

theorem SpanSheet.packet (h : SpanSheet z l) (_hz : 27≤z)
    (hl : ¬SpanWidth l k) :
    ∃ e, SpanPacket z e ∧ k<e.card := by
  classical
  unfold SpanWidth at hl
  push Not at hl
  obtain ⟨i,hi,hs⟩ := hl
  let m := l.filter (fun j=>i≤j ∧ j<2*i)
  let f := fun j => z/j
  have hm : ∀ j∈m, Factor z (f j) ∧ 2<f j ∧ z=f j*j ∧ i≤j ∧ j<2*i := by
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨p,hp,hp',he⟩ := (h.1 _).mp hj
    have h₁ : f j=p := by unfold f;rw [he,Nat.mul_div_cancel _ (by have := (h.2 _ hj).1;omega)]
    rw [h₁]
    exact ⟨⟨hp,j,he⟩,by have := hp.large;omega,he,hj'⟩
  have hf : Set.InjOn f m := by
    intro s hs t ht he
    obtain ⟨_,_,hs',_⟩ := hm s hs
    obtain ⟨_,ht',ht'',_⟩ := hm t ht
    exact Nat.mul_left_cancel (by omega : 0<f t) (by rw [←ht'',←he,←hs'])
  refine ⟨m.image f,⟨?_,?_⟩,by rw [Finset.card_image_of_injOn hf];exact hs⟩
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(hm j hj).1,(hm j hj).2.1⟩
  intro r hr s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨_,_,hu',hu'',_⟩ := hm u hu
  obtain ⟨_,hv',hv'',_,hv'''⟩ := hm v hv
  have ht := Nat.mul_lt_mul_of_pos_left (by omega : v<2*u) (by omega : 0<f v)
  apply Nat.lt_of_mul_lt_mul_right (a:=u)
  rw [←hu',Nat.mul_assoc]
  rw [Nat.mul_left_comm (f v) 2,← hv''] at ht
  exact ht

theorem span_packet_pair (hp : Factor z p) (hr : Factor z r)
    (hp' : 2<p) (hr' : 2<r) (he : p≠r) :
    SpanOddDiv z (p*r) := by
  have hm := Nat.mul_le_mul hp' hr'
  refine ⟨by omega,?_,(hp.coprime hr he).mul_dvd_of_dvd_of_dvd hp.dvd hr.dvd⟩
  exact fun h=>Or.elim (Nat.prime_two.dvd_mul.mp h)
    (odd_prime_not_even hp.prime hp') (odd_prime_not_even hr.prime hr')

end A211384Rounding
#print axioms A211384Rounding.SpanSheet.packet
#print axioms A211384Rounding.span_packet_pair
