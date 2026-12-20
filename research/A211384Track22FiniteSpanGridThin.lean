import A211384Track22FiniteSpanGridTightSurge

/-!
# Split prime deletions by size to sharpen the local width bound
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l e : Finset Nat}

def spanNear (z B : Nat) (l : Finset Nat) := l.filter (fun i=>z/i≤B)
def spanFar (z B : Nat) (l : Finset Nat) := l.filter (fun i=>¬z/i≤B)

theorem SpanSheet.small_packet (h : SpanSheet z l)
    (hl : ¬SpanWidth (spanNear z B l) k) :
    ∃ e, SpanPacket z e ∧ k<e.card ∧ ∀ p∈e,p≤B := by
  classical
  unfold SpanWidth at hl
  push Not at hl
  obtain ⟨i,hi,hs⟩ := hl
  let m := (spanNear z B l).filter (fun j=>i≤j ∧ j<2*i)
  let f := fun j => z/j
  have hm : ∀ j∈m, Factor z (f j) ∧ 2<f j ∧ z=f j*j ∧ i≤j ∧ j<2*i := by
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨p,hp,hp',he⟩ := (h.1 _).mp (Finset.mem_filter.mp hj).1
    have h₁ : f j=p := by unfold f;rw [he,Nat.mul_div_cancel _ (by have := (h.2 _ (Finset.mem_filter.mp hj).1).1;omega)]
    rw [h₁]
    exact ⟨⟨hp,j,he⟩,by have := hp.large;omega,he,hj'⟩
  have hf : Set.InjOn f m := by
    intro s hs t ht he
    obtain ⟨_,_,hs',_⟩ := hm s hs
    obtain ⟨_,ht',ht'',_⟩ := hm t ht
    exact Nat.mul_left_cancel (by omega : 0<f t) (by rw [←ht'',←he,←hs'])
  refine ⟨m.image f,⟨?_,?_⟩,by rw [Finset.card_image_of_injOn hf];exact hs,?_⟩
  rotate_right
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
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



theorem SpanSheet.near_bound (h : SpanSheet z l) (hz : 27≤z)
    (hl : SpanWidth (spanNear z B l) k) :
    (∏ i∈spanNear z B l, Q 2 i)*7^k≤a (z-1)^k :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 7≤a 6) _))
    (hl.bound (by decide) (fun _ hi=>h.2 _ (Finset.mem_filter.mp hi).1) (by omega))

theorem SpanSheet.far_bound (h : SpanSheet z l) (hz : 27≤z)
    (hn : z≤n) (hp : Prior n) (ht : 5^t≤B) :
    (∏ i∈spanFar z B l,Q 2 i)^t*7^(spanFar z B l).card ≤ a (z-1)^(spanFar z B l).card := by
  rw [←Finset.prod_pow,←Finset.prod_const,←Finset.prod_const,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i hi
  obtain ⟨hi,hu⟩ := Finset.mem_filter.mp hi
  have hh := (h.2 _ hi).1
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 7≤a 6) (term_mono hh)))
  apply hp.tie_repeat_fee twoPrime.large (by omega) _ (by omega)
  have hv : 5^t<z/i := by omega
  have hw := Nat.mul_lt_mul_of_pos_right hv (by omega : 0< i)
  have hy := Nat.div_mul_le_self z i
  change 5^t*i≤z-1
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanSheet.small_packet
#print axioms A211384Rounding.SpanSheet.near_bound
#print axioms A211384Rounding.SpanSheet.far_bound
