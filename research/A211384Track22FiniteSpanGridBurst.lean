import A211384Track22FiniteSpanGridSqrt

/-!
# A long list of prime factors with controlled upper endpoint
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B b : Nat} {l : List Nat}

theorem span_grid_tight (ht : 0<t) (hx : 0<x) (hp : SpanTariff p b)
    (ho : l.Pairwise (· > ·)) (hs : ∀ i∈l,∃ r,Factor z r ∧ x=r*i) :
    ∃ B front tail, t≤B ∧ B≤6^front.length*t ∧ l=front++tail ∧
      SpanSet z x B front ∧ p*(b*spanCharge p tail)≤x/B := by
  induction l generalizing t with
  | nil => exact ⟨t,[],[],by simp [SpanSet,spanCharge]⟩
  | cons d l ih =>
    by_cases hh : p*(b*spanCharge p (d::l))≤x/t
    · exact ⟨t,[],d::l,Nat.le_refl _,by simp,
        rfl,by simp [SpanSet],hh⟩
    obtain ⟨hd,ho'⟩ := List.pairwise_cons.mp ho
    obtain ⟨B,front,tail,hb,h₀,rfl,h₁,h₂⟩ :=
      ih (by omega : 0<6*t) ho' (fun _ hi=>hs _ (.tail _ hi))
    refine ⟨B,d::front,tail,by omega,by rwa [List.length_cons,Nat.pow_succ,Nat.mul_assoc],rfl,?_,h₂⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi'
    · obtain ⟨r,fr,he⟩ := hs i (.head _)
      refine ⟨r,fr,?_,he⟩
      cases front with
      | nil => exact span_grid_enlarge hp ht h₂ hb (by exact Nat.lt_of_not_ge hh) he
      | cons j front =>
        obtain ⟨s,_,hs',he'⟩ := h₁ j (.head _)
        have := span_remove_lt hx he he' (hd _ (.head _))
        omega
    exact h₁ _ hi'

def SpanBurst (z t B : Nat) :=
  ∃ l : List Nat, l.Pairwise (· < ·) ∧ (∀ p∈l,Factor z p ∧ t<p ∧ p≤6^l.length*t) ∧
    ∃ p∈l,B<p

theorem span_grid_burst (hx : 0<x) (_hb : t≤B)
    (ho : l.Pairwise (· > ·)) (hh : k≤6^l.length*t)
    (hf : ∀ i∈l,∃ p,Factor z p ∧ t<p ∧ x=p*i)
    (hs : SpanSet z x k l) (hu : ¬SpanSet z x B l) : SpanBurst z t B := by
  let f := fun i=>x/i
  have hf' : ∀ i∈l, Factor z (f i) ∧ t<f i ∧ f i≤k ∧ x=f i*i := by
    intro i hi
    obtain ⟨p,fp,hp,he⟩ := hf _ hi
    obtain ⟨r,_,hr,he'⟩ := hs _ hi
    have hi' := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
    have := Nat.mul_right_cancel hi' (he.symm.trans he')
    rw [show f i=p by unfold f;rw [he,Nat.mul_div_cancel _ hi']]
    exact ⟨fp,hp,by omega,he⟩
  have ho' : (l.map f).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact ho.imp_of_mem fun {i j} hi hj h=>span_remove_lt hx (hf' i hi).2.2.2 (hf' j hj).2.2.2 h
  refine ⟨l.map f,ho',?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨fp,hp,hk,_⟩ := hf' i hi
    rw [List.length_map]
    exact ⟨fp,hp,by omega⟩
  by_contra! he
  apply hu
  intro i hi
  obtain ⟨fp,_,_,hh⟩ := hf' i hi
  exact ⟨f i,fp,he _ (List.mem_map.mpr ⟨i,hi,rfl⟩),hh⟩

end A211384Rounding
#print axioms A211384Rounding.span_grid_tight
#print axioms A211384Rounding.span_grid_burst
