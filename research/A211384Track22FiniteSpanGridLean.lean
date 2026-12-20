import A211384Track22FiniteSpanGridBurst

/-!
# Truncating the fee in the absence of such a prime block
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B b : Nat} {l : List Nat}

theorem span_grid_lean (hx : 0<x) (hp : SpanTariff p b)
    (hu : ¬SpanBurst z t m) (hb : t≤m) (ht' : 1<t)
    (ho : l.Pairwise (· > ·)) (hs : ∀ i∈l,∃ r,Factor z r ∧ x=r*i) :
    ∃ B front tail, t≤B ∧ l=front++tail ∧
      SpanSet z x B front ∧ SpanSet z x m front ∧ p*(b*spanCharge p tail)≤x/B := by
  have he : ∃ front tail, l=front++tail ∧ SpanSet z x t front ∧
      ∀ i∈tail, ∃ p, Factor z p ∧ t<p ∧ x=p*i := by
    induction l with
    | nil => exact ⟨[],[],rfl,by simp [SpanSet],by simp⟩
    | cons d l ih =>
      obtain ⟨hd,ho'⟩ := List.pairwise_cons.mp ho
      obtain ⟨p,fp,he⟩ := hs d (.head _)
      by_cases hp : p≤t
      · obtain ⟨front,tail,rfl,hm,h₁⟩ := ih ho' (fun _ hi=>hs _ (.tail _ hi))
        refine ⟨d::front,tail,rfl,?_,h₁⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact ⟨p,fp,hp,he⟩
        exact hm i hi
      refine ⟨[],d::l,rfl,by simp [SpanSet],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi'
      · exact ⟨p,fp,by omega,he⟩
      obtain ⟨r,fr,hh⟩ := hs i hi
      exact ⟨r,fr,by have := span_remove_lt hx he hh (hd i hi');omega,hh⟩
  obtain ⟨front,tail,rfl,hm,h₁⟩ := he
  have ho' := (List.pairwise_append.mp ho).2.1
  obtain ⟨B,l₁,l₂,hb',h₃,rfl,h₄,h₅⟩ :=
    span_grid_tight (by omega : 0<t) hx hp ho' (fun _ hi=>hs _ (List.mem_append.mpr (.inr hi)))
  have h₆ : SpanSet z x m l₁ := by
    by_contra hh
    exact hu (span_grid_burst hx hb (List.pairwise_append.mp ho').1 h₃
      (fun _ hi=>h₁ _ (List.mem_append.mpr (.inl hi))) h₄ hh)
  refine ⟨B,front++l₁,l₂,hb',by rw [List.append_assoc],?_,?_,h₅⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨p,fp,hp,he⟩ := hm i hi
      exact ⟨p,fp,by omega,he⟩
    exact h₄ _ hi
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · obtain ⟨p,fp,hp,he⟩ := hm i hi
    exact ⟨p,fp,by omega,he⟩
  exact h₆ _ hi

theorem Prior.span_grid_lean (h : Prior n) (hx : 0<x)
    (ht : 1<t) (hl : ¬SpanBurst z t d) (hb' : t≤d) (hp : SpanTariff p b)
    (hh : l.Pairwise (· > ·)) (hf : ∀ i∈l, ∃ p, Factor z p ∧ x=p*i)
    (hy : 1<y) (hu : y≤x) (he : ∀ i∈l,y≤ i) (hn : x<n) :
    ∃ l' : List Nat, l'⊆l ∧ l'.Pairwise (· > ·) ∧ SpanSet z x d l' ∧
      ∃ m,y≤m ∧ m≤max y (x/t) ∧ (∀ i∈l', m≤ i) ∧ fee p l*a y≤fee p l'*a m := by
  obtain ⟨B,front,tail,hb,rfl,hm,hd,h₂⟩ := A211384Rounding.span_grid_lean hx hp hl hb' ht hh hf
  obtain ⟨ho,_,_⟩ := List.pairwise_append.mp hh
  have ha : ∀ i∈tail, y≤ i := fun _ hi=>he _ (List.mem_append.mpr (.inr hi))
  let m := max y (x/B)
  have h₃ : ∀ i∈front, m≤ i := by
    intro i hi
    obtain ⟨r,fr,hr,hi'⟩ := hm i hi
    have h₀ := fr.prime.large
    have h₄ : x/B≤x/r := Nat.div_le_div_left hr (by omega)
    have h₅ : x/r=i := by rw [hi',Nat.mul_div_cancel_left _ (by omega)]
    have := he _ (List.mem_append.mpr (.inl hi))
    unfold m
    omega
  have h₆ := Nat.div_le_self x B
  have h₇ : x/B≤x/t := Nat.div_le_div_left hb (by omega)
  have hn' : m≤x := by unfold m;omega
  refine ⟨front,fun _ hi=>List.mem_append.mpr (.inl hi),ho,hd,
    m,le_max_left _ _,by unfold m;omega,h₃,?_⟩
  rw [span_fee_append,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h.span_grid_precharge hp ha hy (le_max_left _ _)
    (by omega) (Nat.le_trans h₂ (le_max_right _ _)))

end A211384Rounding
#print axioms A211384Rounding.span_grid_lean
#print axioms A211384Rounding.Prior.span_grid_lean
