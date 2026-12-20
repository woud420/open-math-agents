import A211384Track22FiniteSpanGridVacant

/-!
# Splitting ordered deletions across a gap in their primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B A : Nat} {l : List Nat}

def SpanSet (z x lB : Nat) (l : List Nat) :=
  ∀ i∈l, ∃ p, Factor z p ∧ p≤lB ∧ x=p*i

theorem span_grid_length (hz : 0<z) (hx : 0<x) (ht : 1<t)
    (hh : l.Pairwise (· > ·)) (hf : ∀ i∈l, ∃ p, Factor z p ∧ t≤p ∧ x=p*i)
    (hl : z≤t^k) : l.length≤k := by
  let f := fun i=>x/i
  have hf' : ∀ i∈l, Factor z (f i) ∧ t≤f i ∧ x=f i*i := by
    intro i hi
    obtain ⟨p,fp,hp,he⟩ := hf _ hi
    have hi' := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
    rw [show f i=p by unfold f;rw [he,Nat.mul_div_cancel _ hi']]
    exact ⟨fp,hp,he⟩
  have hu : (l.map f).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hh.imp_of_mem fun {i j} hi hj h=>span_remove_lt hx (hf' i hi).2.2 (hf' j hj).2.2 h
  have hp : ∀ p∈l.map f, Factor z p ∧ t≤p := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨(hf' i hi).1,(hf' i hi).2.1⟩
  have h₁ := Nat.le_trans (span_grid_power hz hu hp) hl
  rw [List.length_map] at h₁
  by_contra! h₂
  have h₃ := Nat.pow_le_pow_right (by omega : 0<t) h₂
  rw [Nat.pow_succ'] at h₃
  have := lt_index ht (Nat.pow_pos (n:=k) (by omega : 0<t))
  omega

theorem span_grid_split (hz : 0<z) (hx : 0<x) (ht : 1<t) (hl : z≤t^k)
    (hb : t≤B) (hs : SpanVacant z A B)
    (hh : l.Pairwise (· > ·)) (hf : ∀ i∈l, ∃ p, Factor z p ∧ x=p*i) :
    ∃ front tail, l=front++tail ∧ SpanSet z x B front ∧
      tail.length≤k ∧ ∀ i∈tail, A*i≤x/B := by
  have h₀ : ∃ front tail, l=front++tail ∧ SpanSet z x B front ∧
      ∀ i∈tail, ∃ p, Factor z p ∧ B<p ∧ x=p*i := by
    induction l with
    | nil => exact ⟨[],[],rfl,by simp [SpanSet],by simp⟩
    | cons d l ih =>
      obtain ⟨hd,ho⟩ := List.pairwise_cons.mp hh
      obtain ⟨p,fp,he⟩ := hf d (.head _)
      by_cases hp : p≤B
      · obtain ⟨front,tail,rfl,hm,h₁⟩ := ih ho (fun _ hi=>hf _ (.tail _ hi))
        refine ⟨d::front,tail,rfl,?_,h₁⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact ⟨p,fp,hp,he⟩
        exact hm i hi
      refine ⟨[],d::l,rfl,by simp [SpanSet],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi'
      · exact ⟨p,fp,by omega,he⟩
      obtain ⟨r,fr,hh⟩ := hf i hi
      exact ⟨r,fr,by have := span_remove_lt hx he hh (hd i hi');omega,hh⟩
  obtain ⟨front,tail,rfl,hm,h₁⟩ := h₀
  refine ⟨front,tail,rfl,hm,span_grid_length hz hx ht (List.pairwise_append.mp hh).2.1 ?_ hl,?_⟩
  · intro i hi
    obtain ⟨p,fp,hp,he⟩ := h₁ i hi
    exact ⟨p,fp,by omega,he⟩
  intro i hi
  obtain ⟨p,fp,hp,he⟩ := h₁ i hi
  apply (Nat.le_div_iff_mul_le (by omega : 0<B)).mpr
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (hs p fp hp).le) (Nat.le_of_eq he.symm)

end A211384Rounding
#print axioms A211384Rounding.span_grid_length
#print axioms A211384Rounding.span_grid_split
