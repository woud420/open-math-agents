import A211384Track22FiniteSpanGridLocal

/-!
# Finding a gap above an arbitrary root of the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B A : Nat} {l : List Nat}

theorem span_grid_power (hz : 0<z) (hh : l.Pairwise (· < ·))
    (hf : ∀ p∈l, Factor z p ∧ t≤p) : t^l.length≤z := by
  induction l generalizing z with
  | nil => simpa using (show 1≤z from hz)
  | cons p l ih =>
    obtain ⟨fp,hp⟩ := hf p (.head _)
    obtain ⟨y,rfl⟩ := fp.dvd
    have hy := Nat.pos_of_mul_pos_left hz
    obtain ⟨hh,hh'⟩ := List.pairwise_cons.mp hh
    have h₀ : ∀ r∈l, Factor y r ∧ t≤r := by
      intro r hr
      obtain ⟨fr,h₁⟩ := hf r (.tail _ hr)
      exact ⟨⟨fr.prime,(fr.coprime fp (ne_of_gt (hh _ hr))).dvd_of_dvd_mul_left fr.dvd⟩,h₁⟩
    rw [List.length_cons,Nat.pow_succ']
    exact Nat.mul_le_mul hp (ih hy hh' h₀)

def SpanVacant (z A B : Nat) :=
  ∀ p, Factor z p → B<p → A*B<p

theorem span_grid_filled (ht : 1<t) (ha : 1<A)
    (hh : ∀ B, t≤B → B≤A^k*t → ¬SpanVacant z A B) :
    ∃ l : List Nat, l.Pairwise (· < ·) ∧ l.length=k+1 ∧
      ∀ p∈l, Factor z p ∧ t≤p := by
  induction k generalizing t with
  | zero =>
    have h₀ := hh t (by omega) (by simp)
    unfold SpanVacant at h₀
    push Not at h₀
    obtain ⟨p,fp,hp,_⟩ := h₀
    exact ⟨[p],by simp,by simp,by simpa using And.intro fp hp.le⟩
  | succ k ih =>
    have h₀ := hh t (by omega)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<A)))
    unfold SpanVacant at h₀
    push Not at h₀
    obtain ⟨p,fp,hp,h₁⟩ := h₀
    have h₂ : ∀ B,A*t≤B → B≤A^k*(A*t) → ¬SpanVacant z A B := by
      intro B hb hb'
      apply hh B (by omega)
      rwa [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨l,ho,hl,hf⟩ := ih (by omega) h₂
    have h₃ : ∀ r∈l,p<r := by
      intro r hr
      have hr' := hf _ hr
      have h₄ : p≠A*t := by
        intro he
        have := fp.prime.factors t ⟨A,by rw [he,Nat.mul_comm]⟩
        omega
      omega
    refine ⟨p::l,List.pairwise_cons.mpr ⟨h₃,ho⟩,by simp [hl],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨fp,by omega⟩
    exact ⟨(hf _ hr).1,by have := h₃ r hr;omega⟩

theorem span_grid_vacant (hz : 0<z) (ht : 1<t) (ha : 1<A) (hl : z≤t^k) :
    ∃ B, t≤B ∧ B≤A^k*t ∧ SpanVacant z A B := by
  by_contra! hh
  obtain ⟨l,ho,h₁,hf⟩ := span_grid_filled ht ha hh
  have hu := span_grid_power hz ho hf
  rw [h₁,Nat.pow_succ'] at hu
  have := lt_index ht (Nat.pow_pos (n:=k) (by omega : 0<t))
  omega

end A211384Rounding
#print axioms A211384Rounding.span_grid_power
#print axioms A211384Rounding.span_grid_filled
#print axioms A211384Rounding.span_grid_vacant
