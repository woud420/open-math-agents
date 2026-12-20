import A211384Track22FiniteSpanGridPower

/-!
# Selecting the cutoff by total cost of later quotients
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B b : Nat} {l : List Nat}

def SpanTariff (p b : Nat) := p=2 ∧ b=2 ∨ p=3 ∧ b=1

theorem span_grid_enlarge (hp : SpanTariff p b) (ht : 0<t)
    (hh : p*(b*spanCharge p l)≤x/B) (hb : 6*t≤B)
    (hu : x/t<p*(b*spanCharge p (d::l))) (he : x=r*d) : r≤B := by
  by_contra! hr
  have h₀ := Nat.mul_le_mul (Nat.le_trans hb hr.le) (Nat.le_refl d)
  rw [Nat.mul_assoc,←he] at h₀
  have h₁ := (Nat.le_div_iff_mul_le (by omega : 0<B)).mp hh
  rw [Nat.mul_comm] at h₁
  have h₂ := Nat.le_trans (Nat.mul_le_mul_right _ hb) h₁
  rw [Nat.mul_assoc] at h₂
  have h₃ := (Nat.div_lt_iff_lt_mul ht).mp hu
  rw [Nat.mul_comm _ t,spanCharge] at h₃
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [Nat.mul_left_comm t,Nat.mul_left_comm t,Nat.mul_add t,Nat.mul_left_comm t] at h₃ <;>
    rw [Nat.mul_left_comm t,Nat.mul_left_comm t] at h₂ <;> omega

theorem span_grid_envelope (ht : 0<t) (hx : 0<x) (hp : SpanTariff p b)
    (ho : l.Pairwise (· > ·)) (hs : ∀ i∈l,∃ r,Factor z r ∧ x=r*i) :
    ∃ B front tail, t≤B ∧ B≤6^l.length*t ∧ l=front++tail ∧
      SpanSet z x B front ∧ p*(b*spanCharge p tail)≤x/B := by
  induction l generalizing t with
  | nil => exact ⟨t,[],[],by simp [SpanSet,spanCharge]⟩
  | cons d l ih =>
    by_cases hh : p*(b*spanCharge p (d::l))≤x/t
    · exact ⟨t,[],d::l,Nat.le_refl _,Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<6)),
        rfl,by simp [SpanSet],hh⟩
    obtain ⟨hd,ho'⟩ := List.pairwise_cons.mp ho
    obtain ⟨B,front,tail,hb,h₀,rfl,h₁,h₂⟩ :=
      ih (by omega : 0<6*t) ho' (fun _ hi=>hs _ (.tail _ hi))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    refine ⟨B,d::front,tail,by omega,h₀,rfl,?_,h₂⟩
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

end A211384Rounding
#print axioms A211384Rounding.span_grid_enlarge
#print axioms A211384Rounding.span_grid_envelope
