import A211384Track22FourBoundOneInterChain

/-!
# Retaining a third deletion whenever the first two remain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def InterFour (p A : Nat) : Prop :=
  ∃ d z y, Removed p A d ∧ Removed p A z ∧ Removed p A y ∧ d<z ∧ z<y

theorem SingleInter.two (f : SingleInter n b p A t)
    (hq : InterFour p A) (hl : ∀ i, i∈l ↔ Removed p A i)
    (ho : l.Pairwise (· < ·)) :
    ∀ d z, l.filter (fun i=>decide (t≤i))=[d,z] → (p*d)%3=1 ∨ (p*z)%3=1 := by
  intro d z he
  have hm (i : Nat) : (Removed p A i ∧ t≤i) ↔ i=d ∨ i=z := by
    have hi := List.mem_filter (x:=i) (as:=l) (p:=(fun i=>decide (t≤i)))
    rw [he] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,hl,decide_eq_true_eq] at hi
    exact hi.symm
  obtain ⟨u,v,w,hu,hv,hw,huv,hvw⟩ := hq
  have hh : u<t := by
    apply Nat.lt_of_not_ge
    intro h
    have := (hm u).mp ⟨hu,h⟩
    have := (hm v).mp ⟨hv,by omega⟩
    have := (hm w).mp ⟨hw,by omega⟩
    omega
  obtain ⟨hd,ht⟩ := (hm d).mpr (.inl rfl)
  obtain ⟨hz,ht'⟩ := (hm z).mpr (.inr rfl)
  have ht₁ := ho.filter (fun i=>decide (t≤i))
  rw [he] at ht₁
  exact f.later u d z hu hd hz (by omega) ((List.pairwise_cons.mp ht₁).1 _ (.head _))

end A211384Rounding
#print axioms A211384Rounding.SingleInter.two
