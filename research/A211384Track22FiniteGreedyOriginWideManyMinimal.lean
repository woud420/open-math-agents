import A211384Track22FiniteGreedyOriginWideManyForce

/-!
# Minimal sources with a common large prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat}

def OriginFew (L : Finset Nat) (u : Nat) :=
  ∀ r∈L,∀ s∈L,∀ t∈L,u∣r → u∣s → u∣t → r=s ∨ r=t ∨ s=t

def OriginEligible (L : Finset Nat) (q u : Nat) :=
  0<u ∧ OriginFew L u ∧ q∣multiplier u

def OriginMinimal (L : Finset Nat) (q u : Nat) :=
  OriginEligible L q u ∧ ∀ v,OriginEligible L q v → v∣u → u≤v

theorem origin_many_minimal (hh : OriginEligible L q u) (hd : u∣r) :
    ∃ v,OriginMinimal L q v ∧ v∣r := by
  classical
  have h₁ : ∃ v,OriginEligible L q v ∧ v∣r := ⟨u,hh,hd⟩
  obtain ⟨h₂,h₃⟩ := Nat.find_spec h₁
  exact ⟨_,⟨h₂,fun _ he h=>Nat.find_min' h₁ ⟨he,Nat.dvd_trans h h₃⟩⟩,h₃⟩

theorem origin_many_few (h : OriginFew L d) :
    (L.filter (fun r=>d∣r)).card≤2 := by
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := Finset.two_lt_card.mp hh
  obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hr
  obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
  obtain ⟨ht,hf⟩ := Finset.mem_filter.mp ht
  rcases h _ hr _ hs _ ht hd he hf with h|h|h
  · exact hrs h
  · exact hrt h
  · exact hst h

theorem OriginRowFrame.retrieve (o : OriginRowFrame p z u i L) (h : Peak p p z)
    (hr : r∈L) (ht : Nat.Prime t)
    (ha : (originManyCost L z r*Nat.lcmUpto b^((p*p*z).log2+1)).factorization t<
      (a r).factorization t) :
    ∃ d,OriginMinimal L (t^((Nat.lcmUpto b).factorization t+1)) d ∧ d∣r := by
  have hc := (origin_many_cost h.base L r).1
  rw [origin_value_mul hc (Nat.pow_pos (Nat.lcmUpto_pos _)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ha
  obtain ⟨h₁,h₂,h₃⟩ := o.row _ hr
  obtain ⟨d,hd,hd',he,hf⟩ := origin_row_large_power h₁ h₂.le ht ha
  apply origin_many_minimal (u:=d) _ hd'
  refine ⟨hd,?_,hf⟩
  intro x hx y hy w hw h₄ h₅ h₆
  by_contra! hn
  by_cases h₈ : r=x
  · subst x
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (o.charge hr hy hw hn.1 hn.2.1 hn.2.2 hd' h₅ h₆) t)
  by_cases h₉ : r=y
  · subst y
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (o.charge hr hx hw hn.1.symm hn.2.2 hn.2.1 hd' h₄ h₆) t)
  exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
    (o.charge hr hx hy h₈ h₉ hn.1 hd' h₄ h₅) t)

end A211384Rounding
#print axioms A211384Rounding.origin_many_minimal
#print axioms A211384Rounding.origin_many_few
#print axioms A211384Rounding.OriginRowFrame.retrieve
