import A211384Track22FiniteJointLossQuarter

/-!
# One of the three locations carries a large divisor with the same simultaneous greedy supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointLocation (p q z k b w c u v t n : Nat) (o : Nat) :=
  ∃ i j x y, IsPrime t ∧ b<t^x ∧ w<t^y ∧
    CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
    jointLength (z/i)≤jointLimit z k ∧
    JointMarked p q z c u v (t^n) i j ∧
    jointHigh z<t^((n-1)/4+1) ∧
    match o with
    | 0 => t^((n-1)/4+1)∣multiplier (p*q*z)
    | 1 => t^(3*((n-1)/4)+1)∣lossDiv p q z ∧ OriginRise p q z (t^((n-1)/4+1))
    | _ => t^(3*((n-1)/4)+1)∣lossDiv p q z ∧ Nat.lcm i j=z ∧
      Nat.Coprime (z/i) (z/j) ∧ OriginEdges p q z i j (t^((n-1)/4+1))

theorem JointShift.location (he : JointShift p q z k b w c u v t n) :
    ∃ o, o≤2 ∧ JointLocation p q z k b w c u v t n o := by
  obtain ⟨i,j,x,y,ht,h₁,h₂,hi,hj,hm,hh,hu,he⟩ := he
  rcases he with he|⟨hd,he|he⟩
  · exact ⟨0,by decide,i,j,x,y,ht,h₁,h₂,hi,hj,hm,hh,hu,he⟩
  · exact ⟨1,by decide,i,j,x,y,ht,h₁,h₂,hi,hj,hm,hh,hu,hd,he⟩
  exact ⟨2,by decide,i,j,x,y,ht,h₁,h₂,hi,hj,hm,hh,hu,hd,he⟩

theorem joint_large_subset {l : Finset Nat} {f : Nat→Nat} {P : Nat→Nat→Prop}
    (hp : ∀ t∈l,∃ o,o≤2 ∧ P t o)
    (hh : a (z-1)<(∏ t∈l,f t)^64) :
    ∃ o, o≤2 ∧ ∃ s⊆l, (∀ t∈s,P t o) ∧ a (z-1)<(∏ t∈s,f t)^192 := by
  choose! g hg using hp
  let e := fun o=>l.filter (fun t=>g t=o)
  by_contra! h
  have ht : ∀ o∈Finset.range 3,(∏ t∈e o,f t)^192≤a (z-1) := by
    intro o ho
    have hl := Finset.mem_range.mp ho
    exact h o (by omega) (e o) (Finset.filter_subset _ _)
      (fun t ht=>by obtain ⟨hv,hu⟩ := Finset.mem_filter.mp ht;rw [←hu];exact (hg t hv).2)
  have he := Finset.prod_le_prod' ht
  have hu : ∏ o∈Finset.range 3,∏ t∈e o,f t=∏ t∈l,f t :=
    Finset.prod_fiberwise_of_maps_to (by
      intro t ht
      exact Finset.mem_range.mpr (by have := (hg t ht).1;omega)) _
  rw [Finset.prod_const,Finset.card_range,Finset.prod_pow,hu,
    show (192:Nat)=64*3 by decide,Nat.pow_mul] at he
  exact Nat.not_lt_of_ge he (Nat.pow_lt_pow_left hh (by decide))

end A211384Rounding
#print axioms A211384Rounding.JointShift.location
#print axioms A211384Rounding.joint_large_subset
