import A211384Track22OffsetKCommon

/-!
# Resets outside semiprimes require three distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem StrictBefore.offset_reset_distinct (h : StrictBefore n)
    (ht : 1<t) (hn : t<n) (hm : a t=modulus t)
    (hc : ∀ r s, IsPrime r → IsPrime s → t≠r*s) : ThreeDistinct t := by
  apply Classical.byContradiction
  intro he
  rcases one_or_two ht with ⟨r,x,hr,hx,hy,hcover⟩|⟨r,s,x,hr,hs,hl,hx,hy⟩
  · subst t
    rw [←pitch hr.large hx,modulus_repeated hr hx hcover,Nat.one_mul] at hm
    have hi := lt_index hr.large hx
    have := gap (Nat.le_of_lt hi)
    omega
  subst t
  have hr' := hr.large
  have hs' := hs.large
  have h₁ := all_or_extra hr hs (by omega) he
  have h₂ := covered_reset hr hs hx h₁ hm
  by_cases hv : x=1
  · subst x
    exact hc r s hr hs (by rw [Nat.mul_one])
  have ht := residual_strict (p:=r) (r:=s) (x:=x) ⟨hr,hs,by omega⟩ (by omega) h
    (by rwa [Nat.mul_assoc])
  have h₃ := residual_mul (Q r x) (Q s x)
  have h₄ := q_pos (by omega : 0<r) hx
  have h₅ := Nat.pos_of_mul_pos_right (by omega :
    0<residual (Q r x) (Q s x)*Nat.gcd (Q r x) (Q s x))
  exact Nat.not_le_of_lt ht (Nat.le_of_dvd h₅ h₂)

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.offset_reset_distinct
