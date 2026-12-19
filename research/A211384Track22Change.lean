import A211384Track22Attain

/-!
# A reset at a prime power quotient forces earlier equalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Peak.change (h : Peak p q (r*x)) (hr : IsPrime r) (ho : p≠2 ∨ r≠2)
    (hx : 1<x) (he : Q p x=Q p (r*x)) : Peak p r (q*x) := by
  have hq := h.pair.right.large
  have hm := lt_index hq (by omega : 0<x)
  have hi : p*r*(q*x)=p*q*(r*x) := by
    rw [Nat.mul_assoc,Nat.mul_assoc p q,Nat.mul_left_comm r q]
  have hh := h.chain hr ho hx
  have ht : Q p (q*x)=Q p (r*x) := by omega
  have hv : value p r (q*x)=value p q (r*x) := by
    rw [value,value,ht,Nat.mul_left_comm r q]
  refine ⟨⟨h.pair.left,hr,ho⟩,by omega,hi.symm ▸ h.before,?_,?_⟩
  · rw [Nat.mul_left_comm r q,ht]
    exact h.loss
  intro u v t hab h₁ h₂
  rw [hv]
  exact h.best u v t hab h₁ (h₂.trans hi)

theorem prime_complement (hr : IsPrime r) (hz : ¬ IsPrime (r*x))
    (hl : 1<r*x) : 1<x := by
  have hh := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  by_cases he : x=1
  · rw [he,Nat.mul_one] at hz
    exact False.elim (hz hr)
  omega

theorem Peak.attain (h : Peak p q z) (hz : ¬ IsPrime z)
    (hp : hasPower (Q p z)) (hm : a (p*z)=modulus (p*z)) :
    ∃ r x, IsPrime r ∧ r≠p ∧ 1<x ∧ z=r*x ∧
      Q p x=Q p z ∧ Q p (q*x)=Q p z ∧ Nat.Coprime (Q p x) (Q r x) ∧
      ¬Q q z∣Q q x ∧ Peak p r (q*x) := by
  have hi := h.base
  have he := reset_quotient hm
  rw [he] at hp
  obtain ⟨r,x,hr,hn,hz',hk⟩ := power_attained h.pair.left (by omega) hp
  subst z
  have hx := prime_complement hr hz hi
  have ho : p≠2 ∨ r≠2 := by omega
  obtain ⟨hu,hv,hw⟩ := h.collapse hr ho hx (by rw [he,hk];exact Nat.dvd_refl _)
  have hh := h.chain hr ho hx
  exact ⟨r,x,hr,hn,hx,rfl,hu,by omega,hv,hw,h.change hr ho hx hu⟩

theorem Peak.repeated (h : Peak p p z) (hz : ¬ IsPrime z)
    (hp : hasPower (Q p z)) : a (p*z)≠modulus (p*z) := by
  intro hm
  obtain ⟨_,_,_,_,_,_,he,_,_,hn,_⟩ := h.attain hz hp hm
  exact hn (by rw [he];exact Nat.dvd_refl _)

end A211384Rounding
#print axioms A211384Rounding.Peak.change
#print axioms A211384Rounding.prime_complement
#print axioms A211384Rounding.Peak.attain
#print axioms A211384Rounding.Peak.repeated
