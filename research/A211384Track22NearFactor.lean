import A211384Track22Near

/-!
# A forced composite jump at every low doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.near_composite (h : Prior n) (hx : 44≤x) (hl : 2*x<n)
    (hc : Q 2 x≤b) (ht : (b*b)*(b*b)<Q 3 (x/5)) (hb : b+4≤x) :
    ∃ y, x-4<y ∧ y≤x ∧ ¬IsPrime y ∧ Q 2 y≤b ∧
      b<Q 2 (y-1) ∧ a y < (b+1)*(a y-a (y-1)) ∧ a y≤b*modulus y := by
  obtain ⟨y,hy,hu,hv,hw,hj,hm⟩ := h.near hx hl hc ht
  refine ⟨y,hy,hu,?_,hw,hv,hj,hm⟩
  intro hp
  have hh := above (by omega : 1<y)
  have he := prime_step hp (by omega)
  rw [show a y-a (y-1)=1 by omega,Nat.mul_one] at hj
  omega

theorem Prior.near_factor (h : Prior n) (hx : 44≤x) (hl : 2*x<n)
    (hc : Q 2 x≤b) (ht : (b*b)*(b*b)<Q 3 (x/5))
    (hg : ∀ y, x-4<y → y≤x → price t b*a (y/2) ≤ a (3*(y/2))) :
    ∃ r u, IsPrime r ∧ r≠2 ∧ t≤u ∧ x-4<r*u ∧ r*u≤x ∧
      Q 2 (r*u)≤b ∧ a (r*u) < (b+1)*(a (r*u)-a (r*u-1)) := by
  obtain ⟨y,hy,hu,hv,hw,hj,hm⟩ := h.near hx hl hc ht
  have hh : ¬thin y t := by
    intro hs
    have hp := q_pos (by decide : 0<2) (by omega : 0<y)
    have ha := Nat.lt_of_lt_of_le (priced_step (by omega) hw hv)
      (Nat.mul_le_mul_left _ (hs.le (by omega)))
    have hi := Nat.mul_lt_mul_of_pos_left ha (by omega : 0<b)
    have h₁ := Nat.mul_le_mul_right (a y) hw
    rw [quot] at h₁
    have h₂ := gap (by omega : 3*(y/2)≤2*y)
    have h₃ := hg y hy hu
    rw [price,Nat.mul_assoc,Nat.mul_assoc] at h₃
    omega
  apply Classical.byContradiction
  intro he
  apply hh
  intro r u hr ho hr'
  subst y
  exact Nat.lt_of_not_ge fun hf => he ⟨r,u,hr,ho,hf,hy,hu,hw,hj⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.near_composite
#print axioms A211384Rounding.Prior.near_factor
