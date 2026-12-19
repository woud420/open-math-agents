import A211384Track22FlatJump

/-!
# Large cofactors after excluding any two prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def SmallRest (p q y t : Nat) := ∀ r u, IsPrime r → y=r*u → r≠p → r≠q → u<t

theorem SmallRest.pair_mod (h : SmallRest p q (p*(q*x)) t)
    (hp : 0<p) (hq : 0<q) (hx : 0<x) :
    modulus (p*(q*x)) ∣ small t*(Q p x*a (q*x)) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,u,hr,he,hu⟩ := missing_modulus hn
  have hy := Nat.mul_pos hp (Nat.mul_pos hq hx)
  have hi := Nat.pos_of_mul_pos_left (he ▸ hy : 0<r*u)
  by_cases h₁ : r=p
  · subst r
    have := Nat.mul_left_cancel hp he
    exact hu (by rw [←this]; exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))
  by_cases h₂ : r=q
  · subst r
    rw [Nat.mul_left_comm p q] at he
    have := Nat.mul_left_cancel hq he
    apply hu
    rw [←this,←quot p x]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (divides (Nat.dvd_mul_left ..)))
      (Nat.dvd_mul_left ..)
  exact hu (Nat.dvd_trans ((small_dvd (Nat.le_of_lt (h r u hr he h₁ h₂))).resolve_right
    (by omega)) (Nat.dvd_mul_right ..))

theorem SmallRest.cost (h : SmallRest p q (p*(q*x)) t)
    (hp : 0<p) (hq : 0<q) (hx : 0<x) (hc : Q 2 (p*(q*x))≤b)
    (hm : a (p*(q*x))≤b*modulus (p*(q*x))) :
    a (2*(p*(q*x)))*a x≤b*(b*small t)*(a (p*x)*a (q*x)) := by
  have ha := Nat.le_of_dvd (Nat.mul_pos (small_pos t) (Nat.mul_pos (q_pos hp hx)
    (positive (Nat.mul_pos hq hx)))) (h.pair_mod hp hq hx)
  have hh := Nat.mul_le_mul_right (a (p*(q*x))) hc
  rw [quot] at hh
  have hi := Nat.le_trans hh (Nat.mul_le_mul_left _ (Nat.le_trans hm (Nat.mul_le_mul_left _ ha)))
  rw [←Nat.mul_assoc b (small t),←Nat.mul_assoc b] at hi
  have hv := Nat.mul_le_mul_right (a x) hi
  rw [Nat.mul_assoc (b*(b*small t)),Nat.mul_right_comm (Q p x),quot] at hv
  exact hv

theorem AboveTwo.third_large (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n y p q, Prior n → w≤y → 2*y<n → Q 2 y≤b → a y≤b*modulus y →
      IsPrime p → IsPrime q → p<q → p∣y → q∣y →
      ∃ r u, IsPrime r ∧ y=r*u ∧ r≠p ∧ r≠q ∧ t≤u := by
  let c := b*(b*small t)+b+3
  obtain ⟨w,hw⟩ := hg.pair_bound (by unfold c; omega : 3≤c)
  refine ⟨w+1,?_⟩
  rintro n _ p q h hy hi hc hm hp hq hl ⟨u,rfl⟩ hd
  have ht := hp.large
  have hv := hq.large
  have hn : ¬q∣p := by intro hh;have := hp.factors _ hh;omega
  obtain ⟨x,rfl⟩ := (hq.coprime_of_not_dvd hn).dvd_of_dvd_mul_left hd
  have hx := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (by omega : 0<p*(q*x)))
  apply Classical.byContradiction
  intro he
  have hs : SmallRest p q (p*(q*x)) t := fun r v hr he' h₁ h₂ =>
    Nat.lt_of_not_ge fun hh => he ⟨r,v,hr,he',h₁,h₂,hh⟩
  have hh := hs.cost (by omega) (by omega) hx hc hm
  have h₁ := Nat.le_mul_of_pos_right c (by unfold c;omega : 0<c)
  have h₂ := hw n x p q h hx hp hq hl hi (by unfold c;omega)
    (Nat.le_trans hh (Nat.mul_le_mul_right _ (by unfold c at *;omega)))
  omega

end A211384Rounding
#print axioms A211384Rounding.SmallRest.pair_mod
#print axioms A211384Rounding.SmallRest.cost
#print axioms A211384Rounding.AboveTwo.third_large
