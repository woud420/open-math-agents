import A211384Track22Semi

/-!
# A low doubling quotient forces a nearby jump with at least three factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem semi_small (hp : IsPrime p) (hq : IsPrime q) (hl : p≤t)
    (hx : a (p*q)≤b*modulus (p*q)) (hc : Q 2 (p*q)≤b) :
    a (3*q)≤(b*(b*a t))*a q := by
  have hi := Nat.mul_le_mul_right (a (p*q)) hc
  rw [quot] at hi
  have hh : 3*q≤2*(p*q) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by have := hp.large;omega)
  have hm := Nat.le_trans (term_mono hh) hi
  have hs := Nat.le_trans (semi_mod hp hq) (Nat.mul_le_mul_right _ (term_mono hl))
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.le_trans hx (Nat.mul_le_mul_left _ hs)))

theorem Prior.not_pair (h : Prior n) (hn : x<n) (hb : Lower n 2 t b)
    (hk : 11≤b) (ht : 2≤t) (hc : Q 2 x≤b) (hx : a x≤b*modulus x)
    (hg : ∀ q, x≤t*q → q≤x → b*(b*a t)*a q<a (3*q)) :
    ¬∃ p q, IsPrime p ∧ IsPrime q ∧ x=p*q := by
  rintro ⟨p,q,hp,hq,he⟩
  obtain ⟨u,v,hu,hv,hl,hm⟩ : ∃ u v, IsPrime u ∧ IsPrime v ∧ u≤v ∧ x=u*v := by
    rcases Nat.le_total p q with hh|hh
    · exact ⟨p,q,hp,hq,hh,he⟩
    exact ⟨q,p,hq,hp,hh,by rw [Nat.mul_comm];exact he⟩
  clear he
  subst x
  by_cases hh : u≤t
  · have hw := hg v (Nat.mul_le_mul_right _ hh)
      (Nat.le_mul_of_pos_left _ (by have := hu.large;omega : 0<u))
    exact Nat.not_le_of_lt hw (semi_small hu hv hh hx hc)
  exact h.no_semi hu hv (by omega) hl hn hb (by omega) hk hx

theorem Prior.three_factors (h : Prior n) (hx : 44≤x) (hl : 2*x<n)
    (hc : Q 2 x≤b) (ht : (b*b)*(b*b)<Q 3 (x/5)) (hb : b+4≤x)
    (hk : 11≤b) (hu : 2≤t) (hf : Lower n 2 t b)
    (hg : ∀ q, x-4<t*q → q≤x → b*(b*a t)*a q<a (3*q)) :
    ∃ y, x-4<y ∧ y≤x ∧ Q 2 y≤b ∧ b<Q 2 (y-1) ∧
      a y≤b*modulus y ∧ ∃ p q r, 1<p ∧ 1<q ∧ 1<r ∧ y=p*(q*r) := by
  obtain ⟨y,hy,hy',hn,hw,hv,_,hm⟩ := h.near_composite hx hl hc ht hb
  have hp := h.not_pair (by omega) hf hk hu hw hm
    (fun q h₁ h₂ => hg q (by omega) (by omega))
  obtain ⟨p,z,hr,he,hz,_⟩ := big_factor (by omega) hn
  have hc' : ¬IsPrime z := fun h => hp ⟨p,z,hr,h,he⟩
  obtain ⟨q,r,hq,he',hr',_⟩ := big_factor hz hc'
  exact ⟨y,hy,hy',hw,hv,hm,p,q,r,hr.large,hq.large,hr',by rw [he,he']⟩

end A211384Rounding
#print axioms A211384Rounding.semi_small
#print axioms A211384Rounding.Prior.not_pair
#print axioms A211384Rounding.Prior.three_factors
