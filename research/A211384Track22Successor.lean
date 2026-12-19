import A211384Track22Distinct

/-!
# The prime successor needs two distinct odd prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem high_reset (hx : 3≤x) (hh : 2*a (x-1)<a x) : a x=modulus x := by
  have hs := step_le hx
  have hd := modulus_dvd hx
  have hi := Nat.le_of_dvd (positive (by omega : 0<x)) hd
  by_cases he : a x=modulus x
  · exact he
  have := Nat.le_of_dvd (by omega : 0<a x-modulus x)
    (Nat.dvd_sub hd (Nat.dvd_refl _))
  omega

theorem drop_two (h : ThreeDistinct (2*x)) :
    ∃ p q, IsPrime p ∧ IsPrime q ∧ p≠2 ∧ q≠2 ∧ p≠q ∧ p∣x ∧ q∣x := by
  obtain ⟨p,q,r,hp,hq,hr,hi,hj,hk,hp',hq',hr'⟩ := h
  have hv (s) (hs : IsPrime s) (hd : s∣2*x) (he : s≠2) : s∣x := by
    exact (hs.coprime_of_not_dvd fun hu => he
      ((twoPrime.factors _ hu).resolve_left (by have := hs.large;omega))).dvd_of_dvd_mul_left hd
  by_cases he : p=2
  · exact ⟨q,r,hq,hr,by omega,by omega,hk,hv q hq hq' (by omega),hv r hr hr' (by omega)⟩
  by_cases hf : q=2
  · exact ⟨p,r,hp,hr,he,by omega,hj,hv p hp hp' he,hv r hr hr' (by omega)⟩
  exact ⟨p,q,hp,hq,he,hf,hi,hv p hp hp' he,hv q hq hq' hf⟩

theorem AboveTwo.successor (hg : AboveTwo) (b c : Nat) :
    ∃ t, ∀ n x p, Prior n → t≤p → IsPrime p → ¬2∣x → p^2∣x →
      2*x<n → Q 2 x≤b →
      p%192=127 ∧ Q 2 (2*(p+1))≤b ∧ Q 2 (6*(p+1))≤b ∧
      c*a (2*p+1)<a (2*(p+1)) ∧ a (2*(p+1))=modulus (2*(p+1)) ∧
      ∃ r s, IsPrime r ∧ IsPrime s ∧ r≠2 ∧ s≠2 ∧ r≠s ∧ r∣p+1 ∧ s∣p+1 := by
  obtain ⟨u,hu⟩ := hg.triples.large_step b (c+2)
  obtain ⟨v,hv⟩ := hg.distinct b
  refine ⟨20+u+v,?_⟩
  intro n x p h hp hpr ho hd hl hc
  obtain ⟨hs,ha,hb,hi⟩ := hu n x p h (by omega) hpr ho hd hl hc
  have hr := square_lower (by omega : 20≤p)
  have hx := Nat.le_of_dvd (by omega : 0<x) hd
  rw [Nat.add_mul] at hi
  have he := high_reset (by omega : 3≤2*(p+1))
    (by rw [show 2*(p+1)-1=2*p+1 by omega];omega)
  have ht := q_pos (by decide : 0<2) (by omega : 0<x)
  have hm : a (2*(p+1))≤b*modulus (2*(p+1)) := by
    rw [he]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨hs,ha,hb,by omega,he,drop_two (hv n _ h (by omega) (by omega) ha hm)⟩

end A211384Rounding
#print axioms A211384Rounding.high_reset
#print axioms A211384Rounding.drop_two
#print axioms A211384Rounding.AboveTwo.successor
