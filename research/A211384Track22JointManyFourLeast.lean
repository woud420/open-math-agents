import A211384Track22JointManyFourPrice

/-!
# An absolute least-prime bound on all resets with at most four distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 130000

theorem AboveTwo.many_four_least (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p A, OddBand n b (p*A) → IsPrime p → (∀ q, Factor (p*A) q → p≤q) →
      a (p*A)≤c*modulus (p*A) → w≤p*A → FourOrLess (p*A) → p.log2<1000000100 := by
  obtain ⟨u,hu⟩ := hg.odd_four_distinct b c
  obtain ⟨v,hv⟩ := hg.mixed_spread b
  obtain ⟨t,ht⟩ := hg.large_no_reset b c
  obtain ⟨w,hw⟩ := hg.triples.high ((b+c)^120000)
  refine ⟨u+v+t*(w+2)+1,?_⟩
  intro n p A h hp hlo hm hA hd
  have h₁ : p≤t := by
    apply Nat.le_of_not_gt
    intro he
    exact Nat.not_lt_of_ge hm (ht _ _ h (fun q hq=>Nat.le_trans (Nat.le_of_lt he) (hlo q hq)))
  have h₂ := Nat.mul_le_mul_right A h₁
  have h₃ : w+2<A := Nat.lt_of_mul_lt_mul_left (by omega : t*(w+2)<t*A)
  obtain ⟨r,q,s,z,hr,hq,hs,hz,_,hi,hj,hk,hx⟩ :=
    hu n _ h.before (by omega) h.low.2.1 h.odd h.low.2.2 hm
  have hf := hd.covers hr hq hs hz hi hj hk
  have he : p=r := by
    have := hf p hp (Nat.dvd_mul_right ..)
    have := hlo _ hr
    omega
  subst r
  obtain ⟨x,hx⟩ := hx
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have he := Nat.eq_of_mul_eq_mul_left (by have := hp.large;omega : 0<p) hx
  subst A
  obtain ⟨d,hd'⟩ := high_exists (by omega : 1<q*(s*(z*x)))
  have h₄ : OddBand n (b+c) (p*(q*(s*(z*x)))) :=
    ⟨h.before,⟨h.low.1,h.low.2.1,Nat.le_trans h.low.2.2 (by omega)⟩,h.odd⟩
  apply Nat.lt_of_not_ge
  intro hh
  exact Nat.not_lt_of_ge (four_delete_cost h₄ hp hq.prime hs.prime hz.prime hf
    hi hj hk hd' hh (hv _ _ h (by omega)) (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))))
    (hw _ _ (by omega) hd')

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.many_four_least
