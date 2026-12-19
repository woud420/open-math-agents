import A211384Track22FixOddQR

/-!
# Ordering the prime divisors of a product with three distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_three_dvd (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hs : IsPrime x) (hd : x∣p*(q*r)) : x=p ∨ x=q ∨ x=r := by
  have hh := hs.large
  by_cases he : x∣p
  · exact .inl ((hp.factors x he).resolve_left (by omega))
  exact .inr (prime_two_factors hs hq hr
    ((hs.coprime_of_not_dvd he).dvd_of_dvd_mul_left hd))

theorem ThreeDistinct.order (hd : ThreeDistinct (p*(q*r)))
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 3≤p) (hl : 3≤q) (hk : 3≤r) :
    ∃ i j k, IsPrime i ∧ IsPrime j ∧ IsPrime k ∧
      3≤i ∧ i<j ∧ j<k ∧ p*(q*r)=i*(j*k) := by
  have he : p≠q ∧ p≠r ∧ q≠r := by
    obtain ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃,ht,hu,hv⟩ := hd
    have hi := fix_three_dvd hp hq hr hx ht
    have hj := fix_three_dvd hp hq hr hy hu
    have hw := fix_three_dvd hp hq hr hz hv
    omega
  by_cases hi : p<q
  · by_cases hj : q<r
    · exact ⟨p,q,r,hp,hq,hr,hh,hi,hj,rfl⟩
    by_cases ht : p<r
    · exact ⟨p,r,q,hp,hr,hq,hh,ht,by omega,by ac_rfl⟩
    exact ⟨r,p,q,hr,hp,hq,hk,by omega,hi,by ac_rfl⟩
  by_cases hj : p<r
  · exact ⟨q,p,r,hq,hp,hr,hl,by omega,hj,by ac_rfl⟩
  by_cases ht : q<r
  · exact ⟨q,r,p,hq,hr,hp,hl,ht,by omega,by ac_rfl⟩
  exact ⟨r,q,p,hr,hq,hp,hk,by omega,by omega,by ac_rfl⟩

end A211384Rounding
#print axioms A211384Rounding.fix_three_dvd
#print axioms A211384Rounding.ThreeDistinct.order
