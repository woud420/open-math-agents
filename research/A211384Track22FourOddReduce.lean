import A211384Track22FourOddThird

/-!
# Reducing products of four odd primes to a bounded smallest prime and four distinct factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fo_order (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 3≤p) (hi : 3≤q) (hj : 3≤r) :
    ∃ i j k, IsPrime i ∧ IsPrime j ∧ IsPrime k ∧
      3≤i ∧ i≤j ∧ j≤k ∧ p*(q*r)=i*(j*k) := by
  by_cases hl : p≤q
  · by_cases ht : q≤r
    · exact ⟨p,q,r,hp,hq,hr,hh,hl,ht,rfl⟩
    by_cases hs : p≤r
    · exact ⟨p,r,q,hp,hr,hq,hh,hs,by omega,by ac_rfl⟩
    exact ⟨r,p,q,hr,hp,hq,hj,by omega,hl,by ac_rfl⟩
  by_cases hs : p≤r
  · exact ⟨q,p,r,hq,hp,hr,hi,by omega,hs,by ac_rfl⟩
  by_cases ht : q≤r
  · exact ⟨q,r,p,hq,hr,hp,hi,ht,by omega,by ac_rfl⟩
  exact ⟨r,q,p,hr,hq,hp,hj,by omega,by omega,by ac_rfl⟩

theorem fo_four_order (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hh : 3≤p) (hi : 3≤q) (hj : 3≤r) (hk : 3≤s) :
    ∃ i j k l, IsPrime i ∧ IsPrime j ∧ IsPrime k ∧ IsPrime l ∧
      3≤i ∧ i≤j ∧ j≤k ∧ k≤l ∧ p*(q*(r*s))=i*(j*(k*l)) := by
  obtain ⟨i,j,k,h₁,h₂,h₃,ho,ha,hb,he⟩ := fo_order hq hr hs hi hj hk
  rw [he]
  by_cases hl : p≤i
  · exact ⟨p,i,j,k,hp,h₁,h₂,h₃,hh,hl,ha,hb,rfl⟩
  by_cases hu : p≤j
  · exact ⟨i,p,j,k,h₁,hp,h₂,h₃,ho,by omega,hu,hb,by ac_rfl⟩
  by_cases hv : p≤k
  · exact ⟨i,j,p,k,h₁,h₂,hp,h₃,ho,ha,by omega,hv,by ac_rfl⟩
  exact ⟨i,j,k,p,h₁,h₂,h₃,hp,ho,ha,hb,by omega,by ac_rfl⟩

theorem ThreeDistinct.fo_cases (hd : ThreeDistinct (p*(q*(r*s))))
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hi : p≤q) (hj : q≤r) (hk : r≤s) :
    (p<q ∧ q<r ∧ r<s) ∨
    (p=q ∧ q<r ∧ r<s) ∨ (p<q ∧ q=r ∧ r<s) ∨ (p<q ∧ q<r ∧ r=s) := by
  have hall (d) (he : IsPrime d) (hl : d∣p*(q*(r*s))) : d=p ∨ d=q ∨ d=r ∨ d=s := by
    by_cases hu : d∣p
    · exact .inl ((hp.factors _ hu).resolve_left (by have := he.large;omega))
    exact .inr (fix_three_dvd hq hr hs he ((he.coprime_of_not_dvd hu).dvd_of_dvd_mul_left hl))
  obtain ⟨i,j,k,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hd
  have hcan : ∀ u v, (∀ d, IsPrime d → d∣p*(q*(r*s)) → d=u ∨ d=v) → False := by
    intro u v h
    have ha := h i h₁ h₇
    have hb := h j h₂ h₈
    have hc := h k h₃ h₉
    omega
  by_cases h₀ : p=q
  · have hl : q≠r := by
      intro he
      apply hcan p s
      intro d he' hd'
      have := hall d he' hd'
      omega
    have ht : r≠s := by
      intro he
      apply hcan p s
      intro d he' hd'
      have := hall d he' hd'
      omega
    exact .inr (.inl ⟨h₀,by omega,by omega⟩)
  by_cases hl : q=r
  · have ht : r≠s := by
      intro he
      apply hcan p s
      intro d he' hd'
      have := hall d he' hd'
      omega
    exact .inr (.inr (.inl ⟨by omega,hl,by omega⟩))
  by_cases ht : r=s
  · exact .inr (.inr (.inr ⟨by omega,by omega,ht⟩))
  exact .inl ⟨by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.fo_order
#print axioms A211384Rounding.fo_four_order
#print axioms A211384Rounding.ThreeDistinct.fo_cases
