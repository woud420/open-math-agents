import A211384Track22FourOddAllThree

/-!
# Large low odd candidates have at least four distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem ThreeDistinct.fo_factors (hd : ThreeDistinct x) :
    ∃ p q r, Factor x p ∧ Factor x q ∧ Factor x r ∧ p<q ∧ q<r := by
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,hdp,hdq,hdr⟩ := hd
  have hp' : Factor x p := ⟨hp,hdp⟩
  have hq' : Factor x q := ⟨hq,hdq⟩
  have hr' : Factor x r := ⟨hr,hdr⟩
  by_cases hl : p<q
  · by_cases ht : q<r
    · exact ⟨p,q,r,hp',hq',hr',hl,ht⟩
    by_cases hs : p<r
    · exact ⟨p,r,q,hp',hr',hq',hs,by omega⟩
    exact ⟨r,p,q,hr',hp',hq',by omega,hl⟩
  by_cases hs : p<r
  · exact ⟨q,p,r,hq',hp',hr',by omega,hs⟩
  by_cases ht : q<r
  · exact ⟨q,r,p,hq',hr',hp',ht,by omega⟩
  exact ⟨r,q,p,hr',hq',hp',by omega,by omega⟩

theorem AboveTwo.odd_four_distinct (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, Prior n → w≤y → 2*y<n → ¬2∣y → Q 2 y≤b → a y≤c*modulus y →
      ∃ p q r s, Factor y p ∧ Factor y q ∧ Factor y r ∧ Factor y s ∧
        7≤p ∧ p<q ∧ q<r ∧ r<s ∧ p*(q*(r*s))∣y := by
  obtain ⟨u,hu⟩ := hg.distinct (b+c)
  obtain ⟨v,hv⟩ := hg.fo_all_three b c
  obtain ⟨t,ht⟩ := hg.odd_small b c
  refine ⟨u+v+t+1,?_⟩
  intro n y h hy hn ho hc hm
  have h₁ (d) (hd : Factor y d) : 7≤d := by
    have h₂ := hd.prime.large
    have h₃ : ¬2∣d := fun hk => ho (Nat.dvd_trans hk hd.dvd)
    apply Nat.le_of_not_lt
    intro hh
    have h₄ := hd.dvd
    have hz : 3∣y ∨ 5∣y := by
      rcases (by omega : d=3 ∨ d=5) with rfl|rfl
      · exact .inl h₄
      · exact .inr h₄
    exact Nat.not_le_of_lt (ht n _ h (by omega) hn ho hz hc) hm
  obtain ⟨p,q,r,hp,hq,hr,hi,hj⟩ := (hu n y h (by omega) hn (by omega)
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega : c≤b+c)))).fo_factors
  have hp' := h₁ p hp
  have he : ∃ s, Factor y s ∧ s≠p ∧ s≠q ∧ s≠r := by
    apply Classical.byContradiction
    intro he'
    obtain ⟨x,hx⟩ := hp.triple hq hr hi hj
    rw [Nat.mul_assoc,Nat.mul_assoc] at hx
    have h₀ : 0<x := by
      by_cases h₀ : x=0
      · rw [h₀,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at hx
        omega
      omega
    have hE : FoSupported p q r x := by
      intro s hs hd
      have hd' : s∣y := Nat.dvd_trans hd ⟨p*(q*r),by rw [hx];ac_rfl⟩
      by_cases hsp : s=p
      · exact .inl hsp
      by_cases hsq : s=q
      · exact .inr (.inl hsq)
      exact .inr (.inr (Classical.byContradiction fun hsr => he' ⟨s,⟨hs,hd'⟩,hsp,hsq,hsr⟩))
    rw [hx] at hy hn hc hm
    exact Nat.not_le_of_lt (hv n p q r x h hp.prime hq.prime hr.prime
      (by omega) hi hj h₀ hE (by omega) hn hc) hm
  obtain ⟨s,hs,h₂,h₃,h₄⟩ := he
  by_cases hl : r<s
  · exact ⟨p,q,r,s,hp,hq,hr,hs,hp',hi,hj,hl,hp.four hq hr hs hi hj hl⟩
  by_cases hk : q<s
  · exact ⟨p,q,s,r,hp,hq,hs,hr,hp',hi,hk,by omega,hp.four hq hs hr hi hk (by omega)⟩
  by_cases ht' : p<s
  · exact ⟨p,s,q,r,hp,hs,hq,hr,hp',ht',by omega,hj,hp.four hs hq hr ht' (by omega) hj⟩
  exact ⟨s,p,q,r,hs,hp,hq,hr,h₁ s hs,by omega,hi,hj,hs.four hp hq hr (by omega) hi hj⟩

end A211384Rounding
#print axioms A211384Rounding.ThreeDistinct.fo_factors
#print axioms A211384Rounding.AboveTwo.odd_four_distinct
