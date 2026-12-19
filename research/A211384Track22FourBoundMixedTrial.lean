import A211384Track22FourBoundMixedColor

/-!
# Constructing the predecessor tests at a hypothetical large thirteenfold reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fb_mixed_trial (hg : AboveTwo) (b c : Nat) :
    ∃ t, ∀ n x, OddBand n b (13*x) → t≤x → a (13*x)≤c*modulus (13*x) →
      ((∀ d, Removed 13 x d → t≤d) ∨ x%3=1) → ∃ w, ThirteenTrial n b x w := by
  obtain ⟨i,hi⟩ := hg.mixed_four b c
  obtain ⟨j,hj⟩ := hg.odd_small b c
  obtain ⟨k,hk⟩ := hg.mixed_spread b
  obtain ⟨l,hl⟩ := hg.triples.isolated b
  obtain ⟨r,hr⟩ := hg.mixed_four b b
  obtain ⟨m,hm⟩ := hg.odd_four_distinct b b
  let w := l+r+m+100
  obtain ⟨s,hs⟩ := hg.triples.large_factor b (100*w)
  obtain ⟨v,hv⟩ := hg.mixed_away b
  let t := i+j+k+s+v+100
  obtain ⟨e,he⟩ := hg.triples.large_factor b (100*w+100*t)
  refine ⟨t+e,?_⟩
  intro n x h hx ha hd
  unfold t at hx
  have hw : 100≤w := by unfold w;omega
  have hh : DivSpread (13*x) := hk _ _ h (by omega)
  have hu : ¬(3∣13*x ∨ 5∣13*x) := fun he =>
    Nat.not_le_of_lt (hj n _ h.before (by omega) h.low.2.1 h.odd he h.low.2.2) ha
  refine ⟨w,h,?_,?_,hh,hw,fun y z hy => hl n y z h.before (by unfold w at hy;omega),?_,?_⟩
  · intro p hp hn
    have := hp.prime.large
    have he := Nat.dvd_trans hp.dvd (Nat.dvd_mul_left x 13)
    have hf : ¬2∣p := fun e => h.odd (Nat.dvd_trans e he)
    have hg : ¬3∣p := fun e => hu (.inl (Nat.dvd_trans e he))
    have hi' : ¬5∣p := fun e => hu (.inr (Nat.dvd_trans e he))
    have h₀ : p≠3 := fun e => hg (by rw [e];decide)
    have h₀' : p≠5 := fun e => hi' (by rw [e];decide)
    by_cases hp' : p≤15
    · have h₁ : p<13 := by omega
      have := hv n _ h (by omega) p 13 ⟨hp.prime,he⟩ ⟨thirteenPrime,Nat.dvd_mul_right ..⟩
        h₁ (by decide)
      omega
    exact hh _ _ (Nat.dvd_mul_right 13 x) he (by decide) (by omega)
  · intro u v w
    apply Classical.byContradiction
    intro he
    apply Nat.not_le_of_lt (hi _ _ h (by omega) _ (.inr (.inr (Nat.dvd_mul_right ..)))) ha
    refine ⟨13,u,v,w,?_⟩
    intro p hp hd
    by_cases hh : p=13
    · exact .inl hh
    have hf : Factor x p := ⟨hp,(hp.coprime_of_not_dvd (fun hc =>
      hh ((thirteenPrime.factors p hc).resolve_left (by have := hp.large;omega)))).dvd_of_dvd_mul_left hd⟩
    by_cases hu : p=u
    · exact .inr (.inl hu)
    by_cases hv : p=v
    · exact .inr (.inr (.inl hv))
    exact .inr (.inr (.inr (Classical.byContradiction fun hw => he ⟨p,hf,hh,hu,hv,hw⟩)))
  · rintro y hy hy' ⟨p,q,u,hf⟩
    have h₁ := h.inside (Nat.mul_dvd_mul_left 13 hy) (by omega)
    have h₂ := h₁.inside (Nat.dvd_mul_left y 13) (by omega)
    constructor
    · apply Nat.le_of_not_lt
      intro he
      obtain ⟨a,d,e,f,ha,hd,he,hf',_,_,_,_,_⟩ := hm _ _ h.before (by unfold w at hy';omega)
        h₂.low.2.1 h₂.odd h₂.low.2.2 (step_small (by omega) h₂.low.2.2 he)
      have := hf _ ha.prime ha.dvd
      have := hf _ hd.prime hd.dvd
      have := hf _ he.prime he.dvd
      have := hf _ hf'.prime hf'.dvd
      omega
    apply Nat.le_of_not_lt
    intro he
    apply Nat.not_le_of_lt (hr n _ h₁ (by unfold w at hy';omega) _
      (.inr (.inr (Nat.dvd_mul_right ..)))) (step_small (by omega) h₁.low.2.2 he)
    refine ⟨13,p,q,u,?_⟩
    intro d hv hd
    by_cases hh : d∣13
    · exact .inl ((thirteenPrime.factors d hh).resolve_left (by have := hv.large;omega))
    exact .inr (hf d hv ((hv.coprime_of_not_dvd hh).dvd_of_dvd_mul_left hd))
  have h₁ := h.inside (Nat.dvd_mul_left x 13) (by omega)
  obtain ⟨u,hu,⟨d,he⟩,hu'⟩ := he n _ h.before (by omega) h₁.low.2.1 h₁.odd h₁.low.2.2
  have h₀ := Nat.le_trans (Nat.le_add_right (100*w) (100*t)) hu'
  by_cases hh : t≤d
  case neg =>
    right
    have hd' := hd.resolve_left (fun hf => by
      have := hf d ⟨u,hu,by omega,he⟩
      omega)
    exact ⟨u,d,hu,h₀,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hh) (by decide : 0<100)) (Nat.le_trans (Nat.le_add_left ..) hu'),he,hd'⟩
  left
  unfold t at hh
  have hd'' : d∣x := by rw [he];exact Nat.dvd_mul_left ..
  have h₂ := h₁.inside hd'' (by omega)
  obtain ⟨v,hv,hv',hv''⟩ := hs n _ h.before (by omega) h₂.low.2.1 h₂.odd h₂.low.2.2
  refine ⟨u,v,⟨hu,_,he⟩,⟨hv,Nat.dvd_trans hv' hd''⟩,h₀,hv'',?_⟩
  rw [he]
  exact Nat.mul_dvd_mul_left _ hv'

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fb_mixed_trial
