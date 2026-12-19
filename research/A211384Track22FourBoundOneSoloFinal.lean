import A211384Track22FourBoundOneSoloBound
import A211384Track22FourBoundOneInterior

/-!
# Two distinct prime factors of residue two in all large residue-one resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def SoloColor (y : Nat) : Prop := ∃ p q r, Factor y p ∧ Factor y q ∧ Factor y r ∧
  p<q ∧ q<r ∧ q%3=2 ∧ (p%3=2 ∨ r%3=2)

theorem AboveTwo.solo_color_step (hg : AboveTwo) (b c : Nat) :
    SpreadStep b c SoloColor := by
  intro t
  obtain ⟨i,hi⟩ := hg.single_avoid b c
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨k,hk⟩ := hg.large_no_reset b c
  obtain ⟨m,hm⟩ := finite_interior_color b c
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  obtain ⟨s,hs⟩ := finite_absolute b c
  obtain ⟨o,ho⟩ := fixed_step_19 b c t
  let w := 10000+k+v+t
  obtain ⟨u,hu⟩ := hg.solo_uniform b c w k
  refine ⟨i+j+m+s+u+o,?_⟩
  intro n y h hy hr ha hb
  obtain ⟨p,hp,hf,hp',_⟩ := hs n y h (by omega) hr ha
  obtain ⟨A,rfl⟩ := hp.dvd
  have hh : p≤k := Nat.le_of_not_gt (fun he=>Nat.not_lt_of_ge ha
    (hk n _ h (fun q hq=>Nat.le_trans (Nat.le_of_lt he) (hf q hq))))
  have h₀ : SingleSet n b p A :=
    ⟨h,hp.prime,by omega,hf,hi n p A h (by omega) ha hp.prime (by omega) hf,hj n _ h (by omega)⟩
  apply Classical.byContradiction
  intro hno
  obtain ⟨a₁,q,r,ha₁,hq,hrr,h₁,hq',he⟩ := hm _ _ h (by omega) hr ha
  have h₄ := hf a₁ ha₁
  have h₅ : p%3=1 := by
    have hv : ¬3∣p := fun hd=>by have := Nat.dvd_trans hd hp.dvd;omega
    have hv' : p%3≠2 := fun he'=>hno ⟨p,q,r,hp,hq,hrr,by omega,hq',he,.inl he'⟩
    omega
  have h₆ : 31≤p := by
    apply Nat.le_of_not_lt
    intro h'
    have h₇ : Nat.Prime p := prime_iff.mp hp.prime
    have : p=19 := by
      interval_cases p <;> first | decide | exact False.elim (by revert h₇;decide) | omega
    subst p
    exact ho _ _ h (by omega) hr ha hb hp hf
  have h₂ : SpreadTrial n b (p*A) w 0 :=
    ⟨h,by unfold w;omega,hr,h₀.spread,
      fun x z hx=>hv n x z h.before (by unfold w at hx;omega),
      fun d hd ht=>hb d hd (by unfold w at ht;omega),
      fun q hq=>Nat.le_trans (by omega) (hf q hq),by intros;omega⟩
  have h₃ : SingleSolo n b p A w := by
    refine ⟨h₀,h₂,by unfold w;omega,by unfold w;omega,h₅,?_⟩
    rintro _ d y _ ⟨a₁,ha',h₈,h₉⟩ ⟨q,hq,h₁₀,h₁₁⟩ _ hl
    have ha'' : Factor (p*A) a₁ := ⟨ha',Nat.dvd_mul_left_of_dvd ⟨d,h₉⟩ p⟩
    have hq' : Factor (p*A) q := ⟨hq,Nat.dvd_mul_left_of_dvd ⟨y,h₁₁⟩ p⟩
    have hv := hf q hq'
    have ht := fixed_cmp h₀.pos h₉ h₁₁ hl
    have hd₁ := hr
    have hd₂ := hr
    rw [h₉,Nat.mul_left_comm] at hd₁
    rw [h₁₁,Nat.mul_left_comm] at hd₂
    have hh₁ := row_inverse hd₁
    have hh₂ := row_inverse hd₂
    have := h₂.unit ha''.dvd
    have := h₂.unit hq'.dvd
    by_cases hc : a₁%3=2 ∧ q%3=2
    · exact (hno ⟨p,q,a₁,hp,hq',ha'',by omega,ht,hc.2,.inr hc.1⟩).elim
    omega
  have := hu _ _ _ h₃ ha hh h₆
  omega

theorem finite_solo_color (b c : Nat) :
    ∃ u, ∀ n y, OddBand n b y → u≤y → y%3=1 → a y≤c*modulus y → SoloColor y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · have hu (d y) (hd : d∣y) (hs : SoloColor d) : SoloColor y := by
      have ext (q) (hq : Factor d q) : Factor y q := ⟨hq.prime,Nat.dvd_trans hq.dvd hd⟩
      obtain ⟨p,q,r,hp,hq,hr,hh,hi,hj,hk⟩ := hs
      exact ⟨p,q,r,ext p hp,ext q hq,ext r hr,hh,hi,hj,hk⟩
    obtain ⟨u,h⟩ := (hg.solo_color_step b (b+c)).lift hg (by omega) hu
    exact ⟨u,fun n y hy ht hr ha=>h n y hy ht hr
      (Nat.le_trans ha (Nat.mul_le_mul_right _ (by omega)))⟩
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_solo_shaped (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ 31≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ SoloColor j) t k y := by
  obtain ⟨s,hs⟩ := finite_solo_color (oddPrice (riseCost f) b 7) 1
  obtain ⟨v,hv⟩ := finite_shaped f g b (s+t+2) k w
  refine ⟨v,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hl,hd,hy,he⟩ := hv _ _ h hb hn
  refine ⟨p,d,y,hp,hl,hd,hy,(spaced_map he (by omega : t≤s+t+2) ?_).2⟩
  intro j hj hi ht
  obtain ⟨ho,hr,_,_,h₂,h₃⟩ := ht.1.1
  refine ⟨ht,hs (2*q*z) j ⟨h.before,⟨by omega,?_,by omega⟩,ho⟩ (by omega) hr ?_⟩
  · rw [Nat.mul_assoc];omega
  rw [Nat.one_mul,h₃]

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.solo_color_step
#print axioms A211384Rounding.finite_solo_color
#print axioms A211384Rounding.finite_solo_shaped
