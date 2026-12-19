import A211384Track22FourBoundOneInterBound
import A211384Track22FourBoundOneOmniFinal

/-!
# Two distinct strictly interior residue-two prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def InterColor (y : Nat) : Prop :=
  ∃ p q r s, Factor y p ∧ Factor y q ∧ Factor y r ∧ Factor y s ∧ p<q ∧ q<r ∧ r<s ∧ q%3=2 ∧ r%3=2

theorem AboveTwo.inter_color_step (hg : AboveTwo) (b c : Nat) :
    SpreadStep b c InterColor := by
  intro t
  obtain ⟨i,hi⟩ := hg.single_avoid b c
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨k,hk⟩ := hg.large_no_reset b c
  obtain ⟨m,hm⟩ := hg.odd_four_distinct b c
  obtain ⟨a₀,h₁₉⟩ := fixed_step_19 b c t
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  obtain ⟨s,hs⟩ := finite_absolute b c
  obtain ⟨r₀,h₂₃⟩ := fixed_step_23 b c t
  obtain ⟨s₀,h₂₉⟩ := fixed_step_29 b c t
  let W := 100000+k+2*v+2*t
  let w := 2*W+4*W*W
  have hW : 2*W≤w := by unfold w;omega
  have hW' : 100000+k+2*v+2*t≤W := Nat.le_refl _
  obtain ⟨u,hu⟩ := hg.inter_uniform b c w k
  obtain ⟨u₀,hu₀⟩ := hg.solo_uniform b c w k
  refine ⟨i+j+m+s+u+r₀+s₀+u₀+a₀,?_⟩
  intro n y h hy hr ha hb
  obtain ⟨p,hp,hf,hp',_⟩ := hs n y h (by omega) hr ha
  obtain ⟨A,rfl⟩ := hp.dvd
  have hh : p≤k := Nat.le_of_not_gt (fun he=>Nat.not_lt_of_ge ha
    (hk n _ h (fun q hq=>Nat.le_trans (Nat.le_of_lt he) (hf q hq))))
  have h₀ : SingleSet n b p A :=
    ⟨h,hp.prime,by omega,hf,hi n p A h (by omega) ha hp.prime (by omega) hf,hj n _ h (by omega)⟩
  apply Classical.byContradiction
  intro hno
  have h₅' : 31≤p := by
    by_contra! he
    have h₆ : Nat.Prime p := prime_iff.mp hp.prime
    have h₇ : p=19 ∨ p=23 ∨ p=29 := by
      interval_cases p <;> first | decide | exact False.elim (by revert h₆;decide)
    rcases h₇ with rfl|rfl|rfl
    · exact h₁₉ n _ h (by omega) hr ha hb hp hf
    · exact h₂₃ n _ h (by omega) hr ha hb hp hf
    exact h₂₉ n _ h (by omega) hr ha hb hp hf
  have h₂' : SpreadTrial n b (p*A) W 0 :=
    ⟨h,by omega,hr,h₀.spread,fun x z hx=>hv n x z h.before (by omega),
      fun d hd ht=>hb d hd (by omega),fun q hq=>Nat.le_trans (by omega) (hf q hq),by intros;omega⟩
  have h₂ : SpreadTrial n b (p*A) (w/2) 0 :=
    ⟨h,by unfold w;omega,hr,h₀.spread,
      fun x z hx=>hv n x z h.before (by unfold w at hx;omega),
      fun d hd ht=>hb d hd (by unfold w at ht;omega),
      fun q hq=>Nat.le_trans (by omega) (hf q hq),by intros;omega⟩
  have later : ∀ d z y, Removed p A d → Removed p A z → Removed p A y → d<z → z<y →
      (p*z)%3=1 ∨ (p*y)%3=1 := by
    rintro x d y ⟨a₂,ha₂,_,ha₂'⟩ ⟨a₁,ha',h₈,h₉⟩ ⟨q,hq,h₁₀,h₁₁⟩ hl' hl
    have ha₂'' : Factor (p*A) a₂ := ⟨ha₂,Nat.dvd_mul_left_of_dvd ⟨x,ha₂'⟩ p⟩
    have ht' := fixed_cmp h₀.pos ha₂' h₉ hl'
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
    · exact (hno ⟨p,q,a₁,a₂,hp,hq',ha'',ha₂'',by omega,ht,ht',hc.2,hc.1⟩).elim
    omega
  rcases h₂.unit hp.dvd with h₅|h₅
  · have h₆ : SpreadTrial n b (p*A) w 0 :=
      ⟨h,by omega,hr,h₀.spread,fun x z hx=>hv n x z h.before (by omega),
        fun d hd ht=>hb d hd (by omega),fun q hq=>Nat.le_trans (by omega) (hf q hq),by intros;omega⟩
    have h₃ : SingleSolo n b p A w := ⟨h₀,h₆,by omega,by omega,h₅,later⟩
    have := hu₀ _ _ _ h₃ ha hh h₅'
    omega
  have h₃ : SingleBaseTwo n b p A w := ⟨h₀,h₂,by omega,by omega,h₅⟩
  have h₄' : SingleInter n b p A w := ⟨h₃,later,fun _ _ _ hd hz hy ht hl he =>
    h₂'.omni_far h₃ hd hz hy (by unfold w;omega) ht hl he⟩
  obtain ⟨a₁,q,r,s,ha₁,hq,hrr,hss,_,h₁,hq',hr',_⟩ :=
    hm n _ h.before (by omega) h.low.2.1 h.odd h.low.2.2 ha
  have h₄ := hf a₁ ha₁
  have four : InterFour p A := by
    obtain ⟨d,hd⟩ := factor_of_other hss (show p*A=p*A from rfl) hp.prime (by omega)
    obtain ⟨z,hz⟩ := factor_of_other hrr (show p*A=p*A from rfl) hp.prime (by omega)
    obtain ⟨y,hy'⟩ := factor_of_other hq (show p*A=p*A from rfl) hp.prime (by omega)
    exact ⟨d,z,y,⟨s,hss.prime,by omega,hd⟩,⟨r,hrr.prime,by omega,hz⟩,
      ⟨q,hq.prime,by omega,hy'⟩,fixed_cmp h₀.pos (by rwa [Nat.mul_comm] : A=z*r)
        (by rwa [Nat.mul_comm] : A=d*s) hr',fixed_cmp h₀.pos
        (by rwa [Nat.mul_comm] : A=y*q) (by rwa [Nat.mul_comm] : A=z*r) hq'⟩
  have := hu _ _ _ h₄' four ha hh ⟨h₅',h₅⟩
  omega

theorem finite_inter_color (b c : Nat) :
    ∃ u, ∀ n y, OddBand n b y → u≤y → y%3=1 → a y≤c*modulus y → InterColor y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · have hu (d y) (hd : d∣y) (hs : InterColor d) : InterColor y := by
      have ext (q) (hq : Factor d q) : Factor y q := ⟨hq.prime,Nat.dvd_trans hq.dvd hd⟩
      obtain ⟨p,q,r,s,hp,hq,hr,hs,hh,hi,hl,hj,hk⟩ := hs
      exact ⟨p,q,r,s,ext p hp,ext q hq,ext r hr,ext s hs,hh,hi,hl,hj,hk⟩
    obtain ⟨u,h⟩ := (hg.inter_color_step b (b+c)).lift hg (by omega) hu
    exact ⟨u,fun n y hy ht hr ha=>h n y hy ht hr
      (Nat.le_trans ha (Nat.mul_le_mul_right _ (by omega)))⟩
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

theorem finite_inter_shaped (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ 31≤p ∧ d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ InterColor j) t k y := by
  obtain ⟨s,hs⟩ := finite_inter_color (oddPrice (riseCost f) b 7) 1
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
#print axioms A211384Rounding.AboveTwo.inter_color_step
#print axioms A211384Rounding.finite_inter_color
#print axioms A211384Rounding.finite_inter_shaped
