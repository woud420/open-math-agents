import A211384Track22FourBoundOneTwinLimit
import A211384Track22FourBoundOnePureFinal

/-!
# A prime strictly between the least and greatest or a small first exceptional prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def TwinColor (y : Nat) : Prop :=
  (∃ q, Factor y q ∧ q%3=2 ∧ TwinSmall q) ∨
  ∃ p q r, Factor y p ∧ Factor y q ∧ Factor y r ∧ p<q ∧ q<r ∧ q%3=2

theorem AboveTwo.twin_color_step (hg : AboveTwo) (b c : Nat) :
    SpreadStep b c TwinColor := by
  intro t
  obtain ⟨i,hi⟩ := hg.single_avoid b c
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨k,hk⟩ := hg.large_no_reset b c
  obtain ⟨m,hm⟩ := hg.single_color b c
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  obtain ⟨s,hs⟩ := finite_absolute b c
  let w := 10000+k+v+t
  obtain ⟨u,hu⟩ := hg.twin_uniform b c w k
  refine ⟨i+j+m+s+u,?_⟩
  intro n y h hy hr ha hb
  obtain ⟨p,hp,hf,hp',_⟩ := hs n y h (by omega) hr ha
  obtain ⟨A,rfl⟩ := hp.dvd
  have hh : p≤k := Nat.le_of_not_gt (fun he=>Nat.not_lt_of_ge ha
    (hk n _ h (fun q hq=>Nat.le_trans (Nat.le_of_lt he) (hf q hq))))
  have h₀ : SingleSet n b p A :=
    ⟨h,hp.prime,by omega,hf,hi n p A h (by omega) ha hp.prime (by omega) hf,hj n _ h (by omega)⟩
  apply Classical.byContradiction
  intro hno
  have rule (q r) (hq : Factor (p*A) q) (hr' : Factor (p*A) r) (hl : p<q) (ht : q<r) :
      q%3=1 := by
    have hg : ¬3∣q := fun hd=>by have := Nat.dvd_trans hd hq.dvd;omega
    have : q%3≠2 := fun he=>hno (.inr ⟨p,q,r,hp,hq,hr',hl,ht,he⟩)
    omega
  obtain ⟨q,r,hq,hr',hl,he⟩ := hm _ _ h (by omega) hr ha
  have hq' := hf q hq
  have hpq : p=q := Nat.le_antisymm hq'
    (Nat.le_of_not_lt (fun ht=>by have := rule q r hq hr' ht hl;omega))
  have h₁ := twin_limit hp.prime (by omega) (by omega)
    (fun ht=>hno (.inl ⟨p,hp,by omega,ht⟩))
  have h₂ : SpreadTrial n b (p*A) w 0 :=
    ⟨h,by unfold w;omega,hr,h₀.spread,
      fun x z hx=>hv n x z h.before (by unfold w at hx;omega),
      fun d hd ht=>hb d hd (by unfold w at ht;omega),
      fun q hq=>Nat.le_trans (by omega) (hf q hq),by intros;omega⟩
  have h₃ : SingleTwin n b p A w :=
    ⟨h₀,h₂,by unfold w;omega,by unfold w;omega,
      fun a d h₄ h₅=>rule a d ⟨h₄.prime,Nat.dvd_mul_left_of_dvd h₄.dvd p⟩
        ⟨h₅.prime,Nat.dvd_mul_left_of_dvd h₅.dvd p⟩⟩
  have := hu _ _ _ h₃ ha hh h₁
  omega

theorem finite_twin_color (b c : Nat) :
    ∃ u, ∀ n y, OddBand n b y → u≤y → y%3=1 → a y≤c*modulus y → TwinColor y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · have hu (d y) (hd : d∣y) (hs : TwinColor d) : TwinColor y := by
      have ext (q) (hq : Factor d q) : Factor y q := ⟨hq.prime,Nat.dvd_trans hq.dvd hd⟩
      rcases hs with ⟨q,hq,he,hf⟩|⟨p,q,r,hp,hq,hr,hh,hi,hj⟩
      · exact .inl ⟨q,ext q hq,he,hf⟩
      exact .inr ⟨p,q,r,ext p hp,ext q hq,ext r hr,hh,hi,hj⟩
    obtain ⟨u,h⟩ := (hg.twin_color_step b (b+c)).lift hg (by omega) hu
    exact ⟨u,fun n y hy ht hr ha=>h n y hy ht hr
      (Nat.le_trans ha (Nat.mul_le_mul_right _ (by omega)))⟩
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.twin_color_step
#print axioms A211384Rounding.finite_twin_color
