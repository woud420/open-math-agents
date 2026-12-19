import A211384Track22FourBoundOnePureBound
import A211384Track22FiniteAbsolute

/-!
# A large odd reset of residue one needs a nonmaximal prime of residue two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def SingleColor (y : Nat) : Prop :=
  ∃ q r, Factor y q ∧ Factor y r ∧ q<r ∧ q%3=2

theorem AboveTwo.single_color_step (hg : AboveTwo) (b c : Nat) :
    SpreadStep b c SingleColor := by
  intro t
  obtain ⟨i,hi⟩ := hg.single_avoid b c
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨k,hk⟩ := hg.large_no_reset b c
  obtain ⟨m,hm⟩ := hg.mixed_spare b c
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  obtain ⟨s,hs⟩ := finite_absolute b c
  let w := 10000+k+v+t
  obtain ⟨u,hu⟩ := hg.pure_uniform b c w k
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
  have rule (q r) (hq : Factor (p*A) q) (hr' : Factor (p*A) r) (hl : q<r) : q%3=1 := by
    have hg : ¬3∣q := fun hd=>by have := Nat.dvd_trans hd hq.dvd;omega
    have : q%3≠2 := fun he=>hno ⟨q,r,hq,hr',hl,he⟩
    omega
  obtain ⟨r,h₁,h₂,_⟩ := hm _ _ h (by omega) ha p p p
  have h₃ := hf r h₁
  have h₄ := rule p r hp h₁ (by omega)
  have hh' : SinglePure n b p A w :=
    ⟨h₀,hr,h₄,by unfold w;omega,by unfold w;omega,
      fun x z hx=>hv n x z h.before (by unfold w at hx;omega),
      fun d hd ht=>hb d hd (by unfold w at ht;omega),
      fun q r hq hr _=>rule q r ⟨hq.prime,Nat.dvd_mul_left_of_dvd hq.dvd p⟩
        ⟨hr.prime,Nat.dvd_mul_left_of_dvd hr.dvd p⟩⟩
  have := hu _ _ _ hh' ha hh
  omega

theorem AboveTwo.single_color (hg : AboveTwo) (b c : Nat) :
    ∃ u, ∀ n y, OddBand n b y → u≤y → y%3=1 → a y≤c*modulus y → SingleColor y := by
  have hu (d y) (hd : d∣y) (hs : SingleColor d) : SingleColor y := by
    obtain ⟨q,r,hq,hr,hi,hj⟩ := hs
    exact ⟨q,r,⟨hq.prime,Nat.dvd_trans hq.dvd hd⟩,⟨hr.prime,Nat.dvd_trans hr.dvd hd⟩,hi,hj⟩
  obtain ⟨u,h⟩ := (hg.single_color_step b (b+c)).lift hg (by omega) hu
  exact ⟨u,fun n y hy ht hr ha=>h n y hy ht hr
    (Nat.le_trans ha (Nat.mul_le_mul_right _ (by omega)))⟩

theorem finite_single_color (b c : Nat) :
    ∃ u, ∀ n y, OddBand n b y → u≤y → y%3=1 → a y≤c*modulus y → SingleColor y := by
  rcases above_or_bounded with hg|⟨u,hu⟩
  · exact hg.single_color b c
  refine ⟨u,?_⟩
  intro n y h hy
  have := hu n h.before
  have := h.low.2.1
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.single_color_step
#print axioms A211384Rounding.AboveTwo.single_color
#print axioms A211384Rounding.finite_single_color
