import A211384Track22MixedSpread

/-!
# Divisor separation in a hypothetical large odd reset at seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure SevenSet (x : Nat) : Prop where
  pos : 0<x
  spread : DivSpread (7*x)
  big : ∀ p, Factor x p → p≠7 → 17≤p
  spare : ∀ i j k, ∃ s, Factor x s ∧ s≠7 ∧ s≠i ∧ s≠j ∧ s≠k

theorem AboveTwo.seven_set (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x, OddBand n b (7*x) → w≤x → a (7*x)≤c*modulus (7*x) → SevenSet x := by
  obtain ⟨i,hi⟩ := hg.mixed_four b c
  obtain ⟨j,hj⟩ := hg.odd_small b c
  obtain ⟨k,hk⟩ := hg.mixed_spread b
  refine ⟨i+j+k+1,?_⟩
  intro n x h hx hm
  have hs : DivSpread (7*x) := hk _ _ h (by omega)
  have ha : ¬(3∣7*x ∨ 5∣7*x) := fun he =>
    Nat.not_le_of_lt (hj n _ h.before (by omega) h.low.2.1 h.odd he h.low.2.2) hm
  refine ⟨by omega,hs,?_,?_⟩
  · intro p hp hn
    have := hp.prime.large
    have hd := Nat.dvd_trans hp.dvd (Nat.dvd_mul_left x 7)
    have he : ¬2∣p := fun e => h.odd (Nat.dvd_trans e hd)
    have hf : ¬3∣p := fun e => ha (.inl (Nat.dvd_trans e hd))
    have hg : ¬5∣p := fun e => ha (.inr (Nat.dvd_trans e hd))
    have h₁ : p≠3 := fun e => ha (.inl (e ▸ hd))
    have h₂ : p≠5 := fun e => ha (.inr (e ▸ hd))
    have h₃ : 11≤p := by omega
    have := hs _ _ (Nat.dvd_mul_right 7 x) hd (by decide) (by omega)
    have h₄ : p≠15 := fun he => by
      have := hp.prime.factors 3 (by rw [he];decide)
      omega
    omega
  intro u v w
  apply Classical.byContradiction
  intro he
  apply Nat.not_le_of_lt (hi _ _ h (by omega) _ (.inl (Nat.dvd_mul_right ..))) hm
  refine ⟨7,u,v,w,?_⟩
  intro p hp hd
  by_cases hh : p=7
  · exact .inl hh
  have hf : Factor x p := ⟨hp,(hp.coprime_of_not_dvd (fun hc =>
    hh ((sevenPrime.factors p hc).resolve_left (by have := hp.large;omega)))).dvd_of_dvd_mul_left hd⟩
  by_cases hu : p=u
  · exact .inr (.inl hu)
  by_cases hv : p=v
  · exact .inr (.inr (.inl hv))
  exact .inr (.inr (.inr (Classical.byContradiction fun hw => he ⟨p,hf,hh,hu,hv,hw⟩)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.seven_set
