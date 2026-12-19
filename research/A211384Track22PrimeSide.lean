import A211384Track22PrimeOrigin

/-!
# Sources of prime factors in a side quotient are indexed by divisors of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem source_separate (hn : 0<n) (hd : d∣n) (ht : t∣a n/a d)
    (hs : ¬t∣a n/a i) : ¬i∣d := by
  intro hi
  apply hs
  apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.pos_of_dvd_of_pos hi (Nat.pos_of_dvd_of_pos hd hn)))
  rw [Nat.div_mul_cancel (divides (Nat.dvd_trans hi hd))]
  have h := Nat.mul_dvd_mul ht (divides hi)
  rwa [Nat.div_mul_cancel (divides hd)] at h

theorem source_form (hp : IsPrime p) (hi : i∣p*z) (hn : ¬i∣z) :
    ∃ x u, i=p*x ∧ z=u*x ∧ ¬p∣u := by
  obtain ⟨u,he⟩ := hi
  have hp' := hp.large
  have hu : ¬p∣u := by
    rintro ⟨v,hv⟩
    rw [hv,Nat.mul_left_comm i p] at he
    exact hn ⟨v,Nat.mul_left_cancel (by omega : 0<p) he⟩
  obtain ⟨x,hx⟩ := (hp.coprime_of_not_dvd hu).dvd_of_dvd_mul_right
    (show p∣i*u by rw [←he];exact Nat.dvd_mul_right ..)
  rw [hx,Nat.mul_assoc,Nat.mul_comm x u] at he
  exact ⟨x,u,hx,Nat.mul_left_cancel (by omega : 0<p) he,hu⟩

structure SideSource (p z t x u : Nat) : Prop where
  base : z=u*x
  positive : 0<x
  larger : 1<u
  missing : ¬p∣u
  hit : t∣multiplier (p*x)
  clean : Nat.Coprime t (Q u (p*x))

theorem side_source (hp : IsPrime p) (hz : 0<z)
    (he : a (p*z)=modulus (p*z)) (ht : IsPrime t) (hd : t∣Q p z) :
    ∃ x u, SideSource p z t x u := by
  have hp' := hp.large
  have hv := Nat.mul_pos (by omega : 0<p) hz
  have hh := Nat.dvd_mul_right_of_dvd hd (a z)
  rw [quot] at hh
  obtain ⟨i,_,hi,hm,hg⟩ := source_exists hv ht hh
  obtain ⟨x,u,h₁,h₂,hu⟩ := source_form hp hi (source_separate hv (Nat.dvd_mul_left ..) hd hm)
  subst i z
  have hx := Nat.pos_of_mul_pos_left hz
  have hy := Nat.pos_of_mul_pos_right hz
  have hw : u≠1 := by
    intro h
    subst u
    rw [Nat.one_mul] at he
    rw [multiplier,he,Nat.div_self (modulus_pos _)] at hg
    have := Nat.eq_one_of_dvd_one hg
    have := ht.large
    omega
  rw [Nat.mul_left_comm] at hm
  exact ⟨x,u,rfl,hx,by omega,hu,hg,ht.coprime_of_not_dvd hm⟩

end A211384Rounding
#print axioms A211384Rounding.source_separate
#print axioms A211384Rounding.source_form
#print axioms A211384Rounding.side_source
