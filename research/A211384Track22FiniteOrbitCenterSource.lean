import A211384Track22FiniteOrbitCenterEven

/-!
# Tracing one prime power across a family at a single cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {f : Nat→Nat}

def OrbitMeeting (l : Finset Nat) (f : Nat→Nat) (b t : Nat) :=
  ∃ r∈l,∃ s∈l,∃ u v n,0<u ∧ 0<v ∧ u∣f r ∧ ¬u∣f s ∧ v∣f s ∧
    ¬u∣v ∧ ¬v∣u ∧ 0<n ∧ b<t^n ∧ t^n∣multiplier u ∧ t^n∣multiplier v

theorem orbit_center_source (hl : l.Nonempty) (ht : IsPrime t)
    (hx : ∀ r∈l, 0<f r ∧ f r≤n) (hg : 0<d) (hk : (a d).factorization t≤k)
    (he : ∀ i, (∀ r∈l, i∣f r) → i∣d)
    (hb : ∀ r∈l, k+mirrorLevy b t n<(a (f r)).factorization t) :
    OrbitMeeting l f b t := by
  have hh := fun r hr=>mirror_level (hx r hr).1 (hx r hr).2 (hb r hr)
  have hv : ∃ u,∃ r∈l,OriginQuadSource b t k (f r) u := by
    obtain ⟨r,hr⟩ := hl
    obtain ⟨u,hu⟩ := hh r hr
    exact ⟨u,r,hr,hu⟩
  obtain ⟨u,⟨r,hr,hu⟩,hm⟩ := least_of_exists
    (P:=fun u=>∃ r∈l,OriginQuadSource b t k (f r) u) hv
  have hn : ∃ s∈l,¬u∣f s := by
    by_contra! hj
    have ha := hu.high hg (he u hj)
    have hc := origin_damped_dvd (z:=1) (B:=Nat.lcmUpto b) (by decide : 0<1) hg
    rw [origin_leaf_free] at hc
    exact not_lt_of_ge (le_trans (joint_value_dvd
      (origin_damped_pos (by decide) hg) (positive hg) hc t) hk) ha
  obtain ⟨s,hs,hn⟩ := hn
  obtain ⟨v,hv⟩ := hh s hs
  obtain ⟨m,h₀,h₁,h₂,h₃⟩ := origin_quad_shared hu hv ht
  have hu' : ¬u∣v := fun hd=>hn (Nat.dvd_trans hd hv.2.1)
  refine ⟨r,hr,s,hs,u,v,m,hu.1,hv.1,hu.2.1,hn,hv.2.1,hu',?_,h₀,h₁,h₂,h₃⟩
  intro hd
  have hi := Nat.le_of_dvd hu.1 hd
  exact hm v (lt_of_le_of_ne hi (by rintro rfl;exact hu' (dvd_refl _))) ⟨s,hs,hv⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_center_source
