import A211384Track22FiniteOrbitPrivateMax

/-!
# Distinct rows yield disjoint incomparable maximal sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitPrivateTop (q z b : Nat) (S : Finset Nat) (d : Nat) :=
  orbitPrivateMax (orbitPrivateRow q z b d S)

theorem Peak.orbit_private_top (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    {S : Finset Nat}
    (ha : ∀ d∈S,d∣z ∧ 24*i*d≤q ∧ 1<z/d ∧ z/d<2^n)
    (hg : ∀ d∈S,∀ j∈S,d≠j → q<Nat.lcm d j)
    (hl : a (z-1)^(S.card-1)*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hd : d∈S) :
    (orbitPrivateTop q z b S d).lcm id=z/d ∧
    1+(if multiplier (q*(z/d))≤b then 1 else 0)≤(orbitPrivateTop q z b S d).card := by
  have hy := (ha d hd).2.2.1
  have ht : ∀ v∈orbitPrivateRow q z b d S, 0<v := fun _ hv=>
    Nat.pos_of_dvd_of_pos (orbit_private_dvd hv) (Nat.zero_lt_of_lt hy)
  have h₀ := (h.orbit_private_family hz hs hf hh hi hp hq hw ha hg hl hd).1
  have h₁ := (orbit_private_exact ht).trans h₀
  refine ⟨h₁,?_⟩
  split
  · rename_i hm
    exact orbit_private_width hy ht h₀ fun hv=>Nat.not_lt_of_ge hm (Finset.mem_filter.mp hv).2.1
  apply Finset.card_pos.mpr
  by_contra! he
  rw [orbitPrivateTop] at he
  rw [he,Finset.lcm_empty] at h₁
  omega

theorem orbit_private_order {S : Finset Nat} (ha : ∀ d∈S,d∣z)
    (hd : d∈S) (hj : j∈S)
    (hv : v∈orbitPrivateTop q z b S d) (hu : u∈orbitPrivateTop q z b S j) (he : v∣u) :
    d=j ∧ v=u := by
  obtain ⟨hv',hx⟩ := Finset.mem_filter.mp hv
  have hu' := (Finset.mem_filter.mp hu).1
  have h₁ := dvd_trans he (orbit_private_dvd hu')
  have h₂ : d=j := of_not_not fun hn=>orbit_private_only (ha d hd) (ha j hj) hj hn hv' h₁
  subst j
  exact ⟨rfl,hx _ hu' he⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_top
#print axioms A211384Rounding.orbit_private_order
