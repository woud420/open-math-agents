import A211384Track22FiniteOrbitPrivateMinimum

/-!
# A close pair or at least three short prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_private_exact_two (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y) (hn : y<2^n)
    (hl : a (z-1)^y.primeFactors.card*Nat.lcmUpto b^n<a (z-1)^(i-2))
    (hm : multiplier (q*y)≤b)
    (ho : r<s) (hk : orbitPrivateShort q z y={r,s}) :
    s≤q*y/(z-1) ∧ r*s≤2*(q*y/(z-1)) := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ht,_,h₀⟩ := orbit_private_bill hq' h.base hl
  have h₇ := h₀ (by rw [hk,Finset.card_pair ho.ne];decide)
  have hr := (Finset.mem_filter.mp (show r∈orbitPrivateShort q z y by simp [hk])).1
  have hs' := (Finset.mem_filter.mp (show s∈orbitPrivateShort q z y by simp [hk])).1
  have hy' := Nat.zero_lt_of_lt hy
  have hr' := (Nat.mem_primeFactors.mp hr).2.1
  have hs₀ := (Nat.mem_primeFactors.mp hs').2.1
  have h₁ : CornerIndex y (y/r) := ⟨(tie_mass_div hr).1,(tie_mass_div hr).2,Nat.div_dvd_of_dvd hr'⟩
  have h₂ : CornerIndex y (y/s) := ⟨(tie_mass_div hs').1,(tie_mass_div hs').2,Nat.div_dvd_of_dvd hs₀⟩
  have h₃ : ∀ v∈orbitPrivate q z (orbitPrivateRest q z y) b y,v∣y/r ∨ v∣y/s := by
    intro v hv
    obtain ⟨u,hu,hu'⟩ := orbit_private_short hq' hz' hy hm hv
    rw [hk,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact .inl hu'
    exact .inr hu'
  have h₄ := orbit_private_pay h.pair.right h₁.1 h₂.1 hy'
    (show y∣z from ⟨d,he.trans (Nat.mul_comm ..)⟩) hn h₃
  have h₅ : y/(y/r)≤y/(y/s) := by
    rw [Nat.div_div_self hr' hy'.ne',Nat.div_div_self hs₀ hy'.ne']
    exact ho.le
  have h₆ := h.orbit_fork_order hz hs hf hh hi hp hq hw hd he hg
    (Nat.mul_pos ht (Nat.pow_pos (Nat.lcmUpto_pos b))) h₇ h₁ h₂ h₄ h₅
  rw [Nat.div_div_self hr' hy'.ne',Nat.div_div_self hs₀ hy'.ne'] at h₆
  exact ⟨h₆.2.2.1,h₆.2.2.2.1⟩

def OrbitPrivateShape (q z y : Nat) :=
  3≤(orbitPrivateShort q z y).card ∨
    ∃ r s, r<s ∧ orbitPrivateShort q z y={r,s} ∧
      s≤q*y/(z-1) ∧ r*s≤2*(q*y/(z-1))

theorem Peak.orbit_private_shape (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y) (hn : y<2^n)
    (hl : a (z-1)^y.primeFactors.card*Nat.lcmUpto b^n<a (z-1)^(i-2))
    (hm : multiplier (q*y)≤b) :
    OrbitPrivateShape q z y := by
  have h₀ := h.orbit_private_minimum hz hs hf hh hi hp hq hw hd he hg hy hn hl hm
  by_cases h₁ : 3≤(orbitPrivateShort q z y).card
  · exact .inl h₁
  obtain ⟨r,s,h₂,h₃⟩ := Finset.card_eq_two.mp
    (show (orbitPrivateShort q z y).card=2 by omega)
  right
  rcases lt_or_gt_of_ne h₂ with ho|ho
  · exact ⟨r,s,ho,h₃,h.orbit_private_exact_two hz hs hf hh hi hp hq hw hd he hg hy hn hl hm ho h₃⟩
  rw [Finset.pair_comm] at h₃
  exact ⟨s,r,ho,h₃,h.orbit_private_exact_two hz hs hf hh hi hp hq hw hd he hg hy hn hl hm ho h₃⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_exact_two
#print axioms A211384Rounding.Peak.orbit_private_shape
