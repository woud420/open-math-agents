import A211384Track22FiniteOrbitPrivateOnly

/-!
# Each row is reconstructed even after discarding every shared index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitPrivateRow (q z b d : Nat) (S : Finset Nat) :=
  orbitPrivate q z (orbitPrivateCost q z d S) b (z/d)

theorem Peak.orbit_private_family (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    {S : Finset Nat}
    (ha : ∀ d∈S,d∣z ∧ 24*i*d≤q ∧ 1<z/d ∧ z/d<2^n)
    (hg : ∀ d∈S,∀ j∈S,d≠j → q<Nat.lcm d j)
    (hl : a (z-1)^(S.card-1)*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hd : d∈S) :
    (orbitPrivateRow q z b d S).lcm id=z/d ∧
    1+(if multiplier (q*(z/d))≤b then 1 else 0)≤(orbitPrivateRow q z b d S).card ∧
    ∀ v∈orbitPrivateRow q z b d S, ∀ j∈S, v∣z/j ↔ d=j := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  obtain ⟨hd₀,h₀,h₁,h₂⟩ := ha d hd
  have hd' := Nat.pos_of_dvd_of_pos hd₀ hz'
  obtain ⟨ht,ht'⟩ := orbit_private_total hq' hz' hd₀ (fun j hj=>(ha j hj).1) hd (hg d hd)
  have h₃ := le_trans (Nat.mul_le_mul_right _ ht') hl
  have h₄ := (Nat.mul_div_cancel' hd₀).symm
  refine ⟨h.orbit_private_lcm hz hs hf hh hi hp hq hw ht h₃ hd' h₄ h₀ h₂,
    h.orbit_private_rate hz hs hf hh hi hp hq hw ht h₃ hd' h₄ h₀ h₂ h₁,?_⟩
  intro v hv j hj
  constructor
  · exact fun h₅=>of_not_not fun hn=>orbit_private_only hd₀ (ha j hj).1 hj hn hv h₅
  rintro rfl
  exact orbit_private_dvd hv

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_family
