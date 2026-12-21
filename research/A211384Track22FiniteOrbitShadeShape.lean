import A211384Track22FiniteOrbitShadeUnder

/-!
# A cluster of long prime deletions or two short ones
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_shade_shape (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : multiplier (q*y)≤a (Nat.sqrt y)^j)
    (hv : ScaleWidth q (orbitShadeBase y (orbitShade q z y)) (j+1))
    (hj : j+5≤ i) : OrbitPrivateShape q z y := by
  have h₁ := term_mono (by omega : 2≤z-1)
  rw [show a 2=3 by decide] at h₁
  exact h.orbit_private_local hz hs hf hh hi hp hq hw hd he hg hy
    (orbit_shade_quiet hv h.pair.right.large h.base ⟨d,he.trans (Nat.mul_comm ..)⟩
      hy hm hj (by omega))

def OrbitShadeCluster (q z y k : Nat) :=
  ∃ S : Finset Nat, S⊆orbitShade q z y ∧ k≤S.card ∧ ∀ r∈S,∀ s∈S,r<q*s

theorem orbit_shade_cluster
    (hv : ¬ScaleWidth q (orbitShadeBase y (orbitShade q z y)) k) :
    OrbitShadeCluster q z y (k+1) := by
  let S := orbitShade q z y
  let L := orbitShadeBase y S
  change ¬ScaleWidth q L k at hv
  unfold ScaleWidth at hv
  push Not at hv
  obtain ⟨x,_,hl⟩ := hv
  let T := S.filter fun r=>x≤y/r ∧ y/r<q*x
  have ha : L.filter (fun j=>x≤j ∧ j<q*x)⊆orbitShadeBase y T := by
    intro v hh
    obtain ⟨hv,h₀⟩ := Finset.mem_filter.mp hh
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,h₀⟩,rfl⟩
  have hb := le_trans (Finset.card_le_card ha) (Finset.card_image_le (s:=T))
  refine ⟨T,Finset.filter_subset _ _,le_trans hl hb,?_⟩
  intro r hr s hs
  obtain ⟨hr',hr₀,_⟩ := Finset.mem_filter.mp hr
  obtain ⟨hs',_,hs₀⟩ := Finset.mem_filter.mp hs
  have h₁ := (Finset.mem_filter.mp hr').1
  have h₂ := (Finset.mem_filter.mp hs').1
  have h₃ := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs₀
    (Nat.mul_le_mul_left q hr₀)) (Nat.mem_primeFactors.mp h₂).1.pos
  rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp h₂).2.1,Nat.mul_left_comm,
    ←Nat.mul_assoc] at h₃
  apply Nat.lt_of_mul_lt_mul_right (a:=y/r)
  rwa [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp h₁).2.1]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_shade_shape
#print axioms A211384Rounding.orbit_shade_cluster
