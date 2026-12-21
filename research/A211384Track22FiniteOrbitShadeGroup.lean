import A211384Track22FiniteOrbitShadeTotal

/-!
# A dense interval among the primes supporting repeated costs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_shade_far_cluster
    (hv : ¬ScaleWidth (q^k) (orbitShadeBase y (orbitShadeFar q z y k)) j) :
    ∃ S : Finset Nat, S⊆orbitShadeFar q z y k ∧ j+1≤S.card ∧ ∀ r∈S,∀ s∈S,r<q^k*s := by
  let S := orbitShadeFar q z y k
  let L := orbitShadeBase y S
  change ¬ScaleWidth (q^k) L j at hv
  unfold ScaleWidth at hv
  push Not at hv
  obtain ⟨x,_,hl⟩ := hv
  let T := S.filter fun r=>x≤y/r ∧ y/r<q^k*x
  have ha : L.filter (fun j=>x≤j ∧ j<q^k*x)⊆orbitShadeBase y T := by
    intro v hh
    obtain ⟨hv,h₀⟩ := Finset.mem_filter.mp hh
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,h₀⟩,rfl⟩
  have hb := le_trans (Finset.card_le_card ha) (Finset.card_image_le (s:=T))
  refine ⟨T,Finset.filter_subset _ _,le_trans hl hb,?_⟩
  intro r hr s hs
  obtain ⟨hr',hr₀,_⟩ := Finset.mem_filter.mp hr
  obtain ⟨hs',_,hs₀⟩ := Finset.mem_filter.mp hs
  have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr').1).1
  have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs').1).1
  have h₃ := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs₀
    (Nat.mul_le_mul_left (q^k) hr₀)) (Nat.mem_primeFactors.mp h₂).1.pos
  rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp h₂).2.1,Nat.mul_left_comm,
    ←Nat.mul_assoc] at h₃
  apply Nat.lt_of_mul_lt_mul_right (a:=y/r)
  rwa [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp h₁).2.1]

def OrbitShadeFarGroup (q z y k m : Nat) :=
  ∃ S : Finset Nat, S⊆orbitShadeFar q z y k ∧ m≤S.card ∧ ∀ r∈S,∀ s∈S,r<q^k*s

theorem Peak.orbit_shade_far (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hc : ¬Nat.Prime y) (hk : 0<k)
    (hm : multiplier (q*y)^k≤a (Nat.sqrt y)^j)
    (hb : (orbitShadeNear q z y k).card*k+(j+1)+k<(i-2)*k)
    (ho : ¬OrbitPrivateShape q z y) : OrbitShadeFarGroup q z y k (j+2) := by
  have h₀ := Nat.le_mul_of_pos_left i hi
  have h₁ := odd_prime_not_even h.pair.right (by omega)
  have h₂ := term_mono (by omega : 2≤z-1)
  rw [show a 2=3 by decide] at h₂
  apply orbit_shade_far_cluster
  intro hv
  have h₃ := h.orbit_shade_total he hy hc h₁ hk hv
  exact ho (h.orbit_private_local hz hs hf hh hi hp hq hw hd he hg hy
    (orbit_shade_pay (by omega) hk hm h₃ hb))

end A211384Rounding
#print axioms A211384Rounding.orbit_shade_far_cluster
#print axioms A211384Rounding.Peak.orbit_shade_far
