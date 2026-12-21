import A211384Track22FiniteOrbitPrivateTop

/-!
# An antichain reconstructing every row while paying twice for small multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitPrivateMany (q z b : Nat) (S : Finset Nat) :=
  ∃ T : Finset Nat, S.card+(S.filter fun d=>multiplier (q*(z/d))≤b).card≤T.card ∧
    (∀ v∈T,CornerIndex z v ∧ b<multiplier (q*v) ∧ ¬a (q*v)∣a z) ∧
    (∀ v∈T,∀ u∈T,v∣u → v=u) ∧
    (∀ d∈S,(T.filter fun v=>v∣z/d).lcm id=z/d)

theorem Peak.orbit_private_many (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    {S : Finset Nat}
    (ha : ∀ d∈S,d∣z ∧ 24*i*d≤q ∧ 1<z/d ∧ z/d<2^n)
    (hg : ∀ d∈S,∀ j∈S,d≠j → q<Nat.lcm d j)
    (hl : a (z-1)^(S.card-1)*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hb : 0<b) : OrbitPrivateMany q z b S := by
  let f := orbitPrivateTop q z b S
  let T := S.biUnion f
  have hz' := Nat.zero_lt_of_lt h.base
  have hd : ∀ d∈S,d∣z := fun d hv=>(ha d hv).1
  have he : (↑S : Set Nat).PairwiseDisjoint f := by
    intro d hv j hu hn
    exact Finset.disjoint_left.mpr fun _ hx hy=>hn
      (orbit_private_order hd hv hu hx hy (dvd_refl _)).1
  have h₁ (d : Nat) (hv : d∈S) := h.orbit_private_top hz hs hf hh hi hp hq hw ha hg hl hv
  refine ⟨T,?_,?_,?_,?_⟩
  · unfold T
    rw [Finset.card_biUnion he]
    have h₂ := Finset.sum_le_sum (s:=S) fun d hv=>(h₁ d hv).2
    simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one,
      Finset.card_filter] using h₂
  · intro v hv
    obtain ⟨d,hd',hx⟩ := Finset.mem_biUnion.mp hv
    have hx' := (Finset.mem_filter.mp hx).1
    have h₀ := dvd_trans (orbit_private_dvd hx') (Nat.div_dvd_of_dvd (hd _ hd'))
    obtain ⟨_,h₂,h₃⟩ := Finset.mem_filter.mp hx'
    refine ⟨⟨Nat.pos_of_dvd_of_pos h₀ hz',lt_of_le_of_ne (Nat.le_of_dvd hz' h₀) ?_,h₀⟩,
      h₂,fun hv'=>h₃ (Nat.dvd_mul_left_of_dvd hv' _)⟩
    rintro rfl
    rw [multiplier,(h.step_resets (by omega) (by omega) hs hf).2.2,Nat.div_self (modulus_pos _)] at h₂
    omega
  · intro v hv u hu hx
    obtain ⟨d,hd',hv'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j,hj,hu'⟩ := Finset.mem_biUnion.mp hu
    exact (orbit_private_order hd hd' hj hv' hu' hx).2
  intro d hd'
  have h₀ : T.filter (fun v=>v∣z/d)=f d := by
    ext v
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hv,hx⟩
      obtain ⟨j,hj,hu⟩ := Finset.mem_biUnion.mp hv
      have h₃ : j=d := of_not_not fun hn=>orbit_private_only (hd j hj) (hd d hd') hd' hn
        (Finset.mem_filter.mp hu).1 hx
      exact h₃ ▸ hu
    exact fun hv=>⟨Finset.mem_biUnion.mpr ⟨d,hd',hv⟩,orbit_private_dvd (Finset.mem_filter.mp hv).1⟩
  rw [h₀]
  exact (h₁ d hd').1

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_many
