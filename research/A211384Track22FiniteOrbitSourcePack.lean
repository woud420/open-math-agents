import A211384Track22FiniteOrbitSourceCount

/-!
# Forcing one power on many branches outside a common earlier index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitSourcePack (q z t b k x : Nat) :=
  ∃ u∈(residual (Q q z) t).primeFactors,∃ j,0<j ∧ b<u^j ∧
    ∃ T : Finset Nat,k<T.card ∧
      (∀ d∈T,CornerIndex z d ∧ ¬d∣x ∧ u^j∣multiplier (q*d) ∧
        u^j∣residual (cofaceFree q z d) (cofaceFree q z x)) ∧
      (∀ d∈T,∀ e∈T,d∣e → d=e)

theorem Peak.orbit_source_pack (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : 0<x) (ht : 0<t) (hb : t*Nat.lcmUpto b^(z.log2+2)≤a (z-1)^(i-2))
    (L : Finset Nat)
    (hl : ∀ r∈L,1<r ∧ ∃ d,1<d ∧ 24*i*d≤q ∧ z=d*(r*x))
    (hc : ∀ r∈L,∀ s∈L,r≠s → Nat.Coprime r s)
    (hk : (A211384Rounding.residual (Q q z) t).primeFactors.card*k<L.card) : OrbitSourcePack q z t b k x := by
  let w := fun u=>(Nat.lcmUpto b).factorization u+1
  have h₁ (r : Nat) (hr : r∈L) :
      ∃ u, u∈(residual (Q q z) t).primeFactors ∧
      ∃ v, v∣r*x ∧ CornerIndex z v ∧ ¬v∣x ∧ b<u^(w u) ∧ u^(w u)∣multiplier (q*v) ∧
        u^(w u)∣residual (cofaceFree q z v) (cofaceFree q z x) := by
    obtain ⟨hr',d,hd,he,hz'⟩ := hl r hr
    have hy := Nat.mul_pos (by omega : 0<r) hx
    have hu : r*x∣z := ⟨d,hz'.trans (Nat.mul_comm ..)⟩
    have hw' : r*x<z := by rw [hz'];exact lt_index hd hy
    have ha := h.orbit_source_edge hz hs hf hh hi hp hq hw (by omega) he hr' hz'
    obtain ⟨u,h₁,v,h₂,h₃,h₄,_,h₅,h₆,h₇⟩ := orbit_source_power h.pair.right
      (by omega) hx hy hu ht (Nat.lcmUpto_pos b) (lt_of_le_of_lt hb ha)
    have h₈ := Nat.pow_pos (Nat.mem_primeFactors.mp h₁).1.pos (n:=w u)
    exact ⟨u,h₁,v,h₃,⟨h₂,lt_of_le_of_lt (Nat.le_of_dvd hy h₃) hw',Nat.dvd_trans h₃ hu⟩,
      h₄,Nat.lt_of_not_ge (fun hl=>h₅ (tie_lcm_dvd h₈ hl)),h₆,h₇⟩
  choose! f hf g hg using h₁
  obtain ⟨u,hu,hm⟩ := orbit_source_count f hf hk
  let H := L.filter (fun r=>f r=u)
  have h₂ (r : Nat) (hr : r∈L) (s : Nat) (hs : s∈L) (hne : r≠s) : ¬g r∣g s :=
    orbit_source_apart (hc r hr s hs hne) (hg r hr).1 (hg s hs).1 (hg r hr).2.2.1
  have h₃ : Set.InjOn g ↑H := fun r hr s hs he=>of_not_not fun hne=>
    h₂ r (Finset.mem_filter.mp hr).1 s (Finset.mem_filter.mp hs).1 hne (dvd_of_eq he)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hm)
  obtain ⟨hr,hv⟩ := Finset.mem_filter.mp hr
  refine ⟨u,hu,w u,Nat.succ_pos _,hv ▸ (hg r hr).2.2.2.1,H.image g,
    by rw [Finset.card_image_of_injOn h₃];exact hm,?_,?_⟩
  · intro v hv'
    obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp hv'
    obtain ⟨hs',hs₀⟩ := Finset.mem_filter.mp hs'
    obtain ⟨_,ha,hb,_,hd,he⟩ := hg s hs'
    rw [hs₀] at hd he
    exact ⟨ha,hb,hd,he⟩
  intro v hv' e he hd
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv'
  obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp he
  exact congrArg g (of_not_not fun hne=>h₂ r (Finset.mem_filter.mp hr).1 s
    (Finset.mem_filter.mp hs').1 hne hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_source_pack
