import A211384Track22FiniteOrbitSourceDouble
import A211384Track22OrbitCodeSplit

/-!
# Separating any two different divisor sets by a surviving prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitCodeSites (q z b u : Nat) : Finset Nat :=
  z.divisors.filter fun v=>let k := (Nat.lcmUpto b).factorization u+1;
    u^k∣multiplier (q*v) ∧ u^k∣cofaceFree q z v

theorem Peak.orbit_code_separate (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hb : t*Nat.lcmUpto b^(z.log2+2)≤a (z-1)^(i-2))
    (hy : y∣z) (hl : 24*i*(z/y)≤q) (hn : ¬y∣x) :
    ∃ u∈(residual (Q q z) t).primeFactors, ∃ v∈orbitCodeSites q z b u,
      v∣y ∧ (a (q*Nat.gcd y x)).factorization u<(a (q*v)).factorization u := by
  have hy' := Nat.pos_of_dvd_of_pos hy (show 0<z by omega)
  have hx := Nat.gcd_pos_of_pos_left x hy'
  obtain ⟨d,r,hd,he,hr,hr',hd'⟩ := orbit_code_split (by omega : 0<z) hy hn hl
  have ha := h.orbit_source_edge hz hs hf hh hi hp hq hw hd he hr
    (show z=d*(r*Nat.gcd y x) by rw [←hr',←hd'])
  rw [←hr'] at ha
  obtain ⟨u,hu,v,hv,hv',_,hk,_,hj,hk'⟩ := orbit_source_power h.pair.right
    (by omega) hx hy' hy ht (Nat.lcmUpto_pos b) (lt_of_le_of_lt hb ha)
  refine ⟨u,hu,v,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_trans hv' hy,by omega⟩,hj,dvd_trans hk' (residual_dvd ..)⟩,hv',?_⟩
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hv₀ := coface_free_pos (z:=z) hq' hv
  have hu' := (Nat.mem_primeFactors.mp hu).1
  have h₁ := (hu'.pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hv₀).ne').mp hk'
  rw [joint_value_residual hv₀ (coface_free_pos hq' hx),cofaceFree,cofaceFree,
    joint_value_residual (positive (Nat.mul_pos hq' hv)) (positive (by omega : 0<z)),
    joint_value_residual (positive (Nat.mul_pos hq' hx)) (positive (by omega : 0<z))] at h₁
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_code_separate
