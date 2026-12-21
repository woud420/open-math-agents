import A211384Track22FiniteOrbitFinalNeeded

/-!
# Distinct large prime powers in the exclusive parts of the two deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitDoublePower (q z t : Nat) :=
  ∃ r∈z.primeFactors,∃ s∈z.primeFactors,r<s ∧ s<q ∧ r*s<2*q ∧
    Q q z∣t*Nat.lcm (cofaceFree q z (z/r)) (cofaceFree q z (z/s)) ∧
    ∃ u v j k,Nat.Prime u ∧ Nat.Prime v ∧ u≠v ∧ 0<j ∧ 0<k ∧
      orbitNeeded q z t s=u^j ∧ orbitNeeded q z t r=v^k ∧
      a (z-1)<u^j ∧ a (z-1)<v^k ∧
      u^j∣residual (cofaceFree q z (z/r)) (cofaceFree q z (z/s)) ∧
      v^k∣residual (cofaceFree q z (z/s)) (cofaceFree q z (z/r))

theorem Peak.orbit_final_double (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hl : t*a (z-1)<a (z-1)^(i-2)) : OrbitDoublePower q z t := by
  obtain ⟨r,hr,s,hv,h₁,h₂,h₃,h₄⟩ := h.orbit_final_lcm hz hs hf hh hi hp hq hw ht hd hl
  refine ⟨r,hr,s,hv,h₁,h₂,h₃,h₄,?_⟩
  have hx := Nat.zero_lt_of_lt h.pair.right.large
  have hu := coface_free_pos (z:=z) hx (tie_mass_div hr).1
  have hw' := coface_free_pos (z:=z) hx (tie_mass_div hv).1
  have hg := q_pos hx (by omega : 0<z)
  have hy := positive (show 0<z-1 by omega)
  obtain ⟨ha,hb,_⟩ := h.orbit_final_needed hz hs hf hh hi hp hq hw ht hl hr hv h₄
  have hc := orbit_final_distinct hg ht h₄ hu hw'
  rw [Nat.lcm_comm] at h₄
  obtain ⟨he,hf',_⟩ := h.orbit_final_needed hz hs hf hh hi hp hq hw ht hl hv hr h₄
  obtain ⟨u,v,j,k,hu',hv',hn,hj,hk,hu₀,hv₀⟩ := orbit_final_primary
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hg) hd (residual_dvd ..) (residual_dvd ..)
    hc (lt_of_le_of_lt hy hb) (lt_of_le_of_lt hy hf')
  change orbitNeeded q z t s=_ at hu₀
  change orbitNeeded q z t r=_ at hv₀
  exact ⟨u,v,j,k,hu',hv',hn,hj,hk,hu₀,hv₀,hu₀ ▸ hb,hv₀ ▸ hf',hu₀ ▸ ha,hv₀ ▸ he⟩

theorem Peak.orbit_final_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hl : t*a (z-1)<a (z-1)^(i-2))
    (hu : ¬OrbitDoublePower q z t) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hu (h.orbit_final_double hz hs hf hh
    hi hp hq hw ht hd hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_final_double
#print axioms A211384Rounding.Peak.orbit_final_descent
