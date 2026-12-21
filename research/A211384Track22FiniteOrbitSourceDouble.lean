import A211384Track22FiniteOrbitSourceMass
import A211384Track22FiniteOrbitFinalDouble

/-!
# Two incomparable earlier multipliers with different prime bases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitDoubleSource (q z t : Nat) :=
  ∃ r∈z.primeFactors,∃ s∈z.primeFactors,r<s ∧ s<q ∧ r*s<2*q ∧
    Q q z∣t*Nat.lcm (cofaceFree q z (z/r)) (cofaceFree q z (z/s)) ∧
    ∃ u v j k x y,Nat.Prime u ∧ Nat.Prime v ∧ u≠v ∧ 0<j ∧ 0<k ∧
      0<x ∧ 0<y ∧ x∣z/r ∧ y∣z/s ∧ ¬x∣y ∧ ¬y∣x ∧
      a (z-1)<(u^j)^(z.log2+2) ∧ a (z-1)<(v^k)^(z.log2+2) ∧
      u^j∣multiplier (q*x) ∧ v^k∣multiplier (q*y) ∧
      u^j∣residual (cofaceFree q z x) (cofaceFree q z (z/s)) ∧
      v^k∣residual (cofaceFree q z y) (cofaceFree q z (z/r))

theorem OrbitDoublePower.sources (h : OrbitDoublePower q z t) (hq : IsPrime q)
    (hz : 0<z) : OrbitDoubleSource q z t := by
  obtain ⟨r,hr,s,hs,hr',hs',hl,hd,u,v,j,k,hu,hv,hn,hj,hk,_,_,ha,hb,he,hf⟩ := h
  obtain ⟨x,m,hx,hdx,hx',hm,h₁,h₂,h₃⟩ := orbit_source_exclusive hq hz
    (tie_mass_div hr).1 (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr).2.1)
    (tie_mass_div hs).1 hu hj he ha
  obtain ⟨y,n,hy,hdy,hy',hn',h₄,h₅,h₆⟩ := orbit_source_exclusive hq hz
    (tie_mass_div hs).1 (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hs).2.1)
    (tie_mass_div hr).1 hv hk hf hb
  exact ⟨r,hr,s,hs,hr',hs',hl,hd,u,v,m,n,x,y,hu,hv,hn,hm,hn',hx,hy,hdx,hdy,
    fun e=>hx' (dvd_trans e hdy),fun e=>hy' (dvd_trans e hdx),h₁,h₄,h₂,h₅,h₃,h₆⟩

theorem Peak.orbit_double_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hl : t*a (z-1)<a (z-1)^(i-2))
    (hu : ¬OrbitDoubleSource q z t) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hu ((h.orbit_final_double hz hs hf hh
    hi hp hq hw ht hd hl).sources h.pair.right (by omega))

end A211384Rounding
#print axioms A211384Rounding.OrbitDoublePower.sources
#print axioms A211384Rounding.Peak.orbit_double_descent
