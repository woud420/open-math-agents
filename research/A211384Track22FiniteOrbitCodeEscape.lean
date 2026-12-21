import A211384Track22FiniteOrbitCodeActual

/-!
# Descent from a missing pair of large multipliers near the final index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitCodeEscape (q z b : Nat) :=
  ∃ r s,r∣z ∧ s∣z ∧ 1<r ∧ r<s ∧ s<q ∧ r*s<2*q ∧ Nat.Coprime r s ∧
    b<multiplier (q*(z/r)) ∧ b<multiplier (q*(z/s))

theorem OrbitCodePair.escape (h : OrbitCodePair q z t b u v x y) (hz : 0<z) (hq : 0<q)
    (hu : Nat.Prime u) (hv : Nat.Prime v) : OrbitCodeEscape q z b := by
  obtain ⟨hx,hy,hr,hs,hl,h₁,h₂,_,h₃,h₄,_⟩ := h
  refine ⟨z/x,z/y,Nat.div_dvd_of_dvd hx.2.2,Nat.div_dvd_of_dvd hy.2.2,
    hr,hs,hl,h₁,h₂,?_⟩
  rw [Nat.div_div_self hx.2.2 hz.ne',Nat.div_div_self hy.2.2 hz.ne']
  exact ⟨(orbit_code_site hq hu hx.1 h₃).2.2.2,(orbit_code_site hq hv hy.1 h₄).2.2.2⟩

theorem Peak.orbit_code_escape (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2) : OrbitCodeEscape q z b := by
  obtain ⟨_,_,_,_,hu,hv,_,_,he⟩ := h.orbit_code_actual hz hs hf hh hi hp hq hw ht hl hd
  exact he.escape (by omega) (Nat.zero_lt_of_lt h.pair.right.large) hu hv

theorem Peak.orbit_code_escape_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hn : ¬OrbitCodeEscape q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hn (h.orbit_code_escape hz hs hf hh
    hi hp hq hw ht hl hd)

end A211384Rounding
#print axioms A211384Rounding.OrbitCodePair.escape
#print axioms A211384Rounding.Peak.orbit_code_escape
#print axioms A211384Rounding.Peak.orbit_code_escape_descent
