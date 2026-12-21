import A211384Track22FiniteGreedyOriginWideBridgeThird

/-!
# Descent under a common-prime-power bound at two interior deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_bridge_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z)
    (hr : r∈z.primeFactors) (ht : s∈z.primeFactors)
    (hl : r<s) (hm : 3*s≤p) (hc : p≤z/(r*s))
    (hi : 0< i) (hp : 24*(i*i)≤p) (he : OriginTriangleFit p r s)
    (hb : 4*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1)^(2*i+1))
    (hu : ¬OriginAnyCollision p z b) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  exact hu ((h.origin_bridge_third hz hs hf hh hr ht hl hm hc hi hp he hb).foreign
    (Nat.zero_lt_of_lt h.pair.left.large) (by omega))

theorem Peak.origin_bridge_quarter (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hr : r∈z.primeFactors) (ht : s∈z.primeFactors)
    (hl : r<s) (hm : 3*s≤p) (hc : p≤z/(r*s)) (ha : p<4*r)
    (hi : 0< i) (hp : 24*(i*i)≤p) (he : 400≤p)
    (hb : 4*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1)^(2*i+1)) :
    OriginAnyCollision p z b :=
  (h.origin_bridge_third hz hs hf hh hr ht hl hm hc hi hp (origin_triangle_fourth he ha
    (by omega)) hb).foreign (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_bridge_descent
#print axioms A211384Rounding.Peak.origin_bridge_quarter
