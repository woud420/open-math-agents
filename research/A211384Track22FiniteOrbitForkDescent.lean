import A211384Track22FiniteOrbitForkTotal

/-!
# Descent from a local failure or from too few large multipliers globally
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_fork_descent (h : Peak p q z) (hz : 27≤z)
    (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hc : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    {S : Finset Nat} (ha : OrbitForkRange q z i S)
    (hg : ∀ d∈S,∀ j∈S,d<j → (q*z/(z-1))*(j-d)<d*j)
    (hm : (orbitForkPool q z b).card<
      S.card+(S.filter fun d=>multiplier (q*(z/d))≤b).card) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  apply Nat.not_le_of_gt hm
  exact h.orbit_fork_total hz hs hf hh hi hp hq hw ht hl hc ha
    (fun d hd j hj hv=>orbit_fork_distance h.base (ha d hd).1 (ha j hj).1 hv (hg d hd j hj hv))

theorem Peak.orbit_fork_local (h : Peak p q z) (hz : 27≤z)
    (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hc : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y)
    (hm : multiplier (q*y)≤b) (ho : ∀ r s, ¬OrbitForkPair q z y b r s) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨r,s,hr⟩ := h.orbit_fork_force hz hs hf hh hi hp hq hw ht hl hc hd he hg hy hm
  exact ho r s hr

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_fork_descent
#print axioms A211384Rounding.Peak.orbit_fork_local
