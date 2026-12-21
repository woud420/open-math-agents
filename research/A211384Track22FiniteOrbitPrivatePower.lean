import A211384Track22FiniteOrbitPrivateMany

/-!
# Forcing a large greedy multiplier at every eligible prime power without sparsity
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_private_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    {S : Finset Nat}
    (ha : ∀ d∈S,d∣z ∧ 24*i*d≤q ∧ 1<z/d ∧ z/d<2^n)
    (hg : ∀ d∈S,∀ j∈S,d≠j → q<Nat.lcm d j)
    (hl : a (z-1)^(S.card-1)*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hb : 0<b) (hm : ¬OrbitPrivateMany q z b S) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hm (h.orbit_private_many hz hs hf hh
    hi hp hq hw ha hg hl hb)

theorem Peak.orbit_private_power (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hl : t*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hd : 0<d) (he : z=d*y) (hg : 24*i*d≤q) (hn : y<2^n)
    (hy : 1<y) (hr : Nat.Prime r) (hj : y=r^j) :
    b<multiplier (q*y) ∧ ¬a (q*y)∣t*a z := by
  have hj' : j≠0 := by rintro rfl;rw [Nat.pow_zero] at hj;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
  have h₁ : r^k∣y := by rw [hj];exact Nat.pow_dvd_pow _ (by omega)
  have h₂ : r^k<y := by rw [hj,Nat.pow_succ'];exact lt_index hr.one_lt (Nat.pow_pos hr.pos)
  obtain ⟨v,hv,hv'⟩ := h.orbit_private_cover hz hs hf hh hi hp hq hw ht hl hd he hg hn h₁ h₂
  have hx := orbit_private_dvd hv
  rw [hj] at hx
  obtain ⟨l,hl',rfl⟩ := (Nat.dvd_prime_pow hr).mp hx
  have he' : l=k+1 := by
    by_contra! hu
    exact hv' (Nat.pow_dvd_pow _ (by omega))
  rw [he',←hj] at hv
  exact (Finset.mem_filter.mp hv).2

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_descent
#print axioms A211384Rounding.Peak.orbit_private_power
