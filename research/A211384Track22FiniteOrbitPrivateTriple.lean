import A211384Track22FiniteOrbitPrivateDouble

/-!
# A missing close pair forces at least three incomparable large multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_private_pair (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y) (hn : y<2^n)
    (ht : 0<t) (hl : t*Nat.lcmUpto b^n*a (z-1)<a (z-1)^(i-2))
    (hm : multiplier (q*y)≤b)
    (hk : (orbitPrivateMax (orbitPrivate q z t b y)).card=2) :
    ∃ r s, OrbitForkPair q z y b r s := by
  have hy' := Nat.zero_lt_of_lt hy
  have hd' : y∣z := ⟨d,he.trans (Nat.mul_comm ..)⟩
  obtain ⟨x,w,hx,hv,ho,ha⟩ := orbit_private_double h.pair.right hy' hd' hn hk
  have h₀ (v : Nat) (hv : v∈orbitPrivate q z t b y) : CornerIndex y v := by
    have h₁ := orbit_private_dvd hv
    refine ⟨Nat.pos_of_dvd_of_pos h₁ hy',lt_of_le_of_ne (Nat.le_of_dvd hy' h₁) ?_,h₁⟩
    rintro rfl
    exact Nat.not_lt_of_ge hm (Finset.mem_filter.mp hv).2.1
  have hx' := h₀ x hx
  have hw' := h₀ w hv
  have ht' := Nat.mul_pos ht (Nat.pow_pos (n:=n) (Nat.lcmUpto_pos b))
  obtain ⟨hr,hs',h₁,h₂,h₃⟩ := h.orbit_fork_order hz hs hf hh hi hp hq hw hd he hg ht' hl hx' hw' ha ho
  refine ⟨y/x,y/w,Nat.div_dvd_of_dvd hx'.2.2,Nat.div_dvd_of_dvd hw'.2.2,hr,hs',h₁,h₂,h₃,?_⟩
  rw [Nat.div_div_self hx'.2.2 hy'.ne',Nat.div_div_self hw'.2.2 hy'.ne']
  exact ⟨(Finset.mem_filter.mp hx).2.1,(Finset.mem_filter.mp hv).2.1⟩

theorem Peak.orbit_private_triple (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q) (hy : 1<y) (hn : y<2^n)
    (ht : 0<t) (hl : t*Nat.lcmUpto b^n*a (z-1)<a (z-1)^(i-2))
    (hm : multiplier (q*y)≤b)
    (h₀ : ∀ r s, ¬OrbitForkPair q z y b r s) :
    3≤(orbitPrivateMax (orbitPrivate q z t b y)).card := by
  have h₁ := positive (show 0<z-1 by omega)
  have h₂ := Nat.mul_pos ht (Nat.pow_pos (n:=n) (Nat.lcmUpto_pos b))
  have h₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h₁) hl
  have h₄ : 2≤ i := by
    by_contra! hu
    rw [show i-2=0 by omega,Nat.pow_zero] at h₃;omega
  have h₅ := h.orbit_private_lcm hz hs hf hh h₄ (by omega) (by omega) (by omega) ht h₃.le
    hd he (le_trans (Nat.mul_le_mul_right d (show 24*i≤300*i by omega)) hg) hn
  have h₆ := orbit_private_width hy (fun _ hv=>Nat.pos_of_dvd_of_pos (orbit_private_dvd hv)
    (Nat.zero_lt_of_lt hy)) h₅ (fun hv=>Nat.not_lt_of_ge hm (Finset.mem_filter.mp hv).2.1)
  by_contra! hl'
  obtain ⟨r,s,hr⟩ := h.orbit_private_pair hz hs hf hh hi hp hq hw hd he hg hy hn ht hl hm (by omega)
  exact h₀ r s hr

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_private_pair
#print axioms A211384Rounding.Peak.orbit_private_triple
