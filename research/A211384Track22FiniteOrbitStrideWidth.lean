import A211384Track22FiniteOrbitStridePrivate

/-!
# Incomparable multipliers with a linear allowance for the size of the family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_stride_width (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤z-1) (hq : 4*(p-1)*i≤q)
    (hl : ∀ r∈l, 1<r ∧ r∣z ∧ 2*r<p)
    (hd : ∀ r∈l,∀ s∈l,r≠s → p<Nat.lcm r s)
    (hn : z≤2^n) (he : (Nat.lcmUpto b)^n*a (z-1)^(l.card-1)≤a (z-1)^i)
    (ht : t<l.card) : OriginWide p z b t := by
  have h₁ := Nat.le_mul_of_pos_right (4*(p-1)) (by omega : 0< i)
  have hL : ReflectFamily q p z 1 l := by
    refine ⟨?_,hd⟩
    intro r hr
    obtain ⟨hr,hd,hl⟩ := hl r hr
    exact ⟨hr,hd,.inl (by omega),by rw [Nat.one_mul];omega⟩
  have hv := fun r (hr : r∈l)=>h.orbit_stride_private hz hs hf hh hi hp hw hq
    hL hr (hl r hr).2.2 hn (Nat.lcmUpto_pos b) he
  choose! g hg using hv
  exact reflect_private_wide hL (by omega) (Nat.zero_lt_of_lt h.pair.left.large) hg ht

theorem Peak.orbit_stride_width_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 6*i≤p+2) (hw : 6*i≤z-1) (hq : 4*(p-1)*i≤q)
    (hl : ∀ r∈l, 1<r ∧ r∣z ∧ 2*r<p)
    (hd : ∀ r∈l,∀ s∈l,r≠s → p<Nat.lcm r s)
    (hn : z≤2^n) (he : (Nat.lcmUpto b)^n*a (z-1)^(l.card-1)≤a (z-1)^i)
    (ht : t<l.card) (hu : ¬OriginWide p z b t) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hu
    (h.orbit_stride_width hz hs hf hh hi hp hw hq hl hd hn he ht)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_width
#print axioms A211384Rounding.Peak.orbit_stride_width_descent
