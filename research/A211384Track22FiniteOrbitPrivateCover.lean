import A211384Track22FiniteOrbitForkDescent

/-!
# Forcing an earlier multiplier outside any proper divisor without restricting the quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_force (hq : IsPrime q) (_hz : 0<z) (hx : 0<x) (hy : 0<y)
    (hd : y∣z) (hn : y<2^n)
    (he : ¬cofaceFree q z y∣t*Nat.lcmUpto b^n*cofaceFree q z x) :
    ∃ v, v∣y ∧ ¬v∣x ∧ b<multiplier (q*v) ∧ ¬a (q*v)∣t*a z := by
  have hp := Nat.zero_lt_of_lt hq.large
  have h₀ := Nat.mul_pos hp hy
  let D := cofaceFree q z x*(t*a z)
  by_contra! hv
  have hh : a (q*y)∣Nat.lcmUpto b^n*D := by
    apply origin_chain_pay hq hy hn (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_left_of_dvd (divides hd) _) _)
    intro u hu ht
    by_cases hl : u∣x
    · have h₃ := Nat.dvd_trans (divides (Nat.mul_dvd_mul_left q hl))
        ((residual_spec (v:=a z) (positive (Nat.mul_pos hp hx))).mp (Nat.dvd_refl _))
      exact origin_piece_zero hp hu (Nat.dvd_trans h₃
        (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))) _
    by_cases hm : b<multiplier (q*u)
    · exact origin_piece_zero hp hu (Nat.dvd_mul_left_of_dvd (hv _ ht hl hm) _) _
    exact dvd_trans (Nat.gcd_dvd_right ..)
      (tie_lcm_dvd (mul_pos_of_step (Nat.mul_pos hp hu)) (by omega))
  apply he
  apply (residual_spec (positive h₀)).mpr
  exact dvd_trans hh (dvd_of_eq (by unfold D;ac_rfl))

def orbitPrivate (q z t b y : Nat) :=
  y.divisors.filter fun v=>b<multiplier (q*v) ∧ ¬a (q*v)∣t*a z

theorem Peak.orbit_private_cover (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hl : t*Nat.lcmUpto b^n≤a (z-1)^(i-2))
    (hd : 0<d) (he : z=d*y) (hg : 24*i*d≤q) (hn : y<2^n)
    (hx : x∣y) (hx' : x<y) : ∃ v∈orbitPrivate q z t b y, ¬v∣x := by
  have hy := Nat.pos_of_mul_pos_left (show 0<d*y by omega)
  have hz' := Nat.zero_lt_of_lt h.base
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hv := Nat.pos_of_dvd_of_pos hx hy
  have h₀ : y∣z := ⟨d,he.trans (Nat.mul_comm ..)⟩
  obtain ⟨r,hr⟩ := hx
  have hr' : 1<r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_one,←hr];exact hx'
  have h₁ := h.orbit_source_edge hz hs hf hh hi hp hq hw hd hg hr'
    (show z=d*(r*x) by rw [Nat.mul_comm r,←hr,←he])
  rw [Nat.mul_comm r,←hr] at h₁
  have h₂ : ¬cofaceFree q z y∣t*Nat.lcmUpto b^n*cofaceFree q z x := by
    intro hu
    have h₃ := Nat.le_of_dvd (Nat.mul_pos ht (Nat.pow_pos (Nat.lcmUpto_pos b)))
      ((residual_spec (coface_free_pos hq' hy)).mpr hu)
    omega
  obtain ⟨v,h₃,h₄,h₅,h₆⟩ := orbit_private_force h.pair.right hz' hv hy h₀ hn h₂
  exact ⟨v,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₃,hy.ne'⟩,h₅,h₆⟩,h₄⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_private_force
#print axioms A211384Rounding.Peak.orbit_private_cover
