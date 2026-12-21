import A211384Track22FiniteOrbitCodeCredit

/-!
# The final reset excludes the top from the multiplier choices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_top (_hq : 0<q) (hz : 0<z) :
    cofaceFree q z z=Q q z := by
  rw [cofaceFree,←quot,residual,Nat.gcd_eq_right (Nat.dvd_mul_left ..), Nat.mul_div_cancel _ (positive hz)]

theorem orbit_code_proper (_hq : 0<q) (hz : 1<z) (hu : Nat.Prime u)
    (he : a (q*z)=modulus (q*z)) (hd : x∣z)
    (hx : x=1 ∨ x∈orbitCodeSites q z b u) : CornerIndex z x := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp := Nat.pos_of_dvd_of_pos hd hz'
  refine ⟨hp,lt_of_le_of_ne (Nat.le_of_dvd hz' hd) ?_,hd⟩
  rintro rfl
  have hs := (Finset.mem_filter.mp (hx.resolve_left (by omega))).2.1
  rw [multiplier,he,Nat.div_self (modulus_pos _)] at hs
  exact hu.ne_one (Nat.eq_one_of_dvd_one (Nat.dvd_trans
    (dvd_pow_self _ (Nat.succ_ne_zero _)) hs))

theorem orbit_code_site (hq : 0<q) (hu : Nat.Prime u) (hx : 0<x)
    (he : x∈orbitCodeSites q z b u) :
    b<u^((Nat.lcmUpto b).factorization u+1) ∧
    u^((Nat.lcmUpto b).factorization u+1)∣multiplier (q*x) ∧
    u^((Nat.lcmUpto b).factorization u+1)∣cofaceFree q z x ∧ b<multiplier (q*x) := by
  obtain ⟨_,hh⟩ := Finset.mem_filter.mp he
  have ht : b<u^((Nat.lcmUpto b).factorization u+1) := by
    by_contra! hv
    have ha := tie_lcm_dvd (Nat.pow_pos hu.pos) hv
    rw [hu.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos b).ne'] at ha
    omega
  exact ⟨ht,hh.1,hh.2,lt_of_lt_of_le ht
    (Nat.le_of_dvd (mul_pos_of_step (Nat.mul_pos hq hx)) hh.1)⟩

theorem Peak.orbit_code_single (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hx : CornerIndex z x) (ht : 0<t) (hl : t≤a (z-1)^(i-2)) :
    ¬Q q z∣t*cofaceFree q z x := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have h₀ : 24*i*1≤q := by
    have := Nat.le_mul_of_pos_left i (show 0< i by omega)
    omega
  obtain ⟨r,hr⟩ := hx.2.2
  have hr' : 1<r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_one,←hr]
    exact hx.2.1
  have h₁ := h.orbit_source_edge hz hs hf hh hi hp hq hw (by decide : 0<1) h₀ hr'
    (show z=1*(r*x) by rw [Nat.one_mul,Nat.mul_comm r,←hr])
  rw [Nat.mul_comm r,←hr,orbit_code_top hq' (by omega)] at h₁
  intro hd
  exact Nat.not_lt_of_ge (le_trans (Nat.le_of_dvd ht
    ((residual_spec (q_pos hq' (by omega : 0<z))).mpr hd)) hl) h₁

end A211384Rounding
#print axioms A211384Rounding.orbit_code_top
#print axioms A211384Rounding.orbit_code_proper
#print axioms A211384Rounding.orbit_code_site
#print axioms A211384Rounding.Peak.orbit_code_single
