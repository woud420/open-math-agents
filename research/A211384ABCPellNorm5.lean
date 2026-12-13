import Mathlib.Tactic

/-!
# A resultant for the second cubic root

For d=1 or 2, put k=d(d+2). The norm of a quadratic modulo
x³−2x²−kx+k cannot vanish, by reduction modulo five.
-/

namespace A211384ABC.Critical

set_option maxHeartbeats 2400000

section
variable {R : Type*} [CommRing R]

def cc (k x : R) := x^3-2*x^2-k*x+k

def quad (a b c x : R) := a*x^2+b*x+c

private def u (k a b c : R) :=
  (c+k*a)*(c+2*b+(4+k)*a)-(k*b+k*a)*(b+2*a)

private def v (k a b c : R) :=
  (k*b+k*a)*a-b*(c+2*b+(4+k)*a)

private def w (k a b c : R) :=
  b*(b+2*a)-(c+k*a)*a

def cubicNorm (k a b c : R) :=
  c*u k a b c-k*a*v k a b c-(k*b+2*k*a)*w k a b c

theorem norm_identity (k a b c x : R) :
    cubicNorm k a b c =
      quad a b c x * (u k a b c+v k a b c*x+w k a b c*x^2) -
      cc k x * ((a*x+b+2*a)*w k a b c+a*v k a b c) := by
  unfold cubicNorm u v w quad cc
  ring

end

private theorem norm_mod :
    ∀ a b c : ZMod 5, cubicNorm 3 a b c = 0 → a=0 ∧ b=0 ∧ c=0 := by
  decide

private theorem norm_reduce {k a b c : ℤ} (hk : k=3 ∨ k=8)
    (he : cubicNorm k a b c=0) : 5∣a ∧ 5∣b ∧ 5∣c := by
  have h : cubicNorm (k:ZMod 5) a b c=0 := by
    unfold cubicNorm u v w at *
    exact_mod_cast congrArg (fun t : ℤ => (t:ZMod 5)) he
  have hk' : (k:ZMod 5)=3 := by rcases hk with rfl|rfl <;> decide
  rw [hk'] at h
  obtain ⟨ha,hb,hc⟩ := norm_mod _ _ _ h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc⟩

theorem norm_nonzero {k a b c : ℤ} (hk : k=3 ∨ k=8)
    (ha : a≠0) : cubicNorm k a b c≠0 := by
  intro h
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩ := norm_reduce hk h
  have hp' : p≠0 := by omega
  have h₀ : cubicNorm k p q r=0 := by
    apply mul_left_cancel₀ (show (125:ℤ)≠0 by decide)
    rw [mul_zero,←h,hp,hq,hr]
    unfold cubicNorm u v w
    ring
  exact norm_nonzero hk hp' h₀
termination_by a.natAbs
decreasing_by omega

theorem norm_dvd {x k a b c d H : ℤ}
    (hf : H ∣ d*cc k x) (hg : H ∣ quad a b c x) :
    H ∣ d*cubicNorm k a b c := by
  rw [norm_identity k a b c x,mul_sub,←mul_assoc d (cc k x)]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg _) _)
    (dvd_mul_of_dvd_left hf _)

private theorem term_le {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x*y|≤X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem diff_le {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x-y|≤X+Y := (abs_sub ..).trans (add_le_add hx hy)

private theorem plus_le {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x+y|≤X+Y := (abs_add_le ..).trans (add_le_add hx hy)

theorem norm_bound {k a b c M : ℤ} (hk : k=3 ∨ k=8)
    (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M) :
    |cubicNorm k a b c| ≤ 4096*M^3 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans ha
  have h₁ : |k|≤8 := by rw [abs_le]; omega
  have h₂ : |(2:ℤ)|≤2 := by norm_num
  have h₃ : |4+k|≤12 := by rw [abs_le]; omega
  have h₄ : |c+k*a| ≤ 9*M := (plus_le hc (term_le h₁ ha)).trans (by omega)
  have h₅ := (plus_le (plus_le hc (term_le h₂ hb)) (term_le h₃ ha)).trans
    (by omega : M+2*M+12*M≤15*M)
  have h₆ := (plus_le (term_le h₁ hb) (term_le h₁ ha)).trans
    (by omega : 8*M+8*M≤16*M)
  have h₇ := (plus_le hb (term_le h₂ ha)).trans (by omega : M+2*M≤3*M)
  have hu : |u k a b c|≤183*M^2 :=
    (diff_le (term_le h₄ h₅) (term_le h₆ h₇)).trans (by apply le_of_eq; ring)
  have hv : |v k a b c|≤31*M^2 :=
    (diff_le (term_le h₆ ha) (term_le hb h₅)).trans (by apply le_of_eq; ring)
  have hw : |w k a b c|≤12*M^2 :=
    (diff_le (term_le hb h₇) (term_le h₄ ha)).trans (by apply le_of_eq; ring)
  have h₈ := plus_le (term_le h₁ hb) (term_le (term_le h₂ h₁) ha)
  exact (diff_le (diff_le (term_le hc hu) (term_le (term_le h₁ ha) hv))
    (term_le h₈ hw)).trans (by nlinarith only [show 0≤M^3 by positivity])

theorem obstruction {x k a b c d H M : ℤ}
    (hk : k=3 ∨ k=8) (ha₀ : a≠0) (hd : 0<d)
    (hf : H-1 ∣ d*cc k x) (hg : H-1 ∣ quad a b c x)
    (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M) :
    H-1 ≤ d*(4096*M^3) := by
  have ht : H-1 ∣ |d*cubicNorm k a b c| := by
    rw [dvd_abs]
    exact norm_dvd hf hg
  have hn := norm_nonzero (b:=b) (c:=c) hk ha₀
  have hl := Int.le_of_dvd (abs_pos.mpr (by positivity)) ht
  rw [abs_mul,abs_of_nonneg hd.le] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (norm_bound hk ha hb hc) hd.le)

end A211384ABC.Critical

#print axioms A211384ABC.Critical.norm_nonzero
#print axioms A211384ABC.Critical.obstruction
