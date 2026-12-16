import A211384UniversalLatticeGap
import A211384DilationPowerGcd

/-!
# Removing the outside prime from every factor of the smaller index

Suppose a light pair x≥y has a(x)=q^j and J(y)>1. The product term is
exactly the lcm of the two terms. In particular for every splitting
y=m*d, Q_m(d*x) divides Q_m(d). Since q does not divide Q_y(x),
Q_m(d*x) must still divide Q_m(d) after removing every power of q.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y d m n q j c i r b : ℕ}

theorem LightPair.power_exact (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) (hq : q.Prime) (ha : a x=q^j) :
    excess y x=1 ∧ y.Coprime x ∧ mult y x * incrementAt y=a y ∧ ¬q∣mult y x := by
  have hx := h.left
  have hy := h.right
  have hx₀ : 0<x := by omega
  have hy₀ : 0<y := by omega
  obtain ⟨h₀,h₁,h₂,_⟩ := h.power_gcd ho hg hq ha
  have h₃ := h.excess_bound
  rw [h₀,one_mul,←h₁,excess_swap] at h₃
  have h₄ : excess y x≤1 := Nat.le_of_mul_le_mul_left (h₃.trans_eq (mul_one _).symm) hg.le
  have h₅ := excess_pos hy₀ hx₀
  have h₆ : excess y x=1 := by omega
  have h₇ := excess_gcd hy₀ hx₀
  have h₈ := Nat.gcd_pos_of_pos_left x hy₀
  have h₉ := excess_product y x
  rw [Nat.gcd_comm,←h₁,mult_eq y x,←mul_assoc,h₆,one_mul,mul_comm (incrementAt y)] at h₉
  have h₁₀ := Nat.eq_of_mul_eq_mul_right (pos _ hx₀) h₉
  refine ⟨h₆,Nat.coprime_iff_gcd_eq_one.mpr (by omega),h₁₀,?_⟩
  have h₁₁ := (h.rectangle_gcd ho hg).2.2.1
  rw [h₀,one_mul] at h₁₁
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hq).mp ((Nat.gcd_dvd_left (a x) (a y)).trans
    (dvd_of_eq ha))
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hq).mp ((Nat.gcd_dvd_left (a x) (a (y-1))).trans
    (dvd_of_eq ha))
  have h₁₂ : u<v := by
    by_contra! hh
    rw [h₁,hu,hv] at h₁₁
    exact h₁₁.not_ge (Nat.pow_le_pow_right hq.pos hh)
  have h₁₃ : q*incrementAt y∣(a x).gcd (a (y-1)) := by
    rw [h₁,hu,hv,←pow_succ']
    exact pow_dvd_pow q h₁₂
  intro hd
  have h₁₄ : q*incrementAt y∣a y :=
    (Nat.mul_dvd_mul_right hd _).trans (dvd_of_eq h₁₀)
  have h₁₅ := Nat.dvd_gcd (h₁₃.trans (Nat.gcd_dvd_left ..)) h₁₄
  rw [←h₁] at h₁₅
  exact (Nat.le_of_dvd (by omega : 0 < incrementAt y) h₁₅).not_gt
    (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (by omega : 0 < incrementAt y))

theorem LightPair.power_factor (h : LightPair x y) (ho : y≤x)
    (hg : 1 < incrementAt y) (hq : q.Prime) (ha : a x=q^j)
    (hy : y=m*d) (hb : mult m d=q^i*c) :
    mult m (d*x) ∣ c ∧ m≤c ∧
    (200 ≤ d*x → r*10^b ≤ m → r*81^b ≤ c) := by
  have hx := h.left
  have hy' := h.right
  have hx₀ : 0<x := by omega
  have hy₀ : 0<y := by omega
  have hd₀ := Nat.pos_of_mul_pos_left (hy ▸ hy₀ : 0 < m*d)
  obtain ⟨h₀,_,_,h₁⟩ := h.power_exact ho hg hq ha
  have h₂ := excess_factor hy₀ hx₀ hy
  rw [h₀,one_mul,hb] at h₂
  have h₃ : mult m (d*x)*mult d x=mult y x := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx₀)
    rw [mul_assoc,←mult_eq,←mult_eq,←mult_eq,hy,mul_assoc]
  have h₄ : ¬q∣mult m (d*x) := fun hh =>
    h₁ ((dvd_mul_of_dvd_left hh _).trans (dvd_of_eq h₃))
  have h₅ := ((hq.coprime_iff_not_dvd.mpr h₄).symm.pow_right i).dvd_of_dvd_mul_left h₂
  have hm₀ := Nat.pos_of_mul_pos_right (hy ▸ hy₀ : 0 < m*d)
  have hc : 0<c := Nat.pos_of_mul_pos_left (hb ▸ hm₀.trans_le (mult_lower hd₀ m) : 0<q^i*c)
  have h₆ := Nat.le_of_dvd hc h₅
  exact ⟨h₅,(mult_lower (Nat.mul_pos hd₀ hx₀) m).trans h₆,
    fun hl hr => (decade_mult hl hr).trans h₆⟩

theorem power_factor_descent (hy : 26≤y) (hc : ¬y.Prime) (ho : y≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hq : q.Prime) (ha : a x=q^j) (ht : y=m*d) (hb : mult m d=q^i*c)
    (he : c < m ∨ (200 ≤ d*x ∧ r*10^b ≤ m ∧ c<r*81^b)) :
    Bad y ∧ Earlier n := by
  have h₀ := incrementAt_pos (show 0<x by omega)
  have h₁ : incrementAt y≤1 := by
    by_contra! hh
    have h₂ : LightPair x y :=
      ⟨by omega,by omega,hh.trans_le (Nat.le_mul_of_pos_left _ h₀),
        (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    obtain ⟨_,h₃,h₄⟩ := h₂.power_factor (r:=r) (b:=b) ho hh hq ha ht hb
    rcases he with h|⟨hl,hr,h⟩
    · exact h.not_ge h₃
    exact h.not_ge (h₄ hl hr)
  have h₂ := increasing (show y-1<y by omega)
  have h₃ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₄
  exact ⟨h₃,y,h₄.trans_le hxy,h₃⟩

end A211384Global
#print axioms A211384Global.LightPair.power_exact
#print axioms A211384Global.LightPair.power_factor
#print axioms A211384Global.power_factor_descent
