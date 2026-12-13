import A211384ABCPellDivSixth
import A211384ABCPellDivLinear
import A211384ABCPellDivForm

/-!
# Detecting the obstruction on the conic

The gcd of the two cubic values is controlled by a linear form.
A nonzero resultant bounds this gcd. If the resultant vanishes,
or if the first cubic has a double root, use a linear factor instead.
-/

namespace A211384ABC.DivGap
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective CubicSplit

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 120000000

variable {H M T R Z : ℕ} {u v a b c f g i j m n w J p q r : ℤ}

private theorem scaled (hco : IsCoprime u v) (hf : w∣cubic a 0 b c u v)
    (hl : w∣J*(m*u+n*v)) : w∣J*cubic a 0 b c (-n) m := by
  let K := J*cubic a 0 b c (-n) m
  have hv : w∣K*v^3 := by
    have he : K*v^3 = J*m^3*cubic a 0 b c u v -
        J*(m*u+n*v)*(a*(m^2*u^2-m*n*u*v+n^2*v^2)+b*m^2*v^2) := by
      unfold K cubic;ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_left hl _)
  have hu : w∣K*u^3 := by
    have he : K*u^3 = -J*n^3*cubic a 0 b c u v -
        J*(m*u+n*v)*(-c*(m^2*u^2-m*n*u*v+n^2*v^2)+b*n*u*(m*u-n*v)) := by
      unfold K cubic;ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_left hl _)
  obtain ⟨x,y,hxy⟩ := (show IsCoprime (u^3) (v^3) from hco.pow)
  change w∣K
  rw [←mul_one K,←hxy,mul_add,mul_left_comm _ x,mul_left_comm _ y]
  exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

private theorem common {G : ℤ}
    (hco : IsCoprime u v) (hM : 100≤M) (ha : a.natAbs≤M)
    (hb : b.natAbs≤M) (hc : c.natAbs≤M) (hm : m.natAbs≤M)
    (hn : n.natAbs≤M) (hj : J.natAbs≤M) (hj' : J≠0)
    (hnr : cubic a 0 b c (-n) m≠0)
    (hd : ∀ w, w∣cubic a 0 b c u v → w∣G → w∣J*(m*u+n*v)) :
    Nat.gcd (cubic a 0 b c u v).natAbs G.natAbs ≤ M^80 := by
  let W := Nat.gcd (cubic a 0 b c u v).natAbs G.natAbs
  have hf : (W:ℤ) ∣ cubic a 0 b c u v :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..))
  have hg : (W:ℤ) ∣ G :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..))
  have h₀ := Int.natAbs_dvd_natAbs.mpr (scaled hco hf (hd _ hf hg))
  have h₁ := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hj' hnr)) h₀
  rw [Int.natAbs_natCast,Int.natAbs_mul] at h₁
  have h₂ : (cubic a 0 b c (-n) m).natAbs ≤ M^5 := by
    simp only [cubic,zero_mul,add_zero]
    apply (Int.natAbs_add_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow]
    calc
      _ ≤ M*M^3+M*M*M^2+M*M^3 := by gcongr
      _ = 3*M^4 := by ring
      _ ≤ _ := by rw [pow_succ' M 4];gcongr;omega
  apply h₁.trans
  apply (Nat.mul_le_mul hj h₂).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem detect
    (hm : 100≤M) (hm' : M^100000≤H)
    (ht : 0<T) (ht' : T^2≤M*H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hco : IsCoprime u v)
    (hu : u.natAbs≤T) (hv : v.natAbs≤T) (huv : H≤M*(u.natAbs^2+v.natAbs^2))
    (hp : p≠0) (hp' : p.natAbs≤M) (hq : q.natAbs≤M) (hr : r.natAbs≤M)
    (hQ : 0<(p*u^2+q*u*v+r*v^2).natAbs) (hQ' : (p*u^2+q*u*v+r*v^2).natAbs ≤ M)
    (ha' : a≠0) (ha : a.natAbs≤M) (hb : b.natAbs≤M) (hc : c.natAbs≤M)
    (hb₂ : (2*b).natAbs≤M) (hc₃ : (3*c).natAbs≤M) (hbc : c=0 → b≠0)
    (hf : f.natAbs≤M) (hg : g.natAbs≤M) (hi : i.natAbs≤M) (hj : j.natAbs≤M)
    (hm₁ : m.natAbs≤M) (hn₁ : n.natAbs≤M) (hn₂ : n≠0)
    (hj₁ : J.natAbs≤M) (hj₂ : J≠0)
    (hF : 0<(cubic a 0 b c u v).natAbs)
    (hG : 0<(cubic f g i j u v).natAbs)
    (hsize : H^3≤M*(cubic a 0 b c u v).natAbs^2)
    (hprod : (cubic a 0 b c u v).natAbs*(cubic f g i j u v).natAbs=R*Z^6) (hr' : R≤M)
    (hd : ∀ w, w∣cubic a 0 b c u v → w∣cubic f g i j u v → w∣J*(m*u+n*v))
    (hdisc : q^2-4*p*r=0 → 4*b^3+27*a*c^2 ≠ 0 ∧ cubic a 0 b c (-n) m ≠ 0) :
    False := by
  have hlin : ∀ x y : ℤ, x.natAbs≤M → y.natAbs≤M → x≠0 → y≠0 →
      cubic a 0 b c (-y) x=0 → q^2-4*p*r≠0 → False := by
    intro x y hx hy hx' hy' hxy hΔ
    exact linear_factor hm hm' hco ha hb hc ha' hf hg hi hj hx hy hx' hy' rfl rfl hF hG
      hprod hr' hxy (pell_linear hm hm' hη hp hp' hq hr hx hy huv hQ hQ' (.inl hx') hΔ)
  by_cases hΔ : 4*b^3+27*a*c^2 = 0
  · have hc₀ : c≠0 := by
      intro h
      have hb₀ := hbc h
      rw [h] at hΔ
      simp [hb₀] at hΔ
    have hb₀ : b≠0 := by
      intro h
      rw [h] at hΔ
      simp [hc₀,ha'] at hΔ
    refine hlin _ _ hb₂ hc₃ (by simp [hb₀]) (by simp [hc₀]) ?_ (fun h => (hdisc h).1 hΔ)
    unfold cubic
    linear_combination -c*hΔ
  by_cases hroot : cubic a 0 b c (-n) m=0
  · have hm₂ : m≠0 := by
      intro h
      simp [h,cubic,ha',hn₂] at hroot
    exact hlin _ _ hm₁ hn₁ hm₂ hn₂ hroot (fun h => (hdisc h).2 hroot)
  exact small_common hm hm' ht ht' hη ha' hΔ hco ha hb hc hu hv
    (by simp [cubic]) hsize hF hG hprod hr'
    (common hco hm ha hb hc hm₁ hn₁ hj₁ hj₂ hroot hd)

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.detect
