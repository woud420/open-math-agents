import A211384SuperTripleChartMain

/-!
# Restricting the two scales to prime factors of 210
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

def Small (N r B : ℕ) : Prop :=
  ∃ x y d, x.Prime ∧ y.Prime ∧ (x≠2 ∨ y≠2) ∧ x≤7 ∧ y≤7 ∧ r∣d ∧ r≤d ∧
    x*y*d<N ∧ B*Q x (y*d)<Q x d

def Smooth (x : ℕ) : Prop := 0<x ∧ ∀ p, Nat.Prime p → p∣x → p≤7

theorem smooth_mul (hx : Smooth x) (hy : Smooth y) : Smooth (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h|h
  · exact hx.2 p hp h
  exact hy.2 p hp h

theorem three : Smooth 3 := by
  exact ⟨by decide,fun p _ hd => (Nat.le_of_dvd (by decide) hd).trans (by decide)⟩

theorem lift_right (ht : 0<t) (hb : 0<B) (hx : 0<x) (hy : 0<y) (hd : t≤d) (hdr : r∣d)
    (h : ∀ v z : ℕ, v.Prime → v ∣ y → r∣z → t≤z → v*z≤y*d →
      W t B (x*z)*W t B (v*z) ≤ W t B (x*v*z)*W t B z) :
    W t B (x*d)*W t B (y*d) ≤ W t B (x*y*d)*W t B d := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases he : y=1
    · simp [he]
    obtain ⟨v,hv,u,hu⟩ := Nat.exists_prime_and_dvd he
    have hu₀ := Nat.pos_of_mul_pos_left (by omega : 0<v*u)
    have hu' : u<y := by rw [hu];simpa using Nat.mul_lt_mul_of_pos_right hv.one_lt hu₀
    have hu₁ : u∣y := ⟨v,by rw [hu,mul_comm]⟩
    have h₀ := ih u hu' hu₀ fun w z hw hh h₀ hh₁ hh₂ => h w z hw (hh.trans hu₁) h₀ hh₁
      (hh₂.trans (Nat.mul_le_mul_right d hu'.le))
    have h₁ := h v (u*d) hv ⟨u,hu⟩ (dvd_mul_of_dvd_right hdr _) (hd.trans (Nat.le_mul_of_pos_left _ hu₀))
      (by rw [hu,mul_assoc])
    rw [hu,mul_comm v u]
    exact extend_factor hb hx hu₀ hv.pos (ht.trans_le hd) h₀ h₁

theorem product (he : ¬Small N r B) (hr : t≤r) (ht : 0<t) (hb : 0<B)
    (hx : Smooth x) (hy : Smooth y) (hd : r∣d) (hd₀ : 0<d)
    (ho : ¬2∣x ∨ ¬2∣y) (hl : x*y*d<N) :
    W t B (x*d)*W t B (y*d) ≤ W t B (x*y*d)*W t B d := by
  have hd₁ := hr.trans (Nat.le_of_dvd hd₀ hd)
  apply lift_right ht hb hx.1 hy.1 hd₁ hd
  intro v z hv hv' hzr hz hh
  rw [mul_comm (W t B (x*z)),mul_comm x v]
  apply lift_right ht hb hv.pos hx.1 hz hzr
  intro u w hu hu' hwr hw hh'
  have hh₀ : v≠2 ∨ u≠2 := by
    rcases ho with h|h
    · right; rintro rfl;exact h hu'
    left; rintro rfl;exact h hv'
  apply Chart.row_bound ht hb hv hu hh₀ hw
  apply le_of_not_gt
  intro he'
  refine he ⟨v,u,w,hv,hu,hh₀,hy.2 _ hv hv',hx.2 _ hu hu',hwr,Nat.le_of_dvd (by omega) hwr,?_,he'⟩
  calc
    _ = v*(u*w) := by ring
    _ ≤ v*(x*z) := Nat.mul_le_mul_left _ hh'
    _ = x*(v*z) := by ring
    _ ≤ x*(y*d) := Nat.mul_le_mul_left _ hh
    _ < _ := by rwa [←mul_assoc]


end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.product
