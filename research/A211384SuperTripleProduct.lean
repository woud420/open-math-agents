import A211384SuperTripleWeight

/-!
# Lifting prime comparisons to products
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

theorem extend_factor (hb : 0<B) (_hx : 0<x) (hy : 0<y) (_hz : 0<z) (hd : 0<d)
    (h₀ : W t B (x*d)*W t B (y*d) ≤ W t B (x*y*d)*W t B d)
    (h₁ : W t B (x*(y*d))*W t B (z*(y*d)) ≤ W t B (x*z*(y*d))*W t B (y*d)) :
    W t B (x*d)*W t B (y*z*d) ≤ W t B (x*(y*z)*d)*W t B d := by
  apply Nat.le_of_mul_le_mul_right _ (wpos (t:=t) hb (Nat.mul_pos hy hd))
  rw [mul_assoc x y] at h₀
  rw [show y*z*d = z*(y*d) by ring,show x*(y*z)*d=x*z*(y*d) by ring]
  calc
    _ = W t B (x*d)*W t B (y*d)*W t B (z*(y*d)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₀
    _ = W t B (x*(y*d))*W t B (z*(y*d))*W t B d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₁
    _ = _ := by ring

theorem lift_y (ht : 0<t) (hb : 0<B) (hx : 0<x) (hy : 0<y) (hd : t≤d)
    (h : ∀ v z : ℕ, v.Prime → v ∣ y → t≤z → v*z≤y*d →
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
    have h₀ := ih u hu' hu₀ fun w z hw hh hh₁ hh₂ => h w z hw (hh.trans hu₁) hh₁
      (hh₂.trans (Nat.mul_le_mul_right d hu'.le))
    have h₁ := h v (u*d) hv ⟨u,hu⟩ (hd.trans (Nat.le_mul_of_pos_left _ hu₀))
      (by rw [hu,mul_assoc])
    rw [hu,mul_comm v u]
    exact extend_factor hb hx hu₀ hv.pos (ht.trans_le hd) h₀ h₁

theorem sup_product (he : ¬Large N t B) (ht : 0<t) (hb : 0<B)
    (hx : 0<x) (hy : 0<y) (hd : t≤d)
    (ho : ¬2∣x ∨ ¬2∣y) (hl : x*y*d<N) :
    W t B (x*d)*W t B (y*d) ≤ W t B (x*y*d)*W t B d := by
  apply lift_y ht hb hx hy hd
  intro v z hv hv' hz hh
  rw [mul_comm (W t B (x*z)),mul_comm x v]
  apply lift_y ht hb hv.pos hx hz
  intro u w hu hu' hw hh'
  refine atom he ht hb hv hu ?_ hw ?_
  · rcases ho with h|h
    · right; rintro rfl;exact h hu'
    left; rintro rfl;exact h hv'
  calc
    _ = v*(u*w) := by ring
    _ ≤ v*(x*z) := Nat.mul_le_mul_left _ hh'
    _ = x*(v*z) := by ring
    _ ≤ x*(y*d) := Nat.mul_le_mul_left _ hh
    _ < _ := by rwa [←mul_assoc]

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.sup_product
