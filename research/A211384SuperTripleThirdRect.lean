import A211384SuperTripleThirdGcd

/-!
# Two rectangles and one earlier binary comparison

The second rectangle provides a uniform growth factor between
the end of the first y-band and three times the start of the second.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
namespace Third
variable {i j K L k E u v h m n : ℕ}

structure Band (i q x : ℕ) : Prop where
  prime : x.Prime
  gt : 3<x
  lower : i*q ≤ 100*x
  upper : 100*x ≤ (i+1)*q

structure Rectangle (i j k q r B : ℕ) : Prop where
  pos : 0<k
  lower : ∀ x y, Band i q x → Band j r y → q*r≤base k x y
  upper : ∀ x y, Band i q x → Band j r y → level k x y<4*(q*r)
  gain : ∀ x y, Band i q x → Band j r y → B*greedy k x y < reduced k x y

def EitherRect (q r B : ℕ) :=
  Rectangle 90 142 1 q r B ∨ Rectangle 67 96 2 q r B

theorem limits (hq : 0<q) (hr : 0<r)
    (hl : 10000≤k*i*j) (hu : 3*k*(i+1)*(j+1)<40000)
    (hx : Band i q x) (hy : Band j r y) :
    q*r≤base k x y ∧ level k x y<4*(q*r) := by
  have h₁ := Nat.mul_le_mul_left k (Nat.mul_le_mul hx.lower hy.lower)
  have h₂ := Nat.mul_le_mul_left (3*k) (Nat.mul_le_mul hx.upper hy.upper)
  have h₃ := Nat.mul_le_mul_right (q*r) hl
  have h₄ := Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hq hr)
  unfold level base
  constructor
  · nlinarith only [h₁,h₃]
  nlinarith only [h₂,h₄]

theorem failed (hq : 0<q) (hr : 0<r) (hk : 0<k)
    (hl : 10000≤k*i*j) (hu : 3*k*(i+1)*(j+1)<40000)
    (he : ¬Rectangle i j k q r B) :
    ∃ x y, Band i q x ∧ Band j r y ∧ Q 3 x*Q 3 y*a (q*r) < B*a (4*(q*r)) := by
  have hh : ¬∀ x y, Band i q x → Band j r y → B*greedy k x y < reduced k x y :=
    fun h => he ⟨hk,fun _ _ hx hy => (limits hq hr hl hu hx hy).1,
      fun _ _ hx hy => (limits hq hr hl hu hx hy).2,h⟩
  push Not at hh
  obtain ⟨x,y,hx,hy,h⟩ := hh
  obtain ⟨h₁,h₂⟩ := limits hq hr hl hu hx hy
  exact ⟨x,y,hx,hy,product_bound hk hx.prime.pos hy.prime.pos h₁ h₂ h⟩

theorem compare_q (hx : Band i q x) (hi : 67 ≤ i) (hi' : i≤99) :
    Q 2 q ≤ Q 3 x := by
  have hl := (Nat.mul_le_mul_right q hi).trans hx.lower
  have hu := hx.upper.trans (Nat.mul_le_mul_right q (Nat.succ_le_succ hi'))
  apply Nat.le_of_mul_le_mul_right _ (apos hx.prime.pos)
  rw [mul_Q]
  have h := Nat.mul_le_mul_left (Q 2 q) (increasing.monotone (show x≤q by omega))
  rw [mul_Q] at h
  exact h.trans (increasing.monotone (by omega))

def Wide (E r : ℕ) : Prop :=
  ∀ d, 2*r ≤ d → 100*d ≤ 213*r → E*Q 2 d < Q 2 r

theorem compare_r (hr : 0<r) (hy : Band 142 r y) (hv : Band 96 r v)
    (hg : C*a y<a (3*v)) (hh : ¬Wide E r) :
    C*Q 2 r^2 < E*(Q 3 y*Q 3 v) := by
  have hv₀ := hv.upper
  have hy₀ := hy.lower
  unfold Wide at hh
  push Not at hh
  obtain ⟨d,hd,hd',hh⟩ := hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a y*a v)
  have h₂ : Q 2 r^2*a r ≤ E*a (3*y) := by
    rw [sq,mul_assoc,mul_Q]
    have ht := Nat.mul_le_mul hh (increasing.monotone hd)
    rw [mul_assoc,mul_Q] at ht
    exact ht.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega)))
  calc
    _ = C*a y*(Q 2 r^2*a v) := by ring
    _ ≤ C*a y*(E*a (3*y)) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (increasing.monotone (by omega : v≤r))).trans
        h₂)
    _ < a (3*v)*(E*a (3*y)) := Nat.mul_lt_mul_of_pos_right hg (by
      have he : 0<E := Nat.pos_of_mul_pos_right ((qpos (by decide) hr).trans_le hh)
      exact Nat.mul_pos he (apos (by have := hy.gt;omega)))
    _ = _ := by rw [←mul_Q 3 v,←mul_Q 3 y];ring

theorem combine (hq : 0<q) (hr : 0<r) (hx : Band 90 q x) (hy : Band 142 r y)
    (hu : Band 67 q u) (hv : Band 96 r v) (hg : C*a y<a (3*v))
    (hh : ¬Wide E r)
    (h₁ : Q 3 x*Q 3 y*a (q*r) < B*a (4*(q*r)))
    (h₂ : Q 3 u*Q 3 v*a (q*r) < B*a (4*(q*r))) :
    C*(Q 2 q*Q 2 r)^2 < E*B^2*Q 4 (q*r)^2 := by
  have h₃ := compare_r hr hy hv hg hh
  have h₄ := Nat.mul_le_mul (compare_q hx (by decide) (by decide))
    (compare_q hu (by decide) (by decide))
  have h₅ := Nat.mul_le_mul h₁.le h₂.le
  have hp := qpos (show 0<2 by decide) hq
  apply Nat.lt_of_mul_lt_mul_right (a:=a (q*r)^2)
  calc
    _ = (C*Q 2 r^2)*(Q 2 q*Q 2 q)*a (q*r)^2 := by ring
    _ < E*(Q 3 y*Q 3 v)*(Q 2 q*Q 2 q)*a (q*r)^2 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h₃ (Nat.mul_pos hp hp))
        (pow_pos (apos (Nat.mul_pos hq hr)) _)
    _ ≤ E*(Q 3 y*Q 3 v)*(Q 3 x*Q 3 u)*a (q*r)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₄)
    _ = E*(Q 3 x*Q 3 y*a (q*r)*(Q 3 u*Q 3 v*a (q*r))) := by ring
    _ ≤ E*(B*a (4*(q*r))*(B*a (4*(q*r)))) := Nat.mul_le_mul_left _ h₅
    _ = _ := by rw [←mul_Q 4 (q*r)];ring

theorem alternative (C : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ q E B, 0<q →
      ¬Wide E r → E*B^2*Q 4 (q*r)^2 ≤ C*(Q 2 q*Q 2 r)^2 →
      EitherRect q r B := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two C 201 100 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (m+1)] with r hr q E B hq hh ha
  have hr₀ : 0<r := by omega
  by_contra h
  obtain ⟨x,y,hx,hy,h₁⟩ := failed hq hr₀ (by decide : 0<1)
    (by decide) (by decide) (fun h₀ => h (.inl h₀))
  obtain ⟨u,v,hu,hv,h₂⟩ := failed hq hr₀ (by decide : 0<2)
    (by decide) (by decide) (fun h₀ => h (.inr h₀))
  have hg : C*a y<a (3*v) := by
    have := hy.upper
    have := hy.lower
    have := hv.lower
    apply hm _ (by omega) _ (by omega)
  exact ha.not_gt (combine hq hr₀ hx hy hu hv hg hh h₁ h₂)

end Third
end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.alternative
