import A211384ScaleRapid

/-!
# The first violation gives a record for the normalized products

At j≥2 normalize a(j) by the last increment J(j).
An exceptional pair x,y has J(x)J(y)>1 and J(x)J(y)a(xy)≤a(x)a(y).
The first exceptional pair beats the normalized product for any two
indices u,v with uv<xy and J(u)J(v)>1. The comparisons include all
products obtained by replacing one index, or moving one up and one down.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 300000

variable {x y n t u v i z : ℕ}

def incrementAt (x : ℕ) := a x-a (x-1)

theorem incrementAt_pos (hx : 0<x) : 0< incrementAt x :=
  Nat.sub_pos_of_lt (increasing (by omega))

structure LightPair (x y : ℕ) : Prop where
  left : 2≤x
  right : 2≤y
  jump : 1< incrementAt x*incrementAt y
  small : incrementAt x*incrementAt y*a (x*y)≤a x*a y

structure FirstLightPair (x y : ℕ) : Prop extends LightPair x y where
  first : ∀ {u v : ℕ}, u*v<x*y → ¬LightPair u v

theorem LightPair.symm (h : LightPair x y) : LightPair y x := by
  refine ⟨h.right,h.left,by rw [mul_comm];exact h.jump,?_⟩
  rw [mul_comm (incrementAt y),mul_comm y,mul_comm (a y)]
  exact h.small

theorem FirstLightPair.symm (h : FirstLightPair x y) : FirstLightPair y x :=
  ⟨h.toLightPair.symm,fun h' => h.first (h'.trans_eq (mul_comm y x))⟩

theorem LightPair.reduce (h : LightPair x y) :
    ∃ u v, v≤u ∧ u*v≤x*y ∧ FirstLightPair u v := by
  classical
  have h₀ : ∃ n, ∃ u v, n=u*v ∧ LightPair u v :=
    ⟨x*y,x,y,rfl,h⟩
  obtain ⟨u,v,h₁,h₂⟩ := Nat.find_spec h₀
  have h₃ := Nat.find_min' h₀ ⟨x,y,rfl,h⟩
  have h₄ : FirstLightPair u v := by
    refine ⟨h₂,fun {s t} hst ht => Nat.find_min h₀ (hst.trans_eq h₁.symm) ?_⟩
    exact ⟨s,t,rfl,ht⟩
  rw [h₁] at h₃
  rcases le_total v u with h|h
  · exact ⟨u,v,h,h₃,h₄⟩
  exact ⟨v,u,h,(mul_comm v u).le.trans h₃,h₄.symm⟩

theorem LightPair.of_le (ht : 0<t) (hl : t<x) (hz : 0<z) (hz' : z<y)
    (hxy : x*y≤n) (hg : 1< incrementAt x*incrementAt y)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) : LightPair x y := by
  have h₀ := increasing.monotone (show t≤x-1 by omega)
  have h₁ := increasing.monotone (show z≤y-1 by omega)
  refine ⟨by omega,by omega,hg,?_⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul
    (show incrementAt x≤a x-a t by unfold incrementAt;omega)
    (show incrementAt y≤a y-a z by unfold incrementAt;omega))
    (increasing.monotone hxy)).trans hs

theorem FirstLightPair.rectangle (h : FirstLightPair x y)
    (hu : 2≤u) (hv : 2≤v) (hl : u*v<x*y)
    (hg : 1< incrementAt u*incrementAt v) :
    incrementAt x*incrementAt y*(a u*a v)< incrementAt u*incrementAt v*(a x*a y) := by
  have h₀ : a u*a v< incrementAt u*incrementAt v*a (u*v) :=
    lt_of_not_ge (fun hs => h.first hl ⟨hu,hv,hg,hs⟩)
  have h₁ := h.jump
  calc
    _ < incrementAt x*incrementAt y*(incrementAt u*incrementAt v*a (u*v)) :=
      Nat.mul_lt_mul_of_pos_left h₀ (by omega)
    _ ≤ incrementAt x*incrementAt y*(incrementAt u*incrementAt v*a (x*y)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (increasing.monotone hl.le))
    _ = incrementAt u*incrementAt v*(incrementAt x*incrementAt y*a (x*y)) :=
      mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h.small

theorem FirstLightPair.record (h : FirstLightPair x y)
    (hi : 2 ≤ i) (hl : i<y) (hg : 1< incrementAt x*incrementAt i) :
    incrementAt y*a i< incrementAt i*a y := by
  have h₀ := h.rectangle h.left hi
    (Nat.mul_lt_mul_of_pos_left hl (by have := h.left;omega)) hg
  apply Nat.lt_of_mul_lt_mul_left (a:=incrementAt x*a x)
  convert h₀ using 1 <;> ring

theorem FirstLightPair.spacing (h : FirstLightPair x y)
    (hi : 2 ≤ i) (hl : i<y) (hg : 1< incrementAt x*incrementAt i)
    (he : incrementAt i≤ incrementAt y) :
    a i+(y-i)*(incrementAt x*incrementAt y)<a y := by
  have hx : 0<x := by have := h.left;omega
  have h₀ := Nat.mul_lt_mul_of_pos_left hl hx
  have h₁ : a x*a i< incrementAt x*incrementAt i*a (x*i) :=
    lt_of_not_ge (fun hs => h.first h₀ ⟨h.left,hi,hg,hs⟩)
  have h₂ := h.small
  rw [mul_comm x i,mult_eq i x,mul_comm _ (a i),←mul_assoc] at h₁
  rw [mul_comm x y,mult_eq y x,mul_comm _ (a y),←mul_assoc] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₁
  have h₄ := Nat.le_of_mul_le_mul_right h₂ (pos _ hx)
  have h₅ : mult i x+(y-i)≤mult y x := by
    have h₈ : ∀ k, mult i x+k≤mult (i+k) x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h₉ : mult (i+k) x<mult (i+k+1) x :=
          mult_increasing hx (Nat.lt_succ_self _)
        rw [←Nat.add_assoc,←Nat.add_assoc]
        omega
    simpa [Nat.add_sub_of_le hl.le] using h₈ (y-i)
  have h₆ := (Nat.mul_le_mul_left _ h₅).trans h₄
  rw [mul_add,mul_comm _ (y-i)] at h₆
  have h₇ := h₃.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
  omega

theorem FirstLightPair.preceding_jump (h : FirstLightPair x y) (hy : 3≤y)
    (hg : 1< incrementAt x*incrementAt (y-1)) :
    incrementAt y< incrementAt (y-1) := by
  by_contra! he
  have h₀ := h.spacing (by omega) (by omega) hg he
  rw [show y-(y-1)=1 by omega,one_mul] at h₀
  have h₁ := Nat.le_mul_of_pos_left (incrementAt y)
    (incrementAt_pos (show 0<x by have := h.left;omega))
  unfold incrementAt at *
  omega

theorem FirstLightPair.preceding_alternative (h : FirstLightPair x y) (hy : 3≤y) :
    incrementAt y< incrementAt (y-1) ∨
      incrementAt x=1 ∧ incrementAt (y-1)=1 := by
  by_cases hg : 1< incrementAt x*incrementAt (y-1)
  · exact .inl (h.preceding_jump hy hg)
  have h₀ := incrementAt_pos (show 0<x by have := h.left;omega)
  have h₁ := incrementAt_pos (show 0<y-1 by omega)
  have h₂ := Nat.le_mul_of_pos_right (incrementAt x) h₁
  have h₃ := Nat.le_mul_of_pos_left (incrementAt (y-1)) h₀
  exact .inr ⟨by omega,by omega⟩

end A211384Global
#print axioms A211384Global.LightPair.reduce
#print axioms A211384Global.FirstLightPair.spacing
#print axioms A211384Global.FirstLightPair.preceding_alternative
