import A211384ScaleFork

/-!
# A smaller pair of composite indices or a smaller unit step

For x,y with xy≤n and y composite, y≥26, write P=J(x)J(y).
The corner inequality PH<C+b gives an earlier bad index unless there
are composites u<x,v<y with P a(uv)<a(u)a(v). At these indices all
proper factors force drops of dilation quotients, and each coordinate
is a strict record minimum for the other multiplier.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 1000000

variable {x y i m d P n t z b H : ℕ}

structure DropAt (x y P : ℕ) : Prop where
  composite : 3≤x ∧ ¬x.Prime
  large : P< incrementAt x
  limit : a x+P*(a x).gcd (a y)≤ incrementAt x*(a x).gcd (a y)
  strict : ∀ i, 0 < i → i<x → mult y x<mult y i
  decrease : ∀ m d, x=m*d → 2≤m →
    mult m (d*y)<mult m d ∧ 1<(mult m d).gcd (mult y d)
  greedy : a (x-1)/M x+1<(a x).gcd (a y) ∧ P*(a (x-1)/M x)<a y
  power : ∀ p k : ℕ, p.Prime → x=p^(k+1) → P*p<a y

theorem Threshold.dropAt (h : Threshold x y P) (hp : 1<P) :
    DropAt x y P := by
  have h₀ := (h.large hp.le).1
  have h₁ := h.toBelow.two hp.le
  have hx : 3≤x := by
    by_contra! hh
    have h₂ : incrementAt x=2 := by rw [show x=2 by omega];decide
    omega
  have hc : ¬x.Prime := by
    intro hh
    have h₂ : incrementAt x=1 := by
      unfold incrementAt
      rw [OMA.A211384.prime_increment x hx hh]
      omega
    omega
  obtain ⟨h₂,h₃,_⟩ := h.greedy_bound hp
  rw [Nat.add_sub_cancel] at h₃
  exact ⟨⟨hx,hc⟩,h₀,(h.factor hp.le).2.1,fun _ => h.minimum,
    fun _ _ hd hm => ⟨h.drop hd hm,h.share hd hm⟩,⟨h₂,h₃⟩,
    fun _ _ hp' he => (h.power hp hp' he).2.1⟩

theorem LightPair.smaller_composites (h : LightPair x y) :
    let P := incrementAt x*incrementAt y
    ∃ u v, u<x ∧ v<y ∧ Threshold u v P ∧ DropAt u v P ∧ DropAt v u P := by
  intro P
  obtain ⟨u,v,hu,hv,h₀⟩ := h.threshold
  exact ⟨u,v,hu,hv,h₀,h₀.dropAt h.jump,h₀.symm.dropAt h.jump⟩

theorem drop_or_descent (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime) (hxy : x*y≤n)
    (hs : incrementAt x*incrementAt y*a n≤a x*a y) :
    let P := incrementAt x*incrementAt y
    (Bad y ∧ Earlier n) ∨
      (1<P ∧ ∃ u v, u<x ∧ v<y ∧ Threshold u v P ∧ DropAt u v P ∧ DropAt v u P) := by
  intro P
  have h₀ := incrementAt_pos (show 0<x by omega)
  by_cases h₁ : 1< incrementAt y
  · have h₂ : 1<P := h₁.trans_le (Nat.le_mul_of_pos_left _ h₀)
    have h₃ : LightPair x y :=
      ⟨hx,by omega,h₂,(Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    exact .inr ⟨h₂,h₃.smaller_composites⟩
  have h₂ := increasing (show y-1<y by omega)
  have h₃ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₄
  exact .inl ⟨h₃,y,h₄.trans_le hxy,h₃⟩

theorem corner_drop (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b) :
    let P := incrementAt x*incrementAt y
    (Bad y ∧ Earlier n) ∨
      (1<P ∧ ∃ u v, u<x ∧ v<y ∧ Threshold u v P ∧ DropAt u v P ∧ DropAt v u P) := by
  apply drop_or_descent hx hy hc hxy
  have h₃ := increasing.monotone (show t≤x-1 by omega)
  have h₄ := increasing.monotone (show z≤y-1 by omega)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (show incrementAt x≤a x-a t by unfold incrementAt;omega)
    (show incrementAt y≤a y-a z by unfold incrementAt;omega))).trans ?_
  by_contra! h₅
  rw [ha,←Nat.gcd_mul_lcm (a x) (a y),mul_comm _ H,←mul_assoc] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_right h₅
  have h₇ := corner_residue hu ht hz ha hb h₁ h₂
  have h₈ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₆) ((Nat.modEq_iff_dvd' h₆.le).mp h₇.symm)
  omega

end A211384Global
#print axioms A211384Global.corner_drop
#print axioms A211384Global.drop_or_descent
