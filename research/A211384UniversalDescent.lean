import A211384UniversalProduct
import A211384ScaleDilationDescent
import A211384ScaleUnaligned

/-!
# Descent from the normalized product with a bounded factor

A failed product at threshold P greater than one would already fail
at two strictly smaller indices. Neither of them can be at most 1763.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {x y n t z u v P b H d p C : ℕ}

theorem width (h : Below u v P) (hp : 1<P) (hu : u*v ≤ 2^128) : 1764≤u := by
  by_contra! hh
  have h₁ := product h.left h.right hu (by omega)
  have h₂ := Nat.mul_le_mul_right (a (u*v)) (show 2≤P by omega)
  exact (h₁.trans_le h₂).not_ge h.small.le

theorem both_wide (h : LightPair x y) (hu : x*y≤2^128) : 1765≤x ∧ 1765≤y := by
  obtain ⟨u,v,hx,hy,h₀⟩ := h.threshold
  have h₁ := (Nat.mul_le_mul hx.le hy.le).trans hu
  have := width h₀.toBelow h.jump h₁
  have := width h₀.toBelow.symm h.jump ((mul_comm ..).le.trans h₁)
  omega

theorem normalized (hx : 2≤x) (hy : 2≤y) (hu : x*y≤2^128)
    (hl : x≤1764 ∨ y≤1764) (hp : 1 < incrementAt x*incrementAt y) :
    a x*a y < incrementAt x*incrementAt y*a (x*y) := by
  by_contra! h
  obtain ⟨_,_⟩ := both_wide ⟨hx,hy,hp,h⟩ hu
  omega

theorem descend (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime) (hxy : x*y≤n)
    (hu : x*y≤2^128) (hl : x≤1764 ∨ y≤1764)
    (hs : incrementAt x*incrementAt y*a n≤a x*a y) : Bad y ∧ Earlier n := by
  rcases drop_or_descent hx hy hc hxy hs with h|⟨hp,u,v,hx,hy,h₀,_⟩
  · exact h
  have h₁ := (Nat.mul_le_mul hx.le hy.le).trans hu
  have := width h₀.toBelow hp h₁
  have := width h₀.toBelow.symm hp ((mul_comm ..).le.trans h₁)
  omega

theorem corner (hn : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hu : x*y≤2^128) (hl : x≤1764 ∨ y≤1764) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hn hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨hp,u,v,hx,hy,h₀,_⟩
  · exact h
  have h₁ := (Nat.mul_le_mul hx.le hy.le).trans hu
  have := width h₀.toBelow hp h₁
  have := width h₀.toBelow.symm hp ((mul_comm ..).le.trans h₁)
  omega

theorem small_prime (hn : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hu : d*p≤2^128) (hl : p≤1764)
    (hy : b∣a (d-1)) (hz : b∣a (p-1)) (hn' : b∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hs : C*mult d p*(a d-a (d-1))<a d*(C+b)) :
    Bad d ∧ Earlier (d*p) := by
  have h₀ := (offset_split hn (by omega) hp hp' hy hz hn' hc' hv).resolve_right hs.not_ge
  apply descend (x:=p) (by omega) hd hc (mul_comm ..).le ((mul_comm ..).le.trans hu) (.inl hl)
  have h₁ : incrementAt p=1 := by
    unfold incrementAt
    rw [OMA.A211384.prime_increment p hp hp'];omega
  rw [h₁,one_mul,mult_eq d p,←mul_assoc,mul_comm (a p),mul_comm (incrementAt d)]
  exact Nat.mul_le_mul_right _ h₀

end A211384Universal.Budget
#print axioms A211384Universal.Budget.width
#print axioms A211384Universal.Budget.both_wide
#print axioms A211384Universal.Budget.normalized
#print axioms A211384Universal.Budget.descend
#print axioms A211384Universal.Budget.corner
#print axioms A211384Universal.Budget.small_prime
