import A211384Track22OriginRungBase
import A211384Track22FiniteRungBandRoot

/-!
# A large reset forces a dense group above the cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.rung_band_jump (h : Prior n) (hp : IsPrime r) (hx : 1<x)
    (hn : r*x≤n) (hs : SmallFour (r*x)) (hk : 0<k) (hr : r≤v)
    (ht : rungStretch r k≤r*v) (ha : a (r*x)=modulus (r*x))
    (hb : ∀ s∈x.primeFactors,s≤v → s≠r → a (r*(x/s))∣b*a x) (hb' : 0<b)
    (hd : 0<d) (he : a (r*x-1)^(d+1)<c*a (r*x))
    (hc : (c*b)^k≤a (Nat.sqrt x)^(d*k-1)) :
    RungPanel x v (rungStretch r k) (d*k) := by
  by_contra! hu
  have hv := Nat.mul_pos hd hk
  have hl := h.rung_band_roots (m:=d*k-1) hp hx hn hs hk hr ht (by
    rwa [Nat.sub_add_cancel hv])
  rw [Nat.sub_add_cancel hv] at hl
  have hp' := hp.large
  have hi := Nat.le_of_dvd (Nat.mul_pos hb' (rung_band_positive (by omega : 0<r)))
    (rung_band_cover hp (by omega) ha hb)
  have hh' := Nat.mul_le_mul_right (a x) hi
  rw [quot] at hh'
  exact rung_base_charge_paid he hh' (term_mono (by have := lt_index hp' (by omega : 0<x);omega)) hk hc hl

theorem Prior.rung_band_square (h : Prior n) (hp : IsPrime r) (hx : 1<x)
    (hn : r*x≤n) (hs : SmallFour (r*x)) (hk : 0<k) (hr : r≤v)
    (ht : rungStretch r k≤r*v) (ha : a (r*x)=modulus (r*x))
    (hb : ∀ s∈x.primeFactors,s=r ∨ v<s)
    (he : a (r*x-1)^2<a (r*x)) :
    RungPanel x v (rungStretch r k) k := by
  have hu := h.rung_band_jump hp hx hn hs hk hr ht ha (b:=1)
    (fun s hu hv hs=>False.elim (Nat.not_lt_of_ge hv ((hb s hu).resolve_left hs)))
    (by decide) (by decide : 0<1) (c:=1) (by rwa [Nat.one_mul]) (by
      rw [Nat.mul_one,Nat.one_pow]
      exact pow_pos (positive (Nat.sqrt_pos.mpr (by omega))) _)
  rwa [Nat.one_mul] at hu

end A211384Rounding
#print axioms A211384Rounding.Prior.rung_band_jump
#print axioms A211384Rounding.Prior.rung_band_square
