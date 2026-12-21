import A211384Track22FiniteGreedyOriginFiveTriple

/-!
# Excluding a dense seven-prime cluster by a weighted bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_tail_limit (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u) (hv : u<v) (hw : v<w)
    (hx : 0<x) (hg : OriginTailRoom p t u v w)
    (hc : SevenCover p r s t u v w (r*(s*(t*(u*(v*(w*x)))))))
    (he : d=p*(r*(s*(t*(u*(v*(w*x))))))) (hn : d≤n) :
    36*modulus d≤a (d-1)^3 := by
  have ha := Nat.mul_pos (by omega : 0<u) (Nat.mul_pos (by omega : 0<v)
    (Nat.mul_pos (by omega : 0<w) hx))
  have hb := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx)
  have h₁ := h.span_fee_high hp hr hs ht ha hl hi hj hk he hn
  have h₃ := hc.modulus_bound hr.large hs.large ht.large (by omega) (by omega) (by omega)
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) ha))) rfl
    (show r*(s*(t*(u*(v*(w*x)))))=s*(r*(t*(u*(v*(w*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=t*(r*(s*(u*(v*(w*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=u*(v*(w*(t*(r*(s*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=v*(u*(w*(t*(r*(s*x))))) by ac_rfl)
    (show r*(s*(t*(u*(v*(w*x)))))=w*(u*(v*(t*(r*(s*x))))) by ac_rfl) hp
  rw [←he] at h₃
  unfold spanFee at h₁
  have h₄ := h.origin_tail_triple hp.large hb (by omega : p<t) hu hv hw
    (Nat.mul_le_mul hi.le (le_trans (by omega : p≤s) (Nat.le_mul_of_pos_right _ hx)))
    (odd_prime_not_even hp hl) hg (d:=d) (by rw [he];ac_rfl) hn
  rw [show u*(v*(w*(r*(s*x))))=r*(s*(u*(v*(w*x)))) by ac_rfl] at h₄
  have h₅ := Nat.mul_le_mul (by omega : 4≤r) (Nat.mul_le_mul (by omega : 5≤s) hx)
  have h₆ := Nat.mul_le_mul (by omega : 3≤u) (Nat.mul_le_mul (by omega : 3≤w)
    (Nat.mul_le_mul (by omega : 3≤t) h₅))
  have h₇ := above (by omega : 1<u*(w*(t*(r*(s*x)))))
  have h₈ := positive (Nat.mul_pos (by omega : 0<u) (Nat.mul_pos (by omega : 0<v)
    (Nat.mul_pos (by omega : 0<t) hb)))
  have h₉ := Nat.mul_le_mul (by omega : 36≤a (u*(w*(t*(r*(s*x)))))) h₈
  rw [Nat.mul_one] at h₉
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) ha)))
  rw [Nat.pow_succ]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₉ h₃))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul h₁ h₄) (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_tail_limit
