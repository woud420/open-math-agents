import A211384Track22FiniteGreedyOriginSevenLocal

/-!
# The intermediate term of a three-deletion product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_pack_triple (h : Prior n) (hz : 200000000≤z) (hn : z≤n)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hu' : u≤100) (hv' : v≤100) (hw' : w≤100)
    (hd : 7*d∣z) (he : 7*p∣z) (hl : 0<p) (hp : p≤49)
    (hr : OriginPackTriple u v w d p) :
    originPackAt z u*originPackAt z v*originPackAt z w≤
      a (z-1)*originPackAt z (7*d)*originPackAt z (7*p) := by
  obtain ⟨k,m,j,i,hk,hm,hj,hi,hk',hm',hj',hi',ho,ho',h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hr
  let y := j*(z/(7*p))
  have hy := origin_pack_tiny hz (by omega : 0<7*p) (by omega)
  have ha : 400000≤y := le_trans hy (Nat.le_mul_of_pos_left _ hj)
  have h₈ := origin_pack_high hz (by omega : 0<7*p) hu (by omega) hk' hm'
    (by rwa [Nat.mul_comm m] : m*(7*p)<j*u) hj' hu'
  have h₉ := origin_pack_high hz (by omega : 0<7*p) hv (by omega) hm' hk'
    (by rwa [Nat.mul_comm k] : k*(7*p)<j*v) hj' hv'
  rw [Nat.mul_comm m k] at h₉
  have h₁₀ : i*y+i*j≤z := by
    unfold y
    rw [←Nat.mul_assoc]
    have h₁₁ := Nat.mul_le_mul_right (z/(7*p)) (show i*j+1≤7*p from h₅)
    rw [Nat.succ_mul,Nat.mul_div_cancel' he] at h₁₁
    omega
  have h₁₁ := h.span_cover hk hm ho
    (by have := origin_pack_tiny hz hu (by omega);omega : k<z/u)
    (by have := origin_pack_tiny hz hv (by omega);omega : 0<z/v)
    (origin_pack_low hu h₁ hd) (origin_pack_low hv h₂ hd) h₈ h₉ (by have := Nat.le_mul_of_pos_left y hi;omega : y≤n)
  have h₁₂ := origin_pack_high hz (by decide : 0<1) hw (by decide) hi' hj'
    (by omega : j*1<1*w) (by decide) hw'
  rw [Nat.div_one,Nat.one_mul,Nat.mul_comm i j] at h₁₂
  have h₁₃ := h.span_cover hj hi ho' (by omega : j<y-1)
    (by have := origin_pack_tiny hz hw (by omega);omega : 0<z/w)
    (Nat.sub_le _ 1) (origin_pack_low hw h₆ he)
    (by
      have := Nat.mul_le_mul_left i (Nat.sub_le y 1)
      rw [Nat.mul_comm j i]
      omega) h₁₂ hn
  apply le_trans (Nat.mul_le_mul_right _ h₁₁)
  rw [Nat.mul_right_comm,Nat.mul_right_comm (a (z-1))]
  exact Nat.mul_le_mul_right _ h₁₃

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_pack_triple
