import A211384Track22FiniteGreedyOriginRaisedResult

/-!
# Charging only the excess of shifted common factors over the original common factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originSurge (p q z i : Nat) := residual (G p (z/i) (q*i)) (G p (z/i) i)
def originSurplus (p q z b : Nat) :=
  residual ((originCaps p z).lcm (originSurge p q z)) (originGlobal p q z b)
def originCoal (p q z i : Nat) := cofaceAsk q p z i * originSurge p q z i

theorem origin_surge_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    0<originSurge p q z i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.gcd_pos_of_pos_left _ (q_pos hp (Nat.mul_pos hq hi)))

theorem origin_coal_exact (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i) :
    originCoal p q z i * Nat.gcd (G p (z/i) (q*i)) (G p (z/i) i) = Q p (q*i) := by
  rw [originCoal,originSurge,Nat.mul_assoc,residual_mul,←hi.complement.2.2,
    coface_ask_eq hq hp (Nat.zero_lt_of_lt hi.complement.1) hi.1,Nat.mul_div_cancel _ hi.1,
    G,residual_mul]

theorem origin_coal_dvd (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i) :
    originCoal p q z i∣Q p (q*i) := ⟨_,(origin_coal_exact hp hq hi).symm⟩

theorem origin_coal_lower (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i)
    (he : Q p i ≤ Q p (q*i)) : cofaceFree p z i ≤ originCoal p q z i := by
  have hv : cofaceFree p z i * G p (z/i) i = Q p i := by
    rw [←hi.complement.2.2,coface_free_eq hp hi.1,Nat.mul_div_cancel _ hi.1,G,residual_mul]
  have ht := Nat.gcd_pos_of_pos_left (Q (z/i) i) (q_pos hp hi.1)
  rw [←hv,←origin_coal_exact hp hq hi] at he
  exact Nat.le_of_mul_le_mul_right (le_trans he
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd ht (Nat.gcd_dvd_right ..)))) ht

theorem origin_coal_positive {l : Finset Nat} (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) :
    0<l.lcm (originCoal p q z) := by
  exact Nat.pos_of_dvd_of_pos (Finset.lcm_mono_fun
    (fun _ hi=>origin_coal_dvd hp hq ((prime_rows_iff hz).mp (hl hi)).1)) (origin_raised_pos hp hq hz hl)

end A211384Rounding
#print axioms A211384Rounding.origin_coal_dvd
#print axioms A211384Rounding.origin_coal_lower
#print axioms A211384Rounding.origin_coal_positive
