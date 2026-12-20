import A211384Track22FiniteSquareBits

/-!
# Pricing a failure at a prescribed divisor

The charge of a failure at i is at most C^(⌊log₂i⌋+2) with
C = packCeiling(z), regardless of the size of k. The failed
divisor must be proper, hence 2i≤k.
-/
namespace A211384Rounding

open private stationary_carry from A211384Track22FiniteSquareChain

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def meshCharge (z d : Nat) := packCeiling z^(Nat.log 2 d+2)

theorem Peak.mesh_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (ht : StationaryFail q z k i p) (hi : i≤d) :
    Q i (p-1)≤meshCharge z d := by
  obtain ⟨hp,hl,hx,hy,ha,hd,he⟩ := ht
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hk : 0<k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos
    (by omega : 0<q) (by omega)) hx)
  have hi' := Nat.pos_of_dvd_of_pos hd hk
  have hm : 2*i≤k := by
    obtain ⟨j,hj⟩ := hd
    have hu : 1<j := by
      have := Nat.pos_of_mul_pos_left (by omega : 0 < i*j)
      apply Nat.lt_of_le_of_ne (by omega)
      intro ht
      rw [←ht,Nat.mul_one] at hj
      exact he (hj ▸ ha)
    rw [hj,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ hu
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p-1))
  rw [quot]
  have hu : 2≤k/i := (Nat.le_div_iff_mul_le hi').mpr hm
  apply h.pack_chain_from hz hb hs hf hr hu
  · rw [←Nat.mul_assoc,Nat.div_mul_cancel hd]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.le_of_lt hy)
  · omega
  have hw := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  have h₁ := Nat.mul_le_mul_right i (by omega : k/i≤2*(k/i-1))
  rw [Nat.div_mul_cancel hd,Nat.mul_assoc,Nat.mul_comm _ i] at h₁
  have hn : q*z≤k*(p-1)+q := by rw [Nat.mul_sub,Nat.mul_one] at hx;omega
  have hu' := Nat.mul_le_mul_left (2*(k/i-1))
    (show i+1≤2^(Nat.log 2 d).succ by omega)
  rw [Nat.mul_succ,Nat.mul_assoc,Nat.mul_comm (k/i-1),Nat.mul_assoc 2 (k/i-1),
    Nat.mul_comm (k/i-1),←Nat.mul_assoc 2 (2^_),←Nat.pow_succ'] at hu'
  have h₅ := Nat.mul_le_mul_right (p-1)
    (by omega : k+1≤2^((Nat.log 2 d).succ).succ*(k/i-1))
  rw [Nat.succ_mul] at h₅
  exact Nat.le_trans (by omega) h₅

theorem Peak.mesh_cost (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (ht : StationaryFail q z k i p) (hi : i≤d) :
    Q (k/i) (i*p)≤meshCharge z d*(Q (k/i) (i*(p-1))-Q (k/i) (i*p)) := by
  have hd := h.mesh_price hz hb hs hf hq ht hi
  obtain ⟨hp,hl,hx,hy,ha,hk,he⟩ := ht
  have hu := h.pair.right.large
  have hk' : 0<k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos
    (by omega : 0<q) (by omega)) hx)
  have hi' := Nat.pos_of_dvd_of_pos hk hk'
  have hj := Nat.le_of_dvd hk' hk
  have hw : Q i (p-1)<Q i p := Nat.lt_of_le_of_ne
    (stationary_carry h hz hb hs hf hq hp (by omega) hi'
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hj) hy)) he
  have hs' := Nat.mul_le_mul_left (Q (k/i) (i*p)) (show Q i (p-1)+1≤Q i p from hw)
  rw [Nat.mul_succ,←q_mul hi' (by omega : 0<p),Nat.div_mul_cancel hk,←ha] at hs'
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hd)
  rw [Nat.mul_comm (Q i (p-1)),Nat.sub_mul,←q_mul hi' (by omega : 0<p-1),Nat.div_mul_cancel hk]
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.mesh_price
#print axioms A211384Rounding.Peak.mesh_cost
