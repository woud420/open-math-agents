import A211384Track22FiniteGreedyOriginSevenPack

/-!
# A single packing inequality for products of two earlier terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPackAt (z i : Nat) := a (z/i)

theorem origin_pack_low (hv : 0<v) (hh : p≤k*v)
    (hd : p∣x) : x/v≤k*(x/p) := by
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [Nat.mul_right_comm k (x/p)]
  exact le_trans (Nat.div_mul_le_self _ _) (le_trans
    (Nat.le_of_eq (Nat.mul_div_cancel' hd).symm) (Nat.mul_le_mul_right _ hh))

theorem origin_pack_tiny (hz : 200000000≤z) (hp : 0<p) (hl : p≤400) :
    400000≤z/p := by
  exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

theorem Prior.origin_pack_local (h : Prior n) (hz : 200000000≤z) (hn : z≤n)
    (hk : 0<k) (hm : 0<m) (ho : ¬2∣k ∨ ¬2∣m)
    (hi : 0< i) (hj : 0<j) (ha : i≤100) (hb : j≤100)
    (hf : p≤k*i) (hg : p≤m*j) (hd : p∣z)
    (hc : 0<c) (hl : c≤400) (hv : m*c< i) (hw : k*c<j)
    (hk' : k≤50) (hm' : m≤50) :
    originPackAt z i*originPackAt z j≤a (z/c-1)*originPackAt z p := by
  have h₁ := origin_pack_tiny hz hi (by omega)
  have h₂ := origin_pack_tiny hz hj (by omega)
  have h₃ := origin_pack_high hz hc hi hl hk' hm' (j:=1) (by omega) (by decide) ha
  have h₄ := origin_pack_high hz hc hj hl hm' hk' (j:=1) (by omega) (by decide) hb
  rw [Nat.one_mul] at h₃
  rw [Nat.one_mul,Nat.mul_comm m k] at h₄
  exact h.span_cover hk hm ho (by omega : k<z/i) (by omega : 0<z/j)
    (origin_pack_low hi hf hd) (origin_pack_low hj hg hd) h₃ h₄
    (le_trans (Nat.div_le_self ..) hn)

theorem Prior.origin_pack_pair (h : Prior n) (hz : 200000000≤z) (hn : z≤n)
    (hi : 0< i) (hj : 0<j) (ha : i≤100) (hb : j≤100)
    (hd : 7*p∣z) (hr : OriginPackPair i j p) :
    originPackAt z i*originPackAt z j≤a (z-1)*originPackAt z (7*p) := by
  obtain ⟨k,m,hk,hm,hk',hm',ho,hl,ht,hv,hw⟩ := hr
  simpa only [Nat.div_one] using h.origin_pack_local hz hn hk hm ho hi hj ha hb
    hl ht hd (by decide : 0<1) (by decide)
    (by simpa only [Nat.mul_one] using hv) (by simpa only [Nat.mul_one] using hw) hk' hm'

end A211384Rounding
#print axioms A211384Rounding.origin_pack_low
#print axioms A211384Rounding.origin_pack_tiny
#print axioms A211384Rounding.Prior.origin_pack_local
#print axioms A211384Rounding.Prior.origin_pack_pair
