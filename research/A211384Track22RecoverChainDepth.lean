import A211384Track22RecoverChainJump

/-!
# Removing the exceptional chains down to any fixed power below the square root
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

def chainDepth (e z : ℕ) := e*Nat.log 2 z / (2*e+1)

theorem depth_cap (e A : ℕ) :
    ∀ᶠ z : ℕ in atTop, A*(Nat.log 2 z+1)^6*(2^chainDepth e z)^2 ≤ z := by
  let d := 2*e+1
  filter_upwards [mark_log_eventually (A^d) (6*d),eventually_gt_atTop 0] with z hz hz'
  have hd : 0 < d := by unfold d;omega
  have he : (2^chainDepth e z)^d ≤ z^e := by
    rw [←Nat.pow_mul]
    have hv : chainDepth e z*d ≤ Nat.log 2 z*e := by
      rw [Nat.mul_comm (Nat.log 2 z)]
      exact Nat.div_mul_le_self _ _
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hv).trans
      (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ hz'.ne') _)
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  rw [Nat.mul_pow,Nat.mul_pow A,←Nat.pow_mul,←Nat.pow_mul _ 2 d,Nat.mul_comm 2 d,
    Nat.pow_mul _ d 2]
  refine (Nat.mul_le_mul hz.le (Nat.pow_le_pow_left he 2)).trans ?_
  rw [←Nat.pow_mul,Nat.mul_comm e,Nat.mul_comm z,←Nat.pow_succ]

theorem SlowLoss.chain_price {B C : ℕ} (h : SlowLoss n z q)
    (hu : Q 2 z ≤ C*z) (hl : Q 2 z ≤ z^2)
    (hk : (4*C*(40*B)^2)*(Nat.log 2 z+1)^6*(2^k)^2 ≤ z) :
    2*B*(#(rootMiss z)*(2^(k+1)-1))*(Nat.log 2 z+1) ≤ z := by
  let R := Nat.sqrt (4*Q 2 z)
  let K := Nat.log 2 z+1
  have hr : R^2 ≤ 4*(C*z) :=
    (show R^2 ≤ 4*Q 2 z by rw [sq];exact Nat.le_sqrt.mp (le_refl R)).trans (Nat.mul_le_mul_left _ hu)
  have hc : #(rootMiss z) ≤ R*(10*K^2) := by
    have hh := h.miss
    unfold markExp at hh
    rw [←Nat.mul_succ] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (h.height hl))
  have hw : (40*B*R*2^k*K^3)^2 ≤ z^2 := by
    calc
      _ = (40*B)^2*R^2*(2^k)^2*(K^3)^2 := by simp only [Nat.mul_pow]
      _ ≤ (40*B)^2*(4*(C*z))*(2^k)^2*(K^3)^2 := by gcongr
      _ = 4*C*(40*B)^2*K^6*(2^k)^2*z := by ring
      _ ≤ _ := by rw [sq z];exact Nat.mul_le_mul_right _ hk
  have he := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hw
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul hc (Nat.sub_le (2^(k+1)) 1)))).trans (le_trans ?_ he)
  change 2*B*(R*(10*K^2)*2^(k+1))*K ≤ _
  exact le_of_eq (by ring)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.depth_cap
#print axioms A211384Rounding.LastFall.SlowLoss.chain_price
