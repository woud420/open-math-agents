import A211384Track22FiniteLaneShape

/-!
# A weighted four-prime obstruction and its alternatives
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def LaneControl (n d b : Nat) :=
  ∃ j u v, d≤6*j ∧ j≤d ∧ j≤2*u ∧ 5*j≤6*v ∧ v<n ∧ SpanOdd j ∧
    a u*a v<b*j*modulus j ∧ LaneShape n j (b*j)

theorem prior_lane_uniform (b k : Nat) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<b*d^k*modulus d → LaneControl n d (b*d^k) := by
  obtain ⟨w,hw⟩ := ratio_obstruction_uniform b k
  obtain ⟨m,hm⟩ := span_pay_uniform (b*6^k) (k+1)
  obtain ⟨l,hl⟩ := third_range_uniform ((b*6^k)^2) ((k+1)*2+3) 900
  refine ⟨w+6*(m+l+2),?_⟩
  intro n d u v h hi hd he hn hu
  obtain ⟨j,y,z,hj,hj',hy,hz,ha,ho,hp⟩ := hw n d u v h (by omega) hd he hn hu
  have hf := hm n j h (by omega)
  have hh := hl n j h (by omega)
  have hb : b*d^k*j≤b*6^k*j^(k+1) := by
    have h₁ := Nat.pow_le_pow_left hj k
    rw [Nat.mul_pow] at h₁
    rw [Nat.pow_succ,←Nat.mul_assoc (b*6^k),Nat.mul_assoc b (6^k)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
  have hc : SpanPay n j (b*d^k*j) :=
    ⟨hf.1.weaken hb,fun i h₁ h₂=>Nat.le_trans hb (hf.2 i h₁ h₂)⟩
  rw [Nat.pow_add,Nat.pow_mul,←Nat.mul_assoc,←Nat.mul_pow] at hh
  exact ⟨j,y,z,hj,hj',hy,hz,ha,ho,hp,h.lane_shape (by omega) ho hy hz ha hp hc
    (hh.weaken (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)) (Nat.le_refl _))⟩

def LaneTrace (n z b : Nat) :=
  ∃ d u v, z≤8*d ∧ 2*d<z ∧ d≤2*u ∧ 5*d≤6*v ∧ v<n ∧
    a u*a v<b*d*modulus d ∧ LaneControl n d (b*d)

theorem lane_trace_uniform (b : Nat) :
    ∃ w, ∀ n z d u v, Prior n → w≤z → z≤8*d → 2*d<z → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<b*d*modulus d → LaneTrace n z b := by
  obtain ⟨w,hw⟩ := prior_lane_uniform b 1
  refine ⟨8*w,?_⟩
  intro n z d u v h hi hl hk hd he hn hu
  simp only [Nat.pow_one] at hw
  exact ⟨d,u,v,hl,hk,hd,he,hn,hu,hw n d u v h (by omega) hd he hn hu⟩

end A211384Rounding
#print axioms A211384Rounding.prior_lane_uniform
#print axioms A211384Rounding.lane_trace_uniform
