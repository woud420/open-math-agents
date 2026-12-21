import A211384Track22FiniteGreedyOriginWideBridgeRun

/-!
# Explicit placement at all scales up to the square root of the repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_bridge_price (ht : 2≤t) (hp : 6*(t*t)≤p)
    (hk : k≤p+2) (hu : u*t≤p+2*t) (hv : v*t≤p+t) :
    (t-1)*(u*(v*t)+2*k)≤p*p := by
  have h₁ := Nat.mul_le_mul hu hv
  have h₂ := Nat.mul_le_mul_left (t*t) hk
  have h₃ := Nat.mul_le_mul_left p hp
  have h₄ := Nat.mul_le_mul_left t ht
  have h₅ : 2*t+4≤p := by omega
  have h₆ := Nat.mul_le_mul_left (t*t) h₅
  have h₇ : t*((t-1)*(u*(v*t)+2*k))≤t*(p*p) := by
    have h₈ := Nat.mul_le_mul_left (t-1) h₁
    have h₉ : (t-1)+1=t := by omega
    have h₁₀ := congrArg (fun j=>(p+2*t)*(p+t)*j) h₉
    have h₁₁ := Nat.mul_le_mul_right (2*k*t) (Nat.sub_le t 1)
    nlinarith only [h₂,h₃,h₆,h₈,h₁₀,h₁₁,
      Nat.zero_le (p*t),Nat.zero_le (t*t)]
  exact Nat.le_of_mul_le_mul_left h₇ (by omega)

theorem origin_bridge_place (hz : p<z) (ht : 2≤t) (hp : 6*(t*t)≤p)
    (hk : k≤p+2) :
    ∃ u v,0<u ∧ 0<v ∧ (¬2∣u ∨ ¬2∣v) ∧
      p*z≤u*(t*(z-1)) ∧ p*z≤v*(t*(z-1)) ∧ (t-1)*(u*(v*t)+2*k)≤p*p := by
  obtain ⟨u,hu,ho,ha,hb⟩ := odd_above (by omega : 0<t) (Nat.succ_pos p)
  obtain ⟨v,hv,hc,hd⟩ := ceil_mul (by omega : 0<t) (Nat.succ_pos p)
  have h₁ : p*z≤(p+1)*(z-1) := by
    rw [Nat.succ_mul]
    conv_lhs => rw [show z=(z-1)+1 by omega,Nat.mul_succ]
    omega
  refine ⟨u,v,hu,hv,.inl ho,?_,?_,origin_bridge_price ht hp hk (by omega) (by omega)⟩
  · rw [←Nat.mul_assoc]
    exact le_trans h₁ (Nat.mul_le_mul_right _ ha)
  rw [←Nat.mul_assoc]
  exact le_trans h₁ (Nat.mul_le_mul_right _ hc)

end A211384Rounding
#print axioms A211384Rounding.origin_bridge_price
#print axioms A211384Rounding.origin_bridge_place
