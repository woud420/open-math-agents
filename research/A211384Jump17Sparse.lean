import A211384Jump17First

/-!
# Spacing of large quotient losses

If a(2x−2) < K a(x) and x < y ≤ 2x−2, the doubling quotient at
y−1 controls a(2y−2) / a(y). With a doubling floor K², at most one
index of the entire dyadic interval has ratio < K.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q x y k K : ℕ}

def Stretched (n p x k : ℕ) : Prop :=
  p*(x-1)<n ∧ n≤p*x ∧ p*(2*x-2) ≤ 2*n-2 ∧ k * mult p (2*x-2) < mult p x

theorem stretch (hv : mult 2 n=2) (hn : 0<n)
    (hx₁ : p*(x-1)<n) (hx₂ : n≤p*x) (ha : 2*k*a x ≤ a (2*x-2)) :
    Stretched n p x k := by
  have hl : p*(2*x-2) ≤ 2*n-2 := by
    rw [show 2*x-2=2*(x-1) by omega,mul_left_comm]
    omega
  have h₁ := increasing (show p*(2*x-2)<2*n by omega)
  rw [mult_eq 2 n,hv] at h₁
  have h₂ := h₁.trans_le (Nat.mul_le_mul_left 2 (increasing.monotone hx₂))
  rw [mult_eq p (2*x-2), mult_eq p x] at h₂
  refine ⟨hx₁,hx₂,hl, Nat.lt_of_mul_lt_mul_right (a:=2*a x) ?_⟩
  calc
    _ = mult p (2*x-2) * (2*k*a x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ha
    _ < _ := h₂.trans_eq (by ring)

theorem spacing (hxy : x<y) (hy : y≤2*x-2) (hk : 0<K)
    (hf : K^2 ≤ mult 2 (y-1))
    (hx : a (2*x-2)<K*a x) : K*a y<a (2*y-2) := by
  have h₁ := (increasing.monotone hy).trans_lt hx
  have h₂ := h₁.trans_le (Nat.mul_le_mul_left _ (increasing.monotone (show x≤y-1 by omega)))
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ hk
  rw [←mul_assoc,←sq] at h₃
  have h₄ := h₃.trans_le (Nat.mul_le_mul_right _ hf)
  rwa [←mult_eq,show 2*(y-1)=2*y-2 by omega] at h₄

theorem two_stretches (hv : mult 2 n=2)
    (h₁ : p*(x-1)<n) (h₂ : n≤p*x)
    (h₃ : q*(y-1)<n) (h₄ : n≤q*y)
    (hxy : x<y) (hy : y≤2*x-2)
    (hk : 0<k) (hf : (2*k)^2 ≤ mult 2 (y-1)) :
    Stretched n p x k ∨ Stretched n q y k := by
  by_cases hx : 2*k*a x ≤ a (2*x-2)
  · exact .inl (stretch hv (by omega) h₁ h₂ hx)
  exact .inr (stretch hv (by omega) h₃ h₄ (spacing hxy hy (by omega) hf (lt_of_not_ge hx)).le)

def block (n p : ℕ) : ℕ := (n-1)/p+1

theorem block_cut (hn : 0<n) (hp : 0<p) :
    p*(block n p-1)<n ∧ n≤p*block n p := by
  have := Nat.mod_add_div (n-1) p
  have := Nat.mod_lt (n-1) hp
  unfold block
  rw [Nat.add_sub_cancel,Nat.mul_succ]
  omega

theorem comparable (hp : 5≤p) (hq : p<q) (hs : 2*q≤3*p) (hn : q^2≤n) :
    block n q < block n p ∧ block n p ≤ 2*block n q-2 := by
  have hq₀ : 0<q := by omega
  have hn₀ : 0<n := (show 0<q^2 by positivity).trans_le hn
  obtain ⟨h₁,h₂⟩ := block_cut hn₀ (show 0<p by omega)
  obtain ⟨h₃,h₄⟩ := block_cut hn₀ hq₀
  have hm : q≤block n q :=
    Nat.le_of_mul_le_mul_left (by rw [←sq];exact hn.trans h₄) hq₀
  constructor
  · by_contra! h
    have h₅ := Nat.mul_le_mul (show p+1≤q by omega) (show block n p-1≤block n q-1 by omega)
    have h₆ : p+1 ≤ block n p-1 := by
      have ht : p*(q+1)<q^2 := by
        have ht := Nat.mul_le_mul_right (q+1) hq
        rw [Nat.succ_mul, Nat.mul_succ q] at ht
        rw [sq]
        omega
      have hh : q+1<block n p := Nat.lt_of_mul_lt_mul_left (ht.trans_le (hn.trans h₂))
      omega
    rw [Nat.succ_mul,Nat.mul_sub, Nat.mul_one] at h₅
    omega
  have hx : 6≤block n q := by omega
  have ht := Nat.mul_le_mul_right (block n q) hs
  have hu := Nat.mul_le_mul_left p hx
  apply Nat.le_of_mul_le_mul_left _ (show 0<p by omega)
  rw [Nat.mul_sub]
  rw [Nat.mul_sub,Nat.mul_one] at h₁
  rw [mul_assoc, mul_assoc] at ht
  rw [mul_comm p 6] at hu
  rw [mul_left_comm p 2, mul_comm p 2]
  omega

end A211384Jump17
#print axioms A211384Jump17.stretch
#print axioms A211384Jump17.spacing
#print axioms A211384Jump17.two_stretches
#print axioms A211384Jump17.comparable
