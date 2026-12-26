import A211384Track22RecoverPowerScale

/-!
# A finite criterion using powers of a fixed set of primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {Y F G M A B H L m c₀ : ℕ}

structure PowerPlan (k m t Y F G M H s n c₀ : ℕ) : Prop where
  large : 4 ≤ k
  start : 12 ≤ Y
  slope : 2 ≤ F
  depth : 2 ≤ m
  high : 0 < G
  cutoff : Y ≤ 2^(m+1)
  supply : (m+1)*(Y+n) ≤ 2^m
  primePower : 12*k*(24*G) ≤ 2^H
  slope_le : F ≤ 2^H
  tilt : 2*G+1 ≤ 2^H
  many : c₀*(2*2^H+1)*((n*s+1)*(12*k*(24*G)))^2 < s^n
  size : (2^(m+1))^(H*s*n) < 2^c₀
  period : 12*(M*(2^(m+1))^(H*s*n)) ≤ 2^(k-2)
  price : 12*k*(24*G)*(2*(M*(2^(m+1))^(H*s*n))) ≤ 2^t
  room : 0 < t

theorem PowerPlan.force (h : PowerPlan k m t Y F G M H s n c₀)
    (ha : Anchor A B F G Y M) (hd : 0 < d) (hl : 4*2^k ≤ F*d) (hu : d ≤ 2^k)
    (hc : BinaryCap r (2^(m+(k+t)))) (hr : 2 ≤ r) :
    2^(k-2) < 2*k*(3+(d+2^t*r^(m+1))*((k+t+2)*(Nat.log 2 r+1)+1)) := by
  have hk := h.large
  have hg := h.high
  obtain ⟨P,hp,hp'⟩ := step_pool h.start h.depth h.supply
  obtain ⟨S,f,hs⟩ := power_select (H:=H) (E:=s) (c₀:=c₀) (F:=2^H)
    (R:=12*k*(24*G)) hp (by rw [hp'];exact h.size)
    (by rw [hp'];exact h.many)
  obtain ⟨N,hN,hn,h₁,h₂⟩ := hp.period (H:=H*s) ha h.large (by rw [hp'];exact h.period)
  have hf := hs.family hp ha.smooth.1 (by omega) hN (by omega) (by omega) h.primePower
  have he := h.price
  have hh : M*(2^(m+1))^(H*s*n) ≤ 2^t := by
    have hx := Nat.mul_pos (show 0 < 12*k by omega) (show 0 < 24*G by omega)
    exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans
      ((Nat.le_mul_of_pos_left _ hx).trans he)
  have hw := Nat.mul_le_mul hh h₁
  rw [←Nat.pow_add,Nat.add_comm t] at hw
  have hv := fun i hi => (hs.good i hi).scale (w:=2^(k+t)) hp ha h.cutoff h.tilt h.slope_le h.slope
    ((Nat.mul_le_mul_left _ h₁).trans hl) (by rw [hp'];exact hw)
  have hw' : 2*N+d ≤ 2^(k+t) := by
    have h₀ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k+1 ≤ k+t by have := h.room;omega)
    rw [Nat.pow_succ] at h₀
    omega
  rw [Nat.pow_add] at hc
  have hz := hf.force (by omega) (fun i hi => (hv i hi).1) (fun i hi => (hv i hi).2)
    hd hw' h₂ h₁ le_rfl hc hr (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [hs.card,hp'] at hz
  exact (hn.trans_lt hz).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)) _))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.PowerPlan.force
