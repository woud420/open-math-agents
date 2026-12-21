import A211384Track22FiniteReturnLogRamp

/-!
# The unbounded part of each prime table
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

theorem return_ramp_infinite (hp : 0<p)
    (hb : 12*58*r+p*(returnGain u*i) ≥ 12*p*(41+65*i))
    (ha : 12*(147+41*m+65*(i*m))+returnGain u*(7*i+19)+12*58 ≤
      12*(65*i+58*j)+returnGain u*(i*m))
    (hk : p*j+r*k≤p*(v+1)) :
    ReturnRamp i u (m+k) v := by
  let d := (i*(m+k)-7*i-8)/12
  have h₁ : i*(m+k)≤12*d+7*i+19 := by unfold d;omega
  have h₂ := Nat.mul_le_mul_left p ha
  have h₃ := Nat.mul_le_mul_right k hb
  have h₄ := Nat.mul_le_mul_left (12*58) hk
  have h₅ := Nat.mul_le_mul_left p (Nat.mul_le_mul_left (returnGain u) h₁)
  unfold ReturnRamp
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<12) hp)
  change 12*p*(147+41*(m+k)+65*(i*(m+k)))≤12*p*(65*i+58*v+returnGain u*d)
  linarith only [h₂,h₃,h₄,h₅]

theorem ReturnRampTable.infinite {S T : Finset Nat} (h : ReturnRampTable i u b p r T)
    (hs : ∀ y∈S, Nat.Prime y ∧ 2^i<y) (hm : m+1=S.card) :
    ReturnRamp i u m (Nat.log 2 (∏ y∈S, y)) := by
  by_cases hl : m<T.card
  · exact h.finite hs hm hl
  obtain ⟨h₁,h₂,_,ht,hp,hb,hc,hd⟩ := h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : T.card-1≤m)
  have h₃ := return_log_tail (u:=b) (S:=S) (T:=T)
    (fun _ hh=>(h₁ _ hh).2) (by
      intro y hy hh
      exact Nat.le_of_not_lt fun hw=>hh (h₂ _ (mem_range.mpr hw) (hs y hy).1 (hs y hy).2))
  have h₄ : 0<b := by
    obtain ⟨y,hy⟩ := Finset.card_pos.mp ht
    exact Nat.lt_of_lt_of_le (h₁ _ hy).1 (h₁ _ hy).2
  have h₅ : 0<(∏ y∈T,y) := Finset.prod_pos fun y hy=>(h₁ _ hy).1

  rw [show S.card=T.card+k by omega,Nat.pow_add,Nat.mul_assoc] at h₃
  have h₇ := Nat.le_of_mul_le_mul_left h₃ (Nat.pow_pos h₄)
  rw [Nat.mul_comm] at h₇
  rw [hk]
  apply return_ramp_infinite hp hc hd
  have h₈ := Nat.pow_le_pow_left h₇ p
  have h₉ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 h₅.ne') p
  have h₁₀ := Nat.pow_le_pow_left hb k
  have h₁₁ := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2)
    (∏ y∈S,y)).le p
  rw [Nat.mul_pow,←Nat.pow_mul b,Nat.mul_comm k p,Nat.pow_mul b] at h₈
  have h₁₂ := Nat.le_trans (Nat.mul_le_mul h₉ h₁₀) (Nat.le_trans h₈ h₁₁)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul,
    Nat.mul_comm (Nat.log 2 _) p,Nat.mul_comm _ p] at h₁₂
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h₁₂

end A211384Rounding
#print axioms A211384Rounding.return_ramp_infinite
#print axioms A211384Rounding.ReturnRampTable.infinite
