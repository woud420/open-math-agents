import A211384Track22FiniteShareTrace
import A211384Track22FiniteTieFreeEarly

/-!
# The binary common divisor after removal of an earlier term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_trace_uniform (b m k : Nat) (hb : 3≤b) :
    ∃ w, ∀ n q x j y, Prior n → w≤x → x≤n → 1<q → ¬IsPrime x →
      a (2*x)=modulus (2*x) → a (x-1)<k*(slots 2 q x+1) →
      0<y → y^8≤2*x → 0<j → j≤(2*x)^m*a y → ShareTrace 2 q x b j := by
  let r := (Nat.factorial b).log2+1
  obtain ⟨t,ht⟩ := tie_earlier_gap (k*Nat.factorial b) (m+r)
  refine ⟨t+6,?_⟩
  intro n q x j y h hx hn hq hc hm hu hy he hj hj'
  have hr := ht n (2*x) y h (by omega) hy he
  have hx' : 0<x := by omega
  have h₁ := tie_chain_power hx' (Nat.le_of_lt (Nat.lt_log2_self (n:=Nat.factorial b)))
  have h₂ := Nat.pow_le_pow_left (by omega : x≤2*x) r
  have h₃ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)
  have h₄ := Nat.mul_le_mul_left k (Nat.mul_le_mul hj' h₃)
  rw [show k*((2*x)^m*a y*(Nat.factorial b*(2*x)^r))=
      k*Nat.factorial b*(2*x)^(m+r)*a y by rw [Nat.pow_add (2*x) m r];ac_rfl] at h₄
  obtain ⟨l,hl⟩ := tie_free_exists twoPrime hx' (Nat.factorial b) (K 2 (q*x)*j)
  have hs := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (tie_share_slots (by decide : 1<2) hq hx'))
  exact hl.share_trace (share_least_two x) hq rfl hx' hb (hl.binary h (by omega) hn hc hm hq
    (Nat.factorial_pos _) hj hs (hr.weaken h₄))

theorem share_trace_peak (b m k : Nat) (hb : 3≤b) :
    ∃ w, ∀ q x j y, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<y → y^8≤2*x → 0<j → j≤(2*x)^m*a y →
      ShareTrace 2 q x b j := by
  obtain ⟨w,hw⟩ := share_trace_uniform b m k hb
  refine ⟨w+26,?_⟩
  intro q x j y h hx hs hf hu hy he hj hj'
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  exact hw _ q x j y h.before (by omega) hn hq hc
    (h.step_resets (by omega) (by omega) hs hf).2.1 hu hy he hj hj'

end A211384Rounding
#print axioms A211384Rounding.share_trace_uniform
#print axioms A211384Rounding.share_trace_peak
