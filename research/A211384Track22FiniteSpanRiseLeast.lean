import A211384Track22FiniteSpanRiseRatio

/-!
# A square root logarithm bound for the smallest prime factor distinct from the opposite prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_log (hq : 3≤q) (hr : 0<r) (hl : q^3<r) :
    ∃ k u, 4*2^k≤q+1 ∧ 3≤u ∧ q^u<r ∧ r≤2^(4*((k+1)*u)) := by
  let k := Nat.log 2 (q+1)-2
  let u := Nat.log q (r-1)
  have hk : 2≤Nat.log 2 (q+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hu : 3≤u := Nat.le_log_of_pow_le (by omega) (by omega)
  have h₀ : 4*2^k=2^(Nat.log 2 (q+1)) := by
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_add,show 2+k=Nat.log 2 (q+1) by unfold k;omega]
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) (q+1)
  have h₂ := Nat.lt_pow_succ_log_self (by omega : 1<q) (r-1)
  rw [Nat.succ_eq_add_one] at h₂
  have h₃ := Nat.pow_log_le_self q (by have := Nat.pow_pos (show 0<q by omega) (n:=3);omega : r-1≠0)
  refine ⟨k,u,by rw [h₀];exact Nat.pow_log_le_self _ (by omega),hu,
    by unfold u;omega,?_⟩
  have h₄ : Nat.log 2 (q+1)+1=k+3 := by unfold k;omega
  have h₅ : (k+3)*(u+1)≤4*((k+1)*u) := by nlinarith
  have h₆ : q≤2^(k+3) := by rw [←h₄];omega
  exact Nat.le_trans (by unfold u;omega : r≤q^(u+1))
    (Nat.le_trans (Nat.pow_le_pow_left h₆ _) (by rw [←Nat.pow_mul];exact Nat.pow_le_pow_right (by decide) h₅))

theorem Peak.span_rise_least (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hr : 0<r) (hl : ∀ p∈z.primeFactors,p=q ∨ r≤p) (ht : q^3<r) :
    ∃ v, r≤2^(4*v) ∧ 2^(2*v^2)<z ∧ 2*v<z.primeFactors.card := by
  have hq : 3≤q := by have := h.pair.right.large;have := h.pair.odd;omega
  obtain ⟨k,u,h₀,h₁,h₂,h₃⟩ := span_rise_log hq hr ht
  have h₄ := h.span_rise_ratio hz hs hf hh hd h₀ (by omega : 0<u)
    (fun p hp=>(hl p hp).imp_right (fun he=>Nat.lt_of_lt_of_le h₂ he)) h₁
  exact ⟨_,h₃,h₄.1,h₄.2.2⟩

end A211384Rounding
#print axioms A211384Rounding.span_rise_log
#print axioms A211384Rounding.Peak.span_rise_least
