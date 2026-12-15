import A211384ScaleShort

/-!
# Loss at every changing multiplier in a short interval at a square
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem gap_price {p q c H : ℕ} (hp : 3≤p) (hc : p-1=q*c) (hh : 0<H)
    (ha : a (p^2-1)=a (p-1)*(a p*H+1))
    (hd : mult q (c*(p+1)) < mult q (c*p)) :
    a (c*p)*a (c*(p+1)) < a p^2*(H*(a (c*(p+1))-a (c*p))) := by
  have h₀ : 0<q*c := by omega
  have h₁ := Nat.pos_of_mul_pos_left h₀
  have h₂ : q*(c*(p+1))=p^2-1 := by
    rw [←mul_assoc,←hc,mul_comm]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  have h₃ := price (Nat.mul_pos h₁ (show 0<p by omega))
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h₁) (Nat.pos_of_mul_pos_right h₀) hd
  have h₄ : a (p^2-1)≤a p^2*H := by
    rw [ha,sq,mul_assoc]
    have h₅ := increasing (show p-1<p by omega)
    have h₆ : a (p-1)≤a p*H := h₅.le.trans (Nat.le_mul_of_pos_right _ hh)
    have h₇ := Nat.mul_le_mul_right (a p*H) (show a (p-1)+1≤a p from h₅)
    rw [add_mul,one_mul] at h₇
    rw [mul_add,mul_one]
    omega
  rw [h₂] at h₃
  rw [←mul_assoc]
  exact h₃.trans_le (Nat.mul_le_mul_right _ h₄)

theorem high_cost (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c H : ℕ, q^401≤p → p-1=q*c → 0<H →
      a (p^2-1)=a (p-1)*(a p*H+1) →
      a (c*(p+1))-a (c*p)≤p^D*a p →
      mult q (c*(p+1)) < mult q (c*p) →
      (p^D)^4*a p^2<H*(a (c*(p+1))-a (c*p)) := by
  filter_upwards [ends D,eventually_ge_atTop 3] with p hw hp q c H hq hc hh ha hs hd
  obtain ⟨h₀,h₁⟩ := hw q c hq hc hs
  apply Nat.lt_of_mul_lt_mul_left (a:=a p^2)
  apply lt_of_le_of_lt _ (gap_price hp hc hh ha hd)
  exact (show a p^2*((p^D)^4*a p^2)=(p^D*a p)^2*(p^D*a p)^2 by ring).trans_le
    (Nat.mul_le_mul h₀.le h₁.le)

theorem no_change (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c H : ℕ, q^401≤p → p-1=q*c → 0<H →
      a (p^2-1)=a (p-1)*(a p*H+1) →
      a (p^2-1)≤a (p*(p-1))+a (c*(p+1)) →
      a (c*(p+1))-a (c*p)≤p^D*a p →
      H*(a (c*(p+1))-a (c*p))≤(p^D)^4*a p^2 →
      mult q (c*p)=mult q (c*(p+1)) := by
  filter_upwards [high_cost D,eventually_ge_atTop 3] with p h hp q c H hq hc hh ha ht hs hb
  have h₀ : 0<q*c := by omega
  have h₁ := Nat.pos_of_mul_pos_left h₀
  have h₂ : q*(c*(p+1))=p^2-1 := by
    rw [←mul_assoc,←hc,mul_comm]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  have h₃ : q*(c*p)=p*(p-1) := by rw [←mul_assoc,←hc,mul_comm]
  by_contra he
  apply hb.not_gt
  exact h q c H hq hc hh ha hs (signed_change (Nat.mul_pos h₁ (by omega))
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h₁)
    (Nat.pos_of_mul_pos_right h₀) (by rwa [h₂,h₃]) he)

end A211384Scale
#print axioms A211384Scale.gap_price
#print axioms A211384Scale.high_cost
#print axioms A211384Scale.no_change
