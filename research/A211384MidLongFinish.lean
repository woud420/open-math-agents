import A211384MidLongLinks

/-!
# Transfer of a quotient into a chain of intervals
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t b s c : ℕ}

theorem collect (hp : 101≤p) (hr : 1<r) (hq : 0<q)
    (he : ¬Decrease (2*(p*q*r))) (hg : 0<G)
    (hc : Bridge p q r G C d k)
    (ht : 1<t) (hb : 0<b)
    (hs : b*(p*left q d*r+2*t) ≤ 98*(p*q*r)/100) :
    G^k * mult b t < C^k := by
  obtain ⟨v,hv,hu,hm⟩ := hc
  let u := p*left q d*r
  let z := 2*((u+t)/(2*t))+1
  have hz : 0<z := by unfold z;omega
  have h₀ : ¬2∣z := by unfold z;omega
  have h₁ : u≤z*t ∧ z*t≤u+2*t := by
    have hl := Nat.mul_div_le (u+t) (2*t)
    have hu' := Nat.lt_mul_div_succ (u+t) (show 0<2*t by omega)
    rw [mul_add,mul_one] at hu'
    rw [show z*t=2*t*((u+t)/(2*t))+t by unfold z;ring]
    omega
  have hx : 0<p*q*r := by positivity
  have h₂ : b*(z*t)<v := (Nat.mul_le_mul_left b h₁.2).trans_lt (hs.trans_lt (by omega))
  have h₃ := mono_product he hb ht hz (.inr h₀) (by rw [mul_assoc];exact h₂.trans hu)
  have h₄ := Nat.mul_le_mul h₃ (increasing.monotone h₁.1)
  rw [←mult_eq] at h₄
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h₄.trans_lt (increasing h₂)) (pow_pos hg _)).trans_le hm

theorem finish {P T : ℕ} (hp : 101≤p) (hr : 1<r) (hq : 0<q)
    (he : ¬Decrease (2*(p*q*r))) (hg : 0<G)
    (hc : Bridge p q r G C d k)
    (ht : 1<t) (hb : 0<b)
    (hx : 100000*left q d≤P*q)
    (hy : 100000*(2*t)≤T*(p*q*r))
    (hm : b*(P+T)≤98000) :
    G^k * mult b t < C^k := by
  apply collect hp hr hq he hg hc ht hb
  have h₁ : 100000*(p*left q d*r) ≤ P*(p*q*r) := by
    convert Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hx) using 1 <;> ring
  have h₂ := Nat.mul_le_mul_left b (Nat.add_le_add h₁ hy)
  rw [←mul_add,←add_mul,←mul_assoc b (P+T),mul_left_comm] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_right _ hm)
  omega

end A211384Short.Mid
#print axioms A211384Short.Mid.collect
#print axioms A211384Short.Mid.finish
