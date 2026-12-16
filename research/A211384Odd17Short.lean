import A211384Odd17SmallChain

/-!
# Transfer at odd scales up to 89 percent of the product
-/
namespace A211384Short.Mid.Small
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t b s c : ℕ}

theorem collect_odd (hp : 5≤p) (hr : 1<r) (hq : 0<q)
    (he : ¬Decrease (2*(p*q*r))) (hg : 0<G)
    (hc : Bridge p q r G C d k)
    (ht : 1<t) (hb : 0<b) (ho' : ¬2∣b)
    (hs : b*(p*left q d*r+t) ≤ 89*(p*q*r)/100) :
    G^k * mult b t < C^k := by
  obtain ⟨v,hv,hu,hm⟩ := hc
  let u := p*left q d*r
  let z := u/t+1
  have hz : 0<z := Nat.succ_pos _
  have h₁ : u≤z*t ∧ z*t≤u+t := by
    have hl := Nat.mul_div_le u t
    have hu' := Nat.lt_mul_div_succ u (show 0<t by omega)
    rw [mul_add,mul_one] at hu'
    rw [show z*t=t*(u/t)+t by unfold z;ring]
    omega
  have hx : 0<p*q*r := by positivity
  have h₂ : b*(z*t)<v := (Nat.mul_le_mul_left b h₁.2).trans_lt (hs.trans_lt (by omega))
  have h₃ := mono_product he hb ht hz (.inl ho') (by rw [mul_assoc];exact h₂.trans hu)
  have h₄ := Nat.mul_le_mul h₃ (increasing.monotone h₁.1)
  rw [←mult_eq] at h₄
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h₄.trans_lt (increasing h₂)) (pow_pos hg _)).trans_le hm

theorem finish_odd {P T : ℕ} (hp : 5≤p) (hr : 1<r) (hq : 0<q)
    (he : ¬Decrease (2*(p*q*r))) (hg : 0<G)
    (hc : Bridge p q r G C d k)
    (ht : 1<t) (hb : 0<b) (ho' : ¬2∣b)
    (hx : 100000*left q d≤P*q)
    (hy : 100000*t≤T*(p*q*r))
    (hm : b*(P+T)≤89000) :
    G^k * mult b t < C^k := by
  apply collect_odd hp hr hq he hg hc ht hb ho'
  have h₁ : 100000*(p*left q d*r) ≤ P*(p*q*r) := by
    convert Nat.mul_le_mul_right r (Nat.mul_le_mul_left p hx) using 1 <;> ring
  have h₂ := Nat.mul_le_mul_left b (Nat.add_le_add h₁ hy)
  rw [←mul_add,←add_mul,←mul_assoc b (P+T),mul_left_comm] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_right _ hm)
  omega

theorem to_cost_odd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp₀ : 5≤p)
    (he : ¬Decrease (2*(p*q*r))) (hv : mult 2 (p*q*r)=2)
    (ht : 1<t) (hb : 0<b) (ho' : ¬2∣b) (hi : (2*B)^k ≤ mult b t)
    (hm : ∀ G C, Bound (2*(p*q*r)) p q r G C → ¬2∣p → Bridge p q r G C s k)
    (hx : 100000*left q s≤u*q)
    (hy : 100000*t≤v*(p*q*r))
    (hw : b*(u+v)≤89000) :
    B*common p q r < cost p q r := by
  have ho : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have h₀ := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hs := finish_odd hp₀ hr.one_lt hq.pos he (common_pos hp.pos q hr.pos)
    (hm _ _ (charge hp hq hr he (by omega) hv) ho) ht hb ho' hx hy hw
  have ha := Nat.mul_le_mul_left (common p q r^k) hi
  by_contra! hc
  have hu := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hc) k
  rw [←mul_assoc 2 B,mul_pow (2*B),mul_comm ((2*B)^k)] at hu
  exact (ha.trans_lt hs).not_ge hu

end A211384Short.Mid.Small
#print axioms A211384Short.Mid.Small.to_cost_odd
