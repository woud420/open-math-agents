import A211384WideTiltGap

/-!
# Descent from the exact half-interval at width X²

The endpoints for any divisor c of j=(p−1)/2 give a second test
with target 2X^e and width 2X, including all intermediate points
indexed by pc+t with 1≤t≤c.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2200000

theorem odd_of_square {p : ℕ} (hp : p.Prime) (hp' : 3≤p)
    (hs : a (p^2)=a (p^2-1)+1) : Odd (a p) := by
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  have hd : 4∣p^2-1 := by
    refine ⟨t^2+t,?_⟩
    rw [ht,add_sq,one_pow,Nat.add_sub_cancel]
    ring
  have he := (show 2∣a 4 by decide).trans (term_dvd hd)
  have h₀ : a p∣a (p^2) := term_dvd (dvd_pow_self _ (by decide : 2≠0))
  rw [Nat.odd_iff]
  by_contra h
  have h₁ : 2∣a p := by omega
  have h₂ := h₁.trans h₀
  omega

theorem arc_descent :
    ∀ᶠ p : ℕ in atTop, ∀ j e Q : ℕ, p.Prime → p-1=2*j → 11≤e →
      a (p^2)=a (p^2-1)+1 → 0<Q → Q*a (p*j)+2*a p=2*(a p)^e →
      Arc p j e Q → ∀ c t : ℕ, c∣j → 2≤c → 0<t → t≤c →
      let A := 2*(a p)^e
      let W := 2*a p
      let x := a (p*c)
      let y := a (p*c+t)
      Flat A W x y ∨ Forced A W x y := by
  filter_upwards [eventually_ge_atTop (2^20),L_atTop.eventually
    (eventually_ge_atTop (2*(heightThreshold (1/1000):ℝ)))]
    with p hp ht j e Q hpr hj he hs hQ h₀ h c t hc hc₀ ht₀ ht' A W x y
  have hx₀ := pos p hpr.pos
  have hx : 2^20≤a p := le_trans hp (increasing.id_le _)
  have h₁ : L (a p) ≤ L A := lmono hx₀ ((Nat.le_self_pow (by omega : e≠0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
  change 2*(heightThreshold (1/1000):ℝ)≤L (a p) at ht
  have h₂ : a p∣x := term_dvd (dvd_mul_right ..)
  have h₃ : 2*a p≤x := by
    obtain ⟨u,hu⟩ := h₂
    have hl : a p<x := increasing (show p<p*c by
      have := Nat.mul_le_mul_left p hc₀
      omega)
    have hu₀ : 2≤u := by
      by_contra! h'
      have := Nat.mul_le_mul_left (a p) (show u≤1 by omega)
      rw [mul_one] at this
      omega
    rw [hu,mul_comm (a p)]
    exact Nat.mul_le_mul_right _ hu₀
  obtain ⟨i,hi⟩ := hc
  have hi₀ : 0< i := Nat.pos_of_mul_pos_left (show 0<c*i by omega)
  have hi₁ : i*(p*c)=p*j := by rw [hi];ring
  have hi₂ : p*j< i*(p*c+t) := by
    rw [mul_add,hi₁]
    have : 0< i*t := by positivity
    omega
  have hi₃ : i*(p*c+t)≤p*j+j := by
    rw [mul_add,hi₁]
    have := Nat.mul_le_mul_left i ht'
    rw [mul_comm i c,←hi] at this
    omega
  obtain ⟨E,hE,_,h₄,_⟩ := h _ hi₂.le hi₃
  have h₅ := Nat.mul_lt_mul_of_pos_left (increasing hi₂) hQ
  obtain ⟨u,hu⟩ := term_dvd (dvd_mul_left (p*c) i)
  obtain ⟨v,hv⟩ := term_dvd (dvd_mul_left (p*c+t) i)
  rw [hi₁] at hu
  have ho := odd_of_square hpr (by omega) hs
  refine scaled_gap (u:=Q*u) (v:=Q*v) he hx ho h₃ h₂ (increasing (by omega)) hE
    (by omega) ?_ ?_ (by linarith only [h₁,ht])
  · dsimp [x]
    rw [mul_left_comm,←hu]
    exact h₀
  dsimp [y]
  rw [mul_left_comm,←hv]
  exact h₄

#print axioms arc_descent
end A211384Wide
