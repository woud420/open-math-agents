import A211384SuperTripleDualSaturate

/-!
# Exact endpoint values at saturation

The singleton quotients divide nine times the opposite terms after
division by four, and thus their gcd can be only three or nine.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q n t : ℕ}

theorem sharp (hp : p.Prime) (hq : q.Prime) (hl : 5≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3)
    (hprev : ∀ t, 8≤t → t<p*q → 4≤Q 2 t) (hg : (a p).gcd (a q)=4) :
    4*a (2*(p*q))=9*(a p*a q) ∧ 4*a (p*q)=3*(a p*a q) ∧
    Q 2 (p*q)=3 ∧ 16*a p < 9*a q ∧ 4*a q ≤ 9*a p := by
  have hm := Nat.mul_le_mul hl (show 5≤q by omega)
  have hw : Q 2 (p*q)<Q 2 (p*q-1) := by
    have := hprev (p*q-1) (by omega) (by omega)
    omega
  have h₀ := Nat.mul_lt_mul_of_pos_left ho hp.pos
  rw [←sq] at h₀
  have h₁ := Nat.mul_le_mul_right (a (p^2))
    (hprev (p^2) (by rw [sq];exact (show 8≤5*5 by decide).trans (Nat.mul_le_mul hl hl)) h₀)
  rw [mul_Q] at h₁
  have h₂ := (Nat.mul_le_mul_left 4 (Plateau.square (by omega) hp)).trans_lt
    (h₁.trans_lt (increasing (by omega : 2*(p^2)<2*(p*q))))
  have h₃ := (semi_cap hp hq hv hw).1
  rw [hg] at h₃
  have h₄ := (Plateau.square (by omega) hq).trans
    (increasing.monotone (show q^2≤2*(p*q) by rw [sq,←mul_assoc];exact Nat.mul_le_mul_right _ hu))
  have bound : 16*a p < 9*a q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a p)
    rw [mul_left_comm,mul_left_comm (a p) 9,←sq]
    omega
  have bound' : 4*a q ≤ 9*a p := by
    apply Nat.le_of_mul_le_mul_right _ (apos hq.pos)
    rw [mul_assoc,mul_assoc,←sq]
    omega
  obtain ⟨c,hc⟩ := Nat.lcm_dvd (term_dvd (dvd_mul_right p q)) (term_dvd (dvd_mul_left q p))
  have h₅ : 4*a (p*q)=c*(a p*a q) := by
    rw [hc,←mul_assoc,←hg,Nat.gcd_mul_lcm,mul_comm]
  have h₆ : c≤3 := by
    suffices c<4 by omega
    apply Nat.lt_of_mul_lt_mul_left (a:=(a p).lcm (a q))
    have hstep : a (p*q)≤a (p*q-1)+M (p*q) := by
      have hr : a (p*q)=(a (p*q-1)/M (p*q)+1)*M (p*q) := recurrence _ (by omega)
      rw [add_mul,one_mul] at hr
      have := Nat.div_mul_le_self (a (p*q-1)) (M (p*q))
      omega
    have hh := Nat.mul_le_mul_right (a (p*q-1)) (hprev (p*q-1) (by omega) (by omega))
    rw [mul_Q] at hh
    have hi := increasing (by omega : 2*(p*q-1)<2*(p*q))
    have hj := Nat.mul_le_mul_right (a (p*q)) hv
    rw [mul_Q] at hj
    have := Nat.le_of_dvd (Nat.lcm_pos (apos hp.pos) (apos hq.pos)) (semi_lcm hp hq)
    omega
  have h₇ : 4*a (2*(p*q))=Q 2 (p*q)*c*(a p*a q) := by
    rw [mul_assoc,←h₅,mul_left_comm (Q 2 (p*q)),mul_Q]
  have h₈ : 6<Q 2 (p*q)*c := by
    by_contra! h
    have ht := Nat.mul_le_mul_right (a p*a q) h
    have hh := Nat.mul_le_mul_left (a p) bound'
    rw [mul_left_comm,mul_left_comm (a p) 9,←sq] at hh
    omega
  have h₉ : c=3 ∧ Q 2 (p*q)=3 := by
    have := Nat.mul_le_mul_right c hv
    have := Nat.mul_le_mul_left (Q 2 (p*q)) h₆
    omega
  rw [h₉.2,h₉.1] at h₇
  exact ⟨h₇,by rwa [h₉.1] at h₅,h₉.2,bound,bound'⟩

theorem mutual_gcd (hp : p.Prime) (hq : q.Prime) (hl : 5≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3)
    (hprev : ∀ t, 8≤t → t<p*q → 4≤Q 2 t) (hg : (a p).gcd (a q)=4) :
    4*Q 2 p∣9*a q ∧ 4*Q 2 q∣9*a p ∧
    ((Q 2 p).gcd (Q 2 q)=3 ∨ (Q 2 p).gcd (Q 2 q)=9) := by
  have hb := (sharp hp hq hl ho hu hv hprev hg).1
  have h₁ : 4*Q 2 p∣9*a q := by
    apply Nat.dvd_of_mul_dvd_mul_right (apos hp.pos)
    rw [mul_assoc,mul_Q,mul_assoc,mul_comm (a q),←hb]
    exact Nat.mul_dvd_mul_left 4 (term_dvd (Nat.mul_dvd_mul_left 2 (dvd_mul_right ..)))
  have h₂ : 4*Q 2 q∣9*a p := by
    apply Nat.dvd_of_mul_dvd_mul_right (apos hq.pos)
    rw [mul_assoc,mul_Q,mul_assoc,←hb]
    exact Nat.mul_dvd_mul_left 4 (term_dvd (Nat.mul_dvd_mul_left 2 (dvd_mul_left ..)))
  have h₃ : 4*(Q 2 p).gcd (Q 2 q) ∣ 9*(a p).gcd (a q) := by
    rw [←Nat.gcd_mul_left 9]
    exact Nat.dvd_gcd ((Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_right ..)).trans h₂)
      ((Nat.mul_dvd_mul_left 4 (Nat.gcd_dvd_left ..)).trans h₁)
  rw [hg,mul_comm 9] at h₃
  have h₄ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) h₃
  have h₅ := Nat.dvd_gcd (three_at hp (by omega)) (three_at hq (by omega))
  refine ⟨h₁,h₂,?_⟩
  have h₆ := Nat.le_of_dvd (by decide : 0<9) h₄
  generalize (Q 2 p).gcd (Q 2 q)=x at h₄ h₅ h₆ ⊢
  interval_cases x <;> omega

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.sharp
#print axioms SuperGrowth.Triple.Dual.mutual_gcd
