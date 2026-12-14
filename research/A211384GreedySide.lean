import A211384GreedyProducts

/-!
# Forcing growth on both sides of a square via the same smaller product
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem scaled_rise {b d c : ℕ} (hb : 0<b) (hl : d≤c) :
    a (d*b)+(c-d)*a b≤a (c*b) := by
  induction c,hl using Nat.le_induction with
  | base => simp
  | succ c hl ih =>
    have h := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c) hb)
    rw [mult_eq c b,mult_eq (c+1) b] at h
    have h₀ := Nat.mul_le_mul_right (a b) (Nat.succ_le_iff.mpr (Nat.lt_of_mul_lt_mul_right h))
    rw [Nat.succ_mul,←mult_eq,←mult_eq] at h₀
    rw [Nat.succ_sub hl,Nat.succ_mul]
    omega

theorem two_sides {p q : ℕ} (hp₀ : 25≤p) (hu : Bad (p^2)) (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3≤q) (hl : q<p-1) (hd : q-1∣p-1) (h₂ : q∣p+1)
    (hmin : ¬Earlier (p^2)) :
    let X := a p
    let P := a (p+1)
    let Y := a (p-1)
    let H := scale p
    let E := a q
    ∃ m z r, 2≤m ∧ 0<z ∧ a (q*p)=m*E*X ∧
      a (p^2+p)=X*P*z ∧ m*E*r=P*z ∧ (p+1)/q≤r ∧
      m*E+(p-1-q)≤Y*H ∧ (P*z-(Y*H+1))*X≤cost (p^2) p := by
  intro X P Y H E
  have h₀ : q∣p^2-1 := h₂.trans (by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  have h₁ := (square_products hu hp hq hq₀ (by omega) hd h₀ hmin).1
  have h₃ : (a (p^2-1)).Coprime (a (p^2)) := by rw [hu.2.2.2.2];simp
  have h₄ := (h₃.of_dvd_left (term_dvd h₀)).of_dvd_right
    (term_dvd (show p∣p^2 from dvd_pow_self _ (by decide)))
  obtain ⟨m,hm⟩ := h₄.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right q p))
    (term_dvd (dvd_mul_left p q))
  have h₅ : 2≤m := Nat.le_of_mul_le_mul_right (show 2*(a q*a p)≤m*(a q*a p) by
    rw [mul_comm m,←hm]; exact h₁) (Nat.mul_pos (pos _ hq.pos) (pos _ hp.pos))
  have h₆ : a (q*p)=m*E*X := by rw [hm,mul_comm _ m,←mul_assoc]
  obtain ⟨z,s,_,hz,_,ha,_,hs,_,_,_,hc⟩ := forward_square hp hp₀ hu hmin
  have h₇ : (p+1)/q*(q*p)=p^2+p := by rw [←mul_assoc,Nat.div_mul_cancel h₂];ring
  have h₈ : a (p^2+p)=mult ((p+1)/q) (q*p)*a (q*p) := by
    rw [←mult_eq,h₇]
  refine ⟨m,z,mult ((p+1)/q) (q*p),h₅,hz,h₆,ha,?_,mult_lower (Nat.mul_pos hq.pos hp.pos) _,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (pos p hp.pos)
    calc
      _ = mult ((p+1)/q) (q*p)*a (q*p) := by rw [h₆];unfold X;ring
      _ = _ := by rw [←h₈,ha];unfold P;ring
  · have h₉ := (scaled_rise hp.pos hl.le).trans_lt
      (increasing (show (p-1)*p<p^2 by rw [sq];exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos))
    have h₁₀ : a (p^2)=(Y*H+1)*X := by
      rw [hu.2.2.2.2,(scale_eq hp (by omega) hu).2]
      unfold X Y H
      rw [OMA.A211384.prime_increment p (by omega) hp];ring
    rw [h₆,h₁₀,←add_mul] at h₉
    have := Nat.lt_of_mul_lt_mul_right h₉
    omega
  · change (Y*H+1)+s=P*z at hs
    rw [←hs,Nat.add_sub_cancel_left,mul_comm]
    exact hc

#print axioms two_sides
end A211384Greedy
