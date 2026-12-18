import A211384Odd22Split

namespace A211384Odd22
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

def PairCross (p q : ℕ) : Prop :=
  ∃ r s z u, r.Prime ∧ s.Prime ∧ (r≠2 ∨ s≠2) ∧ (u=q-1 ∨ u=q+1) ∧
    r∣p-1 ∧ s∣u ∧ 8∣z ∧ r*s*z∣(p-1)*u ∧
    mult r (s*z)< mult r z

theorem pair_cross (hp : p.Prime) (hq : q.Prime) (hp' : 11≤p) (ho : p≤q)
    (hh : a (p*q)≤3*(a p*a q)) : PairCross p q := by
  obtain ⟨x,y,u,hx,hy,hs,hu,h₀,h₁,h₂,h₃⟩ := split hp hq hp' ho
  have hc : Cross x y 8 := by
    by_contra he
    have hi := A211384Track20.side_product hx hy (by decide : 0<8) he
    rw [h₀] at hi
    have ht := (increasing (cover hp' ho hu)).trans_le hh
    exact (pair_bound hp hq hp' ho).not_ge
      ((gain hp' ho hu h₃).trans (hi.trans (Nat.mul_le_mul_right _ ht.le)))
  obtain ⟨r,s,b,c,hr,hq',hb,hc,h⟩ := hc
  have hr₀ := (dvd_mul_right ..).trans hb
  have hs₀ := (dvd_mul_right ..).trans hc
  refine ⟨r,s,8*b*c,u,hr,hq',?_,hu,hr₀.trans h₁,hs₀.trans h₂,
    dvd_mul_of_dvd_left (dvd_mul_right ..) _,?_,h⟩
  · rcases hs with hs|hs
    · exact .inl (by rintro rfl;exact hs hr₀)
    exact .inr (by rintro rfl;exact hs hs₀)
  rw [←h₀,show r*s*(8*b*c)=r*b*(s*c)*8 by ring]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hb hc) _

theorem PairCross.decrease (h : PairCross p q) (hp : 11≤p) (ho : p≤q)
    (hl : p*q≤n) : Decrease n := by
  obtain ⟨r,s,z,u,hr,hs,h₂,hu,_,_,hz,h₀,h₁⟩ := h
  have ht := Nat.mul_pos (show 0<p-1 by omega) (show 0<u by omega)
  have hz' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos h₀ ht)
  have hv := Nat.le_of_dvd hz' hz
  exact ⟨r,s,z,hr,hs,h₂,by omega,(Nat.le_of_dvd ht h₀).trans_lt
    ((cover hp ho hu).trans_le hl),h₁⟩

theorem tight_pairs (hu : Tight n) (hp : p.Prime) (hq : q.Prime) (ho : p≤q)
    (hd : p*q∣n) : PairCross p q := by
  have hp' := A211384Odd21.tight_rough hu hp ((dvd_mul_right ..).trans hd)
  apply pair_cross hp hq (by omega) ho
  rw [hu.mul hd]
  omega

theorem tight_four (hu : Tight n) (hp : p.Prime) (hq : q.Prime) (hd : p*q∣n) :
    Cross ((p-1)/2) ((q-1)/2) 4 ∨
    ((mult 2 (p-1)=2 ∧ mult 2 (q-1)≤3) ∨
     (mult 2 (q-1)=2 ∧ mult 2 (p-1)≤3)) := by
  have hp' := A211384Odd21.tight_rough hu hp ((dvd_mul_right ..).trans hd)
  have hq' := A211384Odd21.tight_rough hu hq ((dvd_mul_left ..).trans hd)
  have h₀ := (left_bound hu.bad ((dvd_mul_left ..).trans hd)
    (hu.prime hp ((dvd_mul_right ..).trans hd)).2.1 hp (by omega) (by omega)
    hq (hu.mul hd).le).2
  have hp₀ := hp.eq_two_or_odd
  have hq₀ := hq.eq_two_or_odd
  by_cases h : 6< mult 2 (p-1)*mult 2 (q-1)
  · exact .inl (mixed_side (by omega) (by omega) (by omega : 2∣p-1)
      (by omega : 2∣q-1) h₀ (by rw [show a (2*2)=6 by decide];exact h))
  have h₁ := mult_lower (by omega : 0<p-1) 2
  have h₂ := mult_lower (by omega : 0<q-1) 2
  have h₃ := Nat.mul_le_mul_right (mult 2 (q-1)) h₁
  have h₄ := Nat.mul_le_mul_left (mult 2 (p-1)) h₂
  right
  by_cases hx : mult 2 (p-1)=2
  · exact .inl ⟨hx,by omega⟩
  have := Nat.mul_le_mul_right (mult 2 (q-1)) (by omega : 3≤ mult 2 (p-1))
  exact .inr ⟨by omega,by omega⟩

end A211384Odd22
#print axioms A211384Odd22.pair_cross
#print axioms A211384Odd22.PairCross.decrease
#print axioms A211384Odd22.tight_pairs
#print axioms A211384Odd22.tight_four
