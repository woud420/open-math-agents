import A211384EdgeUniversalReset
import A211384Reflect19Exclusion

/-!
# A large jump at a semiprime predecessor forces large common divisors

Suppose 6 divides a(n), a(n)=a(n−1)+1 and 5a(n−2)<4a(n−1).
If n−1=pq with p,q prime, then g=gcd(a(p),a(q)) is 5 modulo 6.
Replacing either or both of p,q by their predecessors forces a gcd
strictly larger than 5g/4.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {H J s t : ℕ}

theorem near_gcd (hs : 0<s) (ht : 0<t) (hl : s*t≤n-2)
    (hj : 5*a (n-2)<4*a (n-1)) :
    5*a s*a t < 4*(a s).gcd (a t)*a (n-1) := by
  have h₀ := Nat.le_of_dvd (pos _ (Nat.mul_pos hs ht))
    (Nat.lcm_dvd (term_dvd (dvd_mul_right s t)) (term_dvd (dvd_mul_left t s)))
  have h₁ := Nat.mul_le_mul_left 5 (h₀.trans (increasing.monotone hl))
  have h₂ := Nat.mul_lt_mul_of_pos_left (h₁.trans_lt hj)
    (Nat.gcd_pos_of_pos_left (a t) (pos s hs))
  rw [mul_left_comm, Nat.gcd_mul_lcm] at h₂
  simpa only [mul_comm,mul_assoc,mul_left_comm] using h₂

private theorem weak_growth (hx : 5≤X) (hg : 5≤G)
    (he : G*U=X*Y) (hl : 5*(X-1)*Y<4*H*U) : G<H := by
  have h := Nat.mul_lt_mul_of_pos_left hl (show 0<G by omega)
  have h₁ : G*(4*H*U)=4*H*(X*Y) := by rw [←he];ring
  rw [h₁] at h
  by_contra! hh
  have h₂ := Nat.mul_le_mul hh (show 4*X≤5*(X-1) by omega)
  have h₃ := Nat.mul_le_mul_right Y h₂
  nlinarith only [h,h₃]

private theorem large_row (hx : 0<X) (hy : X%3=1) (hg : G%6=5) (hh : G<H)
    (hd : G*H∣X) (ho : ¬2∣X) : 11*G≤X := by
  have hp : 0<G := by omega
  have hl := Nat.le_of_dvd hx hd
  obtain ⟨k,hk⟩ := (dvd_mul_right G H).trans hd
  have hk' : H≤k := Nat.le_of_mul_le_mul_left (by rwa [←hk]) hp
  have hk'' := congrArg (·%6) hk
  rw [Nat.mul_mod,hg] at hk''
  exact hk ▸ (by
    rw [mul_comm 11]
    exact Nat.mul_le_mul_left G (by omega))

private theorem strong_growth (hx : 11*G≤X) (hy : 11*G≤Y) (hg : G%6=5)
    (he : G*U=X*Y) (hl : 5*(X-1)*(Y-1)<4*J*U) : 5*G<4*J := by
  have h := Nat.mul_lt_mul_of_pos_left hl (show 0<G by omega)
  have h₁ : G*(4*J*U)=4*J*(X*Y) := by rw [←he];ring
  rw [h₁] at h
  have h₂ : 5*G*(X+Y)≤X*Y := by
    nlinarith only [Nat.mul_le_mul_right X (show 10*G≤Y by omega),
      Nat.mul_le_mul_right Y (show 10*G≤X by omega)]
  have h₃ : (X-1)*(Y-1)+(X+Y)=X*Y+1 := by
    rw [show X=X-1+1 by omega,show Y=Y-1+1 by omega]
    simp only [Nat.add_sub_cancel]
    ring
  by_contra! hh
  have h₄ : 4*J+1≤5*G := by omega
  have h₅ := Nat.mul_le_mul_right (X*Y) h₄
  nlinarith only [Nat.mul_le_mul_left G (show (X-1)*(Y-1)+(X+Y)≥X*Y by omega),h,h₂,h₅]


private theorem prime_data (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) :
    let g := (a p).gcd (a q)
    5≤p ∧ 5≤a p ∧ g%6=5 ∧ a p%3=1 ∧ ¬2∣a p ∧ g*a (n-1)=a p*a q := by
  intro g
  obtain ⟨h₀,_,h₁⟩ := reset_of_jump hn hu h₆ hj
  rw [he] at h₀
  have h₂ := Nat.gcd_mul_lcm (a p) (a q)
  rw [←(semi_exact hp hq h₀).1,←he] at h₂
  have h₃ := h₁.of_dvd_left (term_dvd (show p∣n-1 by rw [he];exact dvd_mul_right ..))
  have h₄ : 5 ≤ p := by
    have := hp.two_le
    by_contra! h
    interval_cases p
    · exact (by decide : ¬(a 2).Coprime 6) h₃
    · exact (by decide : ¬(a 3).Coprime 6) h₃
    · exact (by decide : ¬Nat.Prime 4) hp
  have h₅ : ¬2∣a p := fun h =>
    absurd (Nat.eq_one_of_dvd_coprimes h₃ h (by decide)) (by decide)
  have h₇ : ¬2∣g := fun h => h₅ (h.trans (Nat.gcd_dvd_left ..))
  have h₈ := residue_three hu (by omega) hp hq he (G:=g) (b:=1) (by rw [one_mul];exact h₂)
  have h₉ : ¬2∣p := fun h => hp.ne_one (by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h;omega)
  exact ⟨h₄,(show 5≤a 5 by decide).trans (increasing.monotone h₄),
    by omega,odd_prime_mod hp h₉,h₅,h₂⟩

private theorem first_split (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) :
    let g := (a p).gcd (a q)
    let h := (a p).gcd (a (q-1))
    g.Coprime h ∧ g*h∣a p ∧ 11*g≤a p := by
  intro g h
  obtain ⟨_,_,hg,h₀,h₁,h₂⟩ := prime_data hn hu h₆ hj hp hq he
  obtain ⟨hq',hy,_⟩ := prime_data hn hu h₆ hj hq hp (by rw [he,mul_comm])
  have h₃ : (a q).Coprime (a (q-1)) := by
    rw [OMA.A211384.prime_increment q (by omega) hq];simp
  have h₄ : g.Coprime h := (h₃.of_dvd_left (Nat.gcd_dvd_right (a p) _)).of_dvd_right
    (Nat.gcd_dvd_right (a p) _)
  have h₅ := h₄.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
  refine ⟨h₄,h₅,large_row (pos p hp.pos) h₀ hg ?_ h₅ h₁⟩
  have h₇ := near_gcd hp.pos (show 0<q-1 by omega) (by
    rw [Nat.mul_sub,mul_one];have := hp.pos;omega) hj
  have h₈ : a (q-1)=a q-1 := by
    rw [OMA.A211384.prime_increment q (by omega) hq,Nat.add_sub_cancel]
  rw [h₈] at h₇
  apply weak_growth hy (by unfold g;omega) (U:=a (n-1)) (Y:=a p)
  · rw [mul_comm (a q)];exact h₂
  unfold h
  rw [h₈]
  simpa only [mul_comm,mul_assoc,mul_left_comm] using h₇


theorem near_split (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hs : p-1 ≤ s) (ht : q-1 ≤ t) (hl : s*t≤n-2) :
    5*(a p).gcd (a q)<4*(a s).gcd (a t) := by
  obtain ⟨hp',_,hg,_,_,h₂⟩ := prime_data hn hu h₆ hj hp hq he
  have hq' := (prime_data hn hu h₆ hj hq hp (by rw [he,mul_comm])).1
  have hx := (first_split hn hu h₆ hj hp hq he).2.2
  have hy := (first_split hn hu h₆ hj hq hp (by rw [he,mul_comm])).2.2
  rw [Nat.gcd_comm] at hy
  have h₀ := near_gcd (show 0<s by omega) (show 0<t by omega) hl hj
  apply strong_growth hx hy hg h₂
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 5 ?_) ?_) h₀
  · rw [OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    exact increasing.monotone hs
  rw [OMA.A211384.prime_increment q (by omega) hq,Nat.add_sub_cancel]
  exact increasing.monotone ht

theorem all_splits (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) :
    let g := (a p).gcd (a q)
    let h := (a p).gcd (a (q-1))
    let k := (a (p-1)).gcd (a q)
    let j := (a (p-1)).gcd (a (q-1))
    g%6=5 ∧ 11*g≤a p ∧ 5*g<4*h ∧ 5*g<4*k ∧ 5*g<4*j ∧
      g.Coprime h ∧ g*h∣a p ∧ k.Coprime j ∧ k*j∣a (p-1) := by
  intro g h k j
  obtain ⟨hg,h₀,h₁⟩ := first_split hn hu h₆ hj hp hq he
  obtain ⟨_,_,h₂,_⟩ := prime_data hn hu h₆ hj hp hq he
  have h₃ := hp.two_le
  have h₄ := hq.two_le
  have h₅ : (a q).Coprime (a (q-1)) := by
    rw [OMA.A211384.prime_increment q (by
      have := (prime_data hn hu h₆ hj hq hp (by rw [he,mul_comm])).1
      omega) hq];simp
  have h₇ : k.Coprime j := (h₅.of_dvd_left (Nat.gcd_dvd_right (a (p-1)) _)).of_dvd_right
    (Nat.gcd_dvd_right (a (p-1)) _)
  have h₈ : (p-1)*q≤n-2 := by rw [Nat.sub_mul,one_mul];omega
  refine ⟨h₂,h₁,near_split hn hu h₆ hj hp hq he (Nat.sub_le p 1) le_rfl ?_,
    near_split hn hu h₆ hj hp hq he le_rfl (Nat.sub_le q 1) h₈,
    near_split hn hu h₆ hj hp hq he le_rfl le_rfl
      ((Nat.mul_le_mul_left (p-1) (Nat.sub_le q 1)).trans h₈),
    hg,h₀,h₇,h₇.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)⟩
  rw [Nat.mul_sub,mul_one];omega

end A211384Reflect19
#print axioms A211384Reflect19.near_gcd
#print axioms A211384Reflect19.near_split
#print axioms A211384Reflect19.all_splits
