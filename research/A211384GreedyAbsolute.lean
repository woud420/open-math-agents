import A211384GreedyReduce

/-!
# An absolute bound for the normalized predecessor in the small regime
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem absolute {p q : ℕ} (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) :
    let r := missing (a q) (a (p-1))
    let H := scale p
    let G := a q-a (q-1)
    let c := (a q).gcd (a (q-1))
    budget q H r≤a (q-1) →
      H≤5 ∧ r∣c ∧ r∣H+1 ∧ G≤4*r ∧ (4≤H → G=r ∧ c=r) := by
  intro r H G c hs
  obtain ⟨hh,hv⟩ := scale_eq hp (by omega) hu
  obtain ⟨hr,hE,_,hcp⟩ := missing_factor hq he hv
  have h₀ := increasing (show q-1<q by omega)
  have hr' : r<a q := ((budget_ge hq hr).trans hs).trans_lt h₀
  obtain ⟨d,t,hd,_,ht,hy,hp',h,h',hb⟩ := transfer hp hq he hv hh hr hr' hE hs
  have hc : c∣G := Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have h₁ : a (p+1)∣a (p-1)*(a p*H+1) := by
    rw [←hv]
    exact term_dvd (by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have h₂ : a q=c*(a (q-1)/c)+G := by
    rw [Nat.mul_div_cancel' (show c∣a (q-1) from Nat.gcd_dvd_right ..)]
    exact (Nat.add_sub_of_le h₀.le).symm
  have h₃ : c∣a (p-1) := (Nat.gcd_dvd_right ..).trans
    (term_dvd (show q-1∣p-1 from ⟨2,by omega⟩))
  have h₄ : a q∣a (p+1) := term_dvd (by rw [he];exact dvd_mul_left ..)
  obtain ⟨hrc,hrh⟩ := cancel hr hd (pos _ (by omega)) rfl h₂ h₃ h₄ hy hp'
    (by rw [OMA.A211384.prime_increment p (by omega) hp]) h₁ h
  obtain ⟨h₅,h₆,h₇⟩ := reduce hd ht hr (Nat.sub_pos_of_lt h₀) hh hc hrc hcp h h' hb
  exact ⟨h₅,hrc,hrh,h₆,h₇⟩

theorem dichotomy {p q : ℕ} (hp : p.Prime) (hq : 26≤q) (he : p+1=2*q)
    (hn : ¬q.Prime) (hu : Bad (p^2)) :
    let r := missing (a q) (a (p-1))
    let H := scale p
    Earlier (p^2) ∨ a (q-1)<budget q H r ∨
      (H≤5 ∧ r≤6 ∧ a q-a (q-1)≤16 ∧ (4≤H → 2≤r ∧ a q-a (q-1)=r)) := by
  intro r H
  by_cases h : a (q-1)<budget q H r
  · exact .inr (.inl h)
  obtain ⟨h₀,_,h₁,h₂,h₃⟩ := absolute hp (by omega) he hu (le_of_not_gt h)
  have h₄ : r≤H+1 := Nat.le_of_dvd (Nat.succ_pos _) h₁
  have h₅ := missing_pos (a (p-1)) (pos q (by omega))
  change 0<r at h₅
  by_cases hh : 4≤H
  · have h₆ : a q-a (q-1)=r := (h₃ hh).1
    by_cases he' : r=1
    · have h₇ := increasing (show q-1<q by omega)
      exact .inl ⟨q,lt_of_lt_of_le (show q<p by omega) (Nat.le_self_pow (by decide) _),
        by omega,hn,by omega,by omega,by omega⟩
    change H≤5 at h₀
    exact .inr (.inr ⟨h₀,by omega,by omega,fun _ => ⟨by omega,h₆⟩⟩)
  change a q-a (q-1)≤4*r at h₂
  exact .inr (.inr ⟨h₀,by omega,by omega,fun h => absurd h hh⟩)

#print axioms dichotomy
end A211384Greedy
