import A211384GreedySmall

/-!
# Descent from prime squares to composite half indices
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem half {p q H : ℕ} (hp : p.Prime) (hq : 3≤q) (he : p+1=2*q)
    (hv : a (p^2-1)=a (p-1)*(a p*H+1)) (hh : 4≤H)
    (hE : a q∣a (p-1)) (hs : budget q H 1≤a (q-1)) :
    a q=a (q-1)+1 := by
  have hq' : q≤a q := increasing.id_le q
  obtain ⟨d,t,hd,_,ht,_,_,h,h',h''⟩ := transfer hp hq he hv (by omega)
    (by decide : 0<1) (by omega) (by simpa) hs
  simp only [one_mul,mul_one] at h h' h''
  have h₁ := increasing (show q-1<q by omega)
  have h₂ := small (Nat.sub_pos_of_lt h₁) hd ht hh
    (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)) h h' h''
  omega

theorem half_descent {p q H : ℕ} (hp : p.Prime) (hq : 26≤q)
    (hn : ¬q.Prime) (he : p+1=2*q)
    (hv : a (p^2-1)=a (p-1)*(a p*H+1)) (hh : 4≤H)
    (hE : a q∣a (p-1)) (hs : budget q H 1≤a (q-1)) :
    Earlier (p^2) :=
  ⟨q,lt_of_lt_of_le (show q<p by omega) (Nat.le_self_pow (by decide) _),
    by omega,hn,by omega,by omega,half hp (by omega) he hv hh hE hs⟩

#print axioms half_descent
end A211384Greedy
