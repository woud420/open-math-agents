import A211384SplitOrder

/-!
# Incompatibility of two prime powers at a prime pair

When V=XH+1 and E=a(q) are both prime powers, the shared
prime gives V>E⁴. But P=a(p+1) divides both YV and the
product (P−Y)((P−X)H−1), bounding V strictly below E⁴.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem size_pair {X Y E P H : ℕ} (hx : X=Y+1) (ht : X<P)
    (hw : P≤X+3*E) (hh : 2≤H)
    (hd : P∣Y*(X*H+1)) : X*H+1≤12*E^2*H^2 := by
  let D := P-X
  have hD : 0<D := Nat.sub_pos_of_lt ht
  have hD' : D≤3*E := by unfold D;omega
  have h₀ : P=X+D := (Nat.add_sub_of_le ht.le).symm
  have h₁ : P∣(D+1)*(X*H+1) := by
    apply (Nat.dvd_add_right hd).mp
    rw [←add_mul,show Y+(D+1)=P by omega]
    exact dvd_mul_right ..
  have h₂ : P∣(D+1)*(D*H-1) := by
    apply (Nat.dvd_add_right h₁).mp
    have := Nat.le_mul_of_pos_left H hD
    rw [←mul_add,show X*H+1+(D*H-1)=P*H by rw [h₀,add_mul];omega]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have h₃ := Nat.le_mul_of_pos_left H hD
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) (show 0<D*H-1 by omega)) h₂
  calc
    _ ≤ P*H := by rw [h₀,add_mul];omega
    _ ≤ (D+1)*(D*H-1)*H := Nat.mul_le_mul_right _ h₄
    _ ≤ (4*E)*(3*E*H)*H := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by omega) ((Nat.sub_le ..).trans (Nat.mul_le_mul_right _ hD')))
    _ = _ := by ring

theorem upper_pair {X Y E P H : ℕ} (hx : X=Y+1) (ht : X<P)
    (hw : P≤X+3*E) (hh : 2≤H) (hs : 33*H<E)
    (hd : P∣Y*(X*H+1)) : X*H+1<E^4 := by
  have h₅ := size_pair hx ht hw hh hd
  have h₆ : 12*H^2<E^2 := by nlinarith
  rw [show E^4=E^2*E^2 by ring]
  rw [mul_comm 12,mul_assoc] at h₅
  exact h₅.trans_lt (Nat.mul_lt_mul_of_pos_left h₆ (pow_pos (by omega) 2))

theorem not_both {p q H r e s f : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) (hv : a (p^2-1)=a (p-1)*(a p*H+1))
    (hh : 0<H) (hF : 33*H≤a (q-1))
    (hr : r.Prime) (h : a p*H+1=r^e) (hs : s.Prime) (hE : a q=s^f) : False := by
  obtain ⟨hf,hg⟩ := pair_six hp hq hq₅ he
  have hr' := shares_half hp hq hq₅ he hv hh hF hr h
  have h₀ := hr'
  rw [hE] at h₀
  have h₁ := hr.dvd_of_dvd_pow h₀
  have h₂ := ((Nat.dvd_prime hs).mp h₁).resolve_left hr.ne_one
  subst s
  obtain ⟨hpar,hne⟩ := power_parity hp hq hq₅ he hv hr h
  have hr₅ : 5≤r := by
    have := hr.two_le
    by_contra! ht
    interval_cases r
    · contradiction
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hr
  have hf₀ : 0<f := by by_contra! hf';rw [show f=0 by omega,pow_zero] at hE;omega
  have hx := OMA.A211384.prime_increment p (by omega) hp
  obtain ⟨K,hK⟩ := term_dvd (show q-1∣p-1 from ⟨2,by omega⟩)
  rw [mul_comm] at hK
  have hk := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) by rw [←hK];exact pos _ (by omega))
  have h₃ := (exponent_ratio hr.one_lt hf₀ (hg.symm.trans hE) hk hh
    (by omega) (by rw [←hK,←hx,h])).2.2
  have h₄ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  rw [hv] at h₄
  have h₅ := upper_pair hx (increasing (Nat.lt_succ_self p))
    (pair_round hp hq hq₅ he).2 (by omega) (by omega) h₄
  rw [h,hE,←pow_mul] at h₅
  have h₆ := Nat.mul_le_mul_right f (show 4≤r-1 by omega)
  exact (Nat.pow_lt_pow_right hr.one_lt (show f*4<e by omega)).asymm h₅

#print axioms not_both
end A211384Split
