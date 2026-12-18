import A211384Track21InteriorFull

/-!
# Exact powers of the doubling quotient at any mixed lower cofactor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

private theorem mixed_power_step (hd : 0< d) (x y : ℕ) :
    mult (x*y) d=mult x (y*d)*mult y d := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hd)
  rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←mult_eq]

theorem mixed_power (h : Aligned n p q l V) (he : ¬Decrease n)
    (hc : 2≤c) (ho : ¬2∣c) (hl : 2^j*c=l) (hi : i≤j) :
    mult (2^i) (q-p) = mult 2 (q-p)^i := by
  have hd := Nat.sub_pos_of_lt h.order
  induction i with
  | zero => rw [pow_zero,pow_zero,mult,one_mul,Nat.div_self (pos _ hd)]
  | succ i ih =>
    rw [pow_succ',pow_succ',mixed_power_step hd,ih (by omega)]
    by_cases hh : j≤1
    · rw [show i=0 by omega,pow_zero,one_mul]
    have h₀ : 4∣l := by rw [←hl];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2≤j by omega)) _
    have h₁ : 2*2^(j-1)*c=l := by rw [←pow_succ',Nat.sub_add_cancel (by omega),hl]
    rw [mixed_constant h he h₀ hc ho h₁ (pow_dvd_pow 2 (by omega : i≤j-1))]

theorem mixed_value (h : Aligned n p q l V) (he : ¬Decrease n)
    (hc : 2≤c) (ho : ¬2∣c) (hl : 2^j*c=l) :
    V = mult c (q-p)*mult 2 (q-p)^j := by
  have hd := Nat.sub_pos_of_lt h.order
  have hx : c∣l := (dvd_mul_left ..).trans (dvd_of_eq hl)
  have hy : 2^j∣l := (dvd_mul_right ..).trans (dvd_of_eq hl)
  rw [←mixed_power h he hc ho hl (le_refl j),←h.odd_factor he hx ho hy,
    ←mixed_power_step hd,mul_comm c,hl,(width_start h he).low]

theorem mixed_all (h : Aligned n p q l V) (he : ¬Decrease n)
    (hc : 2≤c) (ho : ¬2∣c) (hl : 2^j*c=l) (hx : x∣l) (hy : y∣l)
    (ht : x*y∣l) :
    mult (x*y) (q-p)=mult x (q-p)*mult y (q-p) := by
  have hd := Nat.sub_pos_of_lt h.order
  obtain ⟨a,b,hb,ha⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_of_dvd_of_pos hx h.size).ne' 2
    Nat.prime_two.ne_one
  obtain ⟨s,r,hr,hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_of_dvd_of_pos hy h.size).ne' 2
    Nat.prime_two.ne_one
  have ht' : 2^(a+s)*(b*r)∣l := by rw [pow_add,show 2^a*2^s*(b*r)=x*y by rw [ha,hs];ring];exact ht
  have has : a+s≤j := by
    by_contra! hh
    have ht'' := (pow_dvd_pow 2 (show j+1≤a+s by omega)).trans ((dvd_mul_right ..).trans ht')
    rw [pow_succ,←hl] at ht''
    exact ho (Nat.dvd_of_mul_dvd_mul_left (by positivity) ht'')
  have hstep (u v : ℕ) (hu : u≤j) (hv : ¬2∣v) (ht : 2^u*v∣l) :
      mult (2^u*v) (q-p)=mult 2 (q-p)^u*mult v (q-p) := by
    rw [mul_comm (2^u),mixed_power_step hd,
      h.odd_factor he ((dvd_mul_left ..).trans ht) hv ((dvd_mul_right ..).trans ht),
      mixed_power h he hc ho hl hu,mul_comm]
  rw [ha,hs,show 2^a*b*(2^s*r)=2^(a+s)*(b*r) by rw [pow_add];ring,
    hstep _ _ has (fun hh => (Nat.prime_two.dvd_mul.mp hh).elim hb hr) ht',
    hstep _ _ (by omega : a≤j) hb (ha ▸ hx),hstep _ _ (by omega : s≤j) hr (hs ▸ hy),
    mixed_power_step hd b r,h.odd_factor he ((dvd_mul_left ..).trans (ha ▸ hx)) hb
      ((dvd_mul_left ..).trans (hs ▸ hy)),pow_add]
  ring

end A211384Track20
#print axioms A211384Track20.mixed_power
#print axioms A211384Track20.mixed_value
#print axioms A211384Track20.mixed_all
