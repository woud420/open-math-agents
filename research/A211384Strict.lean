import A211384Prefix
import A211384Research

/-!
# A strict product gap at small factors of A211384

Suppose a(pq)=a(p)a(q) at odd primes p<q and a(p)|a(q).
The term at pq−p is then exactly a(p)(a(q)−1), leaving an interval
of value length a(p). For p=5,7,13 the divisibilities near both ends
of the interval are incompatible.
-/

namespace A211384Strict
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

theorem product {p q : ℕ} (hp : 1 < p) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hd : a p ∣ a q) :
    a p * a q ≤ a (p*q) ∧
      (a p * a q = a (p*q) → a (p*q-p) = a p * (a q-1)) := by
  have h1 : 0 < p := by omega
  have hq' := OMA.A211384.prime_increment _ hq3 hq
  have hc : (a p).Coprime (a (q-1)) := by
    apply Nat.coprime_of_dvd
    intro l hl hlp hlq
    have hh := hlp.trans hd
    rw [hq'] at hh
    exact hl.not_dvd_one ((Nat.dvd_add_right hlq).mp hh)
  have hlow : a p * (a q-1) ∣ a (p*q-p) := by
    rw [hq',Nat.add_sub_cancel,show p*q-p=p*(q-1) by rw [Nat.mul_sub,mul_one]]
    exact hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))
  have hpq : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt h1
  have hp' := positive p h1
  have hq'' := positive q hq.pos
  have hlt := increasing (show p*q-p < p*q by omega)
  have h0 := positive (p*q-p) (by omega)
  have hlow' := Nat.le_of_dvd h0 hlow
  have hup : a p * a q ≤ a (p*q) := by
    obtain ⟨k,hk⟩ := term_dvd (show p ∣ p*q from dvd_mul_right ..)
    have hlt' := Nat.lt_of_mul_lt_mul_left (show a p*(a q-1)<a p*k by omega)
    rw [hk]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨hup,fun he => ?_⟩
  have hdiv := term_dvd (show p ∣ p*q-p from Nat.dvd_sub (dvd_mul_right ..) dvd_rfl)
  obtain ⟨k,hk⟩ := hdiv
  have hlt' := Nat.lt_of_mul_lt_mul_left (show a p*k<a p*a q by omega)
  exact le_antisymm (hk.le.trans (Nat.mul_le_mul_left _ (by omega))) hlow'

theorem endpoint {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p < q)
    (hd : a p ∣ a q) (hd' : a (p-1) ∣ a q-1) (he : a p * a q = a (p*q)) :
    p-1 ∣ q-1 := by
  have h := (product (by omega : 1 < p) hq (by omega) hd).2 he
  have hpp := OMA.A211384.prime_increment p hp3 hp
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have hh := positive p (by omega)
  have hq0 := positive (q-1) (by omega)
  let k := (p*q)%(p-1)
  have hkle : k < p-1 := Nat.mod_lt _ (by omega)
  have hk0 : 0 < k := by
    by_contra! h0
    have hdq : p-1 ∣ p*q := Nat.dvd_of_mod_eq_zero (show k=0 by omega)
    have hdq' : p-1 ∣ q := by
      have hm := Nat.dvd_sub hdq (dvd_mul_right (p-1) q)
      rw [Nat.sub_mul,one_mul,show p*q-(p*q-q)=q by
        have : q ≤ p*q := Nat.le_mul_of_pos_left _ (by omega)
        omega] at hm
      exact hm
    rcases (Nat.dvd_prime hq).mp hdq' with h'|h' <;> omega
  have hqp : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hleft := increasing (show p*q-p < p*q-k by omega)
  have hright := increasing (show p*q-k < p*q by omega)
  have hint : a p*(a q-1) < a (p*q-k) := h ▸ hleft
  have hdv : a (p-1) ∣ a (p*q-k) := term_dvd (show p-1 ∣ p*q-k from
    ⟨(p*q)/(p-1),by have hv := Nat.mod_add_div (p*q) (p-1); unfold k; omega⟩)
  have hdiff := Nat.dvd_sub hdv (dvd_mul_of_dvd_right hd' (a p))
  have hsum : a p*a q = a p*(a q-1)+a p := by
    rw [hq',Nat.add_sub_cancel,mul_add,mul_one]
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hint) hdiff
  have hkeq : a (p*q-k)+1=a (p*q) := by omega
  have hk1 : k=1 := by
    by_contra hne
    have h1 := increasing (show p*q-k < p*q-1 by omega)
    have h2 := increasing (show p*q-1 < p*q by omega)
    omega
  have hd' : p-1 ∣ p*q-1 := by
    exact ⟨(p*q)/(p-1),by have hv := Nat.mod_add_div (p*q) (p-1); unfold k at hk1; omega⟩
  have hm := Nat.dvd_sub hd' (dvd_mul_right (p-1) q)
  rw [Nat.sub_mul,one_mul,show p*q-1-(p*q-q)=q-1 by
    have : q ≤ p*q := Nat.le_mul_of_pos_left _ (by omega); omega] at hm
  exact hm

private theorem width {x y z k h : ℕ} (hk : h ≤ k) (hl : x < y)
    (hu : y < z) (hw : z=x+h) (hx : k ∣ x) (hy : k ∣ y) : False := by
  have hdiv := Nat.dvd_sub hy hx
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hdiv
  omega

private theorem not_square {p v : ℕ} (hp : 1 < p) (hd : p ∣ v)
    (he : p*p ∣ p*(v-1)) (hv : 0 < v) : False := by
  have h := Nat.dvd_of_mul_dvd_mul_left (show 0 < p by omega) he
  have hh := Nat.dvd_sub hd h
  rw [show v-(v-1)=1 by omega] at hh
  exact hp.ne' (Nat.dvd_one.mp hh)

private theorem third {q : ℕ} (hq : 7 < q) (h : 12 ∣ q-1) (h' : ¬ 36 ∣ q-1) :
    9 ∣ 7*q-1 ∨ 9 ∣ 7*q-4 := by
  let k := (q-1)/36
  have hk : q=36*k+13 ∨ q=36*k+25 := by unfold k; omega
  rcases hk with hk|hk
  · exact Or.inl ⟨28*k+10,by omega⟩
  exact Or.inr ⟨28*k+19,by omega⟩

private theorem five_aux {q : ℕ} (hq : q.Prime) (hpq : 5 < q) (hd : 7 ∣ a q) (heven : 2 ∣ a q-1) :
    7 * a q < a (5*q) := by
  have hd' : a 5 ∣ a q := by rw [show a 5 = 7 by decide]; exact hd
  have hq' := OMA.A211384.prime_increment _ (by omega) hq
  have h6 : a 4 ∣ a q-1 := by
    have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd
      (show 2 ∣ q-1 by obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega); omega))
    rw [show a 4 = 6 by decide]
    omega
  obtain ⟨hh,h⟩ := product (by decide : 1 < 5) hq (by omega) hd'
  rw [show a 5 = 7 by decide] at hh h
  apply lt_of_le_of_ne hh
  intro he
  have hl := h he
  have h4 := endpoint Nat.prime_five (by decide) hq hpq hd' h6
    (by rw [show a 5 = 7 by decide]; exact he)
  have h9 := (show 9 ∣ a 20 by rw [← exact_entries 20 (by decide) (by decide)]; decide +kernel).trans (term_dvd (show 20 ∣ 5*q-5 by omega))
  have h49 : ¬ 8 ∣ q-1 := by
    intro h8
    have hv := (show 49 ∣ a 40 by rw [← exact_entries 40 (by decide) (by decide)]; decide +kernel).trans (term_dvd (show 40 ∣ 5*q-5 by omega))
    have hp := positive q hq.pos
    omega
  have h8 := (show 9 ∣ a 8 by decide).trans (term_dvd (show 8 ∣ 5*q-1 by omega))
  have h1 := increasing (show 5*q-5 < 5*q-1 by omega)
  have h2 := increasing (show 5*q-1 < 5*q by omega)
  have hp := positive q hq.pos
  omega

private theorem seven_aux {q : ℕ} (hq : q.Prime) (hpq : 7 < q)
    (hd : 13 ∣ a q) (heven : 12 ∣ a q-1) :
    13 * a q < a (7*q) := by
  have hd' : a 7 ∣ a q := by rw [show a 7 = 13 by decide]; exact hd
  have hq' := OMA.A211384.prime_increment _ (by omega) hq
  have h6 : a 6 ∣ a q-1 := by rw [show a 6 = 12 by decide]; exact heven
  obtain ⟨hh,h⟩ := product (by decide : 1 < 7) hq (by omega) hd'
  rw [show a 7 = 13 by decide] at hh h
  apply lt_of_le_of_ne hh
  intro he
  have hl := h he
  have h4 := endpoint Nat.prime_seven (by decide) hq hpq hd' h6
    (by rw [show a 7 = 13 by decide]; exact he)
  have hw : a (7*q) = a (7*q-7)+13 := by omega
  have h24 := (show 24 ∣ a 42 by
    rw [← exact_entries 42 (by decide) (by decide)]; decide +kernel).trans
    (term_dvd (show 42 ∣ 7*q-7 by omega))
  have h1 := increasing (show 7*q-7 < 7*q-1 by omega)
  have h2 := increasing (show 7*q-1 < 7*q by omega)
  have h12 : 12 ∣ q-1 := by
    by_contra h'
    have hv := (show 24 ∣ a 12 by decide).trans (term_dvd (show 12 ∣ 7*q-1 by omega))
    exact width (by decide : 13 ≤ 24) h1 h2 hw h24 hv
  have h20 := (show 20 ∣ a 84 by
    rw [← exact_entries 84 (by decide) (by decide)]; decide +kernel).trans
    (term_dvd (show 84 ∣ 7*q-7 by omega))
  have h36 : 36 ∣ q-1 := by
    by_contra h'
    have h9 : 9 ∣ 7*q-1 ∨ 9 ∣ 7*q-4 := third hpq h12 h'
    rcases h9 with h9|h9
    · have hv := (show 20 ∣ a 9 by decide).trans (term_dvd h9)
      exact width (by decide : 13 ≤ 20) h1 h2 hw h20 hv
    · have hv := (show 20 ∣ a 9 by decide).trans (term_dvd h9)
      have h3 := increasing (show 7*q-7 < 7*q-4 by omega)
      have h4 := increasing (show 7*q-4 < 7*q by omega)
      exact width (by decide : 13 ≤ 20) h3 h4 hw h20 hv
  have hv := (show 169 ∣ a 252 by
    rw [← exact_entries 252 (by decide) (by decide)]; decide +kernel).trans
    (term_dvd (show 252 ∣ 7*q-7 by omega))
  rw [hl] at hv
  exact not_square (by decide) hd hv (positive q hq.pos)

private theorem thirteen_aux {q : ℕ} (hq : q.Prime) (hpq : 13 < q)
    (hd : 25 ∣ a q) (heven : 24 ∣ a q-1) :
    25 * a q < a (13*q) := by
  have hd' : a 13 ∣ a q := by rw [show a 13 = 25 by decide]; exact hd
  have hq' := OMA.A211384.prime_increment _ (by omega) hq
  have h6 : a (13-1) ∣ a q-1 := by rw [show a (13-1) = 24 by decide]; exact heven
  obtain ⟨hh,h⟩ := product (by decide : 1 < 13) hq (by omega) hd'
  rw [show a 13 = 25 by decide] at hh h
  apply lt_of_le_of_ne hh
  intro he
  have hl := h he
  have h4 := endpoint (by decide : Nat.Prime 13) (by decide) hq hpq hd' h6
    (by rw [show a 13 = 25 by decide]; exact he)
  have hwidth : a (13*q)=a (13*q-13)+25 := by omega
  have h72 := (show 72 ∣ a 156 by
    rw [← exact_entries 156 (by decide) (by decide)]; decide +kernel).trans
    (term_dvd (show 156 ∣ 13*q-13 by omega))
  have h1 := increasing (show 13*q-13 < 13*q-1 by omega)
  have h2 := increasing (show 13*q-1 < 13*q by omega)
  have h8 : 8 ∣ q-1 := by
    by_contra h'
    have hv := (show 18 ∣ a 8 by decide).trans (term_dvd (show 8 ∣ 13*q-1 by omega))
    have hw := (show 24 ∣ a 12 by decide).trans (term_dvd (show 12 ∣ 13*q-1 by omega))
    exact width (by decide : 25 ≤ 72) h1 h2 hwidth h72 (by clear * - hv hw; omega)
  have hv := (show 125 ∣ a 104 by
    rw [← exact_entries 104 (by decide) (by decide)]; decide +kernel).trans
    (term_dvd (show 104 ∣ 13*q-13 by omega))
  rw [hl] at hv
  have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 25)
    (show 25*5 ∣ 25*(a q-1) from hv)
  have h5 : 5 ∣ a q := (by decide : 5 ∣ 25).trans hd
  have hpos := positive q hq.pos
  clear * - hh h5 hpos
  omega

private theorem prev_dvd {q r t : ℕ} (h : a q=r^t) : r-1 ∣ a q-1 := by
  rw [h]
  simpa using Nat.pow_sub_one_dvd_pow_sub_one r (one_dvd t)

theorem five {q t : ℕ} (hq : q.Prime) (hpq : 5 < q) (h : a q=7^t) :
    7 * a q < a (5*q) := by
  have ht : t ≠ 0 := by
    intro h0
    rw [h0,pow_zero] at h
    have : q ≤ a q := increasing.id_le q
    omega
  exact five_aux hq hpq (by rw [h]; exact dvd_pow_self _ ht)
    ((by decide : 2 ∣ 7-1).trans (prev_dvd h))

theorem seven {q t : ℕ} (hq : q.Prime) (hpq : 7 < q) (h : a q=13^t) :
    13 * a q < a (7*q) := by
  have ht : t ≠ 0 := by
    intro h0
    rw [h0,pow_zero] at h
    have : q ≤ a q := increasing.id_le q
    omega
  exact seven_aux hq hpq (by rw [h]; exact dvd_pow_self _ ht) (prev_dvd h)

theorem thirteen {q t : ℕ} (hq : q.Prime) (hpq : 13 < q) (h : a q=5^t) :
    25 * a q < a (13*q) := by
  have hq' := OMA.A211384.prime_increment _ (by omega) hq
  have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd
    (show 2 ∣ q-1 by obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega); omega))
  have he : Even t := by
    rcases Nat.even_or_odd t with he|ho
    · exact he
    have hm : 1 ≡ 5^t [MOD 3] := (Nat.modEq_iff_dvd'
      (Nat.one_le_pow _ _ (by decide))).mpr (by rw [← h,hq',Nat.add_sub_cancel]; exact h3)
    have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    rw [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,show (5:ZMod 3) = -1 by decide,
      ho.neg_pow,one_pow] at hv
    exact False.elim ((by decide : (1:ZMod 3) ≠ -1) hv)
  obtain ⟨k,hk⟩ := he
  rw [hk,← two_mul,pow_mul,show (5:ℕ)^2=25 by decide] at h
  have ht : k ≠ 0 := by
    intro h0
    rw [h0,pow_zero] at h
    have : q ≤ a q := increasing.id_le q
    omega
  exact thirteen_aux hq hpq (by rw [h]; exact dvd_pow_self _ ht) (prev_dvd h)

end A211384Strict
