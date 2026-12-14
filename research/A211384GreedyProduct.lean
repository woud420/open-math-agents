import A211384GreedyRight

/-!
# Descending to an earlier product of two prime indices
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem previous_multiple {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (hl : q<p) (hd : q-1∣p-1) (h : a (q*p)≤a q*a p) :
    a (q*(p-1))=a q*a (p-1) := by
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  have h₂ := increasing (show q<p-1 from ((show q≤p-1 by omega).lt_or_eq.resolve_right
    (by obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
        obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
        omega)))
  have h₃ : (a (q-1)).Coprime (a p) :=
    (show (a (p-1)).Coprime (a p) by rw [h₀];simp).of_dvd_left (term_dvd hd)
  have h₄ := Nat.le_of_dvd (pos _ (Nat.mul_pos (show 0<q-1 by omega) hp.pos))
    (h₃.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have h₅ := h₄.trans_lt (increasing (show (q-1)*p < q*(p-1) by
    rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_left p hq.pos
    omega))
  have h₆ := (increasing (Nat.mul_lt_mul_of_pos_left (show p-1<p by omega) hq.pos)).trans_le h
  obtain ⟨k,hk⟩ := term_dvd (dvd_mul_left (p-1) q)
  rw [h₀,mul_add,mul_one] at h₅ h₆
  rw [mul_comm (a (p-1))] at hk
  have h₇ : a (q-1)<k := Nat.lt_of_mul_lt_mul_right
    (show a (q-1)*a (p-1)<k*a (p-1) by omega)
  have h₈ : k<a q+1 := Nat.lt_of_mul_lt_mul_right
    (show k*a (p-1)<(a q+1)*a (p-1) by rw [add_mul,one_mul];omega)
  rwa [show k=a q by omega] at hk

theorem product_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3≤q)
    (hl : q<p) (hd : q-1∣p-1) (h : a (q*p)=a q*a p) :
    a (q*p)=a (q*p-1)+1 := by
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  have h₂ : q-1∣q*p-1 := by
    have := Nat.le_mul_of_pos_left p hq.pos
    rw [show q*p-1=(q-1)*p+(p-1) by rw [Nat.sub_mul,one_mul];omega]
    exact dvd_add (dvd_mul_right ..) hd
  have h₃ := increasing (show q*(p-1)<q*p-1 by
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right q hp.pos
    omega)
  rw [previous_multiple hp hq hq₀ hl hd h.le] at h₃
  have h₄ := increasing (show q*p-1<q*p by have := Nat.mul_pos hq.pos hp.pos;omega)
  have h₅ : a (q*p)=a q*a (p-1)+a q := by rw [h,h₀,mul_add,mul_one]
  have h₆ := (term_dvd hd).trans (dvd_mul_left (a (p-1)) (a q))
  have h₇ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) (Nat.dvd_sub (term_dvd h₂) h₆)
  omega

#print axioms product_unit
end A211384Greedy
