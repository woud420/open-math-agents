import A211384ScaleWitness

/-!
# A single short step at an aligned prime forces descent
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem short_step {q t g : ℕ} (hq : 2≤q) (ht : 2≤t) (hl : 26≤q*t)
    (h₀ : g∣a (q*(t-1))) (h₁ : g∣a (q*t-1))
    (hs : a (q*t)≤a (q*(t-1))+g+1) : Bad (q*t) := by
  have h₂ := increasing (show q*(t-1)<q*t-1 by
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right q (by omega : 0<t)
    omega)
  have h₃ := increasing (show q*t-1<q*t by omega)
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub h₁ h₀)
  have h₅ : ¬(q*t).Prime := by
    intro hp
    have h₆ := Nat.mul_le_mul_left q ht
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right q t) with h|h <;> omega
  exact ⟨by omega,h₅,by omega,by omega,by omega⟩

theorem prime_width {q t : ℕ} (ht : 3≤t) (hp : t.Prime)
    (hu : mult q t ≤ mult q (t-1)) :
    a (q*t)≤a (q*(t-1))+mult q t := by
  rw [mult_eq q t,mult_eq q (t-1),OMA.A211384.prime_increment _ ht hp,mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _

theorem aligned_step {q t : ℕ} (hq : 3≤q) (hp : q.Prime) (ht : 3≤t)
    (hl : 26≤q*t) (ha : q-1∣t-1)
    (hw : a (q*t)<a (q*(t-1))+2*a q) : Bad (q*t) := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) hp.pos)
  have h₁ : a q ∣ a (q*t)-a (q*(t-1)) :=
    Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_right ..))
  have h₂ : a (q*t)-a (q*(t-1))≤a q := by
    by_contra! hh
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.dvd_sub h₁ dvd_rfl)
    omega
  have h₃ := OMA.A211384.prime_increment _ hq hp
  have hd : q-1∣q*t-1 := by
    have := Nat.le_mul_of_pos_left t hp.pos
    have hh := dvd_add (dvd_mul_right (q-1) t) ha
    rw [Nat.sub_mul,one_mul] at hh
    rwa [show q*t-1=q*t-t+(t-1) by omega]
  exact short_step (by omega) (by omega) hl (term_dvd (ha.trans (dvd_mul_left ..)))
    (term_dvd hd) (by omega)

theorem aligned_descent {q t b e N : ℕ} (hq : 3≤q) (hp : q.Prime) (ht : t.Prime)
    (hl : 26≤q*t) (ha : q-1∣t-1) (hb : 2≤b) (hi : b<t) (he : t≤e)
    (hw : a (q*e)≤a (q*b)+a b) (hs : mult q b<2*a q) (hn : q*t<N) :
    ∃ i<N, Bad i := by
  have h := decline (show 0<b by omega) (show b≤e by omega) hp.pos hw
  have h₀ := prime_width (by omega) ht (h (t-1) t (by omega) (by omega) he)
  have h₁ := h b t le_rfl hi.le he
  exact ⟨q*t,hn,aligned_step hq hp (by omega) hl ha (by omega)⟩

end A211384Scale
#print axioms A211384Scale.short_step
#print axioms A211384Scale.prime_width
#print axioms A211384Scale.aligned_step
#print axioms A211384Scale.aligned_descent
