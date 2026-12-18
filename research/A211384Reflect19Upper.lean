import A211384Reflect19EdgeGain
import A211384ProngClimb

/-!
# The last possible location near twice the first prime

At the exceptional identity with 2d−1=pq and p≤q≤2p,
one has q≤2p−5. Equality forces either p−1=2s or p−2=3s
to be a jump by a factor exceeding 12/5, with s composite.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t k : ℕ}

theorem reset_above_two (ht : 3 ≤ t) (hj : 2*a (t-1)<a t) : a t=M t := by
  have h₀ := greedy _ ht
  obtain ⟨b,hb⟩ := modulus_dvd ht
  have hb' : 0<b := Nat.pos_of_mul_pos_left (by rw [←hb];exact pos _ (by omega))
  have h₁ : b=1 := by
    by_contra! hh
    have := Nat.mul_le_mul_left (M t) (show 2≤b by omega)
    omega
  rwa [h₁,mul_one] at hb

theorem at_small_prime (hk : k=2 ∨ k=3) (hs : 5 ≤ s) (hj : 2*a (k*s-1)<a (k*s)) :
    a (k*s)=M (k*s) ∧ ¬s.Prime ∧ (∀ r t, Nat.Prime r → k*s≠r^t) := by
  have ht := Nat.mul_le_mul (show 2≤k by omega) hs
  have h₀ := reset_above_two (by omega) hj
  refine ⟨h₀,?_,A211384Prong.no_power (by omega) (by omega)⟩
  intro h
  have h₁ := semi_upper (show k.Prime by rcases hk with rfl|rfl <;> decide) h
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (pos k (by omega)) (pos s h.pos))
    (h₁.trans (Nat.lcm_dvd_mul ..))
  have h₃ := Nat.mul_le_mul_right (a (s-1)) (mult_lower (show 0<s-1 by omega) k)
  rw [←mult_eq] at h₃
  have h₄ := h₃.trans (increasing.monotone (show k*(s-1)≤k*s-1 by rw [Nat.mul_sub,mul_one];omega))
  have h₅ := OMA.A211384.prime_increment s (by omega) h
  have h₇ := (show 6≤a 4 by decide).trans (increasing.monotone (show 4 ≤ s-1 by omega))
  rcases hk with rfl|rfl
  · rw [show a 2=3 by decide] at h₂;omega
  rw [show a 3=4 by decide] at h₂;omega

def Forced (k s : ℕ) : Prop := ¬s.Prime ∧ a (k*s)=M (k*s) ∧
  12*a (k*s-1)<5*a (k*s) ∧ (∀ r t, Nat.Prime r → k*s≠r^t)

theorem forced (hk : k=2 ∨ k=3) (hs : 5 ≤ s) (hj : 12*a (k*s-1)<5*a (k*s)) :
    Forced k s := by
  obtain ⟨h₀,h₁,h₂⟩ := at_small_prime hk hs (by omega)
  exact ⟨h₁,h₀,hj,h₂⟩

theorem upper_limit (hd : 3≤d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime) (he : 2*d-1=p*q)
    (ho : p≤q) (hh : q≤2*p) :
    q≤2*p-5 ∧ (q=2*p-5 →
      p%24=11 ∧ q%24=17 ∧ (Forced 2 ((p-1)/2) ∨ Forced 3 ((p-2)/3))) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := edge_large hd hu hv ha
  have h₃ := (comparable (by omega) h₀ h₁ h₂ hp hq he ho hh).2
  have h₄ := (reset_factors hd hu hv ha).1
  have h₅ := (semiprime_floor hd hu hv ha hp hq he ho).1
  have h₇ : p*q%24=19 := by omega
  rw [Nat.mul_mod] at h₇
  have h₈ : ¬2∣q := by
    intro h
    have := dvd_mul_of_dvd_right h p
    omega
  have h₉ : q≠2*p-3 := by
    intro h
    have := no_one_mod (by omega) h₀ h₁ h₂ hp hq he
    exact this.2 ⟨2,by omega⟩
  refine ⟨by omega,fun he' => ?_⟩
  have h₁₀ : p%24=11 ∧ q%24=17 := by
    have hh : ∀ i : Fin 24, (i.val*((2*i.val+19)%24))%24=19 → i.val=11 := by decide
    rw [show q%24=(2*(p%24)+19)%24 by omega] at h₇
    have := hh ⟨p%24,Nat.mod_lt _ (by decide)⟩ h₇
    change p%24=11 at this
    omega
  have h₁₁ := divisor_growth (by omega) h₀ h₁ h₂ hp hq he (show 0<p-3 by omega)
    (by omega) ⟨2,by omega⟩
  have hg := (before_gcd hd hu hv ha hp hq he).1
  have h₁₂ := Nat.mul_le_mul_right (a (p-3)) (show 25≤5*(a p).gcd (a q) by omega)
  have h₁₃ := OMA.A211384.prime_increment p (by omega) hp
  have h₁₄ : p-3≤a (p-3) := increasing.id_le (p-3)
  refine ⟨h₁₀.1,h₁₀.2,?_⟩
  rcases lt_or_ge (12*a (p-2)) (5*a (p-1)) with h|h
  · left
    apply forced (by decide) (by omega)
    rwa [show 2*((p-1)/2)=p-1 by omega,show p-1-1=p-2 by omega]
  right
  apply forced (by decide) (by omega)
  rw [show 3*((p-2)/3)=p-2 by omega,show p-2-1=p-3 by omega]
  omega

end A211384Reflect19
#print axioms A211384Reflect19.at_small_prime
#print axioms A211384Reflect19.upper_limit
