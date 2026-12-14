import A211384GreedyBalanced

/-!
# Extending the two explicit formulas to prime powers of the half term
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem split_options {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 5≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hd : q-1∣d) (hd' : d∣p^2-1) (h₃ : 3∣a d/a (q-1)) :
    let K := mult 2 (q-1)
    let L := mult 2 q
    let E := a q
    (K=E+2 ∧ L=K) ∨ (K=9*E ∧ L+6=9*E) ∨ (K=L+3 ∧ balanced E) := by
  intro K L E
  obtain ⟨h₀,h₁|h₁|h₁⟩ := exact_options hp hq hq₀ he hu ha hd hd' h₃
  · exact .inl ⟨h₁.1,h₁.2.1⟩
  · let D := a (p+1)-a p
    have h₂ : a (p+1)=L*E := by rw [he];exact mult_eq ..
    have h₃' : a p+K=K*E+1 := by
      rw [OMA.A211384.prime_increment p (by omega) hp,show p-1=2*(q-1) by omega,
        mult_eq,show E=a (q-1)+1 from OMA.A211384.prime_increment q (by omega) hq]
      unfold K
      ring
    have h₄ : L+2=D+3*E := by
      have h₅ : K=L+3 := h₁.1
      rw [h₅,add_mul] at h₃'
      have := increasing (show p<p+1 by omega)
      unfold D
      omega
    have h₆ : E%2=1 := by
      have := (pair_mod hp hq he hq₀).2.2.2.2.2.2.1
      unfold E
      omega
    have h₇ : E%3=1 := by
      obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
      have := (show 3∣a 2 by decide).trans (term_dvd (show 2∣q-1 by omega))
      have h₈ := OMA.A211384.prime_increment q (by omega) hq
      unfold E
      omega
    change D^2=a (p+1)+1 at h₀
    rw [h₂] at h₀
    exact .inr (.inr ⟨h₁.1,balanced_drop h₀ h₄ (hq₀.trans (increasing.id_le q))
      (prime_multiple hq (by omega)) h₇ h₆⟩)
  exact .inr (.inl ⟨h₁.1,h₁.2.1⟩)

theorem power_pair {p q d r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 5≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hd : q-1∣d) (hd' : d∣p^2-1) (h₃ : 3∣a d/a (q-1))
    (hr : r.Prime) (hk : a q=r^k) :
    let K := mult 2 (q-1)
    let L := mult 2 q
    let E := a q
    (K=E+2 ∧ L=K) ∨ (K=9*E ∧ L+6=9*E) := by
  rcases split_options hp hq hq₀ he hu ha hd hd' h₃ with h|h|h
  · exact .inl h
  · exact .inr h
  exact False.elim (balanced_not_power h.2 hr hk)

#print axioms split_options
#print axioms power_pair
end A211384Greedy
