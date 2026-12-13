import A211384Joint

/-!
# Prime earlier terms and the cost of a crossing

Write X=a(p), A=a(p+s), U=a(p−s), V=a(p−s+1). Assume p+s prime
and s²<p. If U is prime and A<2U, divisibility forces the multiplier
at p²−s² to be exactly U. Then V divides (A−1)(U+1), forcing
a nontrivial lower bound on V−U unless this step is one.
-/

namespace A211384PrimeMirror
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Joint

set_option maxHeartbeats 1200000

private theorem remove {D V W : ℕ} (hV : 0 < V) (h : V ∣ D*W) :
    V / V.gcd W ∣ D := by
  have hg := Nat.gcd_pos_of_pos_left W hV
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

theorem prime {p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (ht : (p+s).Prime) (he : a (p^2) = (a p)^2)
    (hu : (a (p-s)).Prime) (hc : a (p+s) < 2*a (p-s)) :
    a (p^2-s^2) = a (p+s)*a (p-s) ∧
    a (p-(s-1)) ∣ a (p+s-1)*(a (p-s)+1) ∧
    (a (p-(s-1)) = a (p-s)+1 ∨
      a (p-(s-1)) ≤ (a (p+s-1)-a (p-(s-1))) * (a (p-(s-1))-(a (p-s)+1))) := by
  have hs₁ : s < p := by nlinarith
  have hp3 : 3 ≤ p := by nlinarith
  have h₀ := increasing (show p-s < p by omega)
  have h₀' := increasing (show p < p+s by omega)
  obtain ⟨u,hu₀,hu₁,h₁,h₂,h₃,_⟩ := adjacent hp hp3 he hs hs' ht
  have hu₂ : a (p-s) ∣ u := by
    rcases hu.dvd_mul.mp h₃ with ha|hb
    · obtain ⟨k,hk⟩ := ha
      have hl := Nat.lt_of_mul_lt_mul_left (show a (p-s)*1 < a (p-s)*k by omega)
      have hg := Nat.mul_le_mul_left (a (p-s)) (by omega : 2 ≤ k)
      omega
    · exact hb
  have hu₃ : u=a (p-s) := by
    obtain ⟨k,hk⟩ := hu₂
    have hk₁ : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hu₀ : 0 < a (p-s)*k)
    have hk₂ := Nat.lt_of_mul_lt_mul_left (show a (p-s)*k < a (p-s)*2 by omega)
    rw [hk,show k=1 by omega,mul_one]
  subst u
  have hv : a (p-(s-1)) ∣ a (p+s-1)*(a (p-s)+1) := by
    rw [← h₂]
    apply term_dvd
    rw [Nat.pow_two_sub_pow_two]
    exact dvd_mul_left ..
  refine ⟨h₁,hv,?_⟩
  have h₄ := increasing (show p-s < p-(s-1) by omega)
  have h₅ := increasing (show p-(s-1) < p+s-1 by omega)
  rcases eq_or_lt_of_le (show a (p-s)+1 ≤ a (p-(s-1)) by omega) with h|h
  · exact Or.inl h.symm
  right
  let V := a (p-(s-1))
  let U := a (p-s)
  let B := a (p+s-1)
  let g := V.gcd (U+1)
  have hg : g ∣ V := Nat.gcd_dvd_left ..
  have hg' : g ∣ U+1 := Nat.gcd_dvd_right ..
  have hv' : V ∣ (B-V)*(U+1) := by
    rw [Nat.sub_mul]
    exact Nat.dvd_sub hv (dvd_mul_right ..)
  have hh := Nat.le_of_dvd (show 0 < B-V from Nat.sub_pos_of_lt h₅)
    (remove (show 0 < V by unfold V; omega) hv')
  have hgg := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hg hg')
  exact (Nat.div_mul_cancel hg).symm.le.trans (Nat.mul_le_mul hh hgg)

end A211384PrimeMirror
