import A211384GreedyMixedDescent

/-!
# Equality for a repeated factor produces a unit step
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem square_exact_unit {p : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (he : a (p^2)=a p^2) : a (p^2)=a (p^2-1)+1 := by
  have h₀ := exact_start hp hp₀ he
  have h₁ := OMA.A211384.prime_increment p hp₀ hp
  have h₂ : p*(p-1)<p^2-1 := by
    have := Nat.le_mul_of_pos_left p hp.pos
    rw [Nat.mul_sub,mul_one,sq]
    omega
  have h₃ := increasing h₂
  have h₄ := increasing (show p^2-1<p^2 by omega)
  have h₅ : p^2-1=(p+1)*(p-1) := by
    rw [Nat.add_mul,one_mul,Nat.mul_sub,mul_one,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  have h₆ := term_dvd (show p-1∣p^2-1 by rw [h₅];exact dvd_mul_left ..)
  have h₇ := term_dvd (dvd_mul_left (p-1) p)
  have h₈ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) (Nat.dvd_sub h₆ h₇)
  rw [h₀] at h₃ h₈
  rw [he,sq (a p)] at h₄ ⊢
  have h₉ : a p*a p=a (p-1)*a p+a p := by rw [←add_one_mul,h₁]
  omega

theorem prime_exact_large {p : ℕ} (hp : p.Prime) (he : a (p*p)=a p*a p) : 7≤p := by
  by_contra! h
  interval_cases p <;> first | exact (by decide : ¬ Nat.Prime _) hp | revert he;decide +kernel

theorem mixed_square {n b p : ℕ} (hu : Bad n) (hb : b∣a (n-1)) {l : Links}
    (hs : Linked n l) (he : index l=n) (hc : Common b l) (hz : surplus l≤b)
    {r : Links} (h : l.Perm (r++[(p,p-1),(p,p-1)]))
    (hp : p.Prime) (ht : p*p<n) : Bad (p*p) ∧ Earlier n := by
  have h₁ := (short_product hu hb hs he hc hz).2.2 r _ h
  simp only [base,index,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₁
  have hp₀ : 3≤p := by
    have := hp.two_le
    by_contra! hsmall
    have h₂ := (short_product hu hb hs he hc hz).2.1 (p,p-1) (by
      apply h.mem_iff.mpr
      simp)
    have : p=2 := by omega
    subst p
    exact (by decide : a 2≠a (2-1)+1) h₂.2
  rw [←OMA.A211384.prime_increment p hp₀ hp] at h₁
  have h₂ := prime_exact_large hp h₁.symm
  have h₃ : 26≤p*p := by nlinarith
  have h₄ : p<p*p := by nlinarith
  have h₅ : ¬(p*p).Prime :=
    fun hx => ((Nat.dvd_prime hx).mp (dvd_mul_right p p)).elim (by omega) (by omega)
  have h₆ : Bad (p*p) :=
    ⟨by omega,h₅,by omega,by omega,by
      rw [←sq]
      exact square_exact_unit hp hp₀ (by rw [sq,sq,h₁])⟩
  exact ⟨h₆,p*p,ht,h₆⟩

#print axioms square_exact_unit
#print axioms mixed_square
end A211384Greedy
