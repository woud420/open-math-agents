import A211384TriSelect

/-!
# Removing contributions to a modulus using the next dilation
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {n h k m p q R V b u v : ℕ}

theorem discard_factor (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (hf : u.factorization p ≤ v.factorization p) : ¬p∣missing u v := by
  intro hd
  have h₁ := hp.factorization_pos_of_dvd (missing_pos v hu).ne' hd
  have h₂ : u.gcd v*missing u v=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₃ := congrArg (fun x : ℕ => x.factorization p) h₂
  rw [Nat.factorization_mul (Nat.gcd_pos_of_pos_left _ hu).ne' (missing_pos v hu).ne',
    Nat.factorization_gcd hu.ne' hv.ne',Finsupp.add_apply,Finsupp.inf_apply,inf_eq_left.mpr hf] at h₃
  omega

/-- Each deleted prime can use its own exponent. -/
def Cut (h k m R V b : ℕ) : Prop :=
  ∀ q ∈ m.primeFactors, q≠h →
    ∃ j : ℕ, a (h*(m/q)) ∣ a m*b * missing (mult k (h*(m/q))) (V*R)^j

theorem remove_order (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (hf : u.factorization p ≤ v.factorization p) {A B j : ℕ}
    (ha : 0 < A) (hb : 0 < B)
    (hd : A ∣ B * missing u v^j) : A.factorization p ≤ B.factorization p := by
  have h₁ := discard_factor hp hu hv hf
  have h₂ := (Nat.factorization_le_iff_dvd ha.ne'
    (Nat.mul_pos hb (pow_pos (missing_pos v hu) j)).ne').mpr hd p
  rw [Nat.factorization_mul hb.ne' (pow_pos (missing_pos v hu) j).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => h₁ (hp.dvd_of_dvd_pow h)),add_zero] at h₂
  exact h₂

theorem Cut.bound (hc : Cut h k m R V b) (hh : h.Prime) (hm : 0 < m) (hn : 3 ≤ h*m)
    (hk : 0 < k) (hb : 0 < b) (ha : a (h*m)=R*M (h*m)) (he : mult k (h*m)=V) :
    M (h*m) ∣ a m*b := by
  have h₀ := Nat.mul_pos hh.pos hm
  have h₁ := pos _ h₀
  have h₂ := pos m hm
  have h₃ := Nat.mul_pos h₂ hb
  have h₄ := Nat.pos_of_mul_pos_right (show 0 < R*M (h*m) by rwa [←ha])
  have h₅ := Nat.mul_pos ((hk.trans_le (mult_lower h₀ k)).trans_eq he) h₄
  have h₆ : a (k*(h*m)) ∣ V*R*M (h*m) := by rw [mult_eq k,he,ha,mul_assoc]
  apply (Nat.factorization_le_iff_dvd (modulus_pos hn).ne' h₃.ne').mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨q,hq,hs⟩ := at_cofactor hn hp
    have ht := select_bound hn hq hs hk h₅ h₆
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    rw [←hs]
    by_cases h : q=h
    · rw [h,Nat.mul_div_cancel_left _ hh.pos]
      exact (Nat.factorization_le_iff_dvd h₂.ne' h₃.ne').mpr (dvd_mul_right ..) p
    have hd' := (hq'.dvd_mul.mp hd).resolve_left fun hd =>
      h ((Nat.prime_dvd_prime_iff_eq hq' hh).mp hd)
    obtain ⟨j,hj⟩ := hc q (Nat.mem_primeFactors.mpr ⟨hq',hd',hm.ne'⟩) h
    have hl := Nat.mul_pos hh.pos (Nat.div_pos (Nat.le_of_dvd hm hd') hq'.pos)
    rw [Nat.mul_div_assoc _ hd'] at ht ⊢
    exact remove_order hp (hk.trans_le (mult_lower hl k)) h₅ ht (pos _ hl) h₃ hj
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

theorem Cut.dvd (hc : Cut h k m R V b) (hh : h.Prime) (hm : 0 < m) (hn : 3 ≤ h*m)
    (hk : 0 < k) (hb : 0 < b) (ha : a (h*m)=R*M (h*m)) (he : mult k (h*m)=V) :
    mult h m ∣ R*b := by
  have hd := Nat.mul_dvd_mul_left R (hc.bound hh hm hn hk hb ha he)
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ hm)
  rwa [←mult_eq,ha,mul_assoc,mul_comm b]

end A211384Greedy
#print axioms A211384Greedy.Cut.bound
#print axioms A211384Greedy.Cut.dvd
