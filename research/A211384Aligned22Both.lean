import A211384Aligned22Prime

/-!
# A prime exponent on either side forces descent or a prime semiproduct
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem prime_upper (h : Aligned n p q l V) (hv : (V+1).Prime) :
    (l+1).Prime ∧ 101<l+1 ∧ V=a l ∧ V+1=a (l+1) ∧ a n=a (l+1)*a p ∧
      Decrease n := by
  obtain ⟨hp,hl,_⟩ := h.limits
  have h₀ := (show 3≤l+1 by omega).trans (increasing.id_le (l+1))
  have h₁ := ((Nat.dvd_prime hv).mp h.quotients.2.2.2.2.1).resolve_left (by omega)
  have h₂ : (l+1).Prime := by
    by_contra! hh
    obtain ⟨d,hd,h₃,h₄⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤l+1)).mp hh
    have h₅ := increasing h₄
    have := h₃.trans (increasing.id_le d)
    exact ((Nat.dvd_prime hv).mp ((term_dvd hd).trans h.quotients.2.2.2.2.1)).elim
      (by omega) (by omega)
  have h₃ := OMA.A211384.prime_increment _ (by omega : 3≤l+1) h₂
  rw [Nat.add_sub_cancel] at h₃
  have h₄ : 101<l+1 := by
    by_contra! hh
    have ha := small_growth (show 3≤l+1 by omega) hh (by omega : 600≤p)
    rw [←h.first,h.top,h₁,mul_comm (a p)] at ha
    omega
  refine ⟨h₂,h₄,by omega,h₁.symm,by rw [h.top,h₁,mul_comm],?_⟩
  by_contra he
  have hh := (h.prime_square_or_decrease h₂ he).1
  rw [h₁,sq] at hh
  have := Nat.le_of_mul_le_mul_left (show (V+1)*(V+1)≤(V+1)*1 by omega) (by omega)
  omega

theorem upper_power_prime (h : Aligned n p q l V) (hr : r.Prime)
    (hk : k.Prime) (hs : a n=r^k) :
    (l+1).Prime ∧ 101<l+1 ∧ a (l+1)=r ∧ 3∣k-1 ∧ a p=r^(k-1) ∧ Decrease n := by
  obtain ⟨h₀,h₁,h₂⟩ := h.upper_prime_exponent hr hs hk
  obtain ⟨h₃,h₄,_,h₅,_,h₆⟩ := h.prime_upper (h₀.symm ▸ hr)
  exact ⟨h₃,h₄,h₅.symm.trans h₀,h₁,h₂,h₆⟩

theorem prime_exponent_either (h : Aligned n p q l V)
    (hr : r.Prime) (hk : k.Prime) (hs : a n=r^k ∨ a (n-1)=r^k) :
    Earlier n ∨ Decrease n := by
  rcases hs with hs|hs
  · exact .inr (h.upper_power_prime hr hk hs).2.2.2.2.2
  exact .inl (h.prime_power_lower hr hk hs).2

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_upper
#print axioms A211384Reflect19.Aligned.upper_power_prime
#print axioms A211384Reflect19.Aligned.prime_exponent_either
