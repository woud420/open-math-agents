import A211384Track22Clash

/-!
# Residue restrictions on odd low doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.small_classes (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → ¬2∣x → Q 2 x≤b →
      (3∣x → ¬5∣x ∧ ¬5∣x-1) ∧
      (5∣x → x%3=2 ∧ ¬7∣x ∧ ¬7∣x-1 ∧ ¬9∣x-1) := by
  obtain ⟨u,hu⟩ := hg.odd_clash b 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨v,hv⟩ := hg.odd_clash b 5 7 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨w,hw⟩ := hg.odd_clash b 5 9 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  refine ⟨u+v+w+2,?_⟩
  intro n x h hx hn ho hc
  constructor
  · intro hd
    have hh := hu n x h (by omega) hn ho (.inl hd) hc (.inl hd)
    exact ⟨fun ht => hh (.inl ht),fun ht => hh (.inr ht)⟩
  intro hd
  have h₁ : ¬(3∣x ∨ 3∣x-1) := fun ht => hu n x h (by omega) hn ho
    (.inr hd) hc ht (.inl hd)
  have h₂ := hv n x h (by omega) hn ho (.inr hd) hc (.inl hd)
  have h₃ := hw n x h (by omega) hn ho (.inr hd) hc (.inl hd)
  exact ⟨by omega,fun ht => h₂ (.inl ht),fun ht => h₂ (.inr ht),fun ht => h₃ (.inr ht)⟩

theorem AboveTwo.five_divisors (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*(5*x)<n → ¬2∣x → Q 2 (5*x)≤b →
      ∀ d, d∣x → d%3=1 := by
  obtain ⟨u,hu⟩ := hg.small_classes b
  let m := u+2
  refine ⟨m*m+1,?_⟩
  intro n x h hx hn ho hc
  have h₀ : x%3=1 := by
    have ha := (hu n (5*x) h (by unfold m at hx;have := Nat.le_mul_of_pos_right (u+2) (by omega : 0<u+2);omega) hn (by omega) hc).2 (Nat.dvd_mul_right ..)
    omega
  have hs (t) (ht : t∣x) (hl : m≤t) : t%3=1 := by
    have hi := Nat.le_of_dvd (by omega : 0<x) ht
    have he : ¬2∣t := fun hd => ho (Nat.dvd_trans hd ht)
    have hv := Nat.le_trans (h.odd_divisor (by unfold m at hl;omega : 1<5*t)
      (by omega) (Nat.mul_dvd_mul_left 5 ht) hn) hc
    have ha := (hu n (5*t) h (by unfold m at hl;omega) (by omega) (by omega) hv).2
      (Nat.dvd_mul_right ..)
    omega
  intro d hd
  by_cases hh : m≤d
  · exact hs d hd hh
  obtain ⟨k,hk⟩ := hd
  have hl : m≤k := Nat.le_of_not_lt fun he =>
    Nat.not_lt_of_le (Nat.mul_le_mul (by omega : d≤m) (by omega : k≤m)) (by omega)
  have hh' := hs k (by rw [hk];exact Nat.dvd_mul_left ..) hl
  rw [hk,Nat.mul_mod,hh',Nat.mul_one,Nat.mod_mod] at h₀
  exact h₀

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.small_classes
#print axioms A211384Rounding.AboveTwo.five_divisors
