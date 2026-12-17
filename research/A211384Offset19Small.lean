import A211384Offset19Family

/-!
# Adjacent increments at a divisor of an odd unit step

When the predecessor is divisible by six, one neighbour of every
odd divisor has term divisible by six. The corresponding jump must
be a unit modulo six. Modulo twelve the sign of the cofactor
determines which jump to use.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}


private theorem step {i : ℕ} (hi : 26≤ i) (ht : i<n) (hc : ¬i.Prime)
    (he : ¬Earlier n) : a (i-1)+2≤a i := by
  have hs := increasing (show i-1< i by omega)
  by_contra! hh
  exact he ⟨i,ht,by omega,hc,by omega,by omega,by omega⟩

private theorem mod_three (h : 2∣i) : 3∣a i :=
  (by decide +kernel : 3∣a 2).trans (term_dvd h)

private theorem mod_six (h : 4∣i) : 6∣a i :=
  (by decide +kernel : 6∣a 4).trans (term_dvd h)

private theorem mod_twelve (h : 6∣i) : 12∣a i :=
  (by decide +kernel : 12∣a 6).trans (term_dvd h)

private theorem split_six (h : x*y%6=1) :
    x%6=y%6 ∧ (y%6=1 ∨ y%6=5) := by
  have table : ∀ i j : Fin 6, i.val*j.val%6=1 →
      i.val=j.val ∧ (j.val=1 ∨ j.val=5) := by decide
  rw [Nat.mul_mod] at h
  exact table ⟨x%6,by omega⟩ ⟨y%6,by omega⟩ h

private theorem split_twelve (h : x*y%12=1) :
    x%12=y%12 ∧ (y%12=1 ∨ y%12=5 ∨ y%12=7 ∨ y%12=11) := by
  have table : ∀ i j : Fin 12, i.val*j.val%12=1 →
      i.val=j.val ∧ (j.val=1 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11) := by decide
  rw [Nat.mul_mod] at h
  exact table ⟨x%12,by omega⟩ ⟨y%12,by omega⟩ h

theorem adjacent_nine (h : Bad n) (he : ¬Earlier n)
    (hs : 6∣a (n-1)) (hd : n=k*v) (ho : v%2=1)
    (hv : 26≤v) (ht : v+1<n) (hc : ¬v.Prime) :
    a (v-1)+9≤a (v+1) ∧
    ((v%12=5 ∨ v%12=7) → a (v-1)+12≤a (v+1)) := by
  have h₀ : mult k v*a v%6=1 := by rw [←mult_eq,←hd,h.2.2.2.2]; omega
  have h₁ := (split_six h₀).2
  have h₂ := step hv (by omega) hc he
  have hn : ¬(v+1).Prime :=
    fun hp => ((Nat.dvd_prime hp).mp (by omega : 2∣v+1)).elim (by omega) (by omega)
  have h₃ := step (by omega) ht hn he
  rw [Nat.add_sub_cancel] at h₃
  have h₄ := mod_three (show 2∣v-1 by omega)
  have h₅ := mod_three (show 2∣v+1 by omega)
  have h₆ : 6∣a (v-1) ∨ 6∣a (v+1) := by
    rcases (show 4∣v-1 ∨ 4∣v+1 by omega) with hh|hh
    · exact Or.inl (mod_six hh)
    exact Or.inr (mod_six hh)
  constructor
  · omega
  intro hh
  have h₇ : 6∣a (v-1) ∧ 6∣a (v+1) := by
    rcases hh with hh|hh
    · exact ⟨mod_six (by omega),dvd_trans (by decide : 6∣12) (mod_twelve (by omega))⟩
    exact ⟨dvd_trans (by decide : 6∣12) (mod_twelve (by omega)),mod_six (by omega)⟩
  omega

theorem oriented (h : Bad n) (he : ¬Earlier n)
    (hs : n%6=1) (hd : n=k*v) (hv : 26≤v) (ht : v+1<n) (hc : ¬v.Prime) :
    let U := mult k v
    U%12=a v%12 ∧ (U%12=1 ∨ U%12=5 ∨ U%12=7 ∨ U%12=11) ∧
    ((v%6=1 ∧ jump v%12=U%12 ∧ 5≤jump v ∧ (U%12=1 → 13≤jump v)) ∨
     (v%6=5 ∧ (jump (v+1)+U)%12=0 ∧ 5≤jump (v+1) ∧ (U%12=11 → 13≤jump (v+1)))) ∧
    ((U%12=1 ∨ U%12=11) → a (v-1)+15≤a (v+1) ∧
      ((v%12=5 ∨ v%12=7) → a (v-1)+18≤a (v+1))) := by
  intro U
  have h₀ : U*a v%12=1 := by
    have := mod_twelve (show 6∣n-1 by omega)
    unfold U
    rw [←mult_eq,←hd,h.2.2.2.2]
    omega
  obtain ⟨h₁,h₂⟩ := split_twelve h₀
  have h₃ := (split_six (show k*v%6=1 by rw [←hd];exact hs)).2
  have h₄ := step hv (by omega) hc he
  have hn : ¬(v+1).Prime :=
    fun hp => ((Nat.dvd_prime hp).mp (by omega : 2∣v+1)).elim (by omega) (by omega)
  have h₅ := step (by omega) ht hn he
  rw [Nat.add_sub_cancel] at h₅
  have h₆ := mod_three (show 2∣v-1 by omega)
  have h₇ := mod_three (show 2∣v+1 by omega)
  refine ⟨h₁,by omega,?_,?_⟩
  · unfold jump
    rw [Nat.add_sub_cancel]
    rcases h₃ with ha|ha
    · have hb := mod_twelve (show 6∣v-1 by omega)
      left
      omega
    have hb := mod_twelve (show 6∣v+1 by omega)
    right
    omega
  intro hh
  rcases h₃ with ha|ha
  · have hb := mod_twelve (show 6∣v-1 by omega)
    refine ⟨by omega,fun hx => ?_⟩
    have := mod_six (show 4∣v+1 by omega)
    omega
  have hb := mod_twelve (show 6∣v+1 by omega)
  refine ⟨by omega,fun hx => ?_⟩
  have := mod_six (show 4∣v-1 by omega)
  omega

end A211384Offset19
#print axioms A211384Offset19.adjacent_nine
#print axioms A211384Offset19.oriented
