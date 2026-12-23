import A211384Track22ActualRecoverGrid

/-!
# Recovery after a low quotient before a later high value
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem recovery (hx : x < y) (hl : Q p x ≤ b) (hu : b < Q p y) :
    ∃ i, x < i ∧ i ≤ y ∧ Q p (i-1) ≤ b ∧ b < Q p i := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases he : Q p y ≤ b
    · exact ⟨y+1,hx,le_rfl,he,hu⟩
    have hh : x < y := by
      by_contra! h
      rw [show y=x by omega] at he
      exact he hl
    obtain ⟨i,hi,hk,hs⟩ := ih hh (by omega)
    exact ⟨i,hi,by omega,hs⟩

theorem recovery_price (hp : 1 < p) (hx : 2 ≤ x)
    (hl : Q p x ≤ b) (hu : b < Q p y) (hy : x ≤ y) (he : ¬ Earlier n) :
    ∃ i, x < i ∧ i ≤ y ∧ Q p (i-1) ≤ b ∧ b < Q p i ∧
      (K p i ∣ b → (b-Q p (i-1))*a (i-1)+b*fee n i ≤ interiorGain p i) := by
  have hh : x < y := lt_of_le_of_ne hy (fun e => by rw [e] at hl;omega)
  obtain ⟨i,hi,ht,hg,hc⟩ := recovery hh hl hu
  refine ⟨i,hi,ht,hg,hc,?_⟩
  intro hd
  have ha := fee_bound he (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at ha
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left b (by omega : fee n i ≤ a i-a (i-1))) _).trans
    (recover_gain hp (by omega) hg hd hc)

theorem odd_prime_binary (hi : i.Prime) (hx : 3 ≤ i) :
    K 2 i = 3 ∧ 3 ∣ Q 2 i := by
  have hl := six_price hi
  have ht := in_modulus (by omega : 1 < i) (by decide : 0 < 2)
  rw [Nat.mul_comm i 2,← pitch (by decide : 1 < 2) hi.pos,show a 2=3 by decide] at ht
  have hh := (Nat.prime_three.dvd_mul.mp ht).resolve_right
    (step_prime_term (prime_iff.mpr hi) hx)
  have hk := pitch_pos (by decide : 1 < 2) hi.pos
  have he : K 2 i=3 := by have := hl.2;omega
  exact ⟨he,he ▸ pitch_dvd (by decide : 1 < 2) hx⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.recovery
#print axioms A211384Rounding.LastFall.recovery_price
#print axioms A211384Rounding.LastFall.odd_prime_binary
