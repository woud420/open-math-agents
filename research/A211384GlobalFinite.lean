import A211384GlobalTotient

/-!
# Testing the neighbours of powers of 59 by dividing out a factorial
-/
namespace A211384GreedyTable.Fifth
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def test71 (x : ℕ) : Bool :=
  let y := x / x.gcd ((Nat.factorial 71)^2)
  y != 1 && y.gcd (Nat.factorial 71) == 1

private theorem test71_sound {x : ℕ} (h : test71 x=true) : ¬Smooth 71 x := by
  simp only [test71,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.1
  intro hs
  have hu := hs p hp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
  have h₁ := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hu)
  rw [h.2] at h₁
  exact hp.not_dvd_one h₁

theorem finite_sub71 {k : ℕ} (hk : 3≤k) (hl : k≤71) : ¬Smooth 71 (59^k-1) := by
  have h : ∀ i : Fin 72, 3 ≤ i.val → test71 (59^i.val-1)=true := by decide +kernel
  exact test71_sound (h ⟨k,by omega⟩ hk)

theorem finite_add71 {k : ℕ} (hk : 3≤k) (hl : k≤1136) : ¬Smooth 71 (59^k+1) := by
  have h : ∀ i : Fin 1137, 3 ≤ i.val → test71 (59^i.val+1)=true := by decide +kernel
  exact test71_sound (h ⟨k,by omega⟩ hk)

#print axioms finite_sub71
#print axioms finite_add71
end A211384GreedyTable.Fifth
