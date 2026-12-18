import A211384Aligned23Lattice

/-!
# Every aligned prime upper quotient exceeds eight hundred thousand
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

private theorem range180 (hk : k.Prime) (hl : 101<k) (hu : k≤180) (ha : (a k).Prime) :
    k=109 ∨ k=139 := by
  have cert : ∀ i : Fin 181, i.val.Prime → 101< i.val →
      i.val=109 ∨ i.val=139 ∨ i.val=103 ∨ i.val=107 ∨ i.val=113 ∨ i.val=127 ∨ i.val=131 ∨ i.val=137 ∨ i.val=149 ∨ i.val=151 ∨ i.val=157 ∨ i.val=163 ∨ i.val=167 ∨ i.val=173 ∨ i.val=179 :=
    by decide +kernel
  rw [←table_eq k hk.pos (by omega)] at ha
  have hh : k=109 ∨ k=139 ∨ k=103 ∨ k=107 ∨ k=113 ∨ k=127 ∨ k=131 ∨ k=137 ∨ k=149 ∨ k=151 ∨ k=157 ∨ k=163 ∨ k=167 ∨ k=173 ∨ k=179 := cert ⟨k,by omega⟩ hk hl
  rcases hh with e|e|hh
  · exact .inl e
  · exact .inr e
  exfalso
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show table5 103=35041 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 67∣35041) (by decide) (by decide) ha
  · rw [show table5 107=48628 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 2∣48628) (by decide) (by decide) ha
  · rw [show table5 113=56161 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 7∣56161) (by decide) (by decide) ha
  · rw [show table5 127=88921 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 7∣88921) (by decide) (by decide) ha
  · rw [show table5 131=137026 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 2∣137026) (by decide) (by decide) ha
  · rw [show table5 137=173449 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 29∣173449) (by decide) (by decide) ha
  · rw [show table5 149=398269 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 61∣398269) (by decide) (by decide) ha
  · rw [show table5 151=416641 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 373∣416641) (by decide) (by decide) ha
  · rw [show table5 157=489601 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 7∣489601) (by decide) (by decide) ha
  · rw [show table5 163=568321 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 13∣568321) (by decide) (by decide) ha
  · rw [show table5 167=667585 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 5∣667585) (by decide) (by decide) ha
  · rw [show table5 173=708373 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 17∣708373) (by decide) (by decide) ha
  · rw [show table5 179=810850 by decide +kernel] at ha
    exact Nat.not_prime_of_dvd_of_ne (by decide : 2∣810850) (by decide) (by decide) ha

theorem prime_range (h : Aligned n p q l V) (hv : (V+1).Prime) :
    181≤l+1 ∧ 846721≤V+1 ∧ l+1≠257 := by
  obtain ⟨hk,hl,he,hu,_⟩ := h.prime_upper hv
  have ht : 181≤l+1 := by
    by_contra! hh
    rcases range180 hk hl (by omega) (hu ▸ hv) with h₁|h₁
    · exact h.no_108 he (by omega)
    exact h.no_138 he (by omega)
  have ha : a 181=846721 := by
    rw [←table_eq 181 (by decide) (by decide)]
    decide +kernel
  exact ⟨ht,by rw [hu,←ha];exact increasing.monotone ht,fun heq => h.no_256 he (by omega)⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_range
