import A211384Track22FiniteFourthCount
import A211384Track22FiniteRungRest

/-!
# Charging only the uncovered part of the small prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.root_filtered (h : Prior n) (hp : IsPrime p) (hz : 1<z) (hn : z≤n)
    (hs : SmallFour z) (ho : 2<p) :
    (∏ s∈rungRest p z k,Q p (z/s))^k*(∏ s∈z.primeFactors,a (z/s))≤
      a (z-1)^z.primeFactors.card := by
  let f := fun s=>if p^k<s then Q p (z/s) else 1
  have he : (∏ s∈rungRest p z k,Q p (z/s))=∏ s∈z.primeFactors,f s := by
    unfold rungRest f
    rw [Finset.prod_filter]
  rw [he,←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro s hu
  by_cases hh : p^k<s
  · rw [show f s=Q p (z/s) by simp [f,hh]]
    simpa only [Nat.one_mul] using h.rung_repeat hp (by omega) hn hs hu (by decide : 0<1)
      (by rwa [Nat.mul_one] : p^k*1<s) ho
  rw [show f s=1 by simp [f,hh],Nat.one_pow,Nat.one_mul]
  exact term_mono (by have := (tie_mass_div hu).2;omega)

theorem Peak.root_paid (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (he : RungEarly p z k b) (hb : 0<b) :
    Q p z^k*a z*a (Nat.sqrt z)^(z.primeFactors.card-2)≤b^k*a (z-1)^z.primeFactors.card := by
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  obtain ⟨ha,ha',_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hu : ∀ u, RungCover z 1 u → a z∣u := by
    intro u hu
    rw [ha]
    by_contra! hm
    obtain ⟨s,i,hs,hi,hv⟩ := missing_modulus hm
    exact hv (by simpa only [Nat.one_mul] using hu s i hs hi)
  have hl := root_product h.base hv (by decide : 0<1) hu
  simp only [Nat.one_mul] at hl
  have ht := Nat.le_of_dvd (Nat.mul_pos hb (Finset.prod_pos
    (fun _ hr=>q_pos (by omega : 0<p) (tie_mass_div (Finset.mem_filter.mp hr).1).1)))
    (rung_rest_quot h.pair.left (by omega) ha' he)
  rw [Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left ht k) hl)
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h.before.root_filtered h.pair.left h.base hn hv hp)

end A211384Rounding
#print axioms A211384Rounding.Prior.root_filtered
#print axioms A211384Rounding.Peak.root_paid
