import A211384Track22FiniteGreedyOriginBlocPrivate

/-!
# Weights for every prime deletion in a surviving reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originWeight (z b k i : Nat) := b*(z/i)^k

theorem origin_all_weight (hz : 0<z) (b k : Nat) :
    (∏ i∈primeRows z,originWeight z b k i)≤b^(primeRows z).card*z^k := by
  have hh : primeRows z⊆originCaps (z+1) z := by
    intro i hi
    have hu := (prime_rows_iff hz).mp hi
    refine (origin_caps_iff hz).mpr ⟨hu,?_⟩
    intro hd
    have := Nat.le_of_dvd hz (Nat.dvd_trans hd hu.1.complement.2.1)
    omega
  unfold originWeight
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  exact Nat.mul_le_mul_left _ (origin_cap_weight hz (z+1) k hh)

theorem Peak.origin_bloc (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hw : 0<w) (hd : b^(primeRows z).card*z^k≤w*slots p q z) :
    ∃ l⊆primeRows z,OriginLeast (cofaceFree p z) (cofaceAsk q p z) (originWeight z b k) w l := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hh : CornerIndex z 1 := ⟨by decide,h.base,one_dvd _⟩
  obtain ⟨i,hi,_⟩ := prime_cut_above hh
  obtain ⟨h₁,h₂,h₃⟩ := h.step_resets (by omega) (by omega) hs hf
  have ht := Nat.mul_lt_mul_of_pos_left
    (coface_price h.pair.right.large h.pair.left.large hz').1 hw
  rw [slots_swap,←Nat.mul_assoc,face_old_exact h.pair.left h.base h₁ h₂,
    face_new_exact h.pair.left h.pair.right h.base h₁ h₂ h₃] at ht
  apply origin_bloc_min ⟨i,(prime_rows_iff hz').mpr hi⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_trans (origin_all_weight hz' b k) hd)) ht

theorem OriginLeast.hit {l : Finset Nat}
    (h : OriginLeast (cofaceFree p z) (cofaceAsk q p z) (originWeight z b k) w l)
    (hl : l.card<2) (hb : w*d≤b) :
    ∃ i∈l,d*(z/i)^k*cofaceAsk q p z i<cofaceFree p z i := by
  have hh := Finset.card_pos.mpr h.1
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  have ht := h.2.1
  simp [OriginBloc,originWeight] at ht
  refine ⟨i,Finset.mem_singleton_self _,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=w)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_bloc
#print axioms A211384Rounding.OriginLeast.hit
