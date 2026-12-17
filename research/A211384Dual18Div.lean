import A211384Dual18Outcome

/-!
# A gap for every proper divisor

Only the three rows at the top of the divisor lattice need a quotient
bound. Each smaller divisor lies in a proper row, where the earlier
binary ratio limits the quotient at both factors.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem odd_three (hf : A211384Jump17.Failure 2 8 4 d) (hx : 1<x)
    (ht : x<d) (ho : ¬2∣x) : 3≤ mult 2 x := by
  by_cases hs : 8≤x
  · exact le_trans (by decide) (hf.prior x hs ht)
  have h : x=3 ∨ x=5 ∨ x=7 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide +kernel

structure Bounded (d : ℕ) : Prop where
  prior : A211384Jump17.Failure 2 8 4 d
  odd : ¬2∣d
  rows : ∀ p ∈ d.primeFactors, 2500000<d/p ∧ mult 2 (d/p)≤6
  earlier : ¬BinaryLoss (2*d)

theorem bounded (hf : A211384Jump17.Failure 2 8 4 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) (hs : ¬Grows d 7) (hb : ¬BinaryLoss (2*d)) :
    Bounded d := by
  obtain ⟨ho,_,hu,_⟩ := sharp hf hv he hs
  refine ⟨hf,ho,fun p hp => ?_,hb⟩
  have := hu p hp
  omega

theorem Bounded.upper (h : Bounded d) (hx : 1<x) (hxd : x∣d) (hl : x<d) :
    mult 2 x ≤ 18 := by
  have hd : 0<d := by omega
  have hm := Nat.mul_div_cancel' hxd
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (n:=d/x)
    (by intro he; rw [he,mul_one] at hm;omega)
  have hp₁ := hp'.trans (Nat.div_dvd_of_dvd hxd)
  have hp₂ := h.rows p (Nat.mem_primeFactors.mpr ⟨hp,hp₁,hd.ne'⟩)
  have hx₁ : x∣d/p := (Nat.dvd_div_iff_mul_dvd hp₁).mpr (by
    rw [mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hxd).mp hp')
  obtain ⟨y,hy⟩ := hx₁
  rw [hy] at hp₂
  have hy₀ : 0<y := Nat.pos_of_mul_pos_left (show 0<x*y by omega)
  by_cases hh : y=1
  · rw [hh,mul_one] at hp₂
    omega
  have hxy : x*y<d := by rw [←hy];exact Nat.div_lt_self hd hp.one_lt
  have ho : ¬2∣x := fun h' => h.odd (h'.trans hxd)
  have ho' : ¬2∣y := fun h' => h.odd (h'.trans ((dvd_mul_left y x).trans
    (by rw [←hy];exact Nat.div_dvd_of_dvd hp₁)))
  have hu := binary_bound hx (by omega) ho ho' hxy h.earlier
  have hv := odd_three h.prior (by omega)
    ((Nat.le_mul_of_pos_left y (by omega : 0<x)).trans_lt hxy) ho'
  have := Nat.mul_le_mul_left (mult 2 x) hv
  omega

theorem Bounded.gap (h : Bounded d) (hxd : x∣d) (hl : x≤2500000) :
    x≤59 := by
  by_contra! hx
  have ht := (h.rows d.minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by have := h.prior.start;omega),Nat.minFac_dvd _,by
      have := h.prior.start;omega⟩)).1
  have hd := Nat.div_le_self d d.minFac
  have hu := h.upper (by omega) hxd (by omega)
  by_cases hs : 155≤x
  · have h₀ := initial_forty hs hl
    rw [mult_eq 2 x] at h₀
    have := Nat.lt_of_mul_lt_mul_right h₀
    omega
  have ho : ¬2∣x := fun h' => h.odd (h'.trans hxd)
  unfold mult at hu
  rw [←table_eq (2*x) (by omega) (by omega),←table_eq x (by omega) (by omega)] at hu
  exact (by decide +kernel : ∀ i : Fin 155, 59< i.val → ¬2∣i.val →
    18<table5 (2*i.val)/table5 i.val) ⟨x,by omega⟩ hx ho |>.not_ge hu

end A211384Dual18
#print axioms A211384Dual18.Bounded.gap
