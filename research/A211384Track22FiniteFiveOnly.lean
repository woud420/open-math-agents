import A211384Track22FiveOnly
import A211384Track22FiniteFive
import A211384Track22FiniteChoice

/-!
# A descent criterion independent of the gaps between the large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_five_only (b c : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → a y≤c*modulus y →
      y%15=1 ∧ ∃ p q r s u, FiveFactors y p q r s u := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · exact hg.five_only b c
  refine ⟨w,?_⟩
  intro n y hy hh
  obtain ⟨p,hp,hd⟩ := prime_factor hy.low.1
  have := hh p ⟨hp,hd⟩
  have := Nat.le_of_dvd (by have := hy.low.1;omega : 0<y) hd
  have := h _ hy.before
  have := hy.low.2.1
  omega

theorem finite_large_failure (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → AllOver t (q*z) →
      share 2 q z (a (z-1)+2) →
      (∀ d, 0<d → ¬(test 2 q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨u,hu⟩ := finite_five_only b 1
  obtain ⟨v,hv⟩ := finite_binary_five b
  refine ⟨u+v+26,?_⟩
  intro q z h ho hb ht hs
  have hz := h.base
  have hq := h.pair.right.large
  have hl := ht q ⟨h.pair.right,Nat.dvd_mul_right ..⟩
  have hh (p) (hp : Factor z p) : u+v+26≤p :=
    ht p ⟨hp.prime,Nat.dvd_mul_left_of_dvd hp.dvd _⟩
  obtain ⟨i,hi,hd⟩ := prime_factor hz
  have := hh i ⟨hi,hd⟩
  have := Nat.le_of_dvd (by omega : 0<z) hd
  have hx := h.crossing (by omega)
  have hf : ¬(test 2 q z).fits (proposal a z 1 z) := by
    intro he
    have hm := (hx.triple_reset hs he).2.1
    have hn := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
    rw [←Nat.mul_assoc] at hn
    have hy : OddBand (2*q*z) b z := ⟨h.before,⟨hz,hn,hb⟩,ho⟩
    obtain ⟨_,p,r,s,x,y,hf⟩ := hu _ z hy (fun p hp => by have := hh p hp;omega)
      (by rw [Nat.one_mul,hm])
    have hp := hh p ⟨hf.primes.1,by rw [hf.product];exact Nat.dvd_mul_right ..⟩
    obtain ⟨ha,hb',hc,hd'⟩ := hf.order
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf.primes
    have hy' : PrimesOver [q,p,r,s,x,y] v := by
      simp only [PrimesOver,List.forall_mem_cons]
      exact ⟨⟨h.pair.right,by omega⟩,⟨h₁,by omega⟩,⟨h₂,by omega⟩,
        ⟨h₃,by omega⟩,⟨h₄,by omega⟩,⟨h₅,by omega⟩,by simp⟩
    have := hv q z _ h ho hb hy' (by simp [hf.product])
    simp at this
  apply hx.one_side hs
  intro he
  exact hf (hx.reset he.1 he.2 proposal_pos)


theorem finite_large_descent (b : Nat) :
    ∃ t, ∀ q z, Peak 2 q z → ¬2∣z → Q 2 z≤b → AllOver t (q*z) →
      ¬Nat.Prime z → share 2 q z (a (z-1)+2) → Earlier (2*q*z) := by
  obtain ⟨t,ht⟩ := finite_large_failure b
  refine ⟨t+26,?_⟩
  intro q z h ho hb hh hc hs
  obtain ⟨i,hi,hd⟩ := prime_factor h.base
  have := hh i ⟨hi,Nat.dvd_mul_left_of_dvd hd _⟩
  have := Nat.le_of_dvd (by have := h.base;omega : 0<z) hd
  obtain ⟨hf,_⟩ := ht q z h ho hb (fun p hp => by have := hh p hp;omega) hs
  exact composite_from_failure h (by omega : 26≤z) (Nat.le_refl _) hc (one_dvd _) (hf _ (by decide))

end A211384Rounding
#print axioms A211384Rounding.finite_five_only
#print axioms A211384Rounding.finite_large_failure
#print axioms A211384Rounding.finite_large_descent
