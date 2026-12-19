import A211384Track22SpreadFirst
import A211384Track22FourBoundOneLeast
import A211384Track22JointManyFourLeast

/-!
# The absolute bound for the least prime in residue one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.spread_complete (hg : AboveTwo) : SpreadLeast := by
  intro b c t
  obtain ⟨i,K,hi⟩ := hg.spread_split b c t
  obtain ⟨j,hj⟩ := hg.single_least b c K t
  obtain ⟨k,hk⟩ := hg.many_four_least b c
  refine ⟨i+j+k,?_⟩
  intro n p A h hp hl hm hy hr hb
  rcases hi n p A h hp hl hm (by omega) hr hb with he|he|he
  · exact he
  · have := hk n p A h hp hl hm (by omega) he
    omega
  exact hj n p A h hp hl hm (by omega) hr hb he

theorem AboveTwo.spread_absolute (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → y%3=1 → a y≤c*modulus y →
      ∃ p, Factor y p ∧ (∀ r, Factor y r → p≤r) ∧ p.log2<100000000000 := by
  obtain ⟨w,hw⟩ := hg.spread_complete.all hg b c
  refine ⟨w,?_⟩
  intro n y h hy hr hm
  obtain ⟨p,A,hp,he,hl⟩ := spread_first h.low.1
  obtain ⟨r,hf,h₁⟩ := hw _ _ h hy hr hm
  exact ⟨p,⟨hp,A,he⟩,hl,Nat.lt_of_le_of_lt (five_log_mono (by have := hp.large;omega) (hl _ hf)) h₁⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.spread_complete
#print axioms A211384Rounding.AboveTwo.spread_absolute
