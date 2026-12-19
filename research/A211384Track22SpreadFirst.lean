import A211384Track22SpreadInduct

/-!
# Reducing the least prime problem to predecessor bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem spread_first (hy : 1<y) :
    ∃ p A, IsPrime p ∧ y=p*A ∧ ∀ q, Factor y q → p≤q := by
  obtain ⟨r,hr,hd⟩ := prime_factor hy
  obtain ⟨p,⟨hp,A,he⟩,hl⟩ := least_of_exists (P:=fun i=>Factor y i) ⟨r,hr,hd⟩
  exact ⟨p,A,hp,he,fun q hq=>Nat.le_of_not_gt fun hv=>hl q hv hq⟩

def SpreadPrime (y : Nat) := ∃ p, Factor y p ∧ p.log2<100000000000

def SpreadLeast :=
  ∀ b c t, ∃ w, ∀ n p A, OddBand n b (p*A) → IsPrime p →
    (∀ q, Factor (p*A) q → p≤q) → a (p*A)≤c*modulus (p*A) →
    w≤p*A → (p*A)%3=1 →
    (∀ d, d∣p*A → t≤d → d<p*A → d%3=1 → Q 2 (d-1)≤b) →
    p.log2<100000000000

theorem SpreadLeast.step (h : SpreadLeast) (b c : Nat) : SpreadStep b c SpreadPrime := by
  intro t
  obtain ⟨w,hw⟩ := h b c t
  refine ⟨w,?_⟩
  intro n y ho hy he ha hb
  obtain ⟨p,A,hp,rfl,hl⟩ := spread_first ho.low.1
  exact ⟨p,⟨hp,Nat.dvd_mul_right ..⟩,hw _ _ _ ho hp hl ha hy he hb⟩

theorem SpreadLeast.all (h : SpreadLeast) (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → y%3=1 → a y≤c*modulus y → SpreadPrime y := by
  obtain ⟨w,hw⟩ := (h.step b (b+c)).lift hg (by omega) (by
    rintro d y hd ⟨p,hp,hh⟩
    exact ⟨p,⟨hp.prime,Nat.dvd_trans hp.dvd hd⟩,hh⟩)
  exact ⟨w,fun n y ho hy he hm=>hw _ _ ho hy he
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))⟩

end A211384Rounding
#print axioms A211384Rounding.spread_first
#print axioms A211384Rounding.SpreadLeast.step
#print axioms A211384Rounding.SpreadLeast.all
