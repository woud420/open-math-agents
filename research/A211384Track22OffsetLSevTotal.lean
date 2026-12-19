import A211384Track22OffsetLSevBound

/-!
# All large low multiples of seventeen congruent to one modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.seventeen_price (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x l w', SeventeenTrial n b x w' → l.Pairwise (· < ·) →
      (∀ y∈l, Removed 17 x y) → Q 17 x≤c*fee 17 l → x<w := by
  obtain ⟨i,hi⟩ := hg.quotients (by decide : 3≤17) c
  obtain ⟨u,hu⟩ := hg.seventeen_head b c
  let C := c*a (17*u)
  obtain ⟨j,hj⟩ := hg.quotients (by decide : 3≤17) C
  obtain ⟨v,hv⟩ := hg.seventeen_head b C
  refine ⟨i+j+u*v+1,?_⟩
  intro n x l w' h ho hl hm
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hm
    have : x<i := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hi x he) hm
    omega
  | cons d l =>
    have hd := hu n x d l w' h ho hl hm
    obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp ho
    obtain ⟨hd',hk⟩ := List.forall_mem_cons.mp hl
    have he := bounded_transfer (p:=17) (Nat.pos_of_dvd_of_pos hd'.dvd h.pos) (Nat.le_of_lt hd)
    rw [fee_cons,←Nat.mul_assoc] at hm
    have hm' : Q 17 x≤C*fee 17 l :=
      Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one] at hm'
      have : x<j := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hj x he) hm'
      omega
    | cons y l =>
      have hy := hv n x y l w' h hj' hk hm'
      have := Nat.le_trans (hd'.product (hk y (.head _)) h.pos (hi' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hy))
      omega


theorem AboveTwo.one_seventeen (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 17∣y → y%3=1 → c*modulus y<a y := by
  obtain ⟨u,hu⟩ := hg.off_seventeen_trial b c
  obtain ⟨v,hv⟩ := hg.seventeen_price b c
  refine ⟨17*(u+v),?_⟩
  rintro n _ h hy ⟨x,rfl⟩ hr
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨w,hs⟩ := hu n x h (by omega) hm (by omega)
  obtain ⟨l,ho,hl⟩ := removals (p:=17) hs.pos
  have := hv n x l w hs ho (fun y hh => (hl y).mp hh) (deletion_bound seventeenPrime hs.pos hl hm)
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.seventeen_price
#print axioms A211384Rounding.AboveTwo.one_seventeen
