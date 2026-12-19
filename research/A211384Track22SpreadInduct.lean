import A211384Track22SpreadLarge
import A211384Track22OffsetLMersenneLength

/-!
# Passing from predecessor bounds to arbitrary residue-one divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def SpreadStep (b c : Nat) (P : Nat → Prop) :=
  ∀ t, ∃ w, ∀ n y, OddBand n b y → w≤y → y%3=1 → a y≤c*modulus y →
    (∀ d, d∣y → t≤d → d<y → d%3=1 → Q 2 (d-1)≤b) → P y

theorem SpreadStep.length {P : Nat → Prop} (hs : SpreadStep b c P) (hc : b≤c)
    (hu : ∀ d y, d∣y → P d → P y) (k : Nat) :
    ∃ w, ∀ n y l, OddBand n b y → w≤y → y%3=1 → a y≤c*modulus y →
      PrimesOver l 0 → l.prod=y → l.length≤k → P y := by
  induction k with
  | zero =>
    refine ⟨2,?_⟩
    intro n y l _ hy _ _ _ he hk
    have := List.length_eq_zero_iff.mp (by omega : l.length=0)
    subst l
    rw [List.prod_nil] at he
    omega
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨w,hw⟩ := hs (t+3)
    refine ⟨w,?_⟩
    intro n y l h hy hr hm hl he hk
    by_cases hp : P y
    · exact hp
    apply hw _ _ h hy hr hm
    intro d hd h₁ h₂ h₃
    apply Nat.le_of_not_lt
    intro ha
    have h₄ : OddBand n b d :=
      ⟨h.before,h.part hd (by omega),fun hh=>h.odd (Nat.dvd_trans hh hd)⟩
    have h₅ := step_small (by omega) h₄.low.2.2 ha
    obtain ⟨s,hq,hf,_⟩ := short_factorization (by omega : 0<d)
    have hj : PrimesOver s 0 := fun p hv=>⟨hq p hv,Nat.zero_le _⟩
    have h₆ := hl.shorter hj (by rwa [hf,he]) (by rwa [hf,he])
    exact hp (hu d y hd (ht n d s h₄ (by omega) h₃
      (Nat.le_trans h₅ (Nat.mul_le_mul_right _ hc)) hj hf (by omega)))

theorem SpreadStep.lift {P : Nat → Prop} (hs : SpreadStep b c P) (hg : AboveTwo)
    (hc : b≤c) (hu : ∀ d y, d∣y → P d → P y) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → y%3=1 → a y≤c*modulus y → P y := by
  obtain ⟨t,v,hv⟩ := hg.short_part b
  obtain ⟨w,hw⟩ := hs.length hc hu (v+39)
  refine ⟨w,?_⟩
  intro n y h hy hr hm
  obtain ⟨l,hl,he,hk⟩ := (hv _ _ h).bound (by have := h.low.1;omega)
  exact hw n y l h hy hr hm (fun p hp=>⟨hl p hp,Nat.zero_le _⟩) he hk

end A211384Rounding
#print axioms A211384Rounding.SpreadStep.length
#print axioms A211384Rounding.SpreadStep.lift
