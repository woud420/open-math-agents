import A211384Track22OffsetLJunctionStep
import A211384Track22FiniteSeventy
import A211384Track22FiniteRoof

/-!
# The last residue class of a possible least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem skip_two (h : FixedRange p) (hn : ¬Skip p) : 83≤p ∧ p%3=2 := by
  have hl := skip_seventy h hn
  have hp := prime_iff.mp h.1
  have hr : p%3≠1 := fun he=>hn (fixed_step_one h.1 hl he)
  have ht : ¬3∣p := fun he=>by
    have := h.1.factors 3 he
    omega
  refine ⟨?_,by omega⟩
  by_contra he
  have hu : p<83 := by omega
  interval_cases p <;> first | omega | exact False.elim (by revert hp;decide)

theorem finite_junction (f g : Nat → Nat) (b t k w : Nat) :
    ∃ v, ∀ q z, Peak 2 q z → Q 2 z≤b → v≤q*z →
      ∃ p d y, FixedRange p ∧ ¬Skip p ∧ 83≤p ∧ p%3=2 ∧
        d≤oddPrice (riseCost f) b 7 ∧ y<q*z ∧
        Spaced g (fun j => Shaped f w p d j ∧ InterColor j) t k y := by
  obtain ⟨v,hv⟩ := finite_seventy f g b t k w
  refine ⟨v,?_⟩
  intro q z h hb hn
  obtain ⟨p,d,y,hp,hl,_,hd,hy,he⟩ := hv _ _ h hb hn
  exact ⟨p,d,y,hp,hl,(skip_two hp hl).1,(skip_two hp hl).2,hd,hy,he⟩

def RemainingPrimes := ∀ p, FixedRange p → 83≤p → p%3=2 → Skip p

theorem RemainingPrimes.all (h : RemainingPrimes) (hr : FixedRange p) : Skip p :=
  Classical.byContradiction fun hn=>hn (h p hr (skip_two hr hn).1 (skip_two hr hn).2)

theorem RemainingPrimes.growth (h : RemainingPrimes) (b : Nat) :
    ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w := by
  obtain ⟨w,hw⟩ := finite_skip (S:=Skip) (fun _ he=>he) (fun _=>2) b 0
  refine ⟨w,?_⟩
  intro n x hn hx hb
  apply Nat.lt_of_not_ge
  intro hl
  obtain ⟨y,_,_,_,p,hp,hl,_⟩ := hw n x hn hl hx hb
  exact hl (h.all hp)

theorem RemainingPrimes.stops (h : RemainingPrimes) : ∀ b, ∃ c t, OffsetOddStop b c t :=
  finite_low_iff_jump.mp h.growth

theorem RemainingPrimes.binary (h : RemainingPrimes) (b : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → q*z<w :=
  finite_binary_from_jump h.stops b

theorem RemainingPrimes.bases (h : RemainingPrimes) (k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → z≤k → p*q*z<w :=
  finite_base_from_jump h.stops k

end A211384Rounding
#print axioms A211384Rounding.skip_two
#print axioms A211384Rounding.finite_junction
#print axioms A211384Rounding.RemainingPrimes.all
#print axioms A211384Rounding.RemainingPrimes.growth
#print axioms A211384Rounding.RemainingPrimes.stops
#print axioms A211384Rounding.RemainingPrimes.binary
#print axioms A211384Rounding.RemainingPrimes.bases
