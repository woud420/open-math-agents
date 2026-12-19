import A211384Track22FiniteRise
import A211384Track22SpreadFixed
import A211384Track22OffsetLOddFinite

/-!
# Only one fixed least prime and one fixed doubling quotient need recur
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def FixedJump (p b y : Nat) : Prop :=
  ¬2∣y ∧ y%3=1 ∧ Factor y p ∧ (∀ r, Factor y r → p≤r) ∧ Q 2 y=b ∧ a y=modulus y

def FixedCap (p b : Nat) : Prop :=
  ∃ c t, ∀ n y, Prior n → 2*y<n → t≤y → FixedJump p b y → a y≤c*a (y-1)

def FixedRange (p : Nat) := IsPrime p ∧ 19≤p ∧ p.log2<100000000000

def LowBounded := ∀ b, ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w

theorem fixed_bounded (k : Nat) : ∃ u, ∀ p : Nat, p.log2<k → p≤u := by
  refine ⟨2^k,?_⟩
  intro p hp
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_of_le (by decide) (show p.log2+1≤k from hp))

theorem finite_fixed_bound (hs : ∀ p, FixedRange p → FixedCap p b) :
    ∃ c t, ∀ n y, Prior n → 2*y<n → t≤y → ¬2∣y → y%3=1 →
      Q 2 y=b → a y=modulus y → a y≤c*a (y-1) := by
  have h (p) : ∃ c t, FixedRange p → ∀ n y, Prior n → 2*y<n → t≤y →
      FixedJump p b y → a y≤c*a (y-1) := by
    by_cases hp : FixedRange p
    · obtain ⟨c,t,ht⟩ := hs p hp
      exact ⟨c,t,fun _=>ht⟩
    exact ⟨0,0,fun hh=>False.elim (hp hh)⟩
  let C p := Classical.choose (h p)
  let T p := Classical.choose (Classical.choose_spec (h p))
  obtain ⟨w,hw⟩ := fixed_bounded 100000000000
  obtain ⟨c,hc⟩ := offset_finite_max C w
  obtain ⟨t,ht⟩ := offset_finite_max T w
  obtain ⟨u,hu⟩ := finite_absolute b 1
  refine ⟨c,t+u+2,?_⟩
  intro n y hn hy he ho hr hl hm
  obtain ⟨p,hp,ha,h₁,h₂⟩ := hu n y ⟨hn,⟨by omega,hy,by omega⟩,ho⟩ (by omega) hr (by omega)
  have hh := hw p h₂
  have hv : T p≤y := Nat.le_trans (ht _ hh) (by omega)
  exact Nat.le_trans (Classical.choose_spec (Classical.choose_spec (h p))
    ⟨hp.prime,h₁,h₂⟩ n y hn hy hv ⟨ho,hr,hp,ha,hl,hm⟩)
    (Nat.mul_le_mul_right _ (hc _ hh))

theorem fixed_stops (hs : ∀ p b, FixedRange p → FixedCap p b) (b : Nat) : StopsOne b := by
  have hh (d) := finite_fixed_bound (b:=d) (fun p=>hs p d)
  let C d := Classical.choose (hh d)
  let T d := Classical.choose (Classical.choose_spec (hh d))
  obtain ⟨c,hc⟩ := offset_finite_max C b
  obtain ⟨t,ht⟩ := offset_finite_max T b
  refine ⟨c,t,?_⟩
  intro n h y hy hn ho hr hl hm hj
  exact Nat.not_lt_of_ge (Nat.le_trans (Classical.choose_spec
    (Classical.choose_spec (hh (Q 2 y))) n y h hn (Nat.le_trans (ht _ hl) hy)
    ho hr rfl hm) (Nat.mul_le_mul_right _ (hc _ hl))) hj

theorem finite_low_iff_fixed : LowBounded ↔ ∀ p b, FixedRange p → FixedCap p b := by
  constructor
  · intro h p b _
    obtain ⟨w,hw⟩ := h b
    refine ⟨1,w,?_⟩
    rintro n y hn hy ht ⟨_,_,_,_,he,_⟩
    exact False.elim (Nat.not_lt_of_ge ht (hw n y hn hy (Nat.le_of_eq he)))
  intro hs
  rcases above_or_bounded with hg|⟨v,hv⟩
  · exact finite_low_iff_jump.mpr (hg.one_to_odd (fixed_stops hs))
  exact fun _=>⟨v,fun n x h hn _=>by have := hv n h;omega⟩

theorem finite_fixed_recurs (hn : ¬LowBounded) :
    ∃ p b, FixedRange p ∧ ∀ c t, ∃ n y, Prior n ∧ 2*y<n ∧ t≤y ∧
      FixedJump p b y ∧ c*a (y-1)<a y := by
  apply Classical.byContradiction
  intro hf
  apply hn
  apply finite_low_iff_fixed.mpr
  intro p b hp
  apply Classical.byContradiction
  intro hh
  apply hf
  refine ⟨p,b,hp,?_⟩
  intro c t
  apply Classical.byContradiction
  intro he
  exact hh ⟨c,t,fun n y h hy ht hj=>Nat.le_of_not_gt
    (fun hv=>he ⟨n,y,h,hy,ht,hj,hv⟩)⟩

end A211384Rounding
#print axioms A211384Rounding.finite_fixed_bound
#print axioms A211384Rounding.fixed_stops
#print axioms A211384Rounding.finite_low_iff_fixed
#print axioms A211384Rounding.finite_fixed_recurs
