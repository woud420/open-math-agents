import A211384Track22MixedSize
import A211384Track22OffsetLFiveSquare
import A211384Track22LayoutComplete

/-!
# Close middle primes for a reset on four distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem mixed_price (hz : 0<z) (ha : z^2≤b^k*t) (hm : t≤b*(z*(y*x))) :
    z≤b^(k+1)*(y*x) := by
  rw [Nat.pow_two] at ha
  rw [Nat.mul_comm z (y*x)] at hm
  have hh := square_cancel hz ha hm
  rw [←Nat.pow_succ] at hh
  exact hh

theorem mixed_price_pair (hz : 0<z) (hy : 0<y) (ha : z^2≤b^k*t) (hb : y^2≤b^k*z)
    (hm : t≤b*(z*(y*x))) : y≤b^(k+(k+1))*x := by
  rw [Nat.pow_two] at hb
  have hh := mixed_price hz ha hm
  rw [Nat.mul_comm y x] at hh
  have he := square_cancel hy hb hh
  rw [←Nat.pow_add] at he
  exact he

theorem FbOrdered.large_price (f : FbOrdered n b p q r s x t) (hi : 17≤p)
    (hp : OffFivePlan p k m) (ht : 10000≤t) :
    Q p (r*(s*x))^2≤b^((2*(k+1)+2)*2+1)*Q p (q*(r*(s*x))) := by
  have h₁ := f.lim
  have h₂ := f.left
  have h₃ := f.right
  have h₄ := Nat.mul_le_mul_right (r*(s*x)) (f.final : 2*p+1≤q)
  rw [Nat.succ_mul,Nat.mul_assoc] at h₄
  exact f.before.off_five_square hi hp (by omega) (by omega) f.below
    f.last f.plast f.top f.endpoint

theorem AboveTwo.mixed_ratio (hg : AboveTwo) (hp : IsPrime p) (hi : 17≤p) (b : Nat) :
    ∃ w, ∀ n q r s x, FbScaled n b p q r s x → w≤r → r<2*p*q := by
  obtain ⟨k,m,hk⟩ := off_five_plan hp hi
  let D := (2*(k+1)+2)*2+1
  obtain ⟨v,hv⟩ := hg.fo_separate b (D+(D+1))
  obtain ⟨w,hw⟩ := hg.fb_ordered b (10000+v+p)
  refine ⟨w+100,?_⟩
  intro n q r s x g hr
  apply Nat.lt_of_not_ge
  intro hh
  have f := hw _ _ _ _ _ _ g (by omega)
  have h₁ := f.lim
  have h₂ := f.left
  have h₃ := f.right
  have h₄ := f.large_price hi hk (by omega)
  have h₅ : 2*p*q<r := by
    have he : ¬2∣r := odd_prime_not_even f.hr
      (by have := f.hi;have := f.hj;omega)
    apply Nat.lt_of_le_of_ne hh
    intro he'
    exact he ⟨p*q,by rw [←he',Nat.mul_assoc]⟩
  have h₆ := Nat.mul_le_mul_right (s*x) (show 2*p*q+1≤r from h₅)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at h₆
  have ht := Nat.le_mul_of_pos_right s f.hx
  have hh' := f.hk
  have hv' := f.qx
  have hl := f.final
  have hn := Nat.mul_lt_mul_of_pos_left
    (lt_index f.hq.large (by omega : 0<r*(s*x))) (by omega : 0<2*p)
  rw [Nat.mul_assoc,Nat.mul_assoc] at hn
  have h₇ := f.before.off_five_square hi hk (by omega : 10000≤q*(s*x)) (by omega)
    (Nat.lt_trans hn f.below) f.mid f.pmid f.last f.plast
  have h₈ := mixed_price_pair (q_pos (by omega) (by omega))
    (q_pos (by omega) (by omega)) h₄ h₇ f.price
  exact Nat.not_le_of_lt (hv n p _ _ f.before hp (by omega) (by omega)
    (by omega) h₂ (by
      have := Nat.mul_le_mul_left (2*p) (Nat.le_of_lt (show q*(s*x)<r*(s*x) by omega))
      rw [Nat.mul_assoc,Nat.mul_assoc] at this
      exact Nat.lt_of_le_of_lt this (Nat.lt_trans hn f.below)) f.first f.mid f.pmid) h₈

end A211384Rounding
#print axioms A211384Rounding.mixed_price_pair
#print axioms A211384Rounding.FbOrdered.large_price
#print axioms A211384Rounding.AboveTwo.mixed_ratio
