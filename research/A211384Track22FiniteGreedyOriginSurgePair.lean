import A211384Track22FiniteGreedyOriginSurgeRise

/-!
# Every excess prime power charges two incomparable multipliers and an earlier quotient rise
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginSurgePair (p q r i b t n : Nat) :=
  ∃ w u v, 0<w ∧ n≤((q*i).log2+2)*w ∧ b<t^w ∧
    0<u ∧ u∣q*i ∧ 0<v ∧ v∣q*i ∧ v<q*i ∧ ¬p*u∣r*v ∧ ¬r*v∣p*u ∧
    t^w∣multiplier (p*u) ∧ t^w∣multiplier (r*v) ∧
    t^w∣cofaceFree p (q*i) u ∧ t^w∣cofaceFree r (q*i) v ∧
    ((¬u∣i ∧ t^w∣riseNum p q i ∧ t^w∣residual (a (p*u)) (a (p*i))) ∨
      (¬v∣i ∧ t^w∣riseNum r q i ∧ t^w∣residual (a (r*v)) (a (r*i))))

theorem origin_surge_pair (hp : IsPrime p) (hr : IsPrime r) (hne : p≠r) (hq : 0<q)
    (hi : 0< i) (ht : IsPrime t) (hn : 0<n) (he : a (r*(q*i))=modulus (r*(q*i)))
    (hh : ((q*i).log2+2)*(Nat.lcmUpto b).factorization t+n ≤
      (residual (G p r (q*i)) (G p r i)).factorization t) :
    OriginSurgePair p q r i b t n := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hx := Nat.mul_pos hq hi
  rw [G,G,joint_value_residual (Nat.gcd_pos_of_pos_left _ (q_pos hp' hx))
    (Nat.gcd_pos_of_pos_left _ (q_pos hp' hi)),
    Nat.factorization_gcd (q_pos hp' hx).ne' (q_pos hr' hx).ne',Finsupp.inf_apply,
    Nat.factorization_gcd (q_pos hp' hi).ne' (q_pos hr' hi).ne',Finsupp.inf_apply] at hh
  let w := originScaledExponent t b (q*i) n
  let k := min ((Q p i).factorization t) ((Q r i).factorization t)
  have hw : 0<w := Nat.succ_pos _
  have h₀ := origin_scale_room (q*i) t b hn
  have h₁ : k+((q*i).log2+2)*(w-1)<min ((Q p (q*i)).factorization t) ((Q r (q*i)).factorization t) := by
    dsimp only [w,k]
    omega
  obtain ⟨u,hu⟩ := origin_surge_supply hp hx ht hw (lt_min_iff.mp h₁).1
  obtain ⟨v,hv⟩ := origin_surge_supply hr hx ht hw (lt_min_iff.mp h₁).2
  refine ⟨w,u,v,hw,h₀.2,origin_scale_large _ _ _ ht,hu.1,hu.2.1,hv.1,hv.2.1,
    hv.proper hr' hx ht hw he,origin_raised_off hp hr hne hx hu.1 hu.2.1 hv.2.1 (hu.high hw),
    origin_raised_off hr hp hne.symm hx hv.1 hv.2.1 hu.2.1 (hv.high hw),
    hu.2.2.2.1,hv.2.2.2.1,hu.2.2.2.2,hv.2.2.2.2,?_⟩
  rcases le_total ((Q p i).factorization t) ((Q r i).factorization t) with h|h
  · exact .inl (hu.lifted hp' hq hi ht hw (le_min (Nat.le_refl _) h))
  exact .inr (hv.lifted hr' hq hi ht hw (le_min h (Nat.le_refl _)))

end A211384Rounding
#print axioms A211384Rounding.origin_surge_pair
