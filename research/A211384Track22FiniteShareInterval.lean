import A211384Track22FiniteSharePair
import A211384Track22OriginFifteen
import A211384Track22FiniteLaneFour

/-!
# A large modulus between a third and two fifths of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_pair_rise (h : Prior n) (hx : 6≤x) (hn : x≤n) (hq : 1<q)
    (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (hu : a (x-1)<k*(slots 2 q x+1)) (hj : 0<j)
    (hg : TieGap n (2*x) (k*j))
    (he : ¬ThreeDistinct (residual (tieShare 2 q x) j)) :
    ∃ t, x=15*t ∧ a (3*t)*a (5*t)<k*j*a (6*t) := by
  have hx' : 0<x := by omega
  obtain ⟨l,hl⟩ := tie_free_exists twoPrime hx' 1 (K 2 (q*x)*j)
  have hs := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (tie_share_slots (by decide : 1<2) hq hx'))
  have ht := hl.binary h hx hn hc hm hq (by decide) hj hs (by simpa using hg)
  obtain ⟨t,ht,he'⟩ := hl.only_pair hx' hq ht he
  have ho := hl.share twoPrime hq hx' hm
  have hr := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hj (Nat.pow_pos (by decide : 0<1)))
    (fee_pos (by decide : 0<2) hx' hl.deleted)) ho
  rw [he',fee_cons,fee_cons,fee_nil,Nat.mul_one,Nat.one_pow,Nat.mul_one] at hr
  have hh := Nat.lt_of_lt_of_le hs (Nat.mul_le_mul_left _ hr)
  rw [ht,←Nat.mul_assoc k] at hh
  exact ⟨t,ht,origin_fifteen (by omega) hh⟩

def ShareInterval (x c m : Nat) := ∃ t d, x=15*t ∧ 5*t<d ∧ d≤6*t ∧
    a (3*t)*a (5*t)<c*d^(m+1)*modulus d

theorem share_pair_interval (k m : Nat) :
    ∃ w, ∀ n q x j, Prior n → w≤x → x≤n → 1<q → ¬IsPrime x →
      a (2*x)=modulus (2*x) → a (x-1)<k*(slots 2 q x+1) →
      0<j → j≤x^m → ¬ThreeDistinct (residual (tieShare 2 q x) j) →
      ShareInterval x (k*3^m) m := by
  obtain ⟨w,hw⟩ := tie_gap_uniform k m
  obtain ⟨u,hu⟩ := prior_power_uniform (6*k) m
  refine ⟨w+u+15,?_⟩
  intro n q x j h hx hn hq hc hm hh hj hj' he
  have hg := hw n (2*x) h (by omega)
  obtain ⟨t,rfl,ht⟩ := share_pair_rise h (by omega) hn hq hc hm hh hj
    (hg.weaken (Nat.mul_le_mul_left _ (Nat.le_trans hj' (Nat.pow_le_pow_left (by omega) _)))) he
  have hv : 15*t≤(2*(3*t))^3 := by
    have := Nat.mul_le_mul_left (2*(3*t)) (by omega : 3≤2*(3*t))
    have hh := Nat.pow_le_pow_right (by omega : 0<2*(3*t)) (by decide : 2≤3)
    rw [Nat.pow_two] at hh
    omega
  have ha := hu n (15*t) (3*t) h (by omega) hv (by omega)
  have hb : 6*(k*j)≤a (3*t) := by
    rw [←Nat.mul_assoc];exact Nat.le_trans (Nat.mul_le_mul_left _ hj') ha
  obtain ⟨d,hd,hj'',ht'⟩ := lane_modulus (by omega : 2≤5*t) (by omega : 5*t≤6*t) hb (by omega)
    (Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨t,d,rfl,hd,hj'',Nat.lt_of_lt_of_le ht' (Nat.mul_le_mul_right _ ?_)⟩
  have hv' := Nat.le_trans hj' (Nat.pow_le_pow_left (by omega : 15*t≤3*d) m)
  rw [Nat.mul_pow] at hv'
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_assoc k (3^m)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv')

end A211384Rounding
#print axioms A211384Rounding.share_pair_rise
#print axioms A211384Rounding.share_pair_interval
