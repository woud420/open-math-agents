import A211384Offset19Sift

/-!
# A common bound for changes at two prime dilations and the intervening half-index
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

def remainder (m x : ℕ) := a (2*x)-mult 2 x*a m

theorem remainder_eq (hm : m≤x) : remainder m x+mult 2 x*a m=a (2*x) :=
  Nat.sub_add_cancel (by rw [mult_eq];exact Nat.mul_le_mul_left _ (increasing.monotone hm))

theorem remainder_mono (hm : m≤x) (hx : x≤y) : remainder m x≤remainder m y := by
  have := remainder_eq hm
  have := remainder_eq (hm.trans hx)
  have := A211384Dyn19.charge_monotone hm hx
  omega

def balanced (t : ℕ) : Prop :=
  mult 2 (t-1)=mult 2 t ∧ mult 3 (t-1)=mult 3 t ∧
  mult 2 ((3*t-1)/2-1)=mult 2 ((3*t-1)/2)

def weight (m t : ℕ) := a (2*t)+a (3*t)+remainder m (3*t/2)

theorem weight_mono (hm : m≤x) (hx : x≤y) : weight m x≤weight m y :=
  Nat.add_le_add (Nat.add_le_add (increasing.monotone (by omega)) (increasing.monotone (by omega)))
    (remainder_mono (by omega) (by omega))

theorem weight_step (hm : 2^128≤ m) (hu : a (4*m)≤56*a m)
    (hp : t.Prime) (hl : m<t) (ht : 3*t<4*m) (hb : ¬ balanced t) :
    weight m (t-1)+a m ≤ weight m t := by
  have hm' : 100≤ m := (by decide : 100≤2^128).trans hm
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  let r := (3*t-1)/2
  have hr : 2*r=3*t-1 ∧ 3*t/2=r ∧ 3*(t-1)/2=r-1 ∧ 2*(r-1)=3*(t-1) := by
    unfold r;omega
  have h₁ := increasing (show 2*(t-1)<2*t by omega)
  have h₂ := increasing (show 3*(t-1)<3*t by omega)
  have h₃ := remainder_mono (by omega : m≤r-1) (by omega : r-1≤r)
  unfold weight
  rw [hr.2.1,hr.2.2.1]
  by_contra! h
  have h₄ := bounded_steady (by decide) hm hp hl ht hu (by decide : 1≤2) (by decide) (by omega)
  have h₅ := bounded_steady (by decide) hm hp hl ht hu (by decide : 1≤3) le_rfl (by omega)
  have h₆ : mult 2 (r-1)≠mult 2 r := fun he => hb ⟨h₄,h₅,he⟩
  have h₇ := remainder_eq (by omega : m≤r-1)
  have h₈ := remainder_eq (by omega : m≤r)
  have h₉ := increasing (show 2*r<3*t by omega)
  rcases lt_or_gt_of_ne h₆ with hd|hd
  · have h₁₀ := Nat.mul_le_mul_right (a (r-1)) hd
    rw [Nat.succ_mul,←mult_eq] at h₁₀
    have h₁₁ := Nat.mul_le_mul_left (mult 2 r) (increasing.monotone (Nat.sub_le r 1))
    rw [←mult_eq] at h₁₁
    have h₁₂ := increasing.monotone (show m≤r-1 by omega)
    rw [hr.2.2.2] at h₁₀
    omega
  have h₁₀ := Nat.mul_le_mul_right (a m) hd
  rw [Nat.succ_mul] at h₁₀
  have := increasing (show 2*(r-1)<2*r by omega)
  omega

noncomputable def changes (m : ℕ) : Finset ℕ := by
  classical
  exact (Ioc m (2*m)).filter fun t => t.Prime ∧ 3*t<4*m ∧ ¬balanced t

theorem changes_count (hme : 2∣m) (hm : 2^128≤ m) (hu : a (4*m)≤56*a m) :
    mult 2 m+(changes m).card+1<110 := by
  classical
  have hm' : 100≤ m := (by decide : 100≤2^128).trans hm
  have estimate (T : Finset ℕ) (ht : T⊆changes m) (j : ℕ) (hj : m≤j) (hb : ∀ i ∈ T, i≤j) :
      weight m m+T.card*a m ≤ weight m j := by
    induction T using Finset.induction_on_max generalizing j with
    | empty => simpa using weight_mono le_rfl hj
    | @insert i T hmax ih =>
      have hi := ht (mem_insert_self i T)
      unfold changes at hi
      obtain ⟨⟨hl,_⟩,hp,hi,hr⟩ := (mem_filter.mp hi).imp_left mem_Ioc.mp
      have h₀ : i∉T := fun h => (hmax i h).false
      have h₁ := ih ((subset_insert i T).trans ht) (i-1) (by omega) fun l hh => by
        have := hmax l hh
        omega
      have h₂ := weight_step hm hu hp hl hi hr
      have h₃ := weight_mono hl.le (hb i (mem_insert_self i T))
      rw [card_insert_of_notMem h₀,add_mul,one_mul]
      omega
  let j := (4*m-1)/3
  have hj : m≤j ∧ 3*j<4*m := by unfold j;omega
  have hh := estimate _ le_rfl j hj.1 fun i hi => by
    unfold changes at hi
    have := (mem_filter.mp hi).2.2.1
    unfold j
    omega
  have h₁ := increasing (show 2*j<3*m by omega)
  have h₂ := increasing (show 3*j<4*m by omega)
  have h₃ := increasing (show 2*(3*j/2)<4*m by omega)
  have h₄ := Nat.mul_le_mul_right (a m) (mult_lower (by omega : 0<3*j/2) 2)
  have := remainder_eq (by omega : m≤3*j/2)
  have h₅ : a m≤remainder m (3*m/2) := by
    have h₆ := increasing (show m<3*m/2 by omega)
    have h₇ := mult_eq 2 (3*m/2)
    rw [show 2*(3*m/2)=3*m by omega,mult_eq 3 m] at h₇
    have h₈ := Nat.mul_lt_mul_of_pos_left h₆
      ((by decide : 0<2).trans_le (mult_lower (show 0<3*m/2 by omega) 2))
    rw [←h₇] at h₈
    have h₉ := Nat.mul_le_mul_right (a m) (Nat.lt_of_mul_lt_mul_right h₈)
    rw [Nat.succ_mul,←mult_eq] at h₉
    have h₁₀ := remainder_eq (show m≤3*m/2 by omega)
    rw [show 2*(3*m/2)=3*m by omega] at h₁₀
    omega
  unfold weight at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a m)
  rw [add_mul,add_mul,one_mul,←mult_eq]
  omega

theorem changes64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1)) :
    (changes (32*q)).card ≤ 80 := by
  have hm := (row64 hq hv hw).1
  have hb := (at64 A211384Bit19.four hq hv hw).2.1
  have he : a (4*(32*q))=56*a (32*q) := by
    rw [show 4*(32*q)=2*(64*q) by omega,mult_eq 2 (64*q),hv,hb]
    ring
  have hh := changes_count (by omega : 2∣32*q) hm.le he.le
  have hx : mult 2 (32*q)=28 := Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<32*q))
    (by rw [←mult_eq,show 2*(32*q)=64*q by omega,hb])
  omega

end A211384Offset19
#print axioms A211384Offset19.changes_count
#print axioms A211384Offset19.changes64
