import A211384Jump17Absolute

/-!
# A simultaneous earlier loss at all multipliers

Let m be the first index after 7 where a(2m-2) < 2a(m).  For every
2 ≤ p ≤ (m-1)/7 let x = ⌈m/p⌉. Then 2x-2 ≥ x and Qp(2x-2) < Qp(x).
Both indices px and p(2x-2) lie in [m,2m-2]. Moreover m is composite.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {n p q x y z t L H C b c m : ℕ}

set_option maxHeartbeats 75000000 in
theorem seed (hl : 8≤ m) (hu : m≤2500000) : 2*a m < a (2*m-2) :=
  sampleCover_sound (δ:=2) (xs:=[8,13,17,25,37,62,104,191,365,545,725,1101,1703,2771,
    5285,8873,17289,34319,65939,123479,232049,457709,914939,1702250,2499750,2500000])
    (by decide +kernel) hl hu

structure First (m : ℕ) : Prop where
  large : 2500000< m
  short : a (2*m-2)<2*a m
  lower : ∀ i, 8≤ i → i< m → 2*a i≤a (2*i-2)

theorem first (hn : 7≤n) (hv : mult 2 n=2) :
    ∃ m, m≤n ∧ First m := by
  have hn₀ := low_double hn hv
  have hs : a (2*n-2)<2*a n := by
    have h := increasing (show 2*n-2<2*n by omega)
    rwa [mult_eq 2 n,hv] at h
  have hex : ∃ m, 8≤ m ∧ a (2*m-2)<2*a m := ⟨n,by omega,hs⟩
  let m := Nat.find hex
  obtain ⟨hm,h⟩ := Nat.find_spec hex
  refine ⟨m,Nat.find_min' hex ⟨by omega,hs⟩,?_,h,?_⟩
  · by_contra! hk
    exact h.not_ge (seed hm hk).le
  intro i hi hi'
  exact le_of_not_gt (fun h => Nat.find_min hex hi' ⟨hi,h⟩)

theorem First.composite (hf : First m) : ¬m.Prime := by
  have hm := hf.large
  have h := hf.lower (m-1) (by omega) (by omega)
  have h₀ : a (2*(m-1)-2)+2 ≤ a (2*m-2) := by
    have := increasing (show 2*(m-1)-2<2*m-3 by omega)
    have := increasing (show 2*m-3<2*m-2 by omega)
    omega
  intro hp
  have := OMA.A211384.prime_increment m (by omega) hp
  have := hf.short
  omega

theorem First.scale (hf : First m) (hp : 2≤p) (hx : 8≤x)
    (hx₁ : p*(x-1)< m) (hx₂ : m≤p*x) :
    p*(2*x-2) ≤ 2*m-2 ∧ mult p (2*x-2) < mult p x := by
  have hl : p*(2*x-2) ≤ 2*m-2 := by
    rw [show 2*x-2=2*(x-1) by omega,mul_left_comm]
    omega
  have hm : x< m := by
    have := Nat.mul_le_mul_right (x-1) hp
    omega
  have h₁ := (increasing.monotone hl).trans_lt
    (hf.short.trans_le (Nat.mul_le_mul_left 2 (increasing.monotone hx₂)))
  rw [mult_eq p (2*x-2), mult_eq p x,mul_left_comm 2] at h₁
  exact ⟨hl,Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left _ (hf.lower x hx hm)).trans_lt h₁)⟩

theorem First.uniform (hf : First m) (hp : 2≤p) (hl : 7*p< m) :
    ∃ x, 8≤x ∧ p*(x-1)< m ∧ m≤p*x ∧ p*(2*x-2)≤2*m-2 ∧
      mult p (2*x-2)< mult p x := by
  have hp₀ : 0<p := by omega
  let x := (m-1)/p+1
  have hx : 8≤x := Nat.succ_le_succ ((Nat.le_div_iff_mul_le hp₀).mpr (by omega))
  have h₁ : p*(x-1)< m := by
    unfold x
    rw [Nat.add_sub_cancel]
    have := Nat.mul_div_le (m-1) p
    omega
  have h₂ : m≤p*x := by
    have := Nat.mod_add_div (m-1) p
    have := Nat.mod_lt (m-1) hp₀
    unfold x
    rw [Nat.mul_succ]
    omega
  exact ⟨x,hx,h₁,h₂,hf.scale hp hx h₁ h₂⟩

end A211384Jump17
#print axioms A211384Jump17.seed
#print axioms A211384Jump17.first
#print axioms A211384Jump17.First.composite
#print axioms A211384Jump17.First.scale
#print axioms A211384Jump17.First.uniform
