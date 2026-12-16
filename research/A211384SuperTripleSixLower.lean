import A211384SuperTripleSixGrid

/-!
# Uniform lower bounds on the reduced denominator
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
namespace Six
variable {i K L X Y U V T : ℕ}

theorem greedy_pos (hx : 0<x) (hy : 0<y) : 0<greedy x y := by
  have h := apos (show 0<level x y by unfold level base;positivity)
  rw [←greedy_mul] at h
  exact Nat.pos_of_mul_pos_right h

theorem bound (ho : q≤r) (hx : Nearby 72 q x) (hy : Nearby 75 r y)
    (ha : T*a (4*(q*r)) ≤ Q 6 x*Q 6 y*a (q*r)) :
    T*greedy x y < reduced x y := by
  have hx₀ := hx.prime.pos
  have hy₀ := hy.prime.pos
  obtain ⟨_,h₁,_,h₂⟩ := sizes ho hx hy
  have hp := Nat.mul_pos (qpos (by decide : 0<6) hx₀) (qpos (by decide : 0<6) hy₀)
  have hb : 0<base x y := by unfold base;positivity
  apply lt_denom (advance_pos hx₀ hy₀)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (base x y))
  rw [mul_assoc,advance_mul hx₀ hy₀,mul_assoc,greedy_mul]
  exact (Nat.mul_le_mul_left _ (increasing.monotone h₂.le)).trans_lt
    (ha.trans_lt (Nat.mul_lt_mul_of_pos_left (increasing h₁) hp))

theorem strong (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r x y T, q≤r → Nearby 72 q x → Nearby 75 r y →
      T*Q 4 (q*r) ≤ C*(Q 2 q*Q 2 r) →
      T*greedy x y < reduced x y := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (local_growth 1)
  filter_upwards [local_growth C,eventually_ge_atTop m] with q h hq r x y T ho hx hy ha
  have hx' := h _ _ hx
  have hy' := hm r (by omega) _ _ hy
  rw [one_mul] at hy'
  apply bound ho hx hy
  rw [←mul_Q,←mul_assoc]
  exact Nat.mul_le_mul_right _ (ha.trans (by rw [←mul_assoc];exact Nat.mul_le_mul hx'.le hy'.le))

theorem prime_low (C G : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → q.Prime → r.Prime →
      a (4*(q*r)) ≤ G*M (2*q*r) →
      ∀ x y, Nearby 72 q x → Nearby 75 r y →
        C*deficit q r*greedy x y < reduced x y := by
  filter_upwards [strong (C*G)] with q h r ho hq hr ha x y hx hy
  apply h r x y _ ho hx hy
  apply Nat.le_of_mul_le_mul_right _ (apos (Nat.mul_pos hq.pos hr.pos))
  rw [mul_assoc,mul_Q]
  convert Nat.mul_le_mul_left C (deficit_cost hq hr ha) using 1 <;> ring

theorem at_drop (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      ∀ x y, Nearby 72 q x → Nearby 75 r y →
        C*deficit q r*greedy x y < reduced x y := by
  filter_upwards [prime_low C 4] with q h r ho hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have h₀ := two_m (by omega) hv hw
  rw [show 2*(2*q*r)=4*(q*r) by ring] at h₀
  exact h r ho hq hr h₀

def side (c : Fin 4) (x y : ℕ) :=
  if c=0 then common x y else if c=1 then common y x else center x y

def kept (c : Fin 4) (x y : ℕ) := (reduced x y).gcd (side c x y)

theorem some_side (hx : 1<x) (hy : 1<y) (h : 0<reduced x y) :
    ∃ c, reduced x y ≤ kept c x y ^ 3 := by
  let X := kept 0 x y
  let Y := kept 1 x y
  let Z := kept 2 x y
  have hm : reduced x y ∣ X*Y*Z := by
    simpa [X,Y,Z,kept,side] using distribute_three (reduced_dvd hx hy)
  have hp : reduced x y ≤ X*Y*Z := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ h)
      (Nat.gcd_pos_of_pos_left _ h)) (Nat.gcd_pos_of_pos_left _ h)) hm
  let A := max (max X Y) Z
  have hx' : X ≤ A := (le_max_left ..).trans (le_max_left ..)
  have hy' : Y ≤ A := (le_max_right ..).trans (le_max_left ..)
  have hz' : Z ≤ A := le_max_right ..
  have ht : reduced x y ≤ A^3 := hp.trans
    ((Nat.mul_le_mul (Nat.mul_le_mul hx' hy') hz').trans_eq (by ring))
  unfold A at ht
  rcases max_choice (max X Y) Z with h₁|h₁
  · rw [h₁] at ht
    rcases max_choice X Y with h₂|h₂
    · rw [h₂] at ht
      exact ⟨0,ht⟩
    rw [h₂] at ht
    exact ⟨1,ht⟩
  rw [h₁] at ht
  exact ⟨2,ht⟩

structure Charge (c : Fin 4) (x y q r C L : ℕ) : Prop where
  earlier : ∀ d ∈ (level x y).properDivisors, d<2*(q*r)
  lower : C*deficit q r*greedy x y < reduced x y
  held : reduced x y ≤ kept c x y ^ 3
  power : largePrimePower L (kept c x y)

theorem charges (hK : 0<K) (C L : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      ∃ c, ∃ f g : Fin K ↪ ℕ, (∀ i, Nearby 72 q (f i)) ∧
      (∀ j, Nearby 75 r (g j)) ∧ ∀ i j, Charge c (f i) (g j) q r C L := by
  filter_upwards [at_drop (max C (L.factorial^3)),prime_grid hK]
    with q h hh r ho hq hr hv hw
  apply hh r ho (fun c x y => Charge c x y q r C L)
  intro x y hx hy
  have hb := h _ ho hq hr hv hw _ _ hx hy
  have hd := deficit_pos hq.pos hr.pos
  have hg := greedy_pos hx.prime.pos hy.prime.pos
  obtain ⟨c,hc⟩ := some_side hx.prime.one_lt hy.prime.one_lt (Nat.zero_lt_of_lt hb)
  refine ⟨c,fun _ hd => previous ho hx hy hd,?_,hc,large_factor ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..))).trans_lt hb
  have ht : L.factorial^3 ≤ max C (L.factorial^3)*deficit q r*greedy x y :=
    (le_max_right ..).trans ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hg))
  exact lt_of_not_ge fun he => (ht.trans_lt (hb.trans_le hc)).not_ge (Nat.pow_le_pow_left he 3)

end Six
end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.Six.strong
#print axioms SuperGrowth.Triple.Uniform.Sampling.Six.at_drop
#print axioms SuperGrowth.Triple.Uniform.Sampling.Six.charges
