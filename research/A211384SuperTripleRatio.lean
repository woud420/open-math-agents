import A211384SuperTripleTwoSides

/-!
# Uniform prime witnesses when the two doubling quotients are far apart

The bound on q depends only on the number of desired prime choices,
and r can be any prime. Both B and G remain arbitrary.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
variable {i K : ℕ}

theorem block (hi : 0 < i) (hK : 0<K) :
    ∀ᶠ p : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ k,
      (f k).Prime ∧ 3<f k ∧ i*p ≤ 2000*f k ∧ 2000*f k ≤ (i+1)*p := by
  let D := (2*i+1)*K
  have hD : 0<D := by unfold D;positivity
  obtain ⟨m,hm⟩ := eventually_atTop.mp (prime_block hD K)
  filter_upwards [eventually_ge_atTop (4000*K*(m+2*i+4))] with p hp
  let d := p/(4000*K)
  have hd : m+2*i+4 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hl : p < 4000*K*(d+1) := Nat.lt_mul_div_succ _ (by omega)
  have hu : 4000*K*d ≤ p := Nat.mul_div_le ..
  obtain ⟨f,hf⟩ := hm d (by omega)
  refine ⟨f,fun k => ?_⟩
  obtain ⟨hk,h₀,h₁⟩ := hf k
  have h₂ : 3 < f k := by have := Nat.le_mul_of_pos_left d hD;omega
  unfold D at h₀ h₁
  exact ⟨hk,h₂,by nlinarith [Nat.mul_le_mul_left i hl.le,
    Nat.mul_le_mul_left K (by omega : 2*i≤d)],
    by nlinarith [Nat.mul_le_mul_left (i+1) hu]⟩

def PrimeLoss (q r B K : ℕ) : Prop :=
  (∃ y, (y=3 ∨ y=5) ∧ ∃ f : Fin K ↪ ℕ, ∀ k, (f k).Prime ∧
    q*r ≤ 5*f k ∧ 3*y*f k<4*(q*r) ∧ B*Q 3 (y*f k)<Q 3 (f k)) ∨
  (∃ f : Fin K ↪ ℕ, ∀ k, (f k).Prime ∧ 3<f k ∧ q ≤ 5*f k ∧
    f k < 2*q ∧ B*Q 2 (f k*r)<Q 2 r)

theorem prime_witness (hK : 0<K) :
    ∀ᶠ q : ℕ in atTop, ∀ r B : ℕ, 0<r → Thin q r B → PrimeLoss q r B K := by
  have hh : ∀ᶠ q : ℕ in atTop, ∀ i ∈ ([47,67,96,194,390] : List ℕ),
      ∃ f : Fin K ↪ ℕ, ∀ k, (f k).Prime ∧ 3<f k ∧
        10*i*q ≤ 2000*f k ∧ 2000*f k ≤ (10*i+1)*q := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    filter_upwards [block (by decide : 0<10*47) hK,block (by decide : 0<10*67) hK,
      block (by decide : 0<10*96) hK,block (by decide : 0<10*194) hK,
      block (by decide : 0<10*390) hK] with q hu hv hw hx hy i hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((block (by decide : 0<460) hK).and (block (by decide : 0<667) hK))
  filter_upwards [hh,eventually_ge_atTop m] with q h hq r B hr he
  have h₀ := hm (q*r) (hq.trans (Nat.le_mul_of_pos_right _ hr))
  rcases he with he|he|⟨i,hi,he⟩
  · obtain ⟨f,hf⟩ := h₀.1
    refine .inl ⟨5,.inr rfl,f,fun k => ?_⟩
    obtain ⟨hk,hl,hu,hv⟩ := hf k
    exact ⟨hk,by omega,by omega,he _ hu (by omega)⟩
  · obtain ⟨f,hf⟩ := h₀.2
    refine .inl ⟨3,.inl rfl,f,fun k => ?_⟩
    obtain ⟨hk,hl,hu,hv⟩ := hf k
    exact ⟨hk,by omega,by omega,he _ hu (by omega)⟩
  obtain ⟨f,hf⟩ := h i hi
  refine .inr ⟨f,fun k => ?_⟩
  obtain ⟨hk,hl,hu,hv⟩ := hf k
  have h₁ : i*q ≤ 200*f k := by rw [mul_assoc] at hu;omega
  have h₂ : 200*f k ≤ (i+1)*q := by rw [add_mul,mul_assoc] at hv;rw [add_mul];omega
  have h₃ : q ≤ 5*f k ∧ f k < 2*q := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨hk,hl,h₃.1,h₃.2,he _ ?_ ?_⟩
  · rw [←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right r h₁
  rw [←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right r h₂

theorem ratio (hK : 0<K) :
    ∀ᶠ q : ℕ in atTop, ∀ r B G : ℕ, q.Prime → r.Prime →
      a (4*(q*r)) ≤ G*M (2*q*r) →
      Q 2 r^2 ≤ B^7*G^3*Q 2 q^3 ∨ PrimeLoss q r B K := by
  filter_upwards [prime_witness hK,eventually_ge_atTop 3] with q h hq r B G hp hr ha
  by_cases hb : Q 2 r^2 ≤ B^7*G^3*Q 2 q^3
  · exact .inl hb
  exact .inr (h r B hr.pos (thin_of_ratio hp hr hq ha (lt_of_not_ge hb)))

theorem ratio_drop (hK : 0<K) :
    ∀ᶠ q : ℕ in atTop, ∀ r B : ℕ, q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      Q 2 r^2 ≤ B^7*4^3*Q 2 q^3 ∨ PrimeLoss q r B K := by
  filter_upwards [ratio hK] with q h r B hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have ha := two_m (by omega) hv hw
  rw [show 2*(2*q*r)=4*(q*r) by ring] at ha
  exact h r B 4 hq hr ha

theorem fifth (hK : 0<K) :
    ∀ᶠ q : ℕ in atTop, ∀ r B : ℕ, 0<r →
      Q 2 r^5 ≤ B^7*Q 4 (q*r)^3 ∨ PrimeLoss q r B K := by
  filter_upwards [prime_witness hK,eventually_gt_atTop 0] with q h hq r B hr
  by_cases hb : Q 2 r^5 ≤ B^7*Q 4 (q*r)^3
  · exact .inl hb
  exact .inr (h r B hr (thin_of_fifth hq hr (lt_of_not_ge hb)))

theorem fifth_at_two (hK : 0<K) :
    ∀ᶠ q : ℕ in atTop, ∀ r B : ℕ, 0<r → Q 2 (2*q*r)=2 →
      Q 2 r^5 ≤ B^7*(2*Q 2 (q*r))^3 ∨ PrimeLoss q r B K := by
  filter_upwards [fifth hK,eventually_gt_atTop 0] with q h hq r B hr hv
  have h₀ : Q 4 (q*r) = 2*Q 2 (q*r) := by
    apply Nat.eq_of_mul_eq_mul_right (apos (Nat.mul_pos hq hr))
    rw [mul_Q,mul_assoc,mul_Q,←mul_assoc 2 q r]
    have h₂ := mul_Q 2 (2*q*r)
    rw [hv,show 2*(2*q*r)=4*(q*r) by ring] at h₂
    exact h₂.symm
  exact h₀ ▸ h r B hr

end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.fifth
#print axioms SuperGrowth.Triple.Uniform.fifth_at_two
#print axioms SuperGrowth.Triple.Uniform.ratio_drop
#print axioms SuperGrowth.Triple.Uniform.ratio
