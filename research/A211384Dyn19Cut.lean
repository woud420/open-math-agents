import A211384Dyn19Jumps
import A211384Bit19LogPrimes

/-!
# The last row of size at most four times the initial term

When a(4m) ≤ 36 a(m), let b be the last index up to 2m whose
term is at most 4 a(m). The two prime counts below are then bounded
on opposite sides of b, with no assumed bound on a(2m).
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 3000000
variable {m t b y k : ℕ}

/-- If 21 divides the intermediate index, the gap in a steady row
must strictly exceed six. -/
theorem scale21 (hp : t.Prime) (ht : t%21=11)
    (hs : mult 2 (t-1)=mult 2 t) : 9≤ mult 2 t := by
  have h₀ := scale_constant_dvd (by omega) hp hs
  rw [show a 2=3 by decide] at h₀
  have h₁ := (by decide +kernel : 6∣a 21).trans (term_dvd (show 21∣2*t-1 by omega))
  have h₂ := hp.eq_two_or_odd.resolve_left (by omega)
  have h₃ := (by decide : 6∣a 4).trans (term_dvd (show 4∣2*(t-1) by omega))
  have h₄ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₅ := increasing (show 2*t-1<2*t by omega)
  have h₆ : a (2*t) = a (2*(t-1)) + mult 2 t := by
    rw [mult_eq 2 t,mult_eq 2 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  omega

def left32 (m b : ℕ) : Finset ℕ :=
  (Ioc m (2*m)).filter fun t => t.Prime ∧ t%32=11 ∧ (3*t-1)/2 ≤ b ∧ 3*t<4*m

def right21 (m b : ℕ) : Finset ℕ :=
  (Ioo b (2*m)).filter fun t => t.Prime ∧ t%21=11

theorem bound32 (hm : 2≤ m) (hu : a (4*m)≤36*a m) (hb : a b≤4*a m) :
    (left32 m b).card≤71 := by
  by_contra! h
  let f := (left32 m b).orderEmbOfCardLe (show 72≤ (left32 m b).card by omega)
  have h₀ : 72*a m < 2*a (4*m) := by
    apply jumps hm (by decide : 0<4) (by decide) f
    intro i
    have hi : f i ∈ left32 m b := (left32 m b).orderEmbOfCardLe_mem _ _
    obtain ⟨h₁,hp,hr,hl,ht⟩ := mem_filter.mp hi
    exact ⟨hp,(mem_Ioc.mp h₁).1,ht,
      (by decide +kernel : 4∣a 16).trans (term_dvd (by omega)),
      (by decide : 4∣a 3).trans (term_dvd (by omega)),(increasing.monotone hl).trans hb⟩
  omega

theorem gap21 (hm : 2^128≤ m) (hu : a (4*m)≤36*a m)
    (hb : m<t) (ha : 4*a m<a t) (hp : t.Prime) (hr : t%21=11)
    (hl : t<2*m) : a (2*(t-1))+a m≤a (2*t) := by
  by_contra! h
  have hs := bounded_steady (by decide) hm hp hb (by omega : 2*t<4*m) hu
    (by decide : 1≤2) le_rfl h
  have hh := Nat.mul_le_mul_right (a t) (scale21 hp hr hs)
  rw [←mult_eq] at hh
  have := increasing (show 2*t<4*m by omega)
  omega

theorem bound21 (hm : 2^128≤ m) (hu : a (4*m)≤36*a m) (hb : m≤b)
    (ht : 4*a m < a (b+1)) : (right21 m b).card≤35 := by
  let S := right21 m b
  have h₀ (T : Finset ℕ) (hT : T ⊆ S) (x : ℕ) (hx : b≤x)
      (hh : ∀ i∈T, i≤x) : a (2*b)+T.card*a m≤a (2*x) := by
    induction T using Finset.induction_on_max generalizing x with
    | empty => simpa using increasing.monotone (Nat.mul_le_mul_left 2 hx)
    | @insert i T hmax ih =>
      have hi := hT (mem_insert_self i T)
      obtain ⟨hl,hp,hr⟩ := mem_filter.mp hi
      obtain ⟨hl,hh'⟩ := mem_Ioo.mp hl
      have h₁ : i∉T := fun h => (hmax i h).false
      have h₂ := ih ((subset_insert i T).trans hT) (i-1) (by omega) fun j hj => by
        have := hmax j hj
        omega
      have h₃ := gap21 hm hu (by omega : m < i)
        (ht.trans_le (increasing.monotone (by omega))) hp hr hh'
      have h₄ := increasing.monotone (Nat.mul_le_mul_left 2 (hh i (mem_insert_self i T)))
      rw [card_insert_of_notMem h₁,add_mul,one_mul]
      omega
  by_contra! hc
  have hh := Nat.mul_le_mul_right (a m) (show 36≤S.card from hc)
  by_cases he : b≤2*m
  · have h₁ := h₀ S le_rfl (2*m) he fun i hi => (mem_Ioo.mp (mem_filter.mp hi).1).2.le
    rw [show 2*(2*m)=4*m by omega] at h₁
    have := pos (2*b) (by norm_num at hm;omega)
    omega
  have h₁ := h₀ S le_rfl b le_rfl fun i hi =>
    (mem_Ioo.mp (mem_filter.mp hi).1).2.le.trans (by omega)
  have := pos m (by norm_num at hm;omega)
  omega

theorem cut (hm : 2^128≤ m) (hu : a (4*m)≤36*a m) :
    ∃ b, m≤b ∧ b<2*m ∧ a b≤4*a m ∧ 4*a m<a (b+1) ∧
      (left32 m b).card≤71 ∧ (right21 m b).card≤35 := by
  have hm' : 2≤ m := (by decide : 2≤2^128).trans hm
  obtain ⟨f,hf⟩ := A211384Bit19.supply32 hm (by decide : 100001≤100001)
  have h₀ : 4*a m<a (2*m) := by
    by_contra! hb
    have h₁ := bound32 hm' hu hb
    let g : Fin 100001 → ↥(left32 m (2*m)) := fun i =>
      ⟨f i,by
        obtain ⟨hp,hl,ht,hr⟩ := hf i
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hp,hr,by omega,ht⟩⟩
    have h₂ := Fintype.card_le_of_injective g (fun _ _ e => f.injective (congrArg Subtype.val e))
    rw [Fintype.card_fin,Fintype.card_coe] at h₂
    omega
  let S := (range (2*m+1)).filter fun i => a i≤4*a m
  have h₁ : m∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  let b := S.max' ⟨m,h₁⟩
  have h₂ : m≤b := le_max' S m h₁
  obtain ⟨h₃,h₄⟩ := mem_filter.mp (show b∈S from S.max'_mem _)
  have h₅ : b<2*m := lt_of_not_ge fun hh =>
    (h₀.trans_le ((increasing.monotone hh).trans h₄)).false
  have h₆ : 4*a m<a (b+1) := by
    by_contra! he
    have hh : b+1∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
    exact (Nat.lt_succ_self b).not_ge (le_max' S _ hh)
  exact ⟨b,h₂,h₅,h₄,h₆,bound32 hm' hu h₄,bound21 hm hu h₂ h₆⟩

end A211384Dyn19
#print axioms A211384Dyn19.cut
