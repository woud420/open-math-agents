import A211384Track22RecoverStripMoment

/-!
# Covering the whole interval by fits in equal blocks
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {B D J H N : ℕ} {P : Finset ℕ} {f : ℕ → ℝ}

structure ScaleCover (P : Finset ℕ) (f : ℕ → ℝ) (k D J H B : ℕ) : Prop where
  depth : 2 ≤ D
  size : 0 < B
  strip : 100 ≤ J
  many : #P=D*J
  primes : StepPool P (2*D*J) H
  width : 4*D*H*H ≤ B
  slopes : ∀ i ∈ P, ScaleSample k J B i (f i)

def stripNoFit (P : Finset ℕ) (f : ℕ → ℝ) (J p : ℕ) := ¬∃ i ∈ P, ∃ t, ScaleFit (f i) J p t

noncomputable def stripMissed (P : Finset ℕ) (f : ℕ → ℝ) (J p : ℕ) : ℕ := by
  classical
  exact if stripNoFit P f J p then 1 else 0

theorem ScaleCover.block (h : ScaleCover P f k D J H B) (p : ℕ) :
    (D+2)*(∑ i ∈ range B, stripMissed P f J (p+i)) ≤ 3*B := by
  classical
  choose! A U hc ht using fun i hi => (h.slopes i hi).strips p
  have hp (b) (hb : b ∈ P) (d) (hd : d ∈ P) : 4*D*b*d ≤ B :=
    le_trans (by gcongr;exact (h.primes.good _ hb).2.2;exact (h.primes.good _ hd).2.2) h.width
  have hs : StripFamily P A U D J B := by
    refine ⟨h.size,h.depth,(by have := h.strip;omega),h.many.ge,?_,hp⟩
    intro b hb
    obtain ⟨hh,he,_⟩ := h.primes.good _ hb
    have hx := (Nat.le_mul_of_pos_right (4*D*b) hh.pos).trans (hp b hb b hb)
    exact ⟨hh,hc b hb,he.le,(by linarith only [hx,(Nat.zero_le (D*b))])⟩
  refine le_trans (Nat.mul_le_mul_left _ ?_) hs.miss
  unfold stripMissed
  rw [←card_filter]
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,sum_eq_zero ?_⟩
  intro b hb
  by_cases hf : A211384Rounding.LastFall.strip (A b) b J (U b) i
  · exact (he ⟨b,hb,ht b hb i (mem_range.mp hi) hf⟩).elim
  exact if_neg hf

theorem ScaleCover.misses (h : ScaleCover P f k D J H B) (hd : B ∣ N) :
    (D+2)*#(scaleMiss P f J N) ≤ 3*N := by
  classical
  have hm : #(scaleMiss P f J N) = ∑ p ∈ range N, stripMissed P f J p := by
    unfold scaleMiss stripMissed stripNoFit
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hm]
  clear hm
  obtain ⟨m,rfl⟩ := hd
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,Nat.mul_add (D+2),Nat.mul_add 3]
    exact Nat.add_le_add ih (h.block _)

theorem scale_cover (hk : scaleReady k) (hd : 2 ≤ D) (hj : 100 ≤ J) (hb : 0 < B)
    (hp : StepPool P (2*D*J) H) (hm : #P=D*J) (hw : 4*D*H*H ≤ B)
    (hf : 4*B*J ≤ 2^k) :
    ∃ f, ScaleCover P f k D J H B := by
  have ht (b : ℕ) (h : b ∈ P) : ∃ μ, ScaleSample k J B b μ := by
    obtain ⟨he,hu,_⟩ := hp.good _ h
    exact scale_choose hj ((Nat.le_mul_of_pos_left J (by omega : 0 < 2*D)).trans hu.le)
      he hk hb hf
  choose! f hf' using ht
  exact ⟨f,hd,hb,hj,hm,hp,hw,hf'⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ScaleCover.block
#print axioms A211384Rounding.LastFall.ScaleCover.misses
#print axioms A211384Rounding.LastFall.scale_cover
