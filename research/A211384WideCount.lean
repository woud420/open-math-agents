import A211384WideBlock

/-!
# Elementary lower sieve, counting recurrences

Estimate counts of multiples of an auxiliary d in (i,i+w] remaining
after sieving out a finite set S of primes. Inserting a new prime
costs a second error with auxiliary modulus qd.
-/

noncomputable section
namespace A211384Wide.Sieve
open Finset
set_option maxHeartbeats 2000000

def count (i w d : ℕ) (S : Finset ℕ) : ℝ :=
  ↑(#{t ∈ Ioc i (i+w) | d ∣ t ∧ ∀ q ∈ S, ¬q ∣ t})

def main (w d : ℕ) (S : Finset ℕ) : ℝ := (w:ℝ)/d*density S
def err (i w d : ℕ) (S : Finset ℕ) : ℝ := count i w d S - main w d S
def regular (S : Finset ℕ) (d : ℕ) : Prop := 0<d ∧ ∀ q ∈ S, Nat.Coprime d q
def good (i w : ℕ) (S : Finset ℕ) (ε E : ℝ) : Prop :=
  ∀ d, regular S d → |err i w d S| ≤ ε*main w d S + E

theorem count_nonneg (i w d : ℕ) (S : Finset ℕ) : 0≤count i w d S := by
  unfold count
  positivity

theorem main_nonneg {S : Finset ℕ} (hs : ∀ q ∈ S, Nat.Prime q) (w d : ℕ) : 0≤main w d S :=
  mul_nonneg (by positivity) (density_nonneg hs)

theorem count_mono {S T : Finset ℕ} (h : S⊆T) (i w d : ℕ) :
    count i w d T≤count i w d S := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨h₀,h₁,fun q hq => h₂ q (h hq)⟩

theorem main_union {S T : Finset ℕ} (h : Disjoint S T) (w d : ℕ) :
    main w d (S∪T)=main w d S*density T := by
  unfold main density
  rw [prod_union h,mul_assoc]

theorem regular_left {S T : Finset ℕ} {d : ℕ} (hr : regular (S∪T) d) : regular S d :=
  ⟨hr.1,fun q hq => hr.2 q (mem_union_left T hq)⟩

theorem regular_insert {S : Finset ℕ} {d q : ℕ} (h : regular (insert q S) d) :
    regular S d ∧ Nat.Coprime d q :=
  ⟨⟨h.1,fun r hr => h.2 r (mem_insert_of_mem hr)⟩,h.2 q (mem_insert_self ..)⟩

theorem regular_mul {S : Finset ℕ} {d q : ℕ} (hr : regular S d) (hq : Nat.Prime q)
    (h : q∉S) (hs : ∀ p ∈ S, Nat.Prime p) : regular S (d*q) := by
  refine ⟨Nat.mul_pos hr.1 hq.pos,fun p hp => Nat.Coprime.mul_left (hr.2 p hp) ?_⟩
  exact (Nat.coprime_primes hq (hs p hp)).mpr (fun e => h (e ▸ hp))

theorem count_insert {S : Finset ℕ} {d q : ℕ} (hc : Nat.Coprime d q) (i w : ℕ) :
    count i w d (insert q S) = count i w d S - count i w (d*q) S := by
  let R := {t ∈ Ioc i (i+w) | d ∣ t ∧ ∀ r ∈ S, ¬r ∣ t}
  have h₀ : R.filter (fun t => q ∣ t) =
      {t ∈ Ioc i (i+w) | d*q ∣ t ∧ ∀ r ∈ S, ¬r ∣ t} := by
    ext t
    simp only [R,mem_filter]
    constructor
    · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
      exact ⟨h₁,hc.mul_dvd_of_dvd_of_dvd h₂ h₄,h₃⟩
    rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,(dvd_mul_right d q).trans h₂,h₃⟩,(dvd_mul_left q d).trans h₂⟩
  have h₁ : R.filter (fun t => ¬q ∣ t) =
      {t ∈ Ioc i (i+w) | d ∣ t ∧ ∀ r ∈ insert q S, ¬r ∣ t} := by
    ext t
    simp only [R,mem_filter,forall_mem_insert]
    tauto
  have h₂ := card_filter_add_card_filter_not (s:=R) (fun t => q ∣ t)
  rw [h₀,h₁] at h₂
  rw [eq_sub_iff_add_eq,add_comm]
  unfold count
  exact_mod_cast h₂

theorem err_insert {S : Finset ℕ} {d q : ℕ} (hs : q∉S) (hc : Nat.Coprime d q)
    (i w : ℕ) :
    err i w d (insert q S)=err i w d S-err i w (d*q) S := by
  unfold err main density
  rw [count_insert hc,prod_insert hs,Nat.cast_mul,←div_div]
  simp only [div_eq_mul_inv]
  ring

theorem count_empty {d : ℕ} (hd : 0<d) (i w : ℕ) :
    count i w d ∅ = ↑((i+w)/d:ℕ) - (↑(i/d:ℕ):ℝ) := by
  unfold count
  simp only [notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  rw [←Nat.cast_sub (Nat.div_le_div_right (show i≤ i+w by omega)),←Nat.card_Ioc]
  apply congrArg
  refine Finset.card_bij' (fun t _ => t/d) (fun k _ => k*d) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h₀,h₁⟩ := mem_filter.mp ht
    obtain ⟨h₂,h₃⟩ := mem_Ioc.mp h₀
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.div_mul_cancel h₁]),
      Nat.div_le_div_right h₃⟩
  · intro k hk
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp h₀,
      (Nat.le_div_iff_mul_le hd).mp h₁⟩,dvd_mul_left ..⟩
  · exact fun _ ht => Nat.div_mul_cancel (mem_filter.mp ht).2
  · exact fun _ _ => Nat.mul_div_cancel _ hd

theorem good_empty (i w : ℕ) (ε : ℝ) (he : 0≤ε) : good i w ∅ ε 1 := by
  intro d hd
  have h₀ := hd.1
  refine le_trans (b:=1) ?_ (le_add_of_nonneg_left
    (mul_nonneg he (main_nonneg (by simp) w d)))
  unfold err main density
  rw [count_empty h₀,prod_empty,mul_one]
  have h₁ (n : ℕ) : (↑(n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ↑(n/d:ℕ)+1 := by
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),add_mul,one_mul]
    exact ⟨by exact_mod_cast Nat.div_mul_le_self n d,by exact_mod_cast
      (Nat.lt_div_mul_add (a:=n) h₀).le⟩
  obtain ⟨h₂,h₃⟩ := h₁ (i+w)
  rw [Nat.cast_add,add_div] at h₂ h₃
  exact abs_le.mpr ⟨by linarith [(h₁ i).1],by linarith [(h₁ i).2]⟩

#print axioms good_empty
#print axioms err_insert
end A211384Wide.Sieve
