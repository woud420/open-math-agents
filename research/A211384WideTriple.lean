import A211384WideScale

/-!
# Three simultaneous residues in the elementary lower sieve

At primes above three, omit the residue classes 0, 1 and −1.
A surviving multiple of six gives a rough triple around its center.
-/

noncomputable section
namespace A211384Wide.Triple
open Finset
set_option maxHeartbeats 2200000

def clean (q t : ℕ) : Prop := ¬ t ≡ 0 [MOD q] ∧ ¬ t ≡ 1 [MOD q] ∧ ¬ t ≡ q-1 [MOD q]
instance (q t : ℕ) : Decidable (clean q t) := by unfold clean; infer_instance

def row (i w d r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  {t ∈ Ioc i (i+w) | t ≡ r [MOD d] ∧ ∀ q ∈ S, clean q t}

def count (i w d r : ℕ) (S : Finset ℕ) : ℝ := (row i w d r S).card
def density (T : Finset ℕ) : ℝ := ∏ q ∈ T,(1-3/(q:ℝ))
def inflation (T : Finset ℕ) : ℝ := ∏ q ∈ T,(1+8/(q:ℝ))
def main (w d : ℕ) (S : Finset ℕ) : ℝ := (w:ℝ)/d*density S
def err (i w d r : ℕ) (S : Finset ℕ) : ℝ := count i w d r S - main w d S
def good (i w : ℕ) (S : Finset ℕ) (ε E : ℝ) : Prop :=
  ∀ d r, Sieve.regular S d → |err i w d r S| ≤ ε*main w d S + E
def valid (T : Finset ℕ) : Prop := ∀ q∈T, Nat.Prime q ∧ 5≤q

theorem count_nonneg (i w d r : ℕ) (S : Finset ℕ) : 0≤count i w d r S := by
  unfold count
  positivity

theorem count_mono {S T : Finset ℕ} (h : S⊆T) (i w d r : ℕ) :
    count i w d r T≤count i w d r S := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨h₀,h₁,fun q hq => h₂ q (h hq)⟩

theorem count_empty {d : ℕ} (hd : 0<d) (i w r : ℕ) :
    count i w d r ∅ = Sieve.count (i+(d-r%d)) w d ∅ := by
  let v := d-r%d
  have hv : r+v ≡ 0 [MOD d] := by
    have he : r+v=d*(r/d+1) := by
      unfold v
      rw [mul_add,mul_one]
      have := Nat.div_add_mod r d
      have := Nat.mod_lt r hd
      omega
    exact Nat.modEq_zero_iff_dvd.mpr ⟨_,he⟩
  have h₀ (t : ℕ) : t ≡ r [MOD d] ↔ d∣t+v := by
    rw [←Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (h.add_right v).trans hv,fun h => Nat.ModEq.add_right_cancel' v (h.trans hv.symm)⟩
  unfold count row Sieve.count
  simp only [notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  apply congrArg
  refine Finset.card_bij' (fun t _ => t+v) (fun k _ => k-v) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(h₀ _).mp h₂⟩
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(h₀ _).mpr
      (by rwa [Nat.sub_add_cancel (by omega : v≤k)])⟩
  · exact fun _ _ => Nat.add_sub_cancel ..
  · intro k hk
    have h := (mem_Ioc.mp (mem_filter.mp hk).1).1
    exact Nat.sub_add_cancel (by omega)

theorem good_empty (i w : ℕ) (ε : ℝ) (he : 0≤ε) : good i w ∅ ε 1 := by
  intro d r hd
  have h := Sieve.good_empty (i+(d-r%d)) w ε he d hd
  unfold err main density
  rw [count_empty hd.1]
  simpa only [Sieve.err,Sieve.main,Sieve.density,prod_empty] using h

theorem count_insert {S : Finset ℕ} {d q : ℕ} (hq : 5≤q) (hc : Nat.Coprime d q)
    (i w r : ℕ) :
    ∃ a b c, count i w d r (insert q S) =
      count i w d r S - count i w (d*q) a S - count i w (d*q) b S - count i w (d*q) c S := by
  obtain ⟨a,ha₁,ha₂⟩ := Nat.chineseRemainder hc r 0
  obtain ⟨b,hb₁,hb₂⟩ := Nat.chineseRemainder hc r 1
  obtain ⟨c,hc₁,hc₂⟩ := Nat.chineseRemainder hc r (q-1)
  refine ⟨a,b,c,?_⟩
  have h₀ {x y : ℕ} (h₁ : x ≡ r [MOD d]) (h₂ : x ≡ y [MOD q]) (t : ℕ) :
      t ≡ x [MOD d*q] ↔ t ≡ r [MOD d] ∧ t ≡ y [MOD q] := by
    rw [←Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact and_congr ⟨fun h => h.trans h₁,fun h => h.trans h₁.symm⟩
      ⟨fun h => h.trans h₂,fun h => h.trans h₂.symm⟩
  let R := row i w d r S
  let U := R.filter (fun t => ¬t ≡ 0 [MOD q])
  let V := U.filter (fun t => ¬t ≡ 1 [MOD q])
  have h₁ : R.filter (fun t => t ≡ 0 [MOD q])=row i w (d*q) a S := by
    ext t
    simp only [R,row,mem_filter,h₀ ha₁ ha₂]
    tauto
  have h₂ : U.filter (fun t => t ≡ 1 [MOD q])=row i w (d*q) b S := by
    ext t
    have h : t ≡ 1 [MOD q] → ¬ t ≡ 0 [MOD q] := by
      intro h h'
      have := (h.symm.trans h').eq_of_lt_of_lt (by omega) (by omega)
      omega
    simp only [U,R,row,mem_filter,h₀ hb₁ hb₂]
    tauto
  have h₃ : V.filter (fun t => t ≡ q-1 [MOD q])=row i w (d*q) c S := by
    ext t
    have h : t ≡ q-1 [MOD q] → ¬ t ≡ 0 [MOD q] := by
      intro h h'
      have := (h.symm.trans h').eq_of_lt_of_lt (by omega) (by omega)
      omega
    have h' : t ≡ q-1 [MOD q] → ¬ t ≡ 1 [MOD q] := by
      intro h h'
      have := (h.symm.trans h').eq_of_lt_of_lt (by omega) (by omega)
      omega
    simp only [V,U,R,row,mem_filter,h₀ hc₁ hc₂]
    tauto
  have h₄ : V.filter (fun t => ¬t ≡ q-1 [MOD q])=row i w d r (insert q S) := by
    ext t
    simp only [V,U,R,row,mem_filter,forall_mem_insert]
    unfold clean
    tauto
  have h₅ := card_filter_add_card_filter_not (s:=R) (fun t => t ≡ 0 [MOD q])
  have h₆ := card_filter_add_card_filter_not (s:=U) (fun t => t ≡ 1 [MOD q])
  have h₇ := card_filter_add_card_filter_not (s:=V) (fun t => t ≡ q-1 [MOD q])
  rw [h₁] at h₅
  rw [h₂] at h₆
  rw [h₃,h₄] at h₇
  change #(row i w (d*q) a S)+#U=#R at h₅
  change #(row i w (d*q) b S)+#V=#U at h₆
  have h₈ : #R = #(row i w d r (insert q S))+#(row i w (d*q) a S)+
      #(row i w (d*q) b S)+#(row i w (d*q) c S) := by omega
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  unfold count
  exact_mod_cast (show #(row i w d r (insert q S))+#(row i w (d*q) c S)+
    #(row i w (d*q) b S)+#(row i w (d*q) a S)=#R by omega)

theorem err_insert {S : Finset ℕ} {d q : ℕ} (hs : q∉S) (hq : 5≤q)
    (hc : Nat.Coprime d q) (i w r : ℕ) :
    ∃ a b c, err i w d r (insert q S)=err i w d r S-err i w (d*q) a S-
      err i w (d*q) b S-err i w (d*q) c S := by
  obtain ⟨a,b,c,h⟩ := count_insert (S:=S) hq hc i w r
  refine ⟨a,b,c,?_⟩
  unfold err main density
  rw [h,prod_insert hs,Nat.cast_mul,←div_div]
  simp only [div_eq_mul_inv]
  ring

#print axioms good_empty
#print axioms err_insert
end A211384Wide.Triple
