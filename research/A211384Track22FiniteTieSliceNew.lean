import A211384Track22FiniteTieSliceDepth

/-!
# Minimal covers for earlier independent losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieNewActive (p q x b i : Nat) :=
  0< i ∧ i<x ∧ i∣x ∧ ¬a (p*i)∣K p (q*x)*a x ∧ ¬tieNew p q x i∣b

def TieNewHits (p q x b : Nat) (l : List Nat) :=
  ∀ i, TieNewActive p q x b i → ∃ d∈l, i∣d

structure TieNewMinimal (p q x b : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed p x d
  hits : TieNewHits p q x b l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed p x d) → TieNewHits p q x b m → l.length≤m.length

theorem TieNewActive.delete (h : TieNewActive p q x b i) :
    ∃ d, Removed p x d ∧ i∣d := by
  obtain ⟨r,d,hr,he,hi⟩ := prime_deletion h.2.1 h.2.2.1
  refine ⟨d,⟨r,hr,?_,he⟩,hi⟩
  intro hv
  subst r
  exact h.2.2.2.1 (Nat.dvd_trans (divides (by rw [he];exact Nat.mul_dvd_mul_left _ hi))
    (Nat.dvd_mul_left ..))

theorem tie_new_minimal_exists (hx : 0<x) (p q b : Nat) : ∃ l, TieNewMinimal p q x b l := by
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieNewHits p q x b l
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) hx
  have he : ∃ i, R i := by
    refine ⟨_,l,rfl,ho,fun _ hd=>(hl _).mp hd,?_⟩
    intro i hi
    obtain ⟨d,hd,hv⟩ := hi.delete
    exact ⟨d,(hl _).mpr hd,hv⟩
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

theorem TieNewMinimal.unique (h : TieNewMinimal p q x b l) (hd : d∈l) :
    ∃ i, TieNewActive p q x b i ∧ i∣d ∧ ∀ j∈l, j≠d → ¬i∣j := by
  have hh : ¬TieNewHits p q x b (l.filter (· != d)) := by
    intro hc
    exact Nat.not_lt_of_le (h.least _ (h.sorted.filter _) (fun j hj=>
      h.deleted j (List.mem_filter.mp hj).1) hc) (tie_filter_short hd)
  unfold TieNewHits at hh
  push Not at hh
  obtain ⟨i,hi,hv⟩ := hh
  have hu : ∀ j∈l, j≠d → ¬i∣j := fun j hj he=>hv j (List.mem_filter.mpr ⟨hj,by simp [he]⟩)
  obtain ⟨j,hj,he⟩ := h.hits i hi
  have ht : j=d := Classical.byContradiction fun h' => hu j hj h' he
  exact ⟨i,hi,ht ▸ he,hu⟩

theorem TieNewHits.pays (h : TieNewHits p q x b l) (hp : IsPrime p) (hq : 1<q)
    (hx : 0<x) (hm : a (p*x)=modulus (p*x)) (hl : ∀ d∈l, Removed p x d) :
    tieShare p q x∣b^(x.log2+1)*fee p l := by
  let c := K p (q*x)*a x
  have ht := tie_new_top (b:=b) hp hx Nat.lt_log2_self
    (Nat.dvd_trans (Nat.dvd_mul_left (a x) (K p (q*x))) (Nat.dvd_mul_left c (fee p l)))
    (Nat.dvd_mul_left c (fee p l))
  have hh : modulus (p*x)∣b^(x.log2+1)*(fee p l*c) := by
    apply ht
    intro i hi he hv hf
    by_contra! hn
    obtain ⟨d,hd,hu⟩ := h _ ⟨hi,he,hv,fun hw=>hf (Nat.dvd_trans hw
      (Nat.dvd_mul_left ..)),hn⟩
    apply hf
    apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hu))
    rw [←quot]
    exact Nat.mul_dvd_mul (fee_dvd hd)
      (Nat.dvd_trans (divides (hl d hd).dvd) (Nat.dvd_mul_left ..))
  unfold c at hh
  have hp' := hp.large
  rw [←hm,←quot,←Nat.mul_assoc (fee p l),←Nat.mul_assoc _ (_ * _),
    ←Nat.mul_assoc _ (fee p l)] at hh
  rw [tie_share_pitch hp' hq hx]
  exact (residual_spec (q_pos (by omega) hx)).mpr
    (Nat.dvd_of_mul_dvd_mul_right (positive hx) hh)

theorem TieNewMinimal.weight (h : TieNewMinimal p q x b l) (hp : IsPrime p) (hq : 1<q)
    (hx : 0<x) (hm : a (p*x)=modulus (p*x)) (hb : 0<b) (hk : b≤2^k) :
    tieShare p q x≤b*x^k*fee p l := by
  have hp' := hp.large
  have hv := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb)
    (fee_pos (by omega : 0<p) hx h.deleted)) (h.hits.pays hp hq hx hm h.deleted)
  exact Nat.le_trans hv (Nat.mul_le_mul_right _ (tie_chain_power hx hk))

end A211384Rounding
#print axioms A211384Rounding.TieNewActive.delete
#print axioms A211384Rounding.tie_new_minimal_exists
#print axioms A211384Rounding.TieNewMinimal.unique
#print axioms A211384Rounding.TieNewHits.pays
#print axioms A211384Rounding.TieNewMinimal.weight
