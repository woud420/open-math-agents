import A211384Track22FiniteShareLoss

/-!
# Distinct primes in the common quotient and earlier losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ShareTrace (p q x b j : Nat) := ∃ (l : List Nat) (f t : Nat → Nat),
  TieCluster x l ∧
  (∀ i∈l, Removed p x i ∧ f i∣i ∧ IsPrime (t i) ∧ t i∣multiplier (p*f i) ∧
    t i∣residual (tieShare p q x) j ∧ t i∣residual (Q q x) (Q q (p*f i)*j) ∧
    t i∣residual (multiplier (p*f i)) (Nat.factorial b)) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧ t i≠t j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem TieFree.share_trace {l : List Nat} (h : TieFree p x (Nat.factorial b) c l)
    (hp : TieLeast p (p*x)) (hq : 1<q) (hc : c=K p (q*x)*j)
    (hx : 0<x) (hb : 3≤b) (ht : TieCluster x l) :
    ShareTrace p q x b j := by
  classical
  let P := fun i j r => TieAssigned p x (Nat.factorial b) l i j r ∧
    r∣residual (tieDiscount p x (Nat.factorial b) j) c ∧
    r∣residual (multiplier (p*j)) (Nat.factorial b)
  have hh : ∀ i, ∃ y : Nat × Nat,
      i∈l → P i y.1 y.2 := by
    intro i
    by_cases hi : i∈l
    · obtain ⟨j,t,hj⟩ := h.assign hp.1 hx hi
      exact ⟨(j,t),fun _=>hj⟩
    exact ⟨(0,0),fun he=>False.elim (hi he)⟩
  choose g hg using hh
  let f := fun i=>(g i).1
  let t := fun i=>(g i).2
  have hg' : ∀ i∈l, P i (f i) (t i) := hg
  have hf : ∀ i∈l, TieAssigned p x (Nat.factorial b) l i (f i) (t i) :=
    fun i hi=>(hg' i hi).1
  have hp' := hp.1.large
  refine ⟨l,f,t,ht,?_,?_⟩
  · intro i hi
    have hu := hf i hi
    have hv := h.deleted i hi
    have hh := Nat.pos_of_dvd_of_pos hv.dvd hx
    have ht := Nat.dvd_trans hu.dvd hv.dvd
    have hm := Nat.lt_of_le_of_lt (Nat.le_of_dvd hh hu.dvd) (hv.lt hx)
    have ha : 0<tieAt p x (f i) := tie_at_pos (by omega) hu.pos
    have he : 0<tieDiscount p x (Nat.factorial b) (f i) :=
      Nat.pos_of_dvd_of_pos (residual_dvd ..) ha
    have h₁ : t i∣residual (tieAt p x (f i)) c :=
      Nat.dvd_trans (hg' i hi).2.1 ((residual_spec he).mpr (Nat.dvd_trans (residual_dvd ..)
        ((residual_spec ha).mp (Nat.dvd_refl _))))
    rw [hc] at h₁
    exact ⟨hv,hu.dvd,hu.prime,hu.hit,Nat.dvd_trans h₁ (share_at hp' hq hx ht),
      Nat.dvd_trans h₁ (share_loss hp' (by omega) hx hu.pos hm ht),(hg' i hi).2.2⟩
  intro i hi j hj he
  have hv := hf i hi
  have ha := hf j hj
  have hw := h.deleted i hi
  have hy := h.deleted j hj
  have hn := hv.excludes j hj he.symm
  have hg : 1<f i := Nat.lt_of_le_of_ne hv.pos (fun he=>hn
    (by rw [←he];exact Nat.one_dvd _))
  have hs : TieModActive p x (Nat.factorial b) (f i) :=
    ⟨hv.pos,Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hw.dvd hx) hv.dvd)
      (hw.lt hx),Nat.dvd_trans hv.dvd hw.dvd,hv.missing,hv.active⟩
  refine ⟨?_,hn,fun h₁=>hn (Nat.dvd_trans h₁ ha.dvd),
    ha.distinct hv (by omega) hj hi (Nat.pos_of_dvd_of_pos hy.dvd hx)
      (Nat.pos_of_dvd_of_pos hw.dvd hx) he,?_⟩
  · obtain ⟨r,hr,hr',hr''⟩ := hw
    have := hp.2 _ ⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,hr''⟩ _⟩
    exact hs.contributes hp' (by omega) hr'' hv.dvd hb hg
  obtain ⟨s,hs',_,he⟩ := hy
  rw [show x/j=s by rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*j))]]
  exact fun _ ht=>tie_full_power hs' he hs.2.2.1 hn ht

end A211384Rounding
#print axioms A211384Rounding.TieFree.share_trace
