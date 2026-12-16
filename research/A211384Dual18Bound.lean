import A211384Dual18Cut

/-!
# A large common divisor on at least one pair of earlier rows

Every member of the minimal family gives a distinct prime dividing
one pair gain. In a two-row family both coprime demands divide that
single gain. Thus whenever there are at least two rows in a minimal
family, some pair has gain at least five.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {d p q r x y u v t C K : ℕ} {S T U : Finset ℕ}

def Small (d K : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p∈S, ∀ q∈S, p≠q → gain (d/p) (d/q)<K

theorem MinimalFamily.count (h : MinimalFamily d t S) (ht : 0<t) (hc : 1<S.card)
    (hs : Small d K S) : S.card ≤ ((Finset.range K).filter Nat.Prime).card := by
  classical
  have hh (q : S) : ∃ r, ∃ p, Source d t S p q r := by
    obtain ⟨p,r,hp⟩ := h.source ht hc q.property
    exact ⟨r,p,hp⟩
  choose f g hf using hh
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact (hf i).unique (by rw [he]; exact hf j)
  rw [←Fintype.card_coe S,←Finset.card_univ,←Finset.card_image_of_injective _ hinj]
  apply Finset.card_le_card
  intro r hr
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
  have hq := hf q
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Nat.le_of_dvd (gain_pos (row_pos (h.sub hq.recipient)) _) (hq.gain_dvd h.sub)).trans_lt
      (hs _ hq.recipient _ hq.donor hq.different)),hq.prime⟩

theorem need_dvd (hx : 0<x) (hy : 0<y)
    (h : a (2*x)∣t*(a x).lcm (a y)) : need t x ∣ missing (a y) (a x) := by
  have h₀ : (a x).lcm (a y) = a x * missing (a y) (a x) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (a x) (pos _ hy))
    rw [Nat.lcm_comm,Nat.gcd_mul_lcm,mul_left_comm _ (a x)]
    unfold missing
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_comm]
  rw [mult_eq,h₀,mul_left_comm t,mul_comm _ (a x)] at h
  have hu : 0 < mult 2 x := lt_of_lt_of_le (by decide : 0<2) (mult_lower hx 2)
  exact (lift_iff hu).mp (Nat.dvd_of_mul_dvd_mul_left (pos _ hx) h)

theorem Family.pair (h : Family d t {p,q}) :
    (need t (d/p)).Coprime (need t (d/q)) ∧
    need t (d/p) * need t (d/q) ∣ gain (d/p) (d/q) ∧
    mult 2 (d/p) * mult 2 (d/q) ∣ t*gain (d/p) (d/q) := by
  have hp := row_pos (h.sub (by simp : p∈({p,q} : Finset ℕ)))
  have hq := row_pos (h.sub (by simp : q∈({p,q} : Finset ℕ)))
  have hu := h.cover p (by simp)
  have hv := h.cover q (by simp)
  have h₀ : basis d {p,q} = (a (d/p)).lcm (a (d/q)) := by
    rw [basis,Finset.lcm_insert,Finset.lcm_singleton,normalize_eq]
    rfl
  rw [h₀] at hu hv
  have h₁ := need_dvd hp hq hu
  have h₂ := need_dvd hq hp (t:=t) (by rw [Nat.lcm_comm];exact hv)
  have h₃ := share_coprime hq t (d/p)
  have h₄ := both_dvd hp hq t
  unfold share at h₃ h₄
  rw [Nat.gcd_eq_left h₁,Nat.gcd_eq_left h₂] at h₃ h₄
  exact ⟨h₃,h₄,gain_cover hp hq (Nat.lcm_dvd hu hv)⟩

theorem Obstruction.card (h : Obstruction d t C S) : 1<S.card :=
  h.toFamily.nontrivial h.needed

theorem Obstruction.pair (h : Obstruction d t C {p,q}) : 6≤gain (d/p) (d/q) := by
  have h₁ := h.needed p (by simp)
  have h₂ := h.needed q (by simp)
  obtain ⟨hc,hg,_⟩ := h.toFamily.pair
  have hx := row_pos (h.sub (by simp : p∈({p,q} : Finset ℕ)))
  refine le_trans ?_ (Nat.le_of_dvd (gain_pos hx _) hg)
  by_cases ha : 3≤need t (d/p)
  · exact Nat.mul_le_mul ha h₂
  have hb : 3≤need t (d/q) := by
    by_contra! hh
    rw [show need t (d/p)=2 by omega,show need t (d/q)=2 by omega] at hc
    exact (by decide : ¬Nat.Coprime 2 2) hc
  exact Nat.mul_le_mul h₁ hb

theorem Obstruction.large_pair (h : Obstruction d t C S) (ht : 0<t) :
    ∃ p∈S, ∃ q∈S, p≠q ∧ 5≤gain (d/p) (d/q) := by
  by_contra! hh
  have hc := h.card
  have h₁ := h.toMinimalFamily.count ht hc (K:=5) hh
  rw [show ((Finset.range 5).filter Nat.Prime).card=2 by decide] at h₁
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp (by omega : S.card=2)
  have := hh p (by simp) q (by simp) hpq
  have := h.pair
  omega

end A211384Dual18
#print axioms A211384Dual18.Obstruction.large_pair
