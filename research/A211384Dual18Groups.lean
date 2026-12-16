import A211384Dual18Anchor

/-!
# Disjoint sets of support for the three top valuations

An index attaining the top valuation is divisible by every deletion
prime of either other type with its full multiplicity in d.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem Six.five_value (h : Six d S) (hp : p∈S) (ht : topAt d 5 S p) :
    mult 2 (d/p)=4 := by
  have := h.five_four hp ht
  have := h.all_rows hp
  omega

theorem Six.two_value (h : Six d S) (hp : p∈S) (ht : topAt d 2 S p) :
    mult 2 (d/p)=6 := by
  have h₀ := h.toFamily.top_absent hp Nat.prime_two ht
  rcases h.all_rows hp with he|he|he
  · rw [need,he] at h₀
    exact absurd (by decide) h₀
  · obtain ⟨q,hq,hq'⟩ := h.toFamily.at_top 5
    have h₁ := h.five_value hq hq'
    have h₂ := h.toFamily.lt_top ht hq Nat.prime_two (by rw [need,h₁];decide)
    have h₃ := h.toFamily.grow hq hp Nat.prime_two (by omega) h₂
    obtain ⟨hne,h₄⟩ := h.odd_gain hp hq hq' (by decide) (by decide) (by omega)
    rw [gain_symm] at h₃
    have := gain_pos (row_pos (h.sub hp)) (d/q)
    have := h.small _ hp _ hq hne
    omega
  exact he

/-- A prescribed quotient on every row containing this anchor. -/
structure Group (d t u v : ℕ) : Prop extends Anchor d t u where
  rows : ∀ p∈d.primeFactors, u∣d/p → mult 2 (d/p)=v

variable {u w s : ℕ}

theorem Group.coprime_to (h : Group d t u v) (h' : Group d k w s) (hv : v≠s) :
    (d/u).Coprime (d/w) :=
  h.toAnchor.coprime h'.toAnchor (fun p hp hu hw => hv ((h.rows p hp hu).symm.trans
    (h'.rows p hp hw)))

theorem Group.join (h : Group d t u v) (h' : Group d k w s) (hv : v≠s) :
    u.lcm w=d := h.toAnchor.length h'.toAnchor (h.coprime_to h' hv)

theorem Group.support (h : Group d t u v) (hp : p∈d.primeFactors) (he : mult 2 (d/p)≠v) :
    ¬p∣d/u := by
  intro hd
  have h₀ := (Nat.dvd_div_iff_mul_dvd h.divides).mp hd
  rw [mul_comm] at h₀
  exact he (h.rows p hp ((Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hp)).mpr h₀))

theorem Group.cofactor (h : Group d t u v) (h' : Group d k w s) (hv : v≠s) :
    d/w ∣ u := by
  have h₀ : d/w∣(d/u)*u := by
    rw [Nat.div_mul_cancel h.divides]
    exact Nat.div_dvd_of_dvd h'.divides
  exact (h.coprime_to h' hv).symm.dvd_of_dvd_mul_left h₀

theorem Group.large (h : Group d t u v) (h' : Group d k w s) (h'' : Group d n x m)
    (h₀ : v≠s) (h₁ : v≠m) (h₂ : s≠m) (ho : ¬2∣d) :
    9≤u ∧ ¬u.Prime := by
  have h₃ : d/w * (d/x) ∣ u := (h'.coprime_to h'' h₂).mul_dvd_of_dvd_of_dvd
    (h.cofactor h' h₀) (h.cofactor h'' h₁)
  have hl (z) (hz : 0<z) (hz' : z∣d) (hzd : z<d) : 3≤d/z := by
    have h₄ := Nat.mul_div_cancel' hz'
    have h₅ : ¬2∣d/z := fun he => ho (he.trans (Nat.div_dvd_of_dvd hz'))
    by_contra! hh
    have := Nat.mul_le_mul_left z (show d/z≤1 by omega)
    omega
  have hw := hl w h'.positive h'.divides h'.proper
  have hx := hl x h''.positive h''.divides h''.proper
  have hu := Nat.le_of_dvd h.positive h₃
  have h₄ := Nat.mul_le_mul hw hx
  have h₅ := Nat.mul_le_mul_left (d/w) hx
  refine ⟨by omega,?_⟩
  intro hp
  rcases (Nat.dvd_prime hp).mp (h.cofactor h' h₀) with hh|hh <;> omega

structure Groups (d x y v : ℕ) : Prop where
  five : Group d 5 x 4
  three : Group d 3 y 5
  two : Group d 2 v 6

theorem Six.groups (h : Six d d.primeFactors) (hd : 3≤d) (ha : a d=M d) :
    ∃ x y v, Groups d x y v := by
  obtain ⟨x,hx⟩ := find_anchor hd ha (by decide : Nat.Prime 5)
  obtain ⟨y,hy⟩ := find_anchor hd ha Nat.prime_three
  obtain ⟨v,hv⟩ := find_anchor hd ha Nat.prime_two
  exact ⟨x,y,v,⟨hx,fun _ hp hu => h.five_value hp (hx.at_deletion ha hp hu)⟩,
    ⟨hy,fun _ hp hu => h.three_five hp (hy.at_deletion ha hp hu)⟩,
    hv,fun _ hp hu => h.two_value hp (hv.at_deletion ha hp hu)⟩

end A211384Dual18
#print axioms A211384Dual18.Six.groups
#print axioms A211384Dual18.Group.large
