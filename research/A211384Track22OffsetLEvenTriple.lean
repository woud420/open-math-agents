import A211384Track22OffsetLEvenSize

/-!
# At least three odd prime deletions enforce the required separation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

theorem Removed.offset_common (hh : Removed 2 x d) (hi : Removed 2 x y)
    (hj : Removed 2 x z) (hx : 0<x) (hl : d<y) (hu : z≠d) (hv : z≠y) :
    d+2≤y ∧ (3*d+6≤y ∨ y+6≤3*d) := by
  obtain ⟨r,s,u,hr,hs,ho,ho',hp,hd,hy,he⟩ := hh.common hi hx hl
  have hr' := hr.large
  have hs' := hs.large
  have h₀ := odd_prime_not_even hr (by omega)
  have h₁ := odd_prime_not_even hs (by omega)
  obtain ⟨p,hp',hne,he'⟩ := hj
  have h₂ := hh.divides_other hp' he' (by omega) hx
  have h₃ : p≠r := by
    intro ht
    rw [ht] at he'
    have hx' : x=r*y := by rw [he,hy,hd];ac_rfl
    exact hv (Nat.mul_left_cancel (by omega : 0<r) (he'.symm.trans hx'))
  have h₄ := hp'.large
  have h₅ : ¬p∣r := fun hs => h₃ ((hr.factors p hs).resolve_left (by omega))
  rw [hd] at h₂
  have h₆ := Nat.le_of_dvd hp ((hp'.coprime_of_not_dvd h₅).dvd_of_dvd_mul_left h₂)
  have h₇ : r<s := Nat.lt_of_mul_lt_mul_right (by rwa [←hd,←hy] : r*u<s*u)
  have h₈ : s≠3*r := by
    intro h
    have := (hs.factors r (by rw [h];exact Nat.dvd_mul_left ..)).resolve_left (by omega)
    omega
  have h₉ := Nat.mul_le_mul_right u (by omega : r+2≤s)
  rw [Nat.add_mul] at h₉
  rw [hd,hy,←Nat.mul_assoc]
  refine ⟨by omega,?_⟩
  by_cases ht : s<3*r
  · have := Nat.mul_le_mul_right u (by omega : s+2≤3*r)
    rw [Nat.add_mul] at this
    omega
  have := Nat.mul_le_mul_right u (by omega : 3*r+2≤s)
  rw [Nat.add_mul] at this
  omega

def OffsetTriple (x : Nat) := ∃ i j k,
  Removed 2 x i ∧ Removed 2 x j ∧ Removed 2 x k ∧ i<j ∧ j<k

theorem OffsetTriple.gap (h : OffsetTriple x) (hd : Removed 2 x d)
    (hy : Removed 2 x y) (hx : 0<x) (hl : d<y) :
    d+2≤y ∧ (3*d+6≤y ∨ y+6≤3*d) := by
  obtain ⟨i,j,k,hi,hj,hk,ha,hb⟩ := h
  by_cases hh : i≠d ∧ i≠y
  · exact hd.offset_common hy hi hx hl hh.1 hh.2
  by_cases ht : j≠d ∧ j≠y
  · exact hd.offset_common hy hj hx hl ht.1 ht.2
  exact hd.offset_common hy hk hx hl (by omega) (by omega)

theorem AboveTwo.offset_even_triple (hg : AboveTwo) (b : Nat) :
    ∃ D, 1≤D ∧ ∀ n x, OffsetEven n b x → ¬5∣x → OffsetTriple x →
      (∀ d, Removed 2 x d → 20≤d → OffsetRise b d) → Links 2 x D := by
  obtain ⟨u,hu⟩ := hg.offset_even_far b
  let c := a (2*(u+20))
  refine ⟨b^5+c*c+1,by omega,?_⟩
  intro n x h he ha hs d y hd hy hl
  have hh := Nat.pos_of_dvd_of_pos hd.dvd h.pos
  by_cases hv : d<u+20
  · have hv' := bounded_transfer (p:=2) hh (by omega : d≤u+20)
    have h₁ := Nat.mul_le_mul hv' hv'
    have h₂ := Nat.le_mul_of_pos_right (b^5+c*c+1)
      (q_pos (by decide : 0<2) (by omega : 0<y))
    unfold c at *
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right (Q 2 y) (by omega : b^5≤b^5+c*c+1))
  rcases hy with hy|rfl
  · obtain ⟨hd',_⟩ := h.removed hd
    obtain ⟨hy',hn⟩ := h.removed hy
    obtain ⟨h₁,h₂⟩ := ha.gap hd hy h.pos hl
    have hi := hu n d y hd' hy' hn (by omega) h₁ h₂ (hs y hy (by omega))
    have hp := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<2*x)) h.low
    exact Nat.le_trans (hy'.wide (by omega) hi hn (hs y hy (by omega)))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide)))
  exact h.top hd (by omega) (hs d hd (by omega)) he

end A211384Rounding
#print axioms A211384Rounding.Removed.offset_common
#print axioms A211384Rounding.OffsetTriple.gap
#print axioms A211384Rounding.AboveTwo.offset_even_triple
