import A211384Track22FourBoundOnePairs

/-!
# Peeling consecutive deletions above an exceptional pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def SingleNear (p x y : Nat) :=
  2*y+100≤p*x ∧ y^6<524288*(p*x)^5*x

def SinglePair (p A w : Nat) :=
  ∃ x y z, Removed p A x ∧ Removed p A y ∧ Removed p A z ∧
    w≤x ∧ 2*x+100≤y ∧ 2*y+100≤z ∧ SingleNear p y z

theorem SingleSet.link (f : SingleSet n b p A) (hk : OffFivePlan p k m)
    (hd : Removed p A d) (hy : Removed p A y ∨ y=A) (hl : d<y)
    (ht : 10000≤d) (he : ¬SingleNear p d y) :
    Q p d^2≤b^(5*p+7)*Q p y := by
  have hp := f.lo
  obtain ⟨h₁,h₂,_⟩ := f.part_pair hd.dvd (by omega)
  have hh : y∣A := hy.elim (·.dvd) (fun he=>he ▸ Nat.dvd_refl _)
  obtain ⟨h₃,h₄,hn⟩ := f.part_pair hh (by omega)
  have hv : 2*(p*d)+100≤y ∨ 2*y+100≤p*d := by
    rcases hy with hy|rfl
    · exact (f.separate hd hy hl).2
    exact .inl (f.top hd (by omega))
  rcases hv with hv|hv
  · have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<d)) h₁
    have hh' := Nat.lt_two_pow_self (n:=k)
    have := Nat.pow_le_pow_left (by decide : 2≤4) k
    have := hk.room
    exact Nat.le_trans (f.before.off_five_square hp hk ht hv hn h₁ h₂ h₃ h₄)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))
  exact f.before.single_square ht (by omega) hv hn h₁ h₃ h₂ h₄
    (Nat.le_of_not_gt fun hv' => he ⟨hv,hv'⟩)

theorem single_last {D : Nat} (h : 0<z) (hp : 0<p)
    (hh : Q p z^2≤D*Q p A) (hm : Q p A≤c*(k*Q p z)) : Q p z≤D*c*k := by
  have ht := Nat.le_trans hh (Nat.mul_le_mul_left _ hm)
  rw [Nat.pow_two,←Nat.mul_assoc _ c,←Nat.mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_right ht (q_pos hp h)

theorem SingleSet.peel (f : SingleSet n b p A) (hk : OffFivePlan p k m)
    (hd : Removed p A d) (ht : 10000≤d)
    (ho : (y::l).Pairwise (· < ·)) (hl : ∀i∈y::l, Removed p A i)
    (hdy : d<y)
    (hu : ∀ i j u, Removed p A i → Removed p A j → Removed p A u → d≤i → i<j → j<u →
      SingleNear p j u → False) :
    Q p y*fee p (y::l)≤(b^(5*p+7))^(l.length+1)*Q p A := by
  induction l generalizing d y with
  | nil =>
    have hy := hl y (by simp)
    rw [fee_cons,fee_nil,Nat.mul_one,←Nat.pow_two,List.length_nil,Nat.pow_one]
    apply f.link hk hy (.inr rfl) (hy.lt f.pos) (by omega)
    have h₀ := f.top hy (by omega)
    exact fun h=>by have := h.1;omega
  | cons z l ih =>
    obtain ⟨hy,hu'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho
    have hz := hu' z (by simp)
    have hv := ha z (by simp)
    have hs := f.link hk hy (.inl hz) hv (by omega) (hu d y z hd hy hz (by omega) hdy hv)
    have hh := ih hy (by omega) hb hu' hv
      (fun i j u hi hj hu' hh=>hu i j u hi hj hu' (by omega))
    rw [fee_cons,←Nat.mul_assoc,←Nat.pow_two,List.length_cons,Nat.pow_succ' (m:=b^(5*p+7)),
      Nat.mul_assoc (b^(5*p+7))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

end A211384Rounding
#print axioms A211384Rounding.SingleSet.link
#print axioms A211384Rounding.single_last
#print axioms A211384Rounding.SingleSet.peel
