import A211384Track22OffsetLJunctionMeet

/-!
# Every earlier deletion with a low third is paid before the pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


variable {B : Nat}

theorem OffJunction.lead (f : OffJunction n b p A t) (g : JunctionRate p k j m)
    (ht : 24*t*t≤x) (ho : (x::l).Pairwise (· < ·)) (hl : ∀ i∈x::l, Removed p A i)
    (hd : d∈l) (hy : y∈l) (hu : d<y) (hv : y≤6*d)
    (hs : B*Q p x≤b^(4*m)*halfQ (p*x)^(2*(k+1))) :
    B*fee p (x::l) ≤ b^(10*m+8*m*l.length)*(b^(2*m)*halfQ A^m) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have hh := Nat.le_mul_of_pos_right (24*t) (by omega : 0<t)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  induction l generalizing x B with
  | nil => exact False.elim (List.not_mem_nil hd)
  | cons z l ih =>
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    obtain ⟨hx,hz⟩ := List.forall_mem_cons.mp hl
    have h₃ := ha z (.head _)
    have h₄ := ha d hd
    have h₅ := hz _ (.head _)
    obtain ⟨_,hc,hn⟩ := f.part_pair h₅.dvd (by omega)
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.mul_succ]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
    rw [Nat.mul_assoc]
    have h₆ : y∈l := (List.mem_cons.mp hy).resolve_left (by
      intro e
      subst z
      rcases List.mem_cons.mp hd with h|h
      · omega
      have := (List.pairwise_cons.mp hr).1 d h
      omega)
    by_cases he : d=z
    · subst z
      have h₇ := f.before_short hx h₅ (hz y hy) ht h₄ hu hv
      have h₈ := Nat.mul_le_mul_left p (Nat.le_of_lt h₇)
      rw [Nat.mul_left_comm p 6] at h₈
      have h₉ := Nat.le_mul_of_pos_left x (by omega : 0<p)
      have h₁₀ := (f.part_pair hx.dvd (by omega)).2.1
      have h₁₁ := Nat.pow_le_pow_left (f.before.off_junction_shift (by omega) h₈ hn h₁₀ hc) (k+1)
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at h₁₁
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁₁))
      rw [Nat.mul_assoc (b^(3*(k+1)))]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (f.meet g (by omega) hr hz h₆ hv)))
      rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
      have := Nat.mul_le_mul_right l.length (by omega : 4*m≤8*m)
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
    have h₇ := (List.mem_cons.mp hd).resolve_left he
    have h₈ := (List.pairwise_cons.mp hr).1 d h₇
    have h₉ := f.pale (hz d hd) (hz y hy) (by omega) hu hv hx h₅ h₃ (by omega) (by omega)
    have h₁₀ := Nat.le_mul_of_pos_left z (by omega : 0<p)
    have h₁₁ := solo_power (x:=halfQ (p*z)) (q_pos (by decide) (by omega)) hb
      (by omega : k+1≤m) (f.step hx h₅ h₃ (by omega) h₉)
    have h₁₂ := solo_pay (x:=halfQ (p*z)) (q_pos (by decide) (by omega)) hb h₁₁
      ((f.bill g.toSoloRate h₅ (by omega)).2 h₉) (by omega : k+1+(k+1)≤2*(k+1))
    rw [show 2*m+2*m=4*m by omega] at h₁₂
    apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (by omega) hr hz h₇ h₆ h₁₂))
    rw [←Nat.mul_assoc,←Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.OffJunction.lead
