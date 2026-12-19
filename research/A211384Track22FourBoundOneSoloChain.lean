import A211384Track22FourBoundOneSoloBill

/-!
# A single exceptional deletion can consume the unused half at each end
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def SoloCarry (p b k m d B : Nat) (l : List Nat) :=
  B*Q p d≤b^(4*m)*halfQ (p*d)^(2*m) ∧
  ((∃ y∈l, (p*y)%3≠1) → B*Q p d≤b^(4*m)*halfQ (p*d)^(2*(k+1)))

theorem solo_power (hx : 0<x) (hb : 0<b) (hk : k+1≤m)
    (he : y^2≤b^2*x) : y^(2*(k+1))≤b^(2*m)*x^(k+1) := by
  rw [Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left he (k+1))
  rw [Nat.mul_pow,←Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) (Nat.pow_le_pow_right hx (Nat.le_refl _))

theorem SingleSolo.advance (f : SingleSolo n b p A t) (g : SoloRate p k j m)
    (hd : Removed p A d) (hy : Removed p A y) (ht : t≤d) (hl : d<y)
    (ho : (y::l).Pairwise (· < ·)) (hh : ∀ i∈l, Removed p A i)
    (hs : SoloCarry p b k m d B (y::l)) :
    ∃ C, B*Q p d ≤ b^(4*m)*C ∧ SoloCarry p b k m y C l := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have h₃ := Nat.le_mul_of_pos_left y (by omega : 0<p)
  have ha : 0<halfQ (p*y) := q_pos (by decide) (by omega)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  obtain ⟨hc,hf⟩ := f.bill g hy (by omega)
  by_cases he : (p*y)%3=1
  · by_cases hz : ∃ z∈l, (p*z)%3≠1
    · refine ⟨halfQ (p*d)^(2*(k+1)),?_,?_,?_⟩
      · obtain ⟨z,hz,hu⟩ := hz
        exact hs.2 ⟨z,List.mem_cons_of_mem _ hz,hu⟩
      · rw [show 4*m=2*m+2*m by omega]
        exact solo_pay ha hb (solo_power ha hb (by omega) (f.step hd hy hl ht he))
          (hf he) (by omega)
      rw [show 4*m=2*m+2*m by omega]
      exact fun _=>solo_pay ha hb (solo_power ha hb (by omega) (f.step hd hy hl ht he))
        (hf he) (by omega)
    refine ⟨halfQ (p*d)^(2*m),hs.1,?_,fun h=>(hz h).elim⟩
    have hv := Nat.pow_le_pow_left (f.step hd hy hl ht he) m
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hv
    rw [show 4*m=2*m+2*m by omega]
    exact solo_pay ha hb hv (hf he) (by omega)
  refine ⟨halfQ (p*d)^(2*(k+1)),hs.2 ⟨y,.head _,he⟩,?_,?_⟩
  · have hv := Nat.pow_le_pow_left (f.back hd hy hl ht) (2*(k+1))
    rw [Nat.mul_pow] at hv
    rw [show 4*m=2*m+2*m by omega]
    exact solo_pay ha hb (Nat.le_trans hv (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb
      (by omega : 2*(k+1)≤2*m)))) hc h₂
  rintro ⟨z,hz,hu⟩
  exact (hu ((f.once y z hy (hh z hz) ((List.pairwise_cons.mp ho).1 z hz)).resolve_left he)).elim

theorem SingleSolo.chain (f : SingleSolo n b p A t) (g : SoloRate p k j m)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (hs : SoloCarry p b k m d B l) :
    B*fee p (d::l) ≤ (b^(4*m))^(l.length+1)*(b^(2*m)*halfQ A^m) := by
  induction l generalizing d B with
  | nil =>
    have hd := hl d (.head _)
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    apply Nat.le_trans hs.1
    have hv := Nat.pow_le_pow_left (f.final hd ht) m
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hv
    exact Nat.mul_le_mul_left _ hv
  | cons y l ih =>
    obtain ⟨hd,hy⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    have hv := ha y (.head _)
    obtain ⟨C,hc,hf⟩ := f.advance g hd (hy _ (.head _)) ht hv hr
      (List.forall_mem_cons.mp hy).2 hs
    have hh := ih (by omega) hr hy hf
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(4*m)),
      Nat.mul_assoc (b^(4*m))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

theorem SingleSolo.start (f : SingleSolo n b p A t) (g : SoloRate p k j m)
    (hd : Removed p A d) (ht : t≤d) (ho : (d::l).Pairwise (· < ·))
    (hl : ∀ i∈l, Removed p A i) :
    SoloCarry p b k m d (halfQ (p*d)) l := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have h₃ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have ha : 0<halfQ (p*d) := q_pos (by decide) (by omega)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have he : halfQ (p*d)≤b^(2*m)*halfQ (p*d)^1 := by
    rw [Nat.pow_one]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)
  obtain ⟨hc,hf⟩ := f.bill g hd ht
  unfold SoloCarry
  rw [show 4*m=2*m+2*m by omega]
  refine ⟨solo_pay ha hb he hc (by omega),?_⟩
  rintro ⟨y,hy,hv⟩
  have hh := (f.once d y hd (hl y hy) ((List.pairwise_cons.mp ho).1 y hy)).resolve_right hv
  exact solo_pay ha hb he (hf hh) (by omega)

end A211384Rounding
#print axioms A211384Rounding.solo_power
#print axioms A211384Rounding.SingleSolo.advance
#print axioms A211384Rounding.SingleSolo.chain
#print axioms A211384Rounding.SingleSolo.start
