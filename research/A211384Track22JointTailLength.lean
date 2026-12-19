import A211384Track22JointTailFlat

/-!
# Control of the number of links by the separation of the deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat} {D : Nat}

def TailGaps (p w : Nat) := ∀d y, Removed p w d → (Removed p w y ∨ y=w) → d<y →
  5*d≤y

theorem JointSparse.tail_three (h : JointSparse (3*w)) (ho : ¬2∣(3*w)) :
    TailGaps 3 w := by
  intro d y hd hy hl
  rcases hy with hy|hy
  · have := h.tail ho (by decide) hd hy hl
    omega
  have := hd.top (fun hh => ho (Nat.dvd_mul_left_of_dvd hh _))
  omega

theorem TailGaps.length_bound (h : TailGaps p w) (hw : 0<w)
    (ho : (d::l).Pairwise (· < ·)) (hl : ∀y∈d::l, Removed p w y) :
    5^(l.length+1)*d≤w := by
  induction l generalizing d with
  | nil =>
    have hd := hl d (by simp)
    rw [List.length_nil,Nat.pow_one]
    exact h d w hd (.inr rfl) (hd.lt hw)
  | cons y l ih =>
    obtain ⟨hd,hu⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ht,hv⟩ := List.pairwise_cons.mp ho
    have hs := h d y hd (.inl (hu y (by simp))) (ht y (by simp))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hs) (ih hv hu)

theorem TailGaps.length (h : TailGaps p w) (hw : 0<w) (hk : w<5^(k+1))
    (ho : l.Pairwise (· < ·)) (hl : ∀y∈l, Removed p w y) : l.length≤k := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons d l =>
    have hd := Nat.pos_of_dvd_of_pos (hl d (by simp)).dvd hw
    have hs := Nat.le_trans (Nat.le_mul_of_pos_right _ hd) (h.length_bound hw ho hl)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<5)).mp
      (Nat.lt_of_le_of_lt hs hk))

theorem Prior.tail_cost (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (he : q≠p) (hi : 3≤p) (hw : 0<w) (hk : w<5^(k+1))
    (hs : TailGaps p w) (hD : 0<D) (hc : TailLinks p q w D)
    (hd : 1<d) (hh : 4*d≤q) (hm : a (p*(q*w))≤c*modulus (p*(q*w))) :
    Q 2 d≤c*Q p w*D^k := by
  obtain ⟨l,ho,hl⟩ := removals (p:=p) hw
  have hl' := hs.length hw hk ho (fun y hy => (hl y).mp hy)
  have ht := h.tail_bound hn hp hq he (by omega) hw ho hl hc hm
  have hj : p*q<n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ hw)) hn
  exact Nat.le_trans (h.tail_witness hi (by omega) hj hd hh)
    (Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hl')))

theorem Peak.tail_setup (h : Peak 2 q (p*w)) (ho : ¬2∣(p*w)) (hb : Q 2 (p*w)≤b)
    (hd : 1<d) (hh : 4*d≤q) (hg : b*b<Q 2 d) :
    Prior (2*(p*(q*w))) ∧ JointLow b (p*(q*w)) ∧ ¬2∣p*(q*w) ∧ JointSparse (p*w) := by
  have hq := h.pair.right
  have he := h.before
  rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q p] at he
  have hc := h.joint_all ho hb
  rw [Nat.mul_left_comm q p] at hc
  have hv := offset_not_even (odd_prime_not_even hq (by omega)) ho
  rw [Nat.mul_left_comm q p] at hv
  exact ⟨he,hc,hv,h.joint_ceiling hd (Nat.lt_of_le_of_lt (Nat.mul_le_mul hb hb) hg)
    (by omega)⟩

theorem Peak.tail_three (h : Peak 2 q (3*w)) (ho : ¬2∣(3*w)) (hb : Q 2 (3*w)≤b)
    (hd : 1<d) (hh : 4*d≤q) (hg : b*b<Q 2 d) (hk : w<5^(k+1))
    (hm : a (q*(3*w))≤c*modulus (q*(3*w))) : Q 2 d≤c*Q 3 w*(b^3)^k := by
  have hz := h.base
  have hw : 0<w := by omega
  have := Nat.le_mul_of_pos_right q hw
  have hb' := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hb
  obtain ⟨hf,hc,hv,hs⟩ := h.tail_setup ho hb hd hh hg
  have ha := hf.tail_three (by omega) hv hs hc
  rw [Nat.mul_left_comm q 3] at hm
  exact hf.tail_cost (by omega) threePrime h.pair.right (by omega)
    (by decide) hw hk (hs.tail_three ho) (Nat.pow_pos hb') ha hd hh hm

end A211384Rounding
#print axioms A211384Rounding.TailGaps.length
#print axioms A211384Rounding.Prior.tail_cost
#print axioms A211384Rounding.Peak.tail_setup
#print axioms A211384Rounding.Peak.tail_three
