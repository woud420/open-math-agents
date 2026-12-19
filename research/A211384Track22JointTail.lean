import A211384Track22JointCeiling

/-!
# Separate out the one prime deletion independent of the large factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat} {D : Nat}

theorem Removed.grow (h : Removed p w d) (q : Nat) : Removed p (q*w) (q*d) := by
  obtain ⟨r,hr,he,hf⟩ := h
  exact ⟨r,hr,he,by rw [hf,Nat.mul_left_comm q r d]⟩

theorem tail_removals (hq : IsPrime q) (he : q≠p) (hl : ∀d, d∈l ↔ Removed p w d) :
    ∀d, d∈w::l.map (q*·) ↔ Removed p (q*w) d := by
  intro d
  constructor
  · intro hd
    rcases List.mem_cons.mp hd with rfl|ht
    · exact ⟨q,hq,he,rfl⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    exact ((hl y).mp hy).grow q
  rintro ⟨r,hr,he,hrw⟩
  by_cases h : r=q
  · subst r
    exact List.mem_cons.mpr (.inl (Nat.eq_of_mul_eq_mul_left
      (by have := hq.large;omega) hrw.symm))
  have h' : ¬r∣q := by
    intro hh
    rcases hq.factors _ hh with h1|h2
    · have := hr.large;omega
    contradiction
  obtain ⟨y,hy⟩ := (hr.coprime_of_not_dvd h').dvd_of_dvd_mul_left
    (show r∣q*w from ⟨d,hrw⟩)
  refine List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨y,(hl y).mpr ⟨r,hr,he,hy⟩,?_⟩))
  apply Nat.eq_of_mul_eq_mul_left (by have := hr.large;omega : 0<r)
  rw [Nat.mul_left_comm r q,←hy,hrw]

def TailLinks (p q w D : Nat) := ∀ d y, Removed p w d → (Removed p w y ∨ y=w) → d<y →
  Q p (q*d)*Q p (q*d)≤D*Q p (q*y)

theorem tail_chain (hc : TailLinks p q w D) (hw : 0<w)
    (ho : (d::l).Pairwise (· < ·)) (hl : ∀y∈d::l, Removed p w y) :
    Q p (q*d)*fee p ((d::l).map (q*·))≤D^(l.length+1)*Q p (q*w) := by
  induction l generalizing d with
  | nil =>
    have hd := hl d (by simp)
    rw [List.map_cons,List.map_nil,fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact hc d w hd (.inr rfl) (hd.lt hw)
  | cons y l ih =>
    obtain ⟨hd,hu⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ht,hv⟩ := List.pairwise_cons.mp ho
    have hs := hc d y hd (.inl (hu y (by simp))) (ht y (by simp))
    have hh := ih hv hu
    rw [List.map_cons,fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ',Nat.mul_assoc D]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

theorem Prior.tail_bound (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (he : q≠p) (hi : p≠2) (hw : 0<w)
    (ho : l.Pairwise (· < ·)) (hl : ∀d, d∈l ↔ Removed p w d)
    (hc : TailLinks p q w D) (hm : a (p*(q*w))≤c*modulus (p*(q*w))) :
    Q p q≤c*Q p w*D^l.length := by
  have hq' := hq.large
  have hp' := hp.large
  have hj := Nat.mul_pos (by omega : 0<q) hw
  have hb := deletion_bound hp hj (tail_removals hq he hl) hm
  rw [fee_cons,←Nat.mul_assoc] at hb
  have hs : ∀d, d∣w → Q p q≤Q p (q*d) := by
    intro d hd
    have hh := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q (Nat.le_of_dvd hw hd))
    rw [Nat.mul_comm q d] at hh ⊢
    exact h.scale hp hq' (Nat.pos_of_dvd_of_pos hd hw) (.inl hi) (Nat.lt_of_le_of_lt hh hn)
  cases l with
  | nil =>
    rw [List.map_nil,fee_nil] at hb
    exact Nat.le_trans (hs w (Nat.dvd_refl w)) hb
  | cons d l =>
    have hd := (hl d).mp (by simp)
    have ht := tail_chain hc hw ho (fun y hy => (hl y).mp hy)
    have hf : 0<fee p ((d::l).map (q*·)) := by
      apply fee_pos (by omega) hj
      intro v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact ((hl y).mp hy).grow q
    apply Nat.le_trans (hs d hd.dvd)
    apply Nat.le_of_mul_le_mul_right _ hf
    rw [List.length_cons,Nat.mul_comm (c*_),Nat.mul_assoc]
    exact Nat.le_trans ht (Nat.mul_le_mul_left _ hb)

theorem Prior.tail_witness (h : Prior n) (hp : 3≤p) (hq : 0<q)
    (hn : p*q<n) (hd : 1<d) (hh : 4*d≤q) : Q 2 d≤Q p q := by
  obtain ⟨k,hk,ho,hl,hu⟩ := odd_above (by omega : 0<d) hq
  have he : 3*q≤p*q := Nat.mul_le_mul_right q hp
  apply Nat.le_trans (h.scale twoPrime hd hk (.inr ho) (by omega))
  apply Nat.le_of_mul_le_mul_right _ (positive hq)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hl))
  rw [quot,quot]
  exact term_mono (by omega)

end A211384Rounding
#print axioms A211384Rounding.tail_removals
#print axioms A211384Rounding.tail_chain
#print axioms A211384Rounding.Prior.tail_bound
#print axioms A211384Rounding.Prior.tail_witness
