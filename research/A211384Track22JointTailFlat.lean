import A211384Track22JointTail

/-!
# A sharper tripling bound for the entire tail of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Removed.not_multiple (h : Removed p w d) (h' : Removed p w y)
    (hw : 0<w) (hp : 1<p) : y≠p*d := by
  have hd := Nat.pos_of_dvd_of_pos h.dvd hw
  obtain ⟨r,hr,hn,he⟩ := h
  obtain ⟨s,hs,_,hh⟩ := h'
  intro hi
  rw [hi,←Nat.mul_assoc] at hh
  have hr' := Nat.eq_of_mul_eq_mul_right hd (he.symm.trans hh)
  rcases hr.factors p (by rw [hr']; exact Nat.dvd_mul_left _ _) with hm|hm
  · omega
  exact hn hm.symm

theorem JointSparse.tail (hs : JointSparse (p*w)) (ho : ¬2∣(p*w)) (hp : 1<p)
    (hd : Removed p w d) (hy : Removed p w y) (hl : d<y) :
    2*(p*d)<y ∨ 2*d<y ∧ 2*y<p*d := by
  have hh : ∀ r s, r∣p*w → s∣p*w → r<s → 2*r<s := by
    intro r s hr ht
    exact hs r s hr ht (fun h => ho (Nat.dvd_trans h hr)) (fun h => ho (Nat.dvd_trans h ht))
  have hw : 0<w := by
    apply Nat.lt_of_not_ge
    intro h
    exact ho (by rw [show w=0 by omega, Nat.mul_zero]; exact Nat.dvd_zero _)
  have hv := Nat.dvd_mul_left_of_dvd hy.dvd p
  have he := Nat.mul_dvd_mul_left p hd.dvd
  have hi := hd.not_multiple hy hw hp
  rcases Nat.lt_or_ge (p*d) y with h|h
  · exact .inl (hh _ _ he hv h)
  exact .inr ⟨hh _ _ (Nat.dvd_mul_left_of_dvd hd.dvd p) hv hl,hh _ _ hv he (by omega)⟩

theorem Prior.tail_move (h : Prior n) (hd : 1<d) (hu : 1<u)
    (hk : ¬2∣k) (hs : 0<k) (hl : 2*(k*u)<n) (hv : u≤2*d) (hy : 3*d≤2*u)
    (hc : Q 2 d≤b) : Q 3 d≤b*Q 2 (k*u) := by
  have he := h.scale twoPrime hu hs (.inr hk) hl
  apply Nat.le_trans _ (Nat.mul_le_mul_left b he)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
  rw [quot,Nat.mul_comm b,Nat.mul_assoc]
  have hh := Nat.mul_le_mul_right (a d) hc
  rw [quot] at hh
  apply Nat.le_trans (term_mono hy)
  rw [←quot]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (term_mono hv) hh)

theorem Prior.tail_transfer (h : Prior n) (hd : 1<d) (hy : 0<y)
    (hc : Q 2 d≤b) (hg : Q 2 (3*y)≤b)
    (hu : 1<u) (hv : 1<v) (hk : 0<k) (hm : 0<m) (ho : ¬2∣k) (ho' : ¬2∣m)
    (hl : u≤2*d) (hl' : v≤2*d) (hy' : 3*d≤2*u) (hy'' : 3*d≤2*v)
    (ha : y≤k*u) (ha' : 2*(k*u)≤m*v) (ha'' : m*v≤3*y) (hn : 2*(m*v)<n) :
    Q 3 d*Q 3 d≤b^3*Q 3 y := by
  have he := h.tail_move hd hu ho hk (by omega) hl hy' hc
  have hf := h.tail_move hd hv ho' hm hn hl' hy'' hc
  have hh := Nat.mul_le_mul he hf
  rw [Nat.mul_mul_mul_comm] at hh
  have ht := Nat.le_trans hh (Nat.mul_le_mul_left _ (two_intervals hy ha ha' ha'' hg))
  rw [←Nat.mul_assoc (b*b),←Nat.pow_two b,←Nat.pow_succ] at ht
  exact ht

theorem Prior.tail_three (h : Prior (2*(3*(q*w)))) (hq : 5≤q)
    (ho : ¬2∣(3*(q*w))) (hs : JointSparse (3*w)) (hc : JointLow b (3*(q*w))) :
    TailLinks 3 q w (b^3) := by
  intro d y hd hy hl
  have hw : 0<w := by
    apply Nat.lt_of_not_ge
    intro he
    exact ho (by rw [show w=0 by omega];simp)
  have hv := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hd.dvd hw)
  have he := hc (q*d) (by omega) (Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hd.dvd) _)
  have hu := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<q)
  rcases hy with hy|hy
  · have hw' : ¬2∣3*w := fun hh => ho (by
      rw [Nat.mul_left_comm 3 q]; exact Nat.dvd_mul_left_of_dvd hh _)
    have hg := hc (3*(q*y)) (by omega) (Nat.mul_dvd_mul_left 3 (Nat.mul_dvd_mul_left q hy.dvd))
    have hh := Nat.mul_lt_mul_of_pos_left (hy.lt hw) (by omega : 0<q)
    have hi := hs.tail hw' (by decide : 1<3) hd hy hl
    have ht := Nat.mul_le_mul_left q (show 6*d≤y by omega)
    rw [Nat.mul_left_comm q 6] at ht
    obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha,ha',ha''⟩ :=
      windows_wide (by omega : 5≤q*d) (.inl ht)
    exact h.tail_transfer (by omega) (by omega) he hg hu hv hk hm ho ho'
      hl hl' hy hy' ha ha' ha'' (by omega)
  subst y
  have hg := hc (3*(q*w)) (by omega) (Nat.dvd_refl _)
  have hw' : ¬2∣q*w := fun hh => ho (Nat.dvd_mul_left_of_dvd hh _)
  obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha,ha',ha''⟩ :=
    joint_windows (by omega : 5≤q*d) hw' (hd.grow q)
  exact h.tail_transfer (by omega) (by omega) he hg hu hv hk hm ho ho'
    hl hl' hy hy' ha ha' (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Removed.not_multiple
#print axioms A211384Rounding.JointSparse.tail
#print axioms A211384Rounding.Prior.tail_move
#print axioms A211384Rounding.Prior.tail_transfer
#print axioms A211384Rounding.Prior.tail_three
