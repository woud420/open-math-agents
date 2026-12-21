import A211384Track22FiniteReturnOctave

/-!
# An arbitrary list of nearby odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnOctave (z b m : Nat) :=
  ∃ r l, List.Pairwise (· < ·) (r::l) ∧ l.length=m ∧ b≤2*r ∧
    ∀ y∈r::l, 1<y ∧ y≤b ∧ ¬2∣y ∧ y∣z

theorem Peak.return_octave_list (h : Peak 2 q z) (hd : 1<d)
    (hw : 2*d*b^2≤q*z)
    {l : List Nat} (hl : l.Pairwise (· < ·))
    (hu : 0<u) (he : z=r*u)
    (hh : ∀ y∈l, 1<y ∧ y<r ∧ ¬2∣y ∧ y∣z)
    (hb : r≤b) (hx : ∀ y∈l, ∀ m, z=y*m → q*m≤x) (hy : q*u≤x) :
    Q 2 d^l.length*a (q*u)≤Q 2 z^l.length*a x := by
  have hq := h.pair.right.large
  induction l generalizing x with
  | nil => simpa using term_mono hy
  | cons i l ih =>
    obtain ⟨hi,hr,ho,m,hm⟩ := hh i (.head _)
    have hm' := Nat.pos_of_mul_pos_left (by have := h.base;omega : 0< i*m)
    have hl' := List.pairwise_cons.mp hl
    have hi₄ := h.joint_low hi ho hm
    have aux (s y : Nat) (hy : z=s*y) (hi' : i<s) (hs : s≤b) :
        q*y+2*d≤q*m := return_octave_spacing (r:=s) (s:=i)
          (by rw [hy,Nat.mul_left_comm]) (by rw [hm,Nat.mul_left_comm]) (by omega) hi hi' hs hw
    have hr' : 0<q*u := Nat.mul_pos (by omega) hu
    have hk : q*u≤q*m-2*d := by have := aux _ _ he hr hb;omega
    have hl'' := ih hl'.2 (fun y hy=>hh y (.tail _ hy))
      (x:=q*m-2*d) (fun y hy v he=>by
        have := aux _ _ he (hl'.1 _ hy) (Nat.le_trans (hh y (.tail _ hy)).2.1.le hb)
        omega) hk
    have hs := h.before.return_octave_step hd (by omega : 0<q*m-2*d)
      (by omega) hi₄.1 hi₄.2
    rw [List.length_cons,Nat.pow_succ',Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hl'') ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans hs (Nat.mul_le_mul_left _
      (term_mono (hx _ (.head _) _ hm))))

theorem Peak.return_octave (h : Peak 2 q z) (hd : 1<d)
    (hw : 2*d*b^2≤q*z) (hh : ReturnOctave z b m) :
    Q 2 d^m≤Q 2 z^(m+1) := by
  obtain ⟨t,l,hl,rfl,hb,hv⟩ := hh
  have hh : (t::l)≠[] := by simp
  let r := (t::l).getLast hh
  have hr : r∈t::l := List.getLast_mem hh
  let L := (t::l).dropLast
  have hp : t::l=L++[r] := (List.dropLast_concat_getLast hh).symm
  have hx := (List.pairwise_append.mp (hp ▸ hl : List.Pairwise (· < ·) (L++[r])))
  obtain ⟨h₁,h₂,h₃,u,hu⟩ := hv r hr
  have ht := Nat.pos_of_mul_pos_left (by have := h.base;omega : 0<r*u)
  have hm := h.return_octave_list hd hw hx.1 ht hu (by
    intro y hy
    have hy' := hv y (by rw [hp];exact List.mem_append.mpr (.inl hy))
    exact ⟨hy'.1,hx.2.2 y hy r (by simp),hy'.2.2⟩) h₂ (x:=2*(q*u))
    (by
      intro y hy v he
      have hy' : y∈t::l := by rw [hp];exact List.mem_append.mpr (.inl hy)
      have hl' : t≤y := by
        rcases List.mem_cons.mp hy' with rfl|hy
        · exact le_rfl
        exact ((List.pairwise_cons.mp hl).1 _ hy).le
      rw [Nat.mul_left_comm]
      apply Nat.mul_le_mul_left
      apply Nat.le_of_mul_le_mul_left _ (by have := (hv y hy').1;omega : 0<y)
      rw [Nat.mul_left_comm y,←Nat.mul_assoc 2 y,←he,hu]
      exact Nat.mul_le_mul_right _ (by omega))
    (by omega)
  have hq := h.pair.right.large
  have he : L.length=l.length := by simp [L]
  rw [he,←quot 2 (q*u)] at hm
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) ht))
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (h.joint_low h₁ h₃ hu).2))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_octave_list
#print axioms A211384Rounding.Peak.return_octave
