import A211384Track22OrbitArcNormalize

/-!
# Simultaneous divisibility for an arbitrary list with repetitions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_list (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d)
    (xs : List Nat) (hl : ∀ r∈xs, 1<r) (hv : xs.prod∣d) :
    Q xs.prod x = (xs.map (fun r => Q r p)).prod ∧ (xs.map a).prod ∣ Q xs.prod x := by
  have hi := lt_index hd (by omega : 0<x)
  have ht := Nat.le_mul_of_pos_right d (by omega : 0<x)
  have hn : d*(d*x)<p*p := by
    rw [he]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.sub_le p 1))
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hm := (h.orbit_arc_odd_three hp hd hx he hs hw hu ho).1
  rw [←he] at hm
  induction xs with
  | nil =>
    simp only [List.prod_nil,List.map_nil,Q,Nat.one_mul,Nat.div_self (positive (by omega : 0<x))]
    exact ⟨True.intro,Nat.dvd_refl _⟩
  | cons r xs ih =>
    have hr := hl r (List.mem_cons_self ..)
    have ht' : ∀ s ∈ xs, 1<s := fun s hs' => hl s (List.mem_cons_of_mem _ hs')
    rw [List.prod_cons] at hv
    have hf := Nat.dvd_trans (Nat.dvd_mul_left ..) hv
    have hr' := Nat.dvd_trans (Nat.dvd_mul_right ..) hv
    obtain ⟨h₁,h₂⟩ := ih ht' hf
    obtain ⟨h₃,h₄,_⟩ := h.orbit_arc_base hp hd hx he hs hw hu ho hr hr'
    rw [List.prod_cons,orbit_arc_linear ho hd hx h hn hm hr' hf hr
      (Nat.pos_of_dvd_of_pos hf (by omega)),List.map_cons,List.prod_cons,List.map_cons,List.prod_cons]
    exact ⟨by rw [h₃,h₁],Nat.mul_dvd_mul h₄ h₂⟩

theorem Prior.orbit_arc_list_divides (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ho : ¬2∣d)
    (xs : List Nat) (hl : ∀ r∈xs, 1<r) (hv : xs.prod∣d) :
    (xs.map a).prod * a x ∣ a (p-1) := by
  have hh := (h.orbit_arc_list hp hd hx he hs hw hu ho xs hl hv).2
  have hg := Nat.mul_dvd_mul_right hh (a x)
  rw [quot] at hg
  rw [←he]
  exact Nat.dvd_trans hg (divides (Nat.mul_dvd_mul_right hv _))

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_list
#print axioms A211384Rounding.Prior.orbit_arc_list_divides
