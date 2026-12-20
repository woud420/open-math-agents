import A211384Track22FiniteJointLossCutItem

/-!
# A lower bound on the disjoint deletion cut with all exchanges and numerator tests
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

def jointCutBill (p q z d : Nat) (e : Finset Nat) :=
  Nat.gcd
    (Nat.gcd (jointCutSide p q z d (z.primeFactors.erase p ∩ e))
      (jointCutSide q p z d (z.primeFactors.erase q \ e)))
    ((jointCutSet p q z e).lcm (fun v=>residual
      (jointTwoCost p q v.1 v.2 (z/(v.1*v.2))) d))

theorem joint_cut_side_pos (hp : 0<p) (he : e⊆z.primeFactors) :
    0<jointCutSide p q z d e := by
  unfold jointCutSide
  apply Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun _ h=>Finset.dvd_prod_of_mem _ h)
  apply Finset.prod_pos
  intro r hr
  exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hp (joint_index (he hr)).1))))

theorem joint_cut_bill_pos (hp : 0<p) : 0<jointCutBill p q z d e :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (joint_cut_side_pos hp
    (fun _ hr=>(Finset.mem_erase.mp (Finset.mem_inter.mp hr).1).2)))

theorem joint_cut_bill (hp : 0<p) (hq : 0<q) (hd : riseZ p q z∣d) :
    jointCut p q z d e∣jointCutBill p q z d e := by
  apply Nat.dvd_gcd (joint_cut_side hp hq hd)
  unfold jointCut
  apply Finset.lcm_mono_fun
  rintro ⟨r,s⟩ hrs
  obtain ⟨hr,hs,_,_,_,_,hn⟩ := joint_cut_mem hrs
  obtain ⟨_,hw,_⟩ := joint_two_place hr hs hn
  have hr' := (Nat.mem_primeFactors.mp hr).1.pos
  have hs' := (Nat.mem_primeFactors.mp hs).1.pos
  exact corner_restrict (joint_cell_pos hp hq hr hs)
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (joint_six_pos hp hs' hw))
      (Nat.pow_pos (joint_five_pos hp hq hr' hs' hw)))
    (joint_two_cell hp hq hr hs hn) (Nat.dvd_refl d)

theorem Peak.joint_cut_bill_large (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hv : riseZ p q z∣d) (hd : 0<d) :
    ∃ e⊆z.primeFactors,requirement p q z≤
      Nat.gcd (requirement p q z) d*jointCutBill p q z d e^4 := by
  obtain ⟨e,he,h₀⟩ := h.joint_cut hz hs hf hv hd
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hh := Nat.le_of_dvd (joint_cut_bill_pos hp) (joint_cut_bill (e:=e) hp hq hv)
  refine ⟨e,he,?_⟩
  rw [Nat.mul_comm]
  exact le_trans (le_of_eq (residual_mul _ d).symm)
    (Nat.mul_le_mul_right _ (le_trans h₀ (Nat.pow_le_pow_left hh _)))

end A211384Rounding
#print axioms A211384Rounding.joint_cut_bill_pos
#print axioms A211384Rounding.joint_cut_bill
#print axioms A211384Rounding.Peak.joint_cut_bill_large
