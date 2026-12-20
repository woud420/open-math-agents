import A211384Track22FiniteGreedyOriginSquareNear
import A211384Track22FiniteCofaceDescent

/-!
# Products of debits from any divisor ideal divide a single residual quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_prefix_carry (hu : 0<u) (_hv : 0<v) (_hx : 0<x) (_hy : 0<y)
    (hh : x∣v) (hm : u∣y) (hd : x∣y) :
    residual u v*x∣y := by
  obtain ⟨w,rfl⟩ := hd
  rw [Nat.mul_comm]
  apply Nat.mul_dvd_mul_left
  apply (residual_spec hu).mpr
  exact Nat.dvd_trans hm (by rw [Nat.mul_comm];exact Nat.mul_dvd_mul_left _ hh)

theorem origin_face_prefix (hp : 0<p) (hz : 0<z)
    (hx : 0<x) (hd : a z∣x) (hl : ∀ i∈l,a (p*i)∣x) (n q : Nat) :
    let y := (∏ i∈facePrefix z n ∩ l,faceDebit p q z i)*a z
    y∣faceBase p z n ∧ y∣x := by
  induction n with
  | zero =>
    have h₀ : facePrefix z 0=∅ := by simp [facePrefix]
    simpa only [faceBase,faceBefore,faceOld,h₀,Finset.lcm_empty,Finset.empty_inter,
      Finset.prod_empty,Nat.one_mul] using And.intro (Nat.dvd_refl (a z)) hd
  | succ n ih =>
    by_cases hi : CornerIndex z n
    · have hv : faceInput p z n*faceBase p z n=faceBase p z (n+1) := by
        rw [faceBase,←Nat.mul_assoc,(face_prefix_mul hp (by decide : 0<1) hz hi).1];rfl
      have hu := (face_mem hz (i:=n) (n:=n)).not.mpr (by simp)
      have ht : 0<∏ i∈facePrefix z n ∩ l,faceDebit p q z i :=
        Finset.prod_pos fun _ h=>face_debit_pos hp
          ((face_mem hz).mp (Finset.mem_inter.mp h).1).1.1
      simp only [face_prefix_step hz hi]
      by_cases he : n∈l
      · rw [Finset.insert_inter_of_mem he,Finset.prod_insert
          (fun h=>hu (Finset.mem_inter.mp h).1),Nat.mul_assoc,←hv]
        refine ⟨Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) ih.1,?_⟩
        apply Nat.dvd_trans (Nat.mul_dvd_mul_right
          (show faceDebit p q z n∣faceInput p z n from Nat.gcd_dvd_left ..) _)
        rw [face_input_eq hp hi.1]
        exact origin_prefix_carry (positive (Nat.mul_pos hp hi.1))
          (face_base_pos hp hz) (Nat.mul_pos ht (positive hz)) hx ih.1 (hl n he) ih.2
      rw [Finset.insert_inter_of_notMem he,←hv]
      exact ⟨Nat.dvd_mul_left_of_dvd ih.1 _,ih.2⟩
    simpa only [faceBase,faceBefore,face_prefix_skip hz hi] using ih

end A211384Rounding
#print axioms A211384Rounding.origin_face_prefix
