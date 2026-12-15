import A211384GlobalTotient

/-!
# Smoothness tests by dividing out two copies of 113!
-/
namespace A211384GreedyTable.Fifth
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def test113 (x : ℕ) : Bool :=
  let y := x / x.gcd ((Nat.factorial 113)^2)
  y != 1 && y.gcd (Nat.factorial 113) == 1

private theorem test113_sound {x : ℕ} (h : test113 x=true) : ¬Smooth 113 x := by
  simp only [test113,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.1
  intro hs
  have hu := hs p hp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
  have h₁ := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hu)
  rw [h.2] at h₁
  exact hp.not_dvd_one h₁

theorem finite_sub113 {b k : ℕ} (hb : b∈[59,109]) (hk : 3≤k) (hl : k≤113) :
    ¬Smooth 113 (b^k-1) := by
  have h : ([59,109].all fun x => (List.range 114).all fun i =>
      i < 3 || test113 (x^i-1))=true := by decide +kernel
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp h b hb) k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h₁
  exact test113_sound (h₁.resolve_left hk.not_gt)

private theorem check_add :
    ([59,73,109].all fun x => ([1,2,4,8,16].all fun d =>
      (List.range 114).all fun i => d*i < 3 || test113 (x^(d*i)+1)))=true := by decide +kernel

theorem finite_add113 {b d i : ℕ} (hb : b∈[59,73,109]) (hd : d∈[1,2,4,8,16])
    (hk : 3≤d*i) (hl : i≤113) : ¬Smooth 113 (b^(d*i)+1) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_add b hb) d hd)
    i (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  exact test113_sound (h.resolve_left hk.not_gt)

#print axioms finite_sub113
#print axioms finite_add113
end A211384GreedyTable.Fifth
