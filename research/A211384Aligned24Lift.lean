import A211384Aligned24Range

/-!
# Iterating the residue sieve along a product of small factors
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

def permits (l B H r j : ℕ) (ds : List ℕ) :=
  (ds.all fun y => decide (B*j%y+l<y)) &&
    decide ((l*(H*j)+1).Coprime r ∧ ((l+1)*(H*j)+1).Coprime r)

def passes (l B H r m : ℕ) (ys xs ds : List ℕ) :=
  ys.all fun x => (List.range r).all fun t =>
    let j := x + m*t
    !(permits l B H r j ds) || xs.contains j

def rows (l B r m s t z : ℕ) (ds : List ℕ) :=
  ds.all fun y => decide (Residue B l y s t z ∧ y∣B*(m*r))

theorem lift_sieve {m v : ℕ} {ds ys xs : List ℕ} (h : Aligned n p q l V)
    (he : V=a l) (hv : q-p=H*v) (hB : B=(l+1)*l*H)
    (hr : 0<r) (hr' : r<p) (hy : v%m ∈ ys)
    (hd : rows l B r m s t z ds=true)
    (hc : passes l B H r m ys xs ds=true) : v%(m*r) ∈ xs := by
  let u := (l+1)*(p-1)
  let j := v%(m*r)
  have hu : u=B*v := by rw [show u=(l+1)*(p-1) from rfl,h.cofactor.1,hv,hB];ring
  have hh : u ≡ B*j [MOD B*(m*r)] := by
    rw [hu];exact (Nat.mod_modEq v (m*r)).symm.mul_left' B
  have h₁ : (ds.all fun y => decide (B*j%y+l<y))=true := by
    apply List.all_eq_true.mpr
    intro y hy'
    obtain ⟨hy₁,hy₂⟩ := of_decide_eq_true (List.all_eq_true.mp hd _ hy')
    apply decide_eq_true
    rw [←show u%y=B*j%y from hh.of_dvd hy₂]
    exact hy₁.sound (show B∣u from ⟨_,hu⟩) (h.saturated_interval he).1
  have hj : j ≡ v [MOD r] := (Nat.mod_modEq v (m*r)).of_dvd (dvd_mul_left ..)
  have hp : (l*(H*j)+1).Coprime r := by
    have h₀ := ((hj.mul_left H).mul_left l).add_right 1
    rw [←hv,←h.cofactor.1,Nat.sub_add_cancel h.left.pos] at h₀
    exact h₀.gcd_eq.trans (h.left.coprime_iff_not_dvd.mpr
      (fun hd => hr'.not_ge (Nat.le_of_dvd hr hd))).gcd_eq_one
  have hq : ((l+1)*(H*j)+1).Coprime r := by
    have h₀ := ((hj.mul_left H).mul_left (l+1)).add_right 1
    rw [←hv,←h.cofactor.2.1,Nat.sub_add_cancel h.right.pos] at h₀
    exact h₀.gcd_eq.trans (h.right.coprime_iff_not_dvd.mpr
      (fun hd => (hr'.trans h.order).not_ge (Nat.le_of_dvd hr hd))).gcd_eq_one
  have hj' : permits l B H r j ds=true :=
    Bool.and_eq_true_iff.mpr ⟨h₁,decide_eq_true ⟨hp,hq⟩⟩
  have h₀ := List.all_eq_true.mp (List.all_eq_true.mp hc _ hy) _
    (List.mem_range.mpr (Nat.mod_lt (v/m) hr))
  have h₂ : v%m+m*(v/m%r)=j := by
    have := Nat.mod_add_div (v%(m*r)) m
    rwa [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at this
  dsimp only at h₀
  rw [h₂,hj',Bool.not_true,Bool.false_or] at h₀
  exact List.contains_iff_mem.mp h₀

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.lift_sieve
