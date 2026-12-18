import A211384Aligned24Three

/-!
# Sieve simultaneous index residues by the primality of both endpoints
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

def windows (l B m : ℕ) (ds : List ℕ) :=
  ds.all fun y => decide (l<y ∧ y≤2500000 ∧ y∣B*m ∧ table5 l<Nat.gcd (table5 B) (table5 y))

def valid (l H m j : ℕ) (ds : List ℕ) :=
  (ds.all fun y => decide ((l+1)*l*H*j%y+l<y)) &&
    decide ((l*(H*j)+1).Coprime m ∧ ((l+1)*(H*j)+1).Coprime m)

def sieve (l H m f : ℕ) (ds : List ℕ) : Prop :=
  let B := (l+1)*l*H
  0<B ∧ B≤2500000 ∧ 0< m ∧ f∣m ∧ windows l B m ds=true ∧
    ∀ j : Fin m, valid l H m j.val ds=true → f∣j.val

instance sieve_decidable (l H m f : ℕ) (ds : List ℕ) : Decidable (sieve l H m f ds) := by
  unfold sieve
  dsimp only
  infer_instance

theorem sieve.sound {m f : ℕ} {ds : List ℕ} (h : Aligned n p q l V)
    (he : V=a l) (hd : H∣q-p) (hc : sieve l H m f ds)
    (hm : m<p) : H*f∣q-p := by
  obtain ⟨v,hv⟩ := hd
  let u := (l+1)*(p-1)
  let D := (l+1)*l*H
  obtain ⟨hb,hb',hm',hf,hw,hs⟩ := hc
  have hu : u=D*v := by rw [show u=(l+1)*(p-1) from rfl,h.cofactor.1,hv];unfold D;ring
  have hh : u ≡ D*(v%m) [MOD D*m] := by
    rw [hu];exact (Nat.mod_modEq v m).symm.mul_left' D
  have h₁ : (ds.all fun y => decide (D*(v%m)%y+l<y))=true := by
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := of_decide_eq_true (List.all_eq_true.mp hw _ hy)
    apply decide_eq_true
    rw [←show u%y=D*(v%m)%y from hh.of_dvd hy₃]
    exact table_residue (h.saturated_interval he).1 (show D∣u from ⟨_,hu⟩)
      hy₁ hy₂ hb hb' hy₄ h.size
  have hp : (l*(H*(v%m))+1).Coprime m := by
    have h₀ := ((((Nat.mod_modEq v m).mul_left H).mul_left l).add_right 1)
    rw [←hv,←h.cofactor.1,Nat.sub_add_cancel h.left.pos] at h₀
    exact h₀.gcd_eq.trans (h.left.coprime_iff_not_dvd.mpr
      (fun hd => hm.not_ge (Nat.le_of_dvd hm' hd))).gcd_eq_one
  have hq : ((l+1)*(H*(v%m))+1).Coprime m := by
    have h₀ := ((((Nat.mod_modEq v m).mul_left H).mul_left (l+1)).add_right 1)
    rw [←hv,←h.cofactor.2.1,Nat.sub_add_cancel h.right.pos] at h₀
    exact h₀.gcd_eq.trans (h.right.coprime_iff_not_dvd.mpr
      (fun hd => (hm.trans h.order).not_ge (Nat.le_of_dvd hm' hd))).gcd_eq_one
  have hh' : f∣v%m := hs ⟨v%m,Nat.mod_lt _ hm'⟩
    (Bool.and_eq_true_iff.mpr ⟨h₁,decide_eq_true ⟨hp,hq⟩⟩)
  rw [hv]
  exact Nat.mul_dvd_mul_left H ((Nat.dvd_mod_iff hf).mp hh')

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.sieve.sound
