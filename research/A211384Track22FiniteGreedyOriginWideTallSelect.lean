import A211384Track22FiniteGreedyOriginWideTallShare

/-!
# An antichain of tall sources from a common power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S : Finset Nat}

def OriginHeightMinimum (x z q d : Nat) :=
  z≤d ∧ ¬d∣x ∧ q∣multiplier d ∧ ∀ u,z≤u → ¬u∣x → q∣multiplier u → u∣d → d≤u

theorem origin_height_minimum (hd : d∣r) (hz : z≤d) (hx : ¬d∣x) (hq : q∣multiplier d) :
    ∃ u,OriginHeightMinimum x z q u ∧ u∣r := by
  classical
  have h₁ : ∃ u,z≤u ∧ ¬u∣x ∧ q∣multiplier u ∧ u∣r := ⟨d,hz,hx,hq,hd⟩
  obtain ⟨h₂,h₃,h₄,h₅⟩ := Nat.find_spec h₁
  exact ⟨_,⟨h₂,h₃,h₄,fun _ he hm hv h=>Nat.find_min' h₁ ⟨he,hm,hv,Nat.dvd_trans h h₅⟩⟩,h₅⟩

theorem OriginBundles.tall_row (o : OriginBundles p z k K) (hp : 0<p) (hz : 0<z)
    (hr : r∈K) : 0<p*p*z/r ∧ p*p*z/r<p*p*z ∧ p*p*z/r∣p*p*z := by
  obtain ⟨hv,_,hd,_⟩ := o.admissible _ hr
  have h₁ := Nat.dvd_mul_left_of_dvd hd (p*p)
  have hn : 0<p*p*z := by positivity
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn h₁) (by omega),Nat.div_lt_self hn hv,
    Nat.div_dvd_of_dvd h₁⟩

theorem OriginBundles.tall_select (o : OriginBundles p z k K)
    (hp : 3375≤p) (hz : 0<z) (hs : S⊆K) (hk : 4*m<S.card)
    (hh : ∀ r∈S,∃ d,OriginHeightMinimum x z q d ∧ d∣p*p*z/r) :
    OriginHeightCommon (p*p*z) x z m q := by
  classical
  choose! f hf using hh
  have hc := o.tall_image (f:=f) hp hz hs (fun _ h=>⟨(hf _ h).1.1,(hf _ h).2⟩)
  refine ⟨S.image f,by omega,?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨h₁,h₂,h₃⟩ := o.tall_row (by omega) hz (hs hr)
    obtain ⟨h₄,h₅⟩ := hf _ hr
    exact ⟨h₄.1,lt_of_le_of_lt (Nat.le_of_dvd h₁ h₅) h₂,
      Nat.dvd_trans h₅ h₃,h₄.2.1,h₄.2.2.1⟩
  intro d hd e he hh
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h₁,h₂,h₃,_⟩ := (hf _ hr).1
  exact Nat.le_antisymm (Nat.le_of_dvd (le_trans hz (hf _ hs).1.1) hh)
    ((hf _ hs).1.2.2.2 _ h₁ h₂ h₃ hh)

end A211384Rounding
#print axioms A211384Rounding.origin_height_minimum
#print axioms A211384Rounding.OriginBundles.tall_row
#print axioms A211384Rounding.OriginBundles.tall_select
