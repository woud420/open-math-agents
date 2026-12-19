import A211384Track22FourOddTwoLeast

/-!
# Fitting the two windows at smaller odd factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

def FoNear (p q r : Nat) : Prop := if p<17 then 2*r≤7*q else r≤3*q

theorem fo_close_place (hp : 7≤p) (ho : ¬2∣p)
    (hq : p<q) (ht : 100≤q) (hl : 2*q+3≤r) (hk : FoNear p q r) :
    ∃ i j u v, 0<i ∧ 0<j ∧ ¬2∣i ∧ ¬2∣j ∧ 1<u ∧ 1<v ∧
      u≤2*q ∧ v≤2*q ∧ r≤2*u ∧ r≤2*v ∧ p*q≤i*u ∧ 2*(i*u)≤j*v ∧ j*v≤p*r := by
  unfold FoNear at hk
  split at hk
  case isFalse he => exact fix_close_place (by omega) ho hq hl hk
  case isTrue he =>
    have : p=7 ∨ p=9 ∨ p=11 ∨ p=13 ∨ p=15 := by omega
    rcases this with he|he|he|he|he
    · subst p
      let u := max ((7*q+4)/5) ((r+1)/2)
      let v := max ((10*u+8)/9) ((r+1)/2)
      have hu : 7*q≤5*u ∧ r≤2*u ∧ (5*u≤7*q+4 ∨ 2*u≤r+1) := by unfold u;omega
      have hv : 10*u≤9*v ∧ r≤2*v ∧ (9*v≤10*u+8 ∨ 2*v≤r+1) := by unfold v;omega
      exact ⟨5,9,u,v,by decide,by decide,by decide,by decide,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · subst p
      let u := max ((9*q+4)/5) ((r+1)/2)
      let v := max ((10*u+10)/11) ((r+1)/2)
      have hu : 9*q≤5*u ∧ r≤2*u ∧ (5*u≤9*q+4 ∨ 2*u≤r+1) := by unfold u;omega
      have hv : 10*u≤11*v ∧ r≤2*v ∧ (11*v≤10*u+10 ∨ 2*v≤r+1) := by unfold v;omega
      exact ⟨5,11,u,v,by decide,by decide,by decide,by decide,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · subst p
      let u := max ((11*q+6)/7) ((r+1)/2)
      let v := max ((14*u+12)/13) ((r+1)/2)
      have hu : 11*q≤7*u ∧ r≤2*u ∧ (7*u≤11*q+6 ∨ 2*u≤r+1) := by unfold u;omega
      have hv : 14*u≤13*v ∧ r≤2*v ∧ (13*v≤14*u+12 ∨ 2*v≤r+1) := by unfold v;omega
      exact ⟨7,13,u,v,by decide,by decide,by decide,by decide,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · subst p
      let u := max ((13*q+6)/7) ((r+1)/2)
      let v := max ((14*u+14)/15) ((r+1)/2)
      have hu : 13*q≤7*u ∧ r≤2*u ∧ (7*u≤13*q+6 ∨ 2*u≤r+1) := by unfold u;omega
      have hv : 14*u≤15*v ∧ r≤2*v ∧ (15*v≤14*u+14 ∨ 2*v≤r+1) := by unfold v;omega
      exact ⟨7,15,u,v,by decide,by decide,by decide,by decide,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · subst p
      let u := max ((15*q+8)/9) ((r+1)/2)
      let v := max ((18*u+16)/17) ((r+1)/2)
      have hu : 15*q≤9*u ∧ r≤2*u ∧ (9*u≤15*q+8 ∨ 2*u≤r+1) := by unfold u;omega
      have hv : 18*u≤17*v ∧ r≤2*v ∧ (17*v≤18*u+16 ∨ 2*v≤r+1) := by unfold v;omega
      exact ⟨9,17,u,v,by decide,by decide,by decide,by decide,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.fo_close_place
