import A211384Track22FourBoundPlace

/-!
# Explicit sevenfold transfers at ratios between fourteen and fifty
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

def FbPlan (x y : Nat) := ∃ u v m, FbFit x u ∧ FbFit x v ∧ y≤3*u ∧ 4*u≤2*y ∧ y≤v ∧
  4*v≤m*u ∧ 3*(m*u)≤14*y

theorem fb_3_9 (hx : 1000≤x) (hy : 140*x≤10*y) (hz : 10*y≤178*x) : FbPlan x y := by
  let e := max ((7*x+3)/4) ((y+8)/9)
  have he : e≤2*x ∧ 7*x≤4*e ∧ y≤9*e ∧ (4*e≤7*x+3 ∨ 9*e≤y+8) := by unfold e;omega
  let d := max ((7*x+3)/4) ((36*e+35)/36)
  have hd : 7*x≤4*d ∧ 36*e≤36*d ∧ (4*d≤7*x+3 ∨ 36*d≤36*e+35) := by unfold d;omega
  exact ⟨3*d,9*e,12,⟨d,3,by omega,by omega,by decide,by decide,rfl⟩,
    ⟨e,9,by omega,by omega,by decide,by decide,rfl⟩,by omega,by omega,by omega,by omega,by omega⟩

theorem fb_5_11 (hx : 1000≤x) (hy : 178*x≤10*y) (hz : 10*y≤218*x) : FbPlan x y := by
  let e := max ((7*x+3)/4) ((y+10)/11)
  have he : e≤2*x ∧ 7*x≤4*e ∧ y≤11*e ∧ (4*e≤7*x+3 ∨ 11*e≤y+10) := by unfold e;omega
  let d := max ((7*x+3)/4) ((44*e+44)/45)
  have hd : 7*x≤4*d ∧ 44*e≤45*d ∧ (4*d≤7*x+3 ∨ 45*d≤44*e+44) := by unfold d;omega
  exact ⟨5*d,11*e,9,⟨d,5,by omega,by omega,by decide,by decide,rfl⟩,
    ⟨e,11,by omega,by omega,by decide,by decide,rfl⟩,by omega,by omega,by omega,by omega,by omega⟩

theorem fb_5_13 (hx : 1000≤x) (hy : 218*x≤10*y) (hz : 10*y≤258*x) : FbPlan x y := by
  let e := max ((7*x+3)/4) ((y+12)/13)
  have he : e≤2*x ∧ 7*x≤4*e ∧ y≤13*e ∧ (4*e≤7*x+3 ∨ 13*e≤y+12) := by unfold e;omega
  let d := max ((7*x+3)/4) ((52*e+54)/55)
  have hd : 7*x≤4*d ∧ 52*e≤55*d ∧ (4*d≤7*x+3 ∨ 55*d≤52*e+54) := by unfold d;omega
  exact ⟨5*d,13*e,11,⟨d,5,by omega,by omega,by decide,by decide,rfl⟩,
    ⟨e,13,by omega,by omega,by decide,by decide,rfl⟩,by omega,by omega,by omega,by omega,by omega⟩

theorem fb_5_15 (_hx : 1000≤x) (hy : 258*x≤10*y) (hz : 10*y≤298*x) : FbPlan x y := by
  let e := max ((7*x+3)/4) ((y+14)/15)
  have he : e≤2*x ∧ 7*x≤4*e ∧ y≤15*e ∧ (4*e≤7*x+3 ∨ 15*e≤y+14) := by unfold e;omega
  let d := max ((7*x+3)/4) ((60*e+59)/60)
  have hd : 7*x≤4*d ∧ 60*e≤60*d ∧ (4*d≤7*x+3 ∨ 60*d≤60*e+59) := by unfold d;omega
  exact ⟨5*d,15*e,12,⟨d,5,by omega,by omega,by decide,by decide,rfl⟩,
    ⟨e,15,by omega,by omega,by decide,by decide,rfl⟩,by omega,by omega,by omega,by omega,by omega⟩

theorem fb_7_19 (hx : 1000≤x) (hy : 298*x≤10*y) (hz : 10*y≤378*x) : FbPlan x y := by
  let e := max ((7*x+3)/4) ((y+18)/19)
  have he : e≤2*x ∧ 7*x≤4*e ∧ y≤19*e ∧ (4*e≤7*x+3 ∨ 19*e≤y+18) := by unfold e;omega
  let d := max ((7*x+3)/4) ((76*e+76)/77)
  have hd : 7*x≤4*d ∧ 76*e≤77*d ∧ (4*d≤7*x+3 ∨ 77*d≤76*e+76) := by unfold d;omega
  exact ⟨7*d,19*e,11,⟨d,7,by omega,by omega,by decide,by decide,rfl⟩,
    ⟨e,19,by omega,by omega,by decide,by decide,rfl⟩,by omega,by omega,by omega,by omega,by omega⟩

theorem fb_9_25 (hx : 1000≤x) (hy : 378*x≤10*y) (hz : 10*y≤492*x) : FbPlan x y := by
  let e := max ((7*x+3)/4) ((y+24)/25)
  have he : e≤2*x ∧ 7*x≤4*e ∧ y≤25*e ∧ (4*e≤7*x+3 ∨ 25*e≤y+24) := by unfold e;omega
  let d := max ((7*x+3)/4) ((100*e+98)/99)
  have hd : 7*x≤4*d ∧ 100*e≤99*d ∧ (4*d≤7*x+3 ∨ 99*d≤100*e+98) := by unfold d;omega
  exact ⟨9*d,25*e,11,⟨d,9,by omega,by omega,by decide,by decide,rfl⟩,
    ⟨e,25,by omega,by omega,by decide,by decide,rfl⟩,by omega,by omega,by omega,by omega,by omega⟩

theorem fb_13_31 (hx : 1000≤x) (hy : 492*x≤10*y) (hz : 10*y≤550*x) : FbPlan x y := by
  let e := max ((7*x+3)/4) ((y+30)/31)
  have he : e≤2*x ∧ 7*x≤4*e ∧ y≤31*e ∧ (4*e≤7*x+3 ∨ 31*e≤y+30) := by unfold e;omega
  let d := max ((7*x+3)/4) ((124*e+129)/130)
  have hd : 7*x≤4*d ∧ 124*e≤130*d ∧ (4*d≤7*x+3 ∨ 130*d≤124*e+129) := by unfold d;omega
  exact ⟨13*d,31*e,10,⟨d,13,by omega,by omega,by decide,by decide,rfl⟩,
    ⟨e,31,by omega,by omega,by decide,by decide,rfl⟩,by omega,by omega,by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.fb_3_9
#print axioms A211384Rounding.fb_5_11
#print axioms A211384Rounding.fb_5_13
#print axioms A211384Rounding.fb_5_15
#print axioms A211384Rounding.fb_7_19
#print axioms A211384Rounding.fb_9_25
#print axioms A211384Rounding.fb_13_31
