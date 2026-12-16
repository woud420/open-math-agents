import A211384APSeventhData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Seventh
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_700 : ∀ n : Fin 100,
    passes (6*(700+n.val)) && passes (7*(700+n.val)) := by decide +kernel

theorem sample_800 : ∀ n : Fin 100,
    passes (6*(800+n.val)) && passes (7*(800+n.val)) := by decide +kernel

theorem sample_900 : ∀ n : Fin 100,
    passes (6*(900+n.val)) && passes (7*(900+n.val)) := by decide +kernel

theorem sample_1000 : ∀ n : Fin 100,
    passes (6*(1000+n.val)) && passes (7*(1000+n.val)) := by decide +kernel

theorem sample_1100 : ∀ n : Fin 100,
    passes (6*(1100+n.val)) && passes (7*(1100+n.val)) := by decide +kernel

theorem sample_1200 : ∀ n : Fin 100,
    passes (6*(1200+n.val)) && passes (7*(1200+n.val)) := by decide +kernel

theorem sample_1300 : ∀ n : Fin 100,
    passes (6*(1300+n.val)) && passes (7*(1300+n.val)) := by decide +kernel

end A211384AP.Seventh
#print axioms A211384AP.Seventh.sample_700
