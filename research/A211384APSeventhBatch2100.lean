import A211384APSeventhData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Seventh
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_2100 : ∀ n : Fin 100,
    passes (6*(2100+n.val)) && passes (7*(2100+n.val)) := by decide +kernel

theorem sample_2200 : ∀ n : Fin 100,
    passes (6*(2200+n.val)) && passes (7*(2200+n.val)) := by decide +kernel

theorem sample_2300 : ∀ n : Fin 100,
    passes (6*(2300+n.val)) && passes (7*(2300+n.val)) := by decide +kernel

theorem sample_2400 : ∀ n : Fin 100,
    passes (6*(2400+n.val)) := by decide +kernel

theorem sample_2500 : ∀ n : Fin 100,
    passes (6*(2500+n.val)) := by decide +kernel

theorem sample_2600 : ∀ n : Fin 100,
    passes (6*(2600+n.val)) := by decide +kernel

theorem sample_2700 : ∀ n : Fin 100,
    passes (6*(2700+n.val)) := by decide +kernel

end A211384AP.Seventh
#print axioms A211384AP.Seventh.sample_2100
