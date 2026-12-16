import A211384APSeventhData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Seventh
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_0 : ∀ n : Fin 100,
    passes (6*(0+n.val)) && passes (7*(0+n.val)) := by decide +kernel

theorem sample_100 : ∀ n : Fin 100,
    passes (6*(100+n.val)) && passes (7*(100+n.val)) := by decide +kernel

theorem sample_200 : ∀ n : Fin 100,
    passes (6*(200+n.val)) && passes (7*(200+n.val)) := by decide +kernel

theorem sample_300 : ∀ n : Fin 100,
    passes (6*(300+n.val)) && passes (7*(300+n.val)) := by decide +kernel

theorem sample_400 : ∀ n : Fin 100,
    passes (6*(400+n.val)) && passes (7*(400+n.val)) := by decide +kernel

theorem sample_500 : ∀ n : Fin 100,
    passes (6*(500+n.val)) && passes (7*(500+n.val)) := by decide +kernel

theorem sample_600 : ∀ n : Fin 100,
    passes (6*(600+n.val)) && passes (7*(600+n.val)) := by decide +kernel

end A211384AP.Seventh
#print axioms A211384AP.Seventh.sample_0
