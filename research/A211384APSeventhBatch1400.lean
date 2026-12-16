import A211384APSeventhData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Seventh
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_1400 : ∀ n : Fin 100,
    passes (6*(1400+n.val)) && passes (7*(1400+n.val)) := by decide +kernel

theorem sample_1500 : ∀ n : Fin 100,
    passes (6*(1500+n.val)) && passes (7*(1500+n.val)) := by decide +kernel

theorem sample_1600 : ∀ n : Fin 100,
    passes (6*(1600+n.val)) && passes (7*(1600+n.val)) := by decide +kernel

theorem sample_1700 : ∀ n : Fin 100,
    passes (6*(1700+n.val)) && passes (7*(1700+n.val)) := by decide +kernel

theorem sample_1800 : ∀ n : Fin 100,
    passes (6*(1800+n.val)) && passes (7*(1800+n.val)) := by decide +kernel

theorem sample_1900 : ∀ n : Fin 100,
    passes (6*(1900+n.val)) && passes (7*(1900+n.val)) := by decide +kernel

theorem sample_2000 : ∀ n : Fin 100,
    passes (6*(2000+n.val)) && passes (7*(2000+n.val)) := by decide +kernel

end A211384AP.Seventh
#print axioms A211384AP.Seventh.sample_1400
