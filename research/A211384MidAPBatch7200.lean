import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_7200 : ∀ n : Fin 100,
    passes (9*(7200+n.val)) := by decide +kernel

theorem sample_7300 : ∀ n : Fin 100,
    passes (9*(7300+n.val)) := by decide +kernel

theorem sample_7400 : ∀ n : Fin 100,
    passes (9*(7400+n.val)) := by decide +kernel

theorem sample_7500 : ∀ n : Fin 100,
    passes (9*(7500+n.val)) := by decide +kernel

theorem sample_7600 : ∀ n : Fin 100,
    passes (9*(7600+n.val)) := by decide +kernel

theorem sample_7700 : ∀ n : Fin 100,
    passes (9*(7700+n.val)) := by decide +kernel

theorem sample_7800 : ∀ n : Fin 100,
    passes (9*(7800+n.val)) := by decide +kernel

end A211384AP.MidAP
