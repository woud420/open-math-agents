import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1458816 through 1550975
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_3799 : window 3799 8 1988700000 := by decide +kernel
private theorem piece_3807 : window 3807 8 1988700000 := by decide +kernel
private theorem piece_3815 : window 3815 8 1988700000 := by decide +kernel
private theorem piece_3823 : window 3823 8 1988700000 := by decide +kernel
private theorem piece_3831 : window 3831 8 1988700000 := by decide +kernel
private theorem piece_3839 : window 3839 8 1988700000 := by decide +kernel
private theorem piece_3847 : window 3847 8 1988700000 := by decide +kernel
private theorem piece_3855 : window 3855 8 1988700000 := by decide +kernel
private theorem piece_3863 : window 3863 8 1988700000 := by decide +kernel
private theorem piece_3871 : window 3871 8 1988700000 := by decide +kernel
private theorem piece_3879 : window 3879 8 1988700000 := by decide +kernel
private theorem piece_3887 : window 3887 8 1988700000 := by decide +kernel
private theorem piece_3895 : window 3895 8 1988700000 := by decide +kernel
private theorem piece_3903 : window 3903 8 1988700000 := by decide +kernel
private theorem piece_3911 : window 3911 8 1988700000 := by decide +kernel
private theorem piece_3919 : window 3919 8 1988700000 := by decide +kernel
private theorem piece_3927 : window 3927 8 1988700000 := by decide +kernel
private theorem piece_3935 : window 3935 8 1988700000 := by decide +kernel
private theorem piece_3943 : window 3943 8 1988700000 := by decide +kernel
private theorem piece_3951 : window 3951 8 1988700000 := by decide +kernel
private theorem piece_3959 : window 3959 8 1988700000 := by decide +kernel
private theorem piece_3967 : window 3967 8 1988700000 := by decide +kernel
private theorem piece_3975 : window 3975 8 1988700000 := by decide +kernel
private theorem piece_3983 : window 3983 8 1988700000 := by decide +kernel
private theorem piece_3991 : window 3991 8 1988700000 := by decide +kernel
private theorem piece_3999 : window 3999 8 1988700000 := by decide +kernel
private theorem piece_4007 : window 4007 8 1988700000 := by decide +kernel
private theorem piece_4015 : window 4015 8 1988700000 := by decide +kernel
private theorem piece_4023 : window 4023 8 1988700000 := by decide +kernel
private theorem piece_4031 : window 4031 8 1988700000 := by decide +kernel

theorem strip_3799 : window 3799 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_3799 (window.add piece_3807 piece_3815))
    (window.add (window.add piece_3823 piece_3831)
    (window.add piece_3839 piece_3847)))
    (window.add (window.add (window.add piece_3855 piece_3863)
    (window.add piece_3871 piece_3879))
    (window.add (window.add piece_3887 piece_3895)
    (window.add piece_3903 piece_3911))))
    (window.add (window.add (window.add piece_3919 (window.add piece_3927 piece_3935))
    (window.add (window.add piece_3943 piece_3951)
    (window.add piece_3959 piece_3967)))
    (window.add (window.add (window.add piece_3975 piece_3983)
    (window.add piece_3991 piece_3999))
    (window.add (window.add piece_4007 piece_4015)
    (window.add piece_4023 piece_4031)))))

end A211384Bit19
#print axioms A211384Bit19.strip_3799
