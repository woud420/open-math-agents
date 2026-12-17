import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1090176 through 1182335
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_2839 : window 2839 8 1988700000 := by decide +kernel
private theorem piece_2847 : window 2847 8 1988700000 := by decide +kernel
private theorem piece_2855 : window 2855 8 1988700000 := by decide +kernel
private theorem piece_2863 : window 2863 8 1988700000 := by decide +kernel
private theorem piece_2871 : window 2871 8 1988700000 := by decide +kernel
private theorem piece_2879 : window 2879 8 1988700000 := by decide +kernel
private theorem piece_2887 : window 2887 8 1988700000 := by decide +kernel
private theorem piece_2895 : window 2895 8 1988700000 := by decide +kernel
private theorem piece_2903 : window 2903 8 1988700000 := by decide +kernel
private theorem piece_2911 : window 2911 8 1988700000 := by decide +kernel
private theorem piece_2919 : window 2919 8 1988700000 := by decide +kernel
private theorem piece_2927 : window 2927 8 1988700000 := by decide +kernel
private theorem piece_2935 : window 2935 8 1988700000 := by decide +kernel
private theorem piece_2943 : window 2943 8 1988700000 := by decide +kernel
private theorem piece_2951 : window 2951 8 1988700000 := by decide +kernel
private theorem piece_2959 : window 2959 8 1988700000 := by decide +kernel
private theorem piece_2967 : window 2967 8 1988700000 := by decide +kernel
private theorem piece_2975 : window 2975 8 1988700000 := by decide +kernel
private theorem piece_2983 : window 2983 8 1988700000 := by decide +kernel
private theorem piece_2991 : window 2991 8 1988700000 := by decide +kernel
private theorem piece_2999 : window 2999 8 1988700000 := by decide +kernel
private theorem piece_3007 : window 3007 8 1988700000 := by decide +kernel
private theorem piece_3015 : window 3015 8 1988700000 := by decide +kernel
private theorem piece_3023 : window 3023 8 1988700000 := by decide +kernel
private theorem piece_3031 : window 3031 8 1988700000 := by decide +kernel
private theorem piece_3039 : window 3039 8 1988700000 := by decide +kernel
private theorem piece_3047 : window 3047 8 1988700000 := by decide +kernel
private theorem piece_3055 : window 3055 8 1988700000 := by decide +kernel
private theorem piece_3063 : window 3063 8 1988700000 := by decide +kernel
private theorem piece_3071 : window 3071 8 1988700000 := by decide +kernel

theorem strip_2839 : window 2839 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_2839 (window.add piece_2847 piece_2855))
    (window.add (window.add piece_2863 piece_2871)
    (window.add piece_2879 piece_2887)))
    (window.add (window.add (window.add piece_2895 piece_2903)
    (window.add piece_2911 piece_2919))
    (window.add (window.add piece_2927 piece_2935)
    (window.add piece_2943 piece_2951))))
    (window.add (window.add (window.add piece_2959 (window.add piece_2967 piece_2975))
    (window.add (window.add piece_2983 piece_2991)
    (window.add piece_2999 piece_3007)))
    (window.add (window.add (window.add piece_3015 piece_3023)
    (window.add piece_3031 piece_3039))
    (window.add (window.add piece_3047 piece_3055)
    (window.add piece_3063 piece_3071)))))

end A211384Bit19
#print axioms A211384Bit19.strip_2839
