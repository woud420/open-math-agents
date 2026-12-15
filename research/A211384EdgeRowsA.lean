import A211384EdgeEightyThree

/-!
# Forty primes congruent to 257 modulo 432 in each interval
-/
namespace A211384Edge
open A211384Global.Lucas
set_option maxRecDepth 48000
set_option maxHeartbeats 40000000

private def rows0 : List (ℕ × List Witness) := [
  (4547057,[
    sample 4 3 284191, sample 5 3 142271, sample 5 3 142433, sample 4 3 285433,
    sample 6 3 71419, sample 4 3 288997, sample 5 3 144539, sample 5 3 144593,
    sample 4 3 289213, sample 4 3 290023, sample 5 3 145133, sample 4 3 290617,
    sample 5 3 145349, sample 4 3 291481, sample 6 3 73309, sample 6 3 73363,
    sample 4 3 294991, sample 4 3 295153, sample 4 3 296557, sample 4 3 297421,
    sample 5 3 149993, sample 5 3 150209, sample 6 3 75253, sample 6 3 75577,
    sample 4 3 302983, sample 6 3 75793, sample 4 3 305143, sample 5 3 152639,
    sample 4 3 305521, sample 5 3 153071, sample 6 3 76603, sample 4 3 307033,
    sample 4 3 307843, sample 5 3 154043, sample 4 3 309031, sample 5 3 154799,
    sample 4 3 310111, sample 4 3 310273, sample 5 3 155609, sample 5 3 155663]),
  (8455793,[
    sample 4 3 528487, sample 5 3 264581, sample 5 3 264959, sample 4 3 531997,
    sample 4 3 532267, sample 5 3 266633, sample 4 3 534211, sample 4 3 534697,
    sample 5 3 267551, sample 4 3 536101, sample 5 3 268199, sample 5 3 268253,
    sample 4 3 536533, sample 4 3 536803, sample 5 3 269441, sample 4 3 541447,
    sample 5 3 270791, sample 5 3 273113, sample 5 3 273653, sample 4 3 548953,
    sample 4 3 550843, sample 5 3 275543, sample 4 3 552031, sample 4 3 552787,
    sample 5 3 276461, sample 4 3 553543, sample 4 3 553867, sample 5 3 277703,
    sample 4 3 556351, sample 4 3 556891, sample 5 3 278459, sample 4 3 557863,
    sample 4 3 558457, sample 4 3 558997, sample 4 3 559483, sample 4 3 560887,
    sample 5 3 281429, sample 4 3 565261, sample 5 3 282671, sample 4 3 567097]),
  (15968273,[
    sample 4 3 998017, sample 4 3 1002121, sample 4 3 1003363, sample 4 3 1004551,
    sample 4 3 1007683, sample 4 3 1008547, sample 4 3 1009303, sample 4 3 1009357,
    sample 4 3 1009951, sample 4 3 1010491, sample 4 3 1013893, sample 4 3 1015891,
    sample 4 3 1016971, sample 4 3 1017781, sample 4 3 1020913, sample 4 3 1021291,
    sample 4 3 1022911, sample 4 3 1024477, sample 4 3 1027987, sample 4 3 1030957,
    sample 4 3 1032793, sample 4 3 1032901, sample 4 3 1033171, sample 4 3 1035277,
    sample 4 3 1035547, sample 4 3 1037437, sample 4 3 1037653, sample 4 3 1039651,
    sample 4 3 1040353, sample 4 3 1040731, sample 4 3 1043323, sample 4 3 1043593,
    sample 4 3 1043701, sample 4 3 1047751, sample 4 3 1048507, sample 4 3 1049263,
    sample 4 3 1051153, sample 4 3 1051423, sample 4 3 1054393, sample 4 3 1054717]),
  (30858449,[
    sample 4 3 1928653, sample 4 3 1932001, sample 4 3 1935781, sample 4 3 1936213,
    sample 4 3 1937833, sample 4 3 1940047, sample 4 3 1941343, sample 4 3 1941721,
    sample 4 3 1942207, sample 4 3 1945393, sample 4 3 1946473, sample 4 3 1951441,
    sample 4 3 1951657, sample 4 3 1954357, sample 4 3 1957327, sample 4 3 1958137,
    sample 4 3 1958731, sample 4 3 1960891, sample 4 3 1961593, sample 4 3 1962997,
    sample 4 3 1967533, sample 4 3 1967587, sample 4 3 1968721, sample 4 3 1969423,
    sample 4 3 1972231, sample 4 3 1974121, sample 4 3 1975147, sample 4 3 1975957,
    sample 4 3 1977361, sample 4 3 1979251, sample 4 3 1981627, sample 4 3 1984057,
    sample 4 3 1985677, sample 4 3 1990753, sample 4 3 1991131, sample 4 3 1992481,
    sample 4 3 1992643, sample 4 3 1994911, sample 4 3 1995883, sample 4 3 1995991])]

theorem growth0 {m : ℕ} (hl : 2500000 ≤ m)
    (hu : m < 30858449) : StrongWide m :=
  strong_rows (L:=rows0) (by decide +kernel) hl hu (by omega)

private def rows4 : List (ℕ × List Witness) := [
  (60560177,[
    sample 4 3 3785011, sample 4 3 3786577, sample 4 3 3789277, sample 4 3 3791167,
    sample 4 3 3801211, sample 4 3 3802993, sample 4 3 3807907, sample 4 3 3808177,
    sample 4 3 3814981, sample 4 3 3815467, sample 4 3 3819463, sample 4 3 3820543,
    sample 4 3 3820651, sample 4 3 3821137, sample 4 3 3823513, sample 4 3 3824323,
    sample 4 3 3825781, sample 4 3 3827293, sample 4 3 3827401, sample 4 3 3827671,
    sample 4 3 3829237, sample 4 3 3832207, sample 4 3 3834907, sample 4 3 3836851,
    sample 4 3 3837553, sample 4 3 3837661, sample 4 3 3840307, sample 4 3 3840523,
    sample 4 3 3841063, sample 4 3 3842143, sample 4 3 3842197, sample 4 3 3844303,
    sample 4 3 3846247, sample 4 3 3846841, sample 4 3 3847867, sample 4 3 3850621,
    sample 4 3 3852781, sample 4 3 3852997, sample 4 3 3854671, sample 4 3 3855913]),
  (119234849,[
    sample 5 3 3726089, sample 5 3 3726629, sample 5 3 3726683, sample 5 3 3728141,
    sample 5 3 3728411, sample 5 3 3729329, sample 5 3 3731489, sample 5 3 3735323,
    sample 5 3 3737159, sample 5 3 3738023, sample 5 3 3739481, sample 5 3 3740669,
    sample 5 3 3743153, sample 5 3 3745529, sample 5 3 3749309, sample 5 3 3750389,
    sample 5 3 3751523, sample 5 3 3752009, sample 5 3 3753683, sample 5 3 3756059,
    sample 5 3 3756923, sample 5 3 3757463, sample 5 3 3760541, sample 5 3 3760973,
    sample 5 3 3761729, sample 5 3 3765779, sample 5 3 3765833, sample 5 3 3766751,
    sample 5 3 3767021, sample 5 3 3771071, sample 5 3 3771503, sample 5 3 3773501,
    sample 5 3 3773879, sample 5 3 3774203, sample 5 3 3774473, sample 5 3 3776039,
    sample 5 3 3776471, sample 5 3 3777173, sample 5 3 3779441, sample 5 3 3780251]),
  (232656449,[
    sample 6 3 3635257, sample 6 3 3635689, sample 6 3 3638497, sample 6 3 3646219,
    sample 6 3 3647029, sample 6 3 3649567, sample 6 3 3651673, sample 6 3 3651943,
    sample 6 3 3657613, sample 6 3 3660367, sample 6 3 3660637, sample 6 3 3660799,
    sample 6 3 3665443, sample 6 3 3666037, sample 6 3 3667063, sample 6 3 3667333,
    sample 6 3 3669709, sample 6 3 3673273, sample 6 3 3674029, sample 6 3 3674947,
    sample 6 3 3675703, sample 6 3 3676513, sample 6 3 3678943, sample 6 3 3687583,
    sample 6 3 3689689, sample 6 3 3690823, sample 6 3 3691147, sample 6 3 3692659,
    sample 6 3 3694063, sample 6 3 3695683, sample 6 3 3697033, sample 6 3 3701623,
    sample 6 3 3702757, sample 6 3 3708157, sample 6 3 3712207, sample 6 3 3712747,
    sample 6 3 3717499, sample 6 3 3719389, sample 6 3 3721117, sample 6 3 3723547]),
  (455352449,[
    sample 7 3 3557441, sample 7 3 3563867, sample 7 3 3564569, sample 7 3 3566351,
    sample 7 3 3566729, sample 7 3 3568241, sample 7 3 3571157, sample 7 3 3574127,
    sample 7 3 3577961, sample 7 3 3581579, sample 7 3 3582389, sample 7 3 3583091,
    sample 7 3 3585467, sample 7 3 3587249, sample 7 3 3589031, sample 7 3 3590057,
    sample 7 3 3591191, sample 7 3 3591839, sample 7 3 3600911, sample 7 3 3601019,
    sample 7 3 3602747, sample 7 3 3603287, sample 7 3 3610037, sample 7 3 3610199,
    sample 7 3 3615977, sample 7 3 3620567, sample 7 3 3620999, sample 7 3 3621701,
    sample 7 3 3622079, sample 7 3 3623537, sample 7 3 3625049, sample 7 3 3625211,
    sample 7 3 3625859, sample 7 3 3626291, sample 7 3 3627317, sample 7 3 3627587,
    sample 7 3 3627857, sample 7 3 3629207, sample 7 3 3632879, sample 7 3 3635147])]

theorem growth4 {m : ℕ} (hl : 30858449 ≤ m)
    (hu : m < 455352449) : StrongWide m :=
  strong_rows (L:=rows4) (by decide +kernel) hl hu (by omega)

private def rows8 : List (ℕ × List Witness) := [
  (889201409,[
    sample 8 3 3473443, sample 8 3 3478087, sample 8 3 3478357, sample 8 3 3480031,
    sample 8 3 3482623, sample 8 3 3485593, sample 8 3 3490183, sample 8 3 3494017,
    sample 8 3 3496123, sample 8 3 3496177, sample 8 3 3498823, sample 8 3 3500227,
    sample 8 3 3504223, sample 8 3 3508381, sample 8 3 3508651, sample 8 3 3511243,
    sample 8 3 3511567, sample 8 3 3513511, sample 8 3 3513997, sample 8 3 3514267,
    sample 8 3 3514321, sample 8 3 3516103, sample 8 3 3518101, sample 8 3 3519343,
    sample 8 3 3520261, sample 8 3 3521071, sample 8 3 3523501, sample 8 3 3523771,
    sample 8 3 3526147, sample 8 3 3531331, sample 8 3 3532897, sample 8 3 3533707,
    sample 8 3 3537811, sample 8 3 3540673, sample 8 3 3543913, sample 8 3 3546721,
    sample 8 3 3546883, sample 8 3 3551257, sample 8 3 3551851, sample 8 3 3556981]),
  (1733191169,[
    sample 9 3 3385139, sample 9 3 3386759, sample 9 3 3387353, sample 9 3 3401771,
    sample 9 3 3402149, sample 9 3 3403229, sample 9 3 3406523, sample 9 3 3410249,
    sample 9 3 3410681, sample 9 3 3411599, sample 9 3 3412301, sample 9 3 3412841,
    sample 9 3 3412949, sample 9 3 3416459, sample 9 3 3418889, sample 9 3 3420023,
    sample 9 3 3420401, sample 9 3 3421373, sample 9 3 3424559, sample 9 3 3427691,
    sample 9 3 3429203, sample 9 3 3429473, sample 9 3 3429581, sample 9 3 3430499,
    sample 9 3 3432173, sample 9 3 3439679, sample 9 3 3442163, sample 9 3 3443729,
    sample 9 3 3444323, sample 9 3 3444809, sample 9 3 3447131, sample 9 3 3451991,
    sample 9 3 3453773, sample 9 3 3456743, sample 9 3 3458093, sample 9 3 3458201,
    sample 9 3 3466409, sample 9 3 3468029, sample 9 3 3469163, sample 9 3 3472619]),
  (3372731393,[
    sample 10 3 3293683, sample 10 3 3296437, sample 10 3 3296599, sample 10 3 3306913,
    sample 10 3 3315877, sample 10 3 3316903, sample 10 3 3318793, sample 10 3 3320683,
    sample 10 3 3322519, sample 10 3 3326569, sample 10 3 3328729, sample 10 3 3329377,
    sample 10 3 3330133, sample 10 3 3330889, sample 10 3 3331267, sample 10 3 3332617,
    sample 10 3 3337909, sample 10 3 3340339, sample 10 3 3341203, sample 10 3 3342553,
    sample 10 3 3344119, sample 10 3 3344443, sample 10 3 3345523, sample 10 3 3347413,
    sample 10 3 3352003, sample 10 3 3357349, sample 10 3 3357457, sample 10 3 3358213,
    sample 10 3 3360859, sample 10 3 3363883, sample 10 3 3365287, sample 10 3 3366367,
    sample 10 3 3367069, sample 10 3 3369283, sample 10 3 3370093, sample 10 3 3370687,
    sample 10 3 3371443, sample 10 3 3372199, sample 10 3 3382243, sample 10 3 3384943]),
  (6574508033,[
    sample 11 3 3210209, sample 11 3 3210479, sample 11 3 3211289, sample 11 3 3215447,
    sample 11 3 3215879, sample 11 3 3218471, sample 11 3 3219659, sample 11 3 3220037,
    sample 11 3 3220577, sample 11 3 3221819, sample 11 3 3222251, sample 11 3 3227219,
    sample 11 3 3229379, sample 11 3 3235319, sample 11 3 3238127, sample 11 3 3239261,
    sample 11 3 3241151, sample 11 3 3251411, sample 11 3 3253571, sample 11 3 3253841,
    sample 11 3 3254219, sample 11 3 3257297, sample 11 3 3258107, sample 11 3 3262157,
    sample 11 3 3266369, sample 11 3 3268799, sample 11 3 3269339, sample 11 3 3270257,
    sample 11 3 3271391, sample 11 3 3272849, sample 11 3 3277817, sample 11 3 3279977,
    sample 11 3 3283541, sample 11 3 3284999, sample 11 3 3285377, sample 11 3 3285647,
    sample 11 3 3287699, sample 11 3 3291317, sample 11 3 3291749, sample 11 3 3292451])]

theorem growth8 {m : ℕ} (hl : 455352449 ≤ m)
    (hu : m < 6574508033) : StrongWide m :=
  strong_rows (L:=rows8) (by decide +kernel) hl hu (by omega)

private def rows12 : List (ℕ × List Witness) := [
  (12711866369,[
    sample 12 3 3103483, sample 12 3 3104833, sample 12 3 3105481, sample 12 3 3106021,
    sample 12 3 3109747, sample 12 3 3109801, sample 12 3 3112933, sample 12 3 3116173,
    sample 12 3 3116227, sample 12 3 3117901, sample 12 3 3119197, sample 12 3 3126163,
    sample 12 3 3126973, sample 12 3 3128053, sample 12 3 3130537, sample 12 3 3133183,
    sample 12 3 3137611, sample 12 3 3139231, sample 12 3 3150031, sample 12 3 3151543,
    sample 12 3 3157213, sample 12 3 3160021, sample 12 3 3163801, sample 12 3 3164071,
    sample 12 3 3165853, sample 12 3 3167257, sample 12 3 3167581, sample 12 3 3169093,
    sample 12 3 3181081, sample 12 3 3183511, sample 12 3 3185023, sample 12 3 3185887,
    sample 12 3 3187831, sample 12 3 3188803, sample 12 3 3191017, sample 12 3 3193447,
    sample 12 3 3194041, sample 12 3 3196741, sample 12 3 3199387, sample 12 3 3208837]),
  (24685109249,[
    sample 13 3 3013319, sample 13 3 3019259, sample 13 3 3019853, sample 13 3 3022391,
    sample 13 3 3022823, sample 13 3 3028871, sample 13 3 3031841, sample 13 3 3031949,
    sample 13 3 3032651, sample 13 3 3036053, sample 13 3 3036809, sample 13 3 3040049,
    sample 13 3 3052253, sample 13 3 3052739, sample 13 3 3054899, sample 13 3 3055439,
    sample 13 3 3060461, sample 13 3 3060839, sample 13 3 3061973, sample 13 3 3063701,
    sample 13 3 3067373, sample 13 3 3068939, sample 13 3 3069263, sample 13 3 3070559,
    sample 13 3 3077849, sample 13 3 3078821, sample 13 3 3078983, sample 13 3 3082601,
    sample 13 3 3085139, sample 13 3 3085949, sample 13 3 3086003, sample 13 3 3087839,
    sample 13 3 3093131, sample 13 3 3095453, sample 13 3 3096209, sample 13 3 3099233,
    sample 13 3 3101393, sample 13 3 3101771, sample 13 3 3102311, sample 13 3 3102419]),
  (47710584833,[
    sample 14 3 2912023, sample 14 3 2913697, sample 14 3 2914129, sample 14 3 2914237,
    sample 14 3 2916343, sample 14 3 2918719, sample 14 3 2920339, sample 14 3 2923903,
    sample 14 3 2925847, sample 14 3 2930869, sample 14 3 2933083, sample 14 3 2936107,
    sample 14 3 2943289, sample 14 3 2944153, sample 14 3 2949337, sample 14 3 2950903,
    sample 14 3 2957329, sample 14 3 2963269, sample 14 3 2963377, sample 14 3 2963647,
    sample 14 3 2964349, sample 14 3 2964943, sample 14 3 2971693, sample 14 3 2973097,
    sample 14 3 2973583, sample 14 3 2974987, sample 14 3 2976553, sample 14 3 2978119,
    sample 14 3 2980333, sample 14 3 2981899, sample 14 3 2982979, sample 14 3 2986003,
    sample 14 3 2991619, sample 14 3 2996857, sample 14 3 2997019, sample 14 3 2998153,
    sample 14 3 2998747, sample 14 3 3001879, sample 14 3 3003499, sample 14 3 3012409]),
  (92675080193,[
    sample 15 3 2828219, sample 15 3 2828597, sample 15 3 2832701, sample 15 3 2837777,
    sample 15 3 2838047, sample 15 3 2838911, sample 15 3 2840801, sample 15 3 2841989,
    sample 15 3 2843177, sample 15 3 2847497, sample 15 3 2848091, sample 15 3 2857541,
    sample 15 3 2858459, sample 15 3 2863967, sample 15 3 2865587, sample 15 3 2865641,
    sample 15 3 2871797, sample 15 3 2874119, sample 15 3 2875199, sample 15 3 2876981,
    sample 15 3 2877899, sample 15 3 2880167, sample 15 3 2880707, sample 15 3 2882057,
    sample 15 3 2884919, sample 15 3 2886971, sample 15 3 2887349, sample 15 3 2890319,
    sample 15 3 2891831, sample 15 3 2894747, sample 15 3 2895881, sample 15 3 2896799,
    sample 15 3 2899121, sample 15 3 2899499, sample 15 3 2900039, sample 15 3 2903387,
    sample 15 3 2907977, sample 15 3 2909867, sample 15 3 2910731, sample 15 3 2911757])]

theorem growth12 {m : ℕ} (hl : 6574508033 ≤ m)
    (hu : m < 92675080193) : StrongWide m :=
  strong_rows (L:=rows12) (by decide +kernel) hl hu (by omega)

private def rows16 : List (ℕ × List Witness) := [
  (178764316673,[
    sample 16 3 2727727, sample 16 3 2728321, sample 16 3 2728753, sample 16 3 2729347,
    sample 16 3 2729563, sample 16 3 2733613, sample 16 3 2735017, sample 16 3 2735611,
    sample 16 3 2739337, sample 16 3 2741281, sample 16 3 2743711, sample 16 3 2756671,
    sample 16 3 2758291, sample 16 3 2760721, sample 16 3 2762233, sample 16 3 2766931,
    sample 16 3 2769577, sample 16 3 2773681, sample 16 3 2783887, sample 16 3 2789341,
    sample 16 3 2791123, sample 16 3 2793607, sample 16 3 2793823, sample 16 3 2796361,
    sample 16 3 2796901, sample 16 3 2797387, sample 16 3 2799871, sample 16 3 2800627,
    sample 16 3 2802301, sample 16 3 2802571, sample 16 3 2803327, sample 16 3 2812237,
    sample 16 3 2812291, sample 16 3 2814991, sample 16 3 2817421, sample 16 3 2817583,
    sample 16 3 2817907, sample 16 3 2819473, sample 16 3 2821471, sample 16 3 2828113]),
  (339243040769,[
    sample 17 3 2588219, sample 17 3 2605931, sample 17 3 2613761, sample 17 3 2620403,
    sample 17 3 2623373, sample 17 3 2624561, sample 17 3 2624939, sample 17 3 2626073,
    sample 17 3 2628341, sample 17 3 2630879, sample 17 3 2631581, sample 17 3 2631689,
    sample 17 3 2636279, sample 17 3 2647079, sample 17 3 2647133, sample 17 3 2648213,
    sample 17 3 2652371, sample 17 3 2652479, sample 17 3 2653883, sample 17 3 2655071,
    sample 17 3 2655449, sample 17 3 2661929, sample 17 3 2663711, sample 17 3 2664089,
    sample 17 3 2669111, sample 17 3 2674673, sample 17 3 2676239, sample 17 3 2677319,
    sample 17 3 2677373, sample 17 3 2677643, sample 17 3 2679533, sample 17 3 2683529,
    sample 17 3 2685959, sample 17 3 2690711, sample 17 3 2692763, sample 17 3 2696921,
    sample 17 3 2698649, sample 17 3 2705831, sample 17 3 2716253, sample 17 3 2718143]),
  (650885988353,[
    sample 18 3 2482933, sample 18 3 2494273, sample 18 3 2496757, sample 18 3 2499403,
    sample 18 3 2500753, sample 18 3 2503183, sample 18 3 2508097, sample 18 3 2508313,
    sample 18 3 2512093, sample 18 3 2516413, sample 18 3 2517439, sample 18 3 2518357,
    sample 18 3 2519329, sample 18 3 2519977, sample 18 3 2521003, sample 18 3 2525647,
    sample 18 3 2527537, sample 18 3 2530669, sample 18 3 2531209, sample 18 3 2532883,
    sample 18 3 2539633, sample 18 3 2545573, sample 18 3 2548327, sample 18 3 2549299,
    sample 18 3 2550703, sample 18 3 2551027, sample 18 3 2551999, sample 18 3 2552917,
    sample 18 3 2553457, sample 18 3 2554807, sample 18 3 2559397, sample 18 3 2563933,
    sample 18 3 2566687, sample 18 3 2569549, sample 18 3 2573383, sample 18 3 2573653,
    sample 18 3 2576137, sample 18 3 2579809, sample 18 3 2581213, sample 18 3 2581699]),
  (1274164805633,[
    sample 18 3 4860553, sample 18 3 4864927, sample 18 3 4865683, sample 18 3 4867843,
    sample 18 3 4870597, sample 18 3 4876429, sample 18 3 4879507, sample 18 3 4883719,
    sample 18 3 4892737, sample 18 3 4895329, sample 18 3 4896733, sample 18 3 4902349,
    sample 18 3 4905427, sample 18 3 4906723, sample 18 3 4910449, sample 18 3 4911097,
    sample 18 3 4913473, sample 18 3 4918279, sample 18 3 4918387, sample 18 3 4918873,
    sample 18 3 4922383, sample 18 3 4930699, sample 18 3 4934317, sample 18 3 4935127,
    sample 18 3 4936423, sample 18 3 4936909, sample 18 3 4939933, sample 18 3 4941283,
    sample 18 3 4941337, sample 18 3 4942039, sample 18 3 4942579, sample 18 3 4942633,
    sample 18 3 4942687, sample 18 3 4943767, sample 18 3 4946413, sample 18 3 4946467,
    sample 18 3 4953973, sample 18 3 4955323, sample 18 3 4956943, sample 18 3 4964503])]

theorem growth16 {m : ℕ} (hl : 92675080193 ≤ m)
    (hu : m < 1274164805633) : StrongWide m :=
  strong_rows (L:=rows16) (by decide +kernel) hl hu (by omega)

private def rows20 : List (ℕ × List Witness) := [
  (2492941729793,[
    sample 19 3 4754909, sample 19 3 4755827, sample 19 3 4760579, sample 19 3 4761551,
    sample 19 3 4770677, sample 19 3 4775159, sample 19 3 4778831, sample 19 3 4779209,
    sample 19 3 4781747, sample 19 3 4782341, sample 19 3 4785419, sample 19 3 4794761,
    sample 19 3 4796111, sample 19 3 4796651, sample 19 3 4799999, sample 19 3 4805291,
    sample 19 3 4805939, sample 19 3 4811447, sample 19 3 4812851, sample 19 3 4813607,
    sample 19 3 4814471, sample 19 3 4817387, sample 19 3 4817441, sample 19 3 4818629,
    sample 19 3 4820951, sample 19 3 4827107, sample 19 3 4828079, sample 19 3 4828457,
    sample 19 3 4828997, sample 19 3 4833371, sample 19 3 4834829, sample 19 3 4839581,
    sample 19 3 4840931, sample 19 3 4845899, sample 19 3 4849517, sample 19 3 4851029,
    sample 19 3 4851299, sample 19 3 4852271, sample 19 3 4852919, sample 19 3 4858751]),
  (4877552975873,[
    sample 20 3 4651597, sample 20 3 4658671, sample 20 3 4659481, sample 20 3 4659913,
    sample 20 3 4662667, sample 20 3 4666393, sample 20 3 4667527, sample 20 3 4667581,
    sample 20 3 4667743, sample 20 3 4667851, sample 20 3 4669471, sample 20 3 4684213,
    sample 20 3 4685887, sample 20 3 4687021, sample 20 3 4687993, sample 20 3 4690801,
    sample 20 3 4695121, sample 20 3 4695931, sample 20 3 4696147, sample 20 3 4696957,
    sample 20 3 4698361, sample 20 3 4701547, sample 20 3 4702573, sample 20 3 4702627,
    sample 20 3 4710457, sample 20 3 4711591, sample 20 3 4712941, sample 20 3 4714777,
    sample 20 3 4721527, sample 20 3 4724227, sample 20 3 4726441, sample 20 3 4731733,
    sample 20 3 4732003, sample 20 3 4735513, sample 20 3 4740157, sample 20 3 4741183,
    sample 20 3 4741237, sample 20 3 4745071, sample 20 3 4746151, sample 20 3 4751011]),
  (9555612270593,[
    sample 21 3 4556471, sample 21 3 4558739, sample 21 3 4559063, sample 21 3 4559279,
    sample 21 3 4559441, sample 21 3 4562141, sample 21 3 4564841, sample 21 3 4566623,
    sample 21 3 4567649, sample 21 3 4568891, sample 21 3 4569161, sample 21 3 4569701,
    sample 21 3 4572671, sample 21 3 4581581, sample 21 3 4583471, sample 21 3 4591949,
    sample 21 3 4593299, sample 21 3 4597673, sample 21 3 4598213, sample 21 3 4600103,
    sample 21 3 4601453, sample 21 3 4605179, sample 21 3 4609013, sample 21 3 4610093,
    sample 21 3 4612199, sample 21 3 4613981, sample 21 3 4618409, sample 21 3 4620191,
    sample 21 3 4626833, sample 21 3 4628669, sample 21 3 4630019, sample 21 3 4631639,
    sample 21 3 4632233, sample 21 3 4633583, sample 21 3 4634501, sample 21 3 4636661,
    sample 21 3 4639631, sample 21 3 4641089, sample 21 3 4642493, sample 21 3 4647353]),
  (18513443946497,[
    sample 22 3 4413949, sample 22 3 4414219, sample 22 3 4415893, sample 22 3 4425019,
    sample 22 3 4429069, sample 22 3 4429987, sample 22 3 4436413, sample 22 3 4441219,
    sample 22 3 4443433, sample 22 3 4443973, sample 22 3 4449589, sample 22 3 4450129,
    sample 22 3 4451533, sample 22 3 4455043, sample 22 3 4457473, sample 22 3 4459363,
    sample 22 3 4460173, sample 22 3 4461577, sample 22 3 4464007, sample 22 3 4480153,
    sample 22 3 4484743, sample 22 3 4485823, sample 22 3 4488037, sample 22 3 4490953,
    sample 22 3 4497109, sample 22 3 4503049, sample 22 3 4513039, sample 22 3 4522327,
    sample 22 3 4523569, sample 22 3 4525999, sample 22 3 4529779, sample 22 3 4530157,
    sample 22 3 4537987, sample 22 3 4539823, sample 22 3 4542253, sample 22 3 4542739,
    sample 22 3 4547437, sample 22 3 4550677, sample 22 3 4553917, sample 22 3 4554673])]

theorem growth20 {m : ℕ} (hl : 1274164805633 ≤ m)
    (hu : m < 18513443946497) : StrongWide m :=
  strong_rows (L:=rows20) (by decide +kernel) hl hu (by omega)

private def rows24 : List (ℕ × List Witness) := [
  (36052903395329,[
    sample 23 3 4297841, sample 23 3 4303511, sample 23 3 4307507, sample 23 3 4307669,
    sample 23 3 4310099, sample 23 3 4314689, sample 23 3 4316201, sample 23 3 4317821,
    sample 23 3 4318577, sample 23 3 4322951, sample 23 3 4326137, sample 23 3 4330511,
    sample 23 3 4332617, sample 23 3 4333697, sample 23 3 4352921, sample 23 3 4357349,
    sample 23 3 4359239, sample 23 3 4363829, sample 23 3 4364909, sample 23 3 4365287,
    sample 23 3 4366961, sample 23 3 4368311, sample 23 3 4372091, sample 23 3 4373009,
    sample 23 3 4374521, sample 23 3 4377167, sample 23 3 4378139, sample 23 3 4382297,
    sample 23 3 4384727, sample 23 3 4393799, sample 23 3 4394879, sample 23 3 4398011,
    sample 23 3 4399847, sample 23 3 4402817, sample 23 3 4404977, sample 23 3 4405571,
    sample 23 3 4408109, sample 23 3 4409891, sample 23 3 4413077, sample 23 3 4413131]),
  (69617946984449,[
    sample 24 3 4149553, sample 24 3 4153333, sample 24 3 4157437, sample 24 3 4161271,
    sample 24 3 4164241, sample 24 3 4168561, sample 24 3 4170721, sample 24 3 4173151,
    sample 24 3 4178443, sample 24 3 4182547, sample 24 3 4184707, sample 24 3 4186381,
    sample 24 3 4204363, sample 24 3 4220077, sample 24 3 4221913, sample 24 3 4227043,
    sample 24 3 4229473, sample 24 3 4232443, sample 24 3 4237033, sample 24 3 4238761,
    sample 24 3 4240597, sample 24 3 4240813, sample 24 3 4246051, sample 24 3 4248157,
    sample 24 3 4248967, sample 24 3 4249723, sample 24 3 4255501, sample 24 3 4260901,
    sample 24 3 4264951, sample 24 3 4275643, sample 24 3 4281691, sample 24 3 4283203,
    sample 24 3 4283581, sample 24 3 4284607, sample 24 3 4286011, sample 24 3 4287847,
    sample 24 3 4290547, sample 24 3 4291141, sample 24 3 4296757, sample 24 3 4296973]),
  (135919977889793,[
    sample 25 3 4050731, sample 25 3 4052999, sample 25 3 4056509, sample 25 3 4057103,
    sample 25 3 4058399, sample 25 3 4060613, sample 25 3 4066661, sample 25 3 4067579,
    sample 25 3 4068443, sample 25 3 4070711, sample 25 3 4070819, sample 25 3 4071953,
    sample 25 3 4072709, sample 25 3 4073033, sample 25 3 4073249, sample 25 3 4084049,
    sample 25 3 4087883, sample 25 3 4091663, sample 25 3 4091933, sample 25 3 4093391,
    sample 25 3 4095713, sample 25 3 4100573, sample 25 3 4101869, sample 25 3 4106243,
    sample 25 3 4108889, sample 25 3 4110401, sample 25 3 4118123, sample 25 3 4125629,
    sample 25 3 4125899, sample 25 3 4127573, sample 25 3 4127843, sample 25 3 4128599,
    sample 25 3 4134701, sample 25 3 4138373, sample 25 3 4143071, sample 25 3 4143341,
    sample 25 3 4143449, sample 25 3 4144043, sample 25 3 4147499, sample 25 3 4147553]),
  (261368691294209,[
    sample 26 3 3894697, sample 26 3 3904903, sample 26 3 3905173, sample 26 3 3907927,
    sample 26 3 3910573, sample 26 3 3912679, sample 26 3 3915433, sample 26 3 3916027,
    sample 26 3 3917323, sample 26 3 3919807, sample 26 3 3921859, sample 26 3 3932713,
    sample 26 3 3938383, sample 26 3 3938437, sample 26 3 3941137, sample 26 3 3945349,
    sample 26 3 3945727, sample 26 3 3946483, sample 26 3 3947023, sample 26 3 3947833,
    sample 26 3 3949453, sample 26 3 3954637, sample 26 3 3955069, sample 26 3 3956203,
    sample 26 3 3962359, sample 26 3 3966517, sample 26 3 3970459, sample 26 3 3980017,
    sample 26 3 3990979, sample 26 3 4006423, sample 26 3 4006963, sample 26 3 4015117,
    sample 26 3 4017007, sample 26 3 4018627, sample 26 3 4018897, sample 26 3 4027213,
    sample 26 3 4028077, sample 26 3 4035637, sample 26 3 4035907, sample 26 3 4050703])]

theorem growth24 {m : ℕ} (hl : 18513443946497 ≤ m)
    (hu : m < 261368691294209) : StrongWide m :=
  strong_rows (L:=rows24) (by decide +kernel) hl hu (by omega)

private def rows28 : List (ℕ × List Witness) := [
  (505406115807233,[
    sample 27 3 3765569, sample 27 3 3770537, sample 27 3 3773129, sample 27 3 3775019,
    sample 27 3 3780149, sample 27 3 3786899, sample 27 3 3790571, sample 27 3 3797699,
    sample 27 3 3798131, sample 27 3 3800669, sample 27 3 3807527, sample 27 3 3808229,
    sample 27 3 3810497, sample 27 3 3816437, sample 27 3 3818651, sample 27 3 3819461,
    sample 27 3 3821351, sample 27 3 3824861, sample 27 3 3828371, sample 27 3 3829289,
    sample 27 3 3833069, sample 27 3 3835877, sample 27 3 3842627, sample 27 3 3845381,
    sample 27 3 3845489, sample 27 3 3853211, sample 27 3 3855479, sample 27 3 3856451,
    sample 27 3 3861041, sample 27 3 3861581, sample 27 3 3863417, sample 27 3 3871841,
    sample 27 3 3873677, sample 27 3 3876539, sample 27 3 3877079, sample 27 3 3879347,
    sample 27 3 3879509, sample 27 3 3881291, sample 27 3 3893657, sample 27 3 3893927]),
  (972955316125697,[
    sample 28 3 3624541, sample 28 3 3625351, sample 28 3 3626053, sample 28 3 3626431,
    sample 28 3 3628321, sample 28 3 3628483, sample 28 3 3642577, sample 28 3 3643063,
    sample 28 3 3661963, sample 28 3 3663043, sample 28 3 3670603, sample 28 3 3678217,
    sample 28 3 3687451, sample 28 3 3688801, sample 28 3 3690961, sample 28 3 3691447,
    sample 28 3 3693661, sample 28 3 3702463, sample 28 3 3702571, sample 28 3 3704461,
    sample 28 3 3708997, sample 28 3 3710617, sample 28 3 3713317, sample 28 3 3714181,
    sample 28 3 3714397, sample 28 3 3717313, sample 28 3 3722443, sample 28 3 3723847,
    sample 28 3 3725521, sample 28 3 3726277, sample 28 3 3729031, sample 28 3 3736807,
    sample 28 3 3737347, sample 28 3 3737941, sample 28 3 3738103, sample 28 3 3738211,
    sample 28 3 3745393, sample 28 3 3747391, sample 28 3 3749281, sample 28 3 3750037]),
  (1875177889595393,[
    sample 29 3 3492791, sample 29 3 3497381, sample 29 3 3499163, sample 29 3 3502619,
    sample 29 3 3504131, sample 29 3 3510503, sample 29 3 3511043, sample 29 3 3515903,
    sample 29 3 3516011, sample 29 3 3519953, sample 29 3 3522653, sample 29 3 3532103,
    sample 29 3 3533021, sample 29 3 3533723, sample 29 3 3533939, sample 29 3 3535289,
    sample 29 3 3536693, sample 29 3 3539663, sample 29 3 3546143, sample 29 3 3549113,
    sample 29 3 3550733, sample 29 3 3555701, sample 29 3 3557483, sample 29 3 3561749,
    sample 29 3 3570011, sample 29 3 3571091, sample 29 3 3574169, sample 29 3 3575573,
    sample 29 3 3578651, sample 29 3 3587453, sample 29 3 3594959, sample 29 3 3603869,
    sample 29 3 3605111, sample 29 3 3605489, sample 29 3 3614669, sample 29 3 3615641,
    sample 29 3 3616829, sample 29 3 3617153, sample 29 3 3618233, sample 29 3 3620933]),
  (3656111311814657,[
    sample 30 3 3405019, sample 30 3 3406747, sample 30 3 3407773, sample 30 3 3411229,
    sample 30 3 3412957, sample 30 3 3413119, sample 30 3 3416359, sample 30 3 3419167,
    sample 30 3 3419707, sample 30 3 3423379, sample 30 3 3424243, sample 30 3 3428833,
    sample 30 3 3431479, sample 30 3 3433153, sample 30 3 3433477, sample 30 3 3435583,
    sample 30 3 3436717, sample 30 3 3436987, sample 30 3 3441469, sample 30 3 3445789,
    sample 30 3 3446383, sample 30 3 3446437, sample 30 3 3447139, sample 30 3 3448273,
    sample 30 3 3448867, sample 30 3 3449947, sample 30 3 3453133, sample 30 3 3458317,
    sample 30 3 3460207, sample 30 3 3467929, sample 30 3 3469387, sample 30 3 3471493,
    sample 30 3 3476299, sample 30 3 3480727, sample 30 3 3486829, sample 30 3 3487207,
    sample 30 3 3487639, sample 30 3 3491149, sample 30 3 3491743, sample 30 3 3492337])]

theorem growth28 {m : ℕ} (hl : 261368691294209 ≤ m)
    (hu : m < 3656111311814657) : StrongWide m :=
  strong_rows (L:=rows28) (by decide +kernel) hl hu (by omega)

private def rows32 : List (ℕ × List Witness) := [
  (7000081580425217,[
    sample 31 3 3259667, sample 31 3 3265337, sample 31 3 3267497, sample 31 3 3274247,
    sample 31 3 3279431, sample 31 3 3288179, sample 31 3 3291311, sample 31 3 3295199,
    sample 31 3 3295361, sample 31 3 3297251, sample 31 3 3309347, sample 31 3 3311669,
    sample 31 3 3316259, sample 31 3 3316961, sample 31 3 3319391, sample 31 3 3330731,
    sample 31 3 3331217, sample 31 3 3342071, sample 31 3 3343421, sample 31 3 3344717,
    sample 31 3 3344987, sample 31 3 3347471, sample 31 3 3349469, sample 31 3 3351521,
    sample 31 3 3357407, sample 31 3 3357677, sample 31 3 3359729, sample 31 3 3360809,
    sample 31 3 3361889, sample 31 3 3362591, sample 31 3 3370637, sample 31 3 3371339,
    sample 31 3 3372581, sample 31 3 3374471, sample 31 3 3384569, sample 31 3 3386297,
    sample 31 3 3390239, sample 31 3 3395207, sample 31 3 3395531, sample 31 3 3404657]),
  (13348943039561729,[
    sample 32 3 3108043, sample 32 3 3119167, sample 32 3 3121273, sample 32 3 3122461,
    sample 32 3 3125593, sample 32 3 3127753, sample 32 3 3129913, sample 32 3 3135043,
    sample 32 3 3137257, sample 32 3 3139417, sample 32 3 3152593, sample 32 3 3160747,
    sample 32 3 3161017, sample 32 3 3167497, sample 32 3 3169063, sample 32 3 3170953,
    sample 32 3 3171601, sample 32 3 3172303, sample 32 3 3174247, sample 32 3 3180997,
    sample 32 3 3182833, sample 32 3 3184561, sample 32 3 3185317, sample 32 3 3187531,
    sample 32 3 3191743, sample 32 3 3193633, sample 32 3 3203677, sample 32 3 3206701,
    sample 32 3 3209131, sample 32 3 3212857, sample 32 3 3216853, sample 32 3 3218041,
    sample 32 3 3228733, sample 32 3 3231001, sample 32 3 3233863, sample 32 3 3240451,
    sample 32 3 3243043, sample 32 3 3247147, sample 32 3 3254761, sample 32 3 3258487]),
  (25617598724964353,[
    sample 33 3 2982281, sample 33 3 2987519, sample 33 3 2989031, sample 33 3 2991353,
    sample 33 3 2994701, sample 33 3 3001883, sample 33 3 3006851, sample 33 3 3008633,
    sample 33 3 3008741, sample 33 3 3008849, sample 33 3 3010199, sample 33 3 3011009,
    sample 33 3 3011279, sample 33 3 3015059, sample 33 3 3015113, sample 33 3 3024941,
    sample 33 3 3026669, sample 33 3 3032933, sample 33 3 3033689, sample 33 3 3037631,
    sample 33 3 3044651, sample 33 3 3047189, sample 33 3 3056531, sample 33 3 3059393,
    sample 33 3 3060419, sample 33 3 3064631, sample 33 3 3065333, sample 33 3 3067439,
    sample 33 3 3082073, sample 33 3 3082451, sample 33 3 3087743, sample 33 3 3092171,
    sample 33 3 3092981, sample 33 3 3094439, sample 33 3 3101459, sample 33 3 3101999,
    sample 33 3 3102431, sample 33 3 3102809, sample 33 3 3103943, sample 33 3 3105131]),
  (48768443113013249,[
    sample 34 3 2838697, sample 34 3 2841019, sample 34 3 2849173, sample 34 3 2853979,
    sample 34 3 2855383, sample 34 3 2855707, sample 34 3 2860999, sample 34 3 2864023,
    sample 34 3 2865589, sample 34 3 2868343, sample 34 3 2874877, sample 34 3 2875903,
    sample 34 3 2876983, sample 34 3 2880763, sample 34 3 2885677, sample 34 3 2888647,
    sample 34 3 2890753, sample 34 3 2891023, sample 34 3 2891293, sample 34 3 2893993,
    sample 34 3 2903389, sample 34 3 2908519, sample 34 3 2912839, sample 34 3 2914189,
    sample 34 3 2918239, sample 34 3 2919967, sample 34 3 2920399, sample 34 3 2927797,
    sample 34 3 2937733, sample 34 3 2938489, sample 34 3 2939137, sample 34 3 2947939,
    sample 34 3 2951827, sample 34 3 2955283, sample 34 3 2958577, sample 34 3 2960413,
    sample 34 3 2961979, sample 34 3 2966893, sample 34 3 2976829, sample 34 3 2977963])]

theorem growth32 {m : ℕ} (hl : 3656111311814657 ≤ m)
    (hu : m < 48768443113013249) : StrongWide m :=
  strong_rows (L:=rows32) (by decide +kernel) hl hu (by omega)

private def rows36 : List (ℕ × List Witness) := [
  (92626536015855617,[
    sample 35 3 2695787, sample 35 3 2703347, sample 35 3 2710151, sample 35 3 2715551,
    sample 35 3 2717711, sample 35 3 2719709, sample 35 3 2720789, sample 35 3 2721869,
    sample 35 3 2725001, sample 35 3 2729591, sample 35 3 2731427, sample 35 3 2733371,
    sample 35 3 2733749, sample 35 3 2734181, sample 35 3 2741579, sample 35 3 2746169,
    sample 35 3 2752271, sample 35 3 2761181, sample 35 3 2769551, sample 35 3 2773061,
    sample 35 3 2774411, sample 35 3 2775761, sample 35 3 2777111, sample 35 3 2777219,
    sample 35 3 2777597, sample 35 3 2777651, sample 35 3 2787749, sample 35 3 2793041,
    sample 35 3 2794607, sample 35 3 2795201, sample 35 3 2802599, sample 35 3 2803679,
    sample 35 3 2808809, sample 35 3 2809241, sample 35 3 2810861, sample 35 3 2811509,
    sample 35 3 2816531, sample 35 3 2828141, sample 35 3 2834567, sample 35 3 2836079]),
  (174782010483539969,[
    sample 36 3 2543413, sample 36 3 2549893, sample 36 3 2554753, sample 36 3 2556913,
    sample 36 3 2557507, sample 36 3 2562421, sample 36 3 2565391, sample 36 3 2566687,
    sample 36 3 2574031, sample 36 3 2582077, sample 36 3 2582401, sample 36 3 2585641,
    sample 36 3 2587693, sample 36 3 2588071, sample 36 3 2594821, sample 36 3 2595037,
    sample 36 3 2595793, sample 36 3 2596603, sample 36 3 2601301, sample 36 3 2606053,
    sample 36 3 2606377, sample 36 3 2609401, sample 36 3 2613613, sample 36 3 2615827,
    sample 36 3 2617987, sample 36 3 2625061, sample 36 3 2635483, sample 36 3 2638561,
    sample 36 3 2649307, sample 36 3 2650603, sample 36 3 2654221, sample 36 3 2659081,
    sample 36 3 2661781, sample 36 3 2663347, sample 36 3 2670637, sample 36 3 2673283,
    sample 36 3 2674093, sample 36 3 2678251, sample 36 3 2682247, sample 36 3 2693371]),
  (318605346941698049,[
    sample 37 3 2318159, sample 37 3 2335601, sample 37 3 2337761, sample 37 3 2342513,
    sample 37 3 2344889, sample 37 3 2349803, sample 37 3 2354123, sample 37 3 2354609,
    sample 37 3 2355581, sample 37 3 2359739, sample 37 3 2369459, sample 37 3 2375993,
    sample 37 3 2380421, sample 37 3 2382203, sample 37 3 2382851, sample 37 3 2390411,
    sample 37 3 2396189, sample 37 3 2405261, sample 37 3 2405369, sample 37 3 2423891,
    sample 37 3 2426969, sample 37 3 2446841, sample 37 3 2451539, sample 37 3 2461313,
    sample 37 3 2461853, sample 37 3 2462069, sample 37 3 2472329, sample 37 3 2475029,
    sample 37 3 2480483, sample 37 3 2493983, sample 37 3 2496521, sample 37 3 2504189,
    sample 37 3 2518823, sample 37 3 2523791, sample 37 3 2524979, sample 37 3 2528489,
    sample 37 3 2528651, sample 37 3 2536643, sample 37 3 2539073, sample 37 3 2539289]),
  (607391251343343617,[
    sample 37 3 4419353, sample 37 3 4425779, sample 37 3 4433771, sample 37 3 4437011,
    sample 37 3 4443599, sample 37 3 4449323, sample 37 3 4453751, sample 37 3 4455371,
    sample 37 3 4457639, sample 37 3 4464983, sample 37 3 4467791, sample 37 3 4469681,
    sample 37 3 4476863, sample 37 3 4480211, sample 37 3 4480319, sample 37 3 4487393,
    sample 37 3 4495763, sample 37 3 4503431, sample 37 3 4516283, sample 37 3 4524059,
    sample 37 3 4526003, sample 37 3 4527623, sample 37 3 4529783, sample 37 3 4542203,
    sample 37 3 4553543, sample 37 3 4554353, sample 37 3 4556351, sample 37 3 4557053,
    sample 37 3 4558349, sample 37 3 4558943, sample 37 3 4567583, sample 37 3 4578869,
    sample 37 3 4580651, sample 37 3 4583783, sample 37 3 4586051, sample 37 3 4622879,
    sample 37 3 4625849, sample 37 3 4625903, sample 37 3 4627631, sample 37 3 4631141])]

theorem growth36 {m : ℕ} (hl : 48768443113013249 ≤ m)
    (hu : m < 607391251343343617) : StrongWide m :=
  strong_rows (L:=rows36) (by decide +kernel) hl hu (by omega)

theorem segmentA {m : ℕ} (hl : 2500000 ≤ m)
    (hu : m < 607391251343343617) : StrongWide m := by
  by_cases h : m < 30858449
  · exact growth0 (by omega) h
  by_cases h : m < 455352449
  · exact growth4 (by omega) h
  by_cases h : m < 6574508033
  · exact growth8 (by omega) h
  by_cases h : m < 92675080193
  · exact growth12 (by omega) h
  by_cases h : m < 1274164805633
  · exact growth16 (by omega) h
  by_cases h : m < 18513443946497
  · exact growth20 (by omega) h
  by_cases h : m < 261368691294209
  · exact growth24 (by omega) h
  by_cases h : m < 3656111311814657
  · exact growth28 (by omega) h
  by_cases h : m < 48768443113013249
  · exact growth32 (by omega) h
  exact growth36 (by omega) hu

end A211384Edge
#print axioms A211384Edge.segmentA
