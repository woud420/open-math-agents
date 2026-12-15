import A211384EdgeEightyThree

/-!
# Forty primes congruent to 257 modulo 432 in each interval
-/
namespace A211384Edge
open A211384Global.Lucas
set_option maxRecDepth 48000
set_option maxHeartbeats 40000000

private def rows40 : List (ℕ × List Witness) := [
  (1171080763773288449,[
    sample 38 3 4260367, sample 38 3 4268197, sample 38 3 4278133, sample 38 3 4284559,
    sample 38 3 4286719, sample 38 3 4287313, sample 38 3 4289959, sample 38 3 4296979,
    sample 38 3 4308103, sample 38 3 4310263, sample 38 3 4311667, sample 38 3 4320469,
    sample 38 3 4322359, sample 38 3 4330567, sample 38 3 4330783, sample 38 3 4332187,
    sample 38 3 4332997, sample 38 3 4340503, sample 38 3 4341637, sample 38 3 4344607,
    sample 38 3 4345093, sample 38 3 4348819, sample 38 3 4354813, sample 38 3 4355623,
    sample 38 3 4357513, sample 38 3 4359133, sample 38 3 4363129, sample 38 3 4366639,
    sample 38 3 4368583, sample 38 3 4373389, sample 38 3 4376413, sample 38 3 4380463,
    sample 38 3 4387483, sample 38 3 4390453, sample 38 3 4391587, sample 38 3 4405789,
    sample 38 3 4406329, sample 38 3 4414537, sample 38 3 4416913, sample 38 3 4417669]),
  (2254983449603473409,[
    sample 39 3 4101791, sample 39 3 4102331, sample 39 3 4109891, sample 39 3 4112321,
    sample 39 3 4125551, sample 39 3 4129007, sample 39 3 4130897, sample 39 3 4132031,
    sample 39 3 4134677, sample 39 3 4135541, sample 39 3 4136351, sample 39 3 4146881,
    sample 39 3 4155791, sample 39 3 4156709, sample 39 3 4159247, sample 39 3 4168319,
    sample 39 3 4181279, sample 39 3 4181657, sample 39 3 4184087, sample 39 3 4190027,
    sample 39 3 4191701, sample 39 3 4194131, sample 39 3 4201367, sample 39 3 4202069,
    sample 39 3 4207901, sample 39 3 4208387, sample 39 3 4208549, sample 39 3 4222859,
    sample 39 3 4227827, sample 39 3 4230311, sample 39 3 4231769, sample 39 3 4236359,
    sample 39 3 4242677, sample 39 3 4246727, sample 39 3 4247429, sample 39 3 4248347,
    sample 39 3 4248401, sample 39 3 4252019, sample 39 3 4255637, sample 39 3 4259147]),
  (4274414125141983233,[
    sample 40 3 3887557, sample 40 3 3888151, sample 40 3 3895387, sample 40 3 3900733,
    sample 40 3 3910993, sample 40 3 3917041, sample 40 3 3918553, sample 40 3 3925087,
    sample 40 3 3929461, sample 40 3 3933781, sample 40 3 3960403, sample 40 3 3965911,
    sample 40 3 3975577, sample 40 3 3980761, sample 40 3 3985027, sample 40 3 3986161,
    sample 40 3 3988213, sample 40 3 3993343, sample 40 3 3993397, sample 40 3 4003981,
    sample 40 3 4004683, sample 40 3 4010893, sample 40 3 4017697, sample 40 3 4028281,
    sample 40 3 4029631, sample 40 3 4037083, sample 40 3 4038487, sample 40 3 4038703,
    sample 40 3 4043293, sample 40 3 4044643, sample 40 3 4045831, sample 40 3 4046587,
    sample 40 3 4048531, sample 40 3 4054147, sample 40 3 4054957, sample 40 3 4062841,
    sample 40 3 4069861, sample 40 3 4083253, sample 40 3 4083631, sample 40 3 4085953]),
  (8051022161785126913,[
    sample 41 3 3661181, sample 41 3 3683159, sample 41 3 3692123, sample 41 3 3693203,
    sample 41 3 3701249, sample 41 3 3713453, sample 41 3 3726089, sample 41 3 3731003,
    sample 41 3 3735323, sample 41 3 3749363, sample 41 3 3749633, sample 41 3 3752009,
    sample 41 3 3760541, sample 41 3 3775391, sample 41 3 3776039, sample 41 3 3785273,
    sample 41 3 3785651, sample 41 3 3786569, sample 41 3 3787919, sample 41 3 3792671,
    sample 41 3 3795263, sample 41 3 3795749, sample 41 3 3807359, sample 41 3 3811193,
    sample 41 3 3812381, sample 41 3 3820319, sample 41 3 3820589, sample 41 3 3821723,
    sample 41 3 3827231, sample 41 3 3829283, sample 41 3 3833873, sample 41 3 3836681,
    sample 41 3 3850829, sample 41 3 3855419, sample 41 3 3858011, sample 41 3 3859253,
    sample 41 3 3867623, sample 41 3 3868811, sample 41 3 3880421, sample 41 3 3884093])]

theorem growth40 {m : ℕ} (hl : 607391251343343617 ≤ m)
    (hu : m < 8051022161785126913) : StrongWide m :=
  strong_rows (L:=rows40) (by decide +kernel) hl hu (by omega)

private def rows44 : List (ℕ × List Witness) := [
  (15316632381524279297,[
    sample 42 3 3482599, sample 42 3 3488809, sample 42 3 3490159, sample 42 3 3490483,
    sample 42 3 3491077, sample 42 3 3493183, sample 42 3 3496477, sample 42 3 3501283,
    sample 42 3 3504793, sample 42 3 3505819, sample 42 3 3519589, sample 42 3 3528607,
    sample 42 3 3536437, sample 42 3 3539623, sample 42 3 3540703, sample 42 3 3542593,
    sample 42 3 3542809, sample 42 3 3544159, sample 42 3 3547399, sample 42 3 3563653,
    sample 42 3 3564787, sample 42 3 3566029, sample 42 3 3569539, sample 42 3 3581419,
    sample 42 3 3587197, sample 42 3 3592327, sample 42 3 3597133, sample 42 3 3602749,
    sample 42 3 3604963, sample 42 3 3608257, sample 42 3 3608797, sample 42 3 3622459,
    sample 42 3 3625213, sample 42 3 3625429, sample 42 3 3631423, sample 42 3 3648487,
    sample 42 3 3650593, sample 42 3 3652969, sample 42 3 3653077, sample 42 3 3658639]),
  (28828288882705432577,[
    sample 43 3 3277397, sample 43 3 3289439, sample 43 3 3290789, sample 43 3 3291707,
    sample 43 3 3296837, sample 43 3 3302291, sample 43 3 3307529, sample 43 3 3308447,
    sample 43 3 3311579, sample 43 3 3314819, sample 43 3 3316601, sample 43 3 3344951,
    sample 43 3 3346139, sample 43 3 3347867, sample 43 3 3350297, sample 43 3 3350621,
    sample 43 3 3350999, sample 43 3 3351107, sample 43 3 3373787, sample 43 3 3382157,
    sample 43 3 3404567, sample 43 3 3413099, sample 43 3 3428489, sample 43 3 3428597,
    sample 43 3 3431891, sample 43 3 3436049, sample 43 3 3436157, sample 43 3 3437561,
    sample 43 3 3443339, sample 43 3 3446039, sample 43 3 3449441, sample 43 3 3451439,
    sample 43 3 3452087, sample 43 3 3457109, sample 43 3 3459107, sample 43 3 3466019,
    sample 43 3 3471959, sample 43 3 3477737, sample 43 3 3480761, sample 43 3 3481139]),
  (54723502954969563137,[
    sample 44 3 3110671, sample 44 3 3111481, sample 44 3 3112237, sample 44 3 3116233,
    sample 44 3 3116341, sample 44 3 3126061, sample 44 3 3129031, sample 44 3 3129193,
    sample 44 3 3131353, sample 44 3 3133783, sample 44 3 3141883, sample 44 3 3149821,
    sample 44 3 3152251, sample 44 3 3156031, sample 44 3 3164401, sample 44 3 3171853,
    sample 44 3 3173311, sample 44 3 3181033, sample 44 3 3187027, sample 44 3 3193831,
    sample 44 3 3194047, sample 44 3 3194533, sample 44 3 3200581, sample 44 3 3205603,
    sample 44 3 3205981, sample 44 3 3210301, sample 44 3 3212353, sample 44 3 3221641,
    sample 44 3 3223261, sample 44 3 3225097, sample 44 3 3232387, sample 44 3 3233521,
    sample 44 3 3236437, sample 44 3 3236923, sample 44 3 3239947, sample 44 3 3249613,
    sample 44 3 3250207, sample 44 3 3267217, sample 44 3 3269701, sample 44 3 3270457]),
  (100902410779422097409,[
    sample 45 3 2867819, sample 45 3 2871761, sample 45 3 2875541, sample 45 3 2876513,
    sample 45 3 2886773, sample 45 3 2891201, sample 45 3 2894279, sample 45 3 2896601,
    sample 45 3 2898383, sample 45 3 2903513, sample 45 3 2909993, sample 45 3 2910911,
    sample 45 3 2913179, sample 45 3 2918471, sample 45 3 2929973, sample 45 3 2934563,
    sample 45 3 2957243, sample 45 3 2957621, sample 45 3 2960861, sample 45 3 2965289,
    sample 45 3 2981543, sample 45 3 2985701, sample 45 3 2989319, sample 45 3 2990831,
    sample 45 3 2995799, sample 45 3 3012809, sample 45 3 3024311, sample 45 3 3027659,
    sample 45 3 3035273, sample 45 3 3036731, sample 45 3 3059843, sample 45 3 3068699,
    sample 45 3 3072101, sample 45 3 3072911, sample 45 3 3076259, sample 45 3 3076529,
    sample 45 3 3079283, sample 45 3 3085493, sample 45 3 3088139, sample 45 3 3106769])]

theorem growth44 {m : ℕ} (hl : 8051022161785126913 ≤ m)
    (hu : m < 100902410779422097409) : StrongWide m :=
  strong_rows (L:=rows44) (by decide +kernel) hl hu (by omega)

private def rows48 : List (ℕ × List Witness) := [
  (188761130400584040449,[
    sample 46 3 2682457, sample 46 3 2686669, sample 46 3 2688559, sample 46 3 2690179,
    sample 46 3 2693149, sample 46 3 2694607, sample 46 3 2698819, sample 46 3 2712427,
    sample 46 3 2722147, sample 46 3 2739643, sample 46 3 2742937, sample 46 3 2744449,
    sample 46 3 2746339, sample 46 3 2752117, sample 46 3 2753143, sample 46 3 2754547,
    sample 46 3 2755303, sample 46 3 2756977, sample 46 3 2759677, sample 46 3 2761999,
    sample 46 3 2766859, sample 46 3 2767993, sample 46 3 2771719, sample 46 3 2785813,
    sample 46 3 2788783, sample 46 3 2800663, sample 46 3 2801257, sample 46 3 2808007,
    sample 46 3 2816377, sample 46 3 2818159, sample 46 3 2820319, sample 46 3 2820913,
    sample 46 3 2828257, sample 46 3 2830039, sample 46 3 2834467, sample 46 3 2835169,
    sample 46 3 2843377, sample 46 3 2848507, sample 46 3 2854717, sample 46 3 2865949]),
  (355909767664393781249,[
    sample 47 3 2528891, sample 47 3 2530727, sample 47 3 2536019, sample 47 3 2542607,
    sample 47 3 2543309, sample 47 3 2548547, sample 47 3 2552111, sample 47 3 2555027,
    sample 47 3 2564369, sample 47 3 2565989, sample 47 3 2567987, sample 47 3 2572091,
    sample 47 3 2575061, sample 47 3 2579651, sample 47 3 2582999, sample 47 3 2584511,
    sample 47 3 2590829, sample 47 3 2591261, sample 47 3 2599739, sample 47 3 2603789,
    sample 47 3 2605787, sample 47 3 2609081, sample 47 3 2617721, sample 47 3 2632031,
    sample 47 3 2635109, sample 47 3 2646071, sample 47 3 2647259, sample 47 3 2654711,
    sample 47 3 2658977, sample 47 3 2659841, sample 47 3 2660219, sample 47 3 2660597,
    sample 47 3 2662757, sample 47 3 2663027, sample 47 3 2666537, sample 47 3 2666861,
    sample 47 3 2671181, sample 47 3 2673449, sample 47 3 2677607, sample 47 3 2680631]),
  (679605287194206404609,[
    sample 48 3 2414443, sample 49 3 1211933, sample 48 3 2427727, sample 48 3 2431453,
    sample 49 3 1218953, sample 48 3 2440363, sample 49 3 1221653, sample 48 3 2444737,
    sample 48 3 2445277, sample 49 3 1223489, sample 49 3 1225109, sample 48 3 2450947,
    sample 48 3 2452783, sample 49 3 1228943, sample 48 3 2461153, sample 48 3 2464393,
    sample 49 3 1234613, sample 49 3 1235099, sample 48 3 2476867, sample 49 3 1240769,
    sample 49 3 1240931, sample 48 3 2483671, sample 48 3 2485507, sample 48 3 2487073,
    sample 48 3 2488963, sample 48 3 2489287, sample 49 3 1244819, sample 49 3 1245791,
    sample 49 3 1246061, sample 48 3 2495767, sample 49 3 1254593, sample 48 3 2509537,
    sample 48 3 2510293, sample 48 3 2510401, sample 49 3 1256753, sample 49 3 1257131,
    sample 49 3 1259939, sample 48 3 2522011, sample 48 3 2522227, sample 48 3 2528221]),
  (1283107340510222614529,[
    sample 48 3 4558513, sample 48 3 4559053, sample 48 3 4585297, sample 48 3 4585351,
    sample 48 3 4586377, sample 48 3 4597933, sample 48 3 4599337, sample 48 3 4609327,
    sample 48 3 4618183, sample 48 3 4618507, sample 48 3 4622017, sample 48 3 4626121,
    sample 48 3 4630657, sample 48 3 4631413, sample 48 3 4639891, sample 48 3 4646911,
    sample 48 3 4650907, sample 48 3 4652581, sample 48 3 4668511, sample 48 3 4675963,
    sample 48 3 4680607, sample 48 3 4683577, sample 48 3 4684117, sample 48 3 4684873,
    sample 48 3 4691191, sample 48 3 4693027, sample 48 3 4701937, sample 48 3 4716031,
    sample 48 3 4751293, sample 48 3 4755397, sample 48 3 4759933, sample 48 3 4769977,
    sample 48 3 4790011, sample 48 3 4792387, sample 48 3 4801351, sample 48 3 4803781,
    sample 48 3 4806211, sample 48 3 4806751, sample 48 3 4812151, sample 48 3 4817767])]

theorem growth48 {m : ℕ} (hl : 100902410779422097409 ≤ m)
    (hu : m < 1283107340510222614529) : StrongWide m :=
  strong_rows (L:=rows48) (by decide +kernel) hl hu (by omega)

private def rows52 : List (ℕ × List Witness) := [
  (2418422303848841347073,[
    sample 49 3 4295981, sample 49 3 4306889, sample 49 3 4311533, sample 49 3 4315151,
    sample 49 3 4318823, sample 49 3 4326383, sample 49 3 4341881, sample 49 3 4347659,
    sample 49 3 4352573, sample 49 3 4354463, sample 49 3 4360781, sample 49 3 4361429,
    sample 49 3 4361699, sample 49 3 4370123, sample 49 3 4380059, sample 49 3 4380221,
    sample 49 3 4384379, sample 49 3 4392263, sample 49 3 4392533, sample 49 3 4399553,
    sample 49 3 4413971, sample 49 3 4428713, sample 49 3 4434383, sample 49 3 4438541,
    sample 49 3 4442429, sample 49 3 4445723, sample 49 3 4445939, sample 49 3 4453121,
    sample 49 3 4464731, sample 49 3 4479743, sample 49 3 4479851, sample 49 3 4482389,
    sample 49 3 4489409, sample 49 3 4492919, sample 49 3 4496861, sample 49 3 4498211,
    sample 49 3 4506149, sample 49 3 4516139, sample 49 3 4526831, sample 49 3 4547513]),
  (4646371616857488621569,[
    sample 50 3 4126807, sample 50 3 4128427, sample 50 3 4129777, sample 50 3 4146193,
    sample 50 3 4146517, sample 50 3 4151269, sample 50 3 4155913, sample 50 3 4157749,
    sample 50 3 4160179, sample 50 3 4164607, sample 50 3 4171357, sample 50 3 4176379,
    sample 50 3 4184263, sample 50 3 4189879, sample 50 3 4194847, sample 50 3 4195117,
    sample 50 3 4206889, sample 50 3 4209103, sample 50 3 4210399, sample 50 3 4212127,
    sample 50 3 4216393, sample 50 3 4232539, sample 50 3 4234213, sample 50 3 4235563,
    sample 50 3 4244743, sample 50 3 4245013, sample 50 3 4247767, sample 50 3 4248037,
    sample 50 3 4254193, sample 50 3 4254247, sample 50 3 4254949, sample 50 3 4262509,
    sample 50 3 4273903, sample 50 3 4276549, sample 50 3 4277197, sample 50 3 4278709,
    sample 50 3 4283029, sample 50 3 4287457, sample 50 3 4288213, sample 50 3 4294207]),
  (8932216572745086926849,[
    sample 51 3 3966701, sample 51 3 3967619, sample 51 3 3970751, sample 51 3 3974801,
    sample 51 3 3977717, sample 51 3 3984467, sample 51 3 3992837, sample 51 3 4003151,
    sample 51 3 4007147, sample 51 3 4009631, sample 51 3 4033229, sample 51 3 4037981,
    sample 51 3 4039169, sample 51 3 4039709, sample 51 3 4040411, sample 51 3 4048727,
    sample 51 3 4050617, sample 51 3 4054559, sample 51 3 4058339, sample 51 3 4059581,
    sample 51 3 4067087, sample 51 3 4067411, sample 51 3 4069679, sample 51 3 4080749,
    sample 51 3 4083881, sample 51 3 4085069, sample 51 3 4085447, sample 51 3 4089227,
    sample 51 3 4090577, sample 51 3 4092791, sample 51 3 4093169, sample 51 3 4093709,
    sample 51 3 4096517, sample 51 3 4098839, sample 51 3 4105319, sample 51 3 4107479,
    sample 51 3 4110989, sample 51 3 4111529, sample 51 3 4115471, sample 51 3 4124327]),
  (16923523096941420347393,[
    sample 52 3 3757777, sample 52 3 3760531, sample 52 3 3761773, sample 52 3 3763663,
    sample 52 3 3765607, sample 52 3 3766471, sample 52 3 3768307, sample 52 3 3772141,
    sample 52 3 3777541, sample 52 3 3785641, sample 52 3 3788017, sample 52 3 3792661,
    sample 52 3 3803623, sample 52 3 3812911, sample 52 3 3816691, sample 52 3 3819877,
    sample 52 3 3822037, sample 52 3 3849523, sample 52 3 3856813, sample 52 3 3860431,
    sample 52 3 3863833, sample 52 3 3866263, sample 52 3 3871663, sample 52 3 3873391,
    sample 52 3 3883111, sample 52 3 3886027, sample 52 3 3890563, sample 52 3 3907303,
    sample 52 3 3912487, sample 52 3 3914593, sample 52 3 3918913, sample 52 3 3923611,
    sample 52 3 3925123, sample 52 3 3931927, sample 52 3 3936301, sample 52 3 3946237,
    sample 52 3 3953527, sample 52 3 3957847, sample 52 3 3960007, sample 52 3 3961411])]

theorem growth52 {m : ℕ} (hl : 1283107340510222614529 ≤ m)
    (hu : m < 16923523096941420347393) : StrongWide m :=
  strong_rows (L:=rows52) (by decide +kernel) hl hu (by omega)

private def rows56 : List (ℕ × List Witness) := [
  (31463507083897750945793,[
    sample 53 3 3493151, sample 53 3 3499091, sample 53 3 3505949, sample 53 3 3507839,
    sample 53 3 3508649, sample 53 3 3510809, sample 53 3 3515453, sample 53 3 3522203,
    sample 53 3 3528143, sample 53 3 3537701, sample 53 3 3542993, sample 53 3 3545693,
    sample 53 3 3547529, sample 53 3 3549851, sample 53 3 3557681, sample 53 3 3561893,
    sample 53 3 3569831, sample 53 3 3569939, sample 53 3 3580901, sample 53 3 3582629,
    sample 53 3 3603419, sample 53 3 3615893, sample 53 3 3622373, sample 53 3 3629609,
    sample 53 3 3659849, sample 53 3 3664439, sample 53 3 3664763, sample 53 3 3683879,
    sample 53 3 3693761, sample 53 3 3694841, sample 53 3 3703373, sample 53 3 3717953,
    sample 53 3 3718439, sample 53 3 3729293, sample 53 3 3738743, sample 53 3 3741713,
    sample 53 3 3741821, sample 53 3 3742631, sample 53 3 3753593, sample 53 3 3757643]),
  (57310448971712189956097,[
    sample 54 3 3181369, sample 54 3 3192439, sample 54 3 3193627, sample 54 3 3198163,
    sample 54 3 3205507, sample 54 3 3208693, sample 54 3 3221437, sample 54 3 3223867,
    sample 54 3 3225163, sample 54 3 3231427, sample 54 3 3245467, sample 54 3 3247249,
    sample 54 3 3248437, sample 54 3 3252217, sample 54 3 3257347, sample 54 3 3259237,
    sample 54 3 3263017, sample 54 3 3286993, sample 54 3 3300169, sample 54 3 3313237,
    sample 54 3 3317233, sample 54 3 3330139, sample 54 3 3337969, sample 54 3 3339373,
    sample 54 3 3347689, sample 54 3 3348013, sample 54 3 3353197, sample 54 3 3353359,
    sample 54 3 3354493, sample 54 3 3374743, sample 54 3 3387487, sample 54 3 3389107,
    sample 54 3 3390619, sample 54 3 3414757, sample 54 3 3437653, sample 54 3 3444079,
    sample 54 3 3460117, sample 54 3 3465949, sample 54 3 3483607, sample 54 3 3493057]),
  (105404083147627055546369,[
    sample 55 3 2925551, sample 55 3 2929061, sample 55 3 2935379, sample 55 3 2940239,
    sample 55 3 2948447, sample 55 3 2961137, sample 55 3 2964971, sample 55 3 2967509,
    sample 55 3 2974529, sample 55 3 2979227, sample 55 3 2994779, sample 55 3 2997101,
    sample 55 3 2999099, sample 55 3 3012221, sample 55 3 3019241, sample 55 3 3019349,
    sample 55 3 3029447, sample 55 3 3044567, sample 55 3 3044729, sample 55 3 3047699,
    sample 55 3 3051101, sample 55 3 3067517, sample 55 3 3075671, sample 55 3 3076859,
    sample 55 3 3079721, sample 55 3 3091817, sample 55 3 3092951, sample 55 3 3097649,
    sample 55 3 3117791, sample 55 3 3125459, sample 55 3 3131021, sample 55 3 3132749,
    sample 55 3 3133019, sample 55 3 3148679, sample 55 3 3153809, sample 55 3 3157751,
    sample 55 3 3171089, sample 55 3 3174707, sample 55 3 3177137, sample 55 3 3179999]),
  (201986299172378669744129,[
    sample 56 3 2803123, sample 57 3 1401629, sample 56 3 2808901, sample 56 3 2809603,
    sample 56 3 2812897, sample 56 3 2824021, sample 56 3 2828611, sample 56 3 2833093,
    sample 56 3 2836117, sample 56 3 2837953, sample 56 3 2838007, sample 56 3 2839141,
    sample 56 3 2842597, sample 57 3 1421933, sample 56 3 2846161, sample 56 3 2847727,
    sample 56 3 2854207, sample 56 3 2861767, sample 56 3 2865601, sample 56 3 2867383,
    sample 56 3 2870407, sample 57 3 1435271, sample 56 3 2872621, sample 56 3 2874727,
    sample 56 3 2880181, sample 57 3 1441373, sample 56 3 2883313, sample 56 3 2891737,
    sample 57 3 1446611, sample 56 3 2893951, sample 56 3 2898541, sample 56 3 2903023,
    sample 56 3 2904103, sample 56 3 2906803, sample 57 3 1455359, sample 56 3 2911393,
    sample 56 3 2916523, sample 56 3 2918413, sample 57 3 1460111, sample 56 3 2923651])]

theorem growth56 {m : ℕ} (hl : 16923523096941420347393 ≤ m)
    (hu : m < 201986299172378669744129) : StrongWide m :=
  strong_rows (L:=rows56) (by decide +kernel) hl hu (by omega)

private def rows60 : List (ℕ × List Witness) := [
  (392660420771931108671489,[
    sample 57 3 2724629, sample 58 3 1362463, sample 57 3 2726249, sample 58 3 1363867,
    sample 58 3 1364299, sample 57 3 2729651, sample 58 3 1365109, sample 57 3 2730569,
    sample 58 3 1366297, sample 57 3 2733971, sample 57 3 2734673, sample 58 3 1368943,
    sample 57 3 2738291, sample 57 3 2746283, sample 58 3 1374559, sample 57 3 2750981,
    sample 57 3 2752493, sample 57 3 2753033, sample 58 3 1380607, sample 57 3 2762159,
    sample 57 3 2763833, sample 57 3 2764049, sample 57 3 2766263, sample 58 3 1383199,
    sample 57 3 2769719, sample 57 3 2771933, sample 57 3 2775119, sample 57 3 2777981,
    sample 58 3 1390219, sample 57 3 2782841, sample 58 3 1392379, sample 58 3 1393459,
    sample 58 3 1394539, sample 57 3 2791751, sample 57 3 2798069, sample 58 3 1399183,
    sample 58 3 1400587, sample 58 3 1400803, sample 57 3 2802929, sample 58 3 1401559]),
  (736755176083803395325953,[
    sample 58 3 2556133, sample 59 3 1284317, sample 59 3 1286099, sample 59 3 1292309,
    sample 59 3 1293119, sample 58 3 2590369, sample 59 3 1295711, sample 58 3 2596687,
    sample 59 3 1298357, sample 58 3 2598577, sample 58 3 2604139, sample 58 3 2611159,
    sample 58 3 2615317, sample 59 3 1308077, sample 59 3 1308887, sample 59 3 1311047,
    sample 59 3 1316177, sample 59 3 1318067, sample 58 3 2636863, sample 58 3 2637997,
    sample 58 3 2638267, sample 58 3 2641669, sample 58 3 2641993, sample 59 3 1322171,
    sample 58 3 2649067, sample 58 3 2658247, sample 59 3 1329569, sample 59 3 1332701,
    sample 59 3 1336481, sample 58 3 2683519, sample 59 3 1341881, sample 58 3 2690377,
    sample 58 3 2692537, sample 59 3 1346309, sample 58 3 2693023, sample 58 3 2700367,
    sample 58 3 2704417, sample 58 3 2710303, sample 58 3 2714083, sample 58 3 2716027]),
  (1380290307451867874983937,[
    sample 60 3 1197211, sample 59 3 2398607, sample 59 3 2402549, sample 59 3 2409299,
    sample 59 3 2410271, sample 59 3 2411567, sample 59 3 2413349, sample 59 3 2415779,
    sample 59 3 2434139, sample 60 3 1222483, sample 59 3 2448827, sample 59 3 2449691,
    sample 60 3 1224967, sample 60 3 1228153, sample 59 3 2463947, sample 59 3 2464379,
    sample 59 3 2470859, sample 59 3 2473181, sample 59 3 2476421, sample 60 3 1242193,
    sample 60 3 1244083, sample 59 3 2494781, sample 59 3 2495321, sample 59 3 2497211,
    sample 59 3 2498399, sample 59 3 2499641, sample 60 3 1249861, sample 59 3 2504069,
    sample 59 3 2508227, sample 59 3 2514977, sample 59 3 2529827, sample 59 3 2530961,
    sample 59 3 2531069, sample 59 3 2533499, sample 59 3 2544299, sample 59 3 2547107,
    sample 59 3 2552777, sample 59 3 2552939, sample 59 3 2554829, sample 59 3 2555477]),
  (2606067804238583028514817,[
    sample 59 3 4520807, sample 59 3 4528421, sample 59 3 4557041, sample 59 3 4565357,
    sample 59 3 4568381, sample 59 3 4570001, sample 59 3 4574429, sample 59 3 4580909,
    sample 59 3 4587389, sample 59 3 4589549, sample 59 3 4591817, sample 59 3 4599269,
    sample 59 3 4601537, sample 59 3 4603589, sample 59 3 4606181, sample 59 3 4606829,
    sample 59 3 4620491, sample 59 3 4624649, sample 59 3 4625459, sample 59 3 4637231,
    sample 59 3 4638419, sample 59 3 4639067, sample 59 3 4645169, sample 59 3 4649651,
    sample 59 3 4650461, sample 59 3 4665851, sample 59 3 4666931, sample 59 3 4669199,
    sample 59 3 4670009, sample 59 3 4680701, sample 59 3 4690799, sample 59 3 4718771,
    sample 59 3 4731191, sample 59 3 4746149, sample 59 3 4749497, sample 59 3 4753277,
    sample 59 3 4760027, sample 59 3 4781519, sample 59 3 4782707, sample 59 3 4786541])]

theorem growth60 {m : ℕ} (hl : 201986299172378669744129 ≤ m)
    (hu : m < 2606067804238583028514817) : StrongWide m :=
  strong_rows (L:=rows60) (by decide +kernel) hl hu (by omega)

private def rows64 : List (ℕ × List Witness) := [
  (4936329114459097696043009,[
    sample 60 3 4281583, sample 60 3 4281691, sample 60 3 4283743, sample 60 3 4285201,
    sample 60 3 4287847, sample 60 3 4296433, sample 60 3 4303021, sample 60 3 4306261,
    sample 60 3 4307557, sample 60 3 4311283, sample 60 3 4327051, sample 60 3 4338391,
    sample 60 3 4357993, sample 60 3 4358371, sample 60 3 4362961, sample 60 3 4374571,
    sample 60 3 4379917, sample 60 3 4379971, sample 60 3 4381591, sample 60 3 4402597,
    sample 60 3 4418311, sample 60 3 4429597, sample 60 3 4429813, sample 60 3 4439047,
    sample 60 3 4441477, sample 60 3 4445527, sample 60 3 4452277, sample 60 3 4456651,
    sample 60 3 4457461, sample 60 3 4480897, sample 60 3 4481383, sample 60 3 4482031,
    sample 60 3 4508653, sample 60 3 4510273, sample 60 3 4511893, sample 60 3 4515241,
    sample 60 3 4517671, sample 60 3 4518427, sample 60 3 4519453, sample 60 3 4520101]),
  (9269998488344085913403393,[
    sample 61 3 4020221, sample 61 3 4026593, sample 61 3 4032641, sample 61 3 4033829,
    sample 61 3 4035989, sample 61 3 4042523, sample 61 3 4072709, sample 61 3 4076003,
    sample 61 3 4084859, sample 61 3 4087883, sample 61 3 4095713, sample 61 3 4115801,
    sample 61 3 4118069, sample 61 3 4123793, sample 61 3 4127033, sample 61 3 4137509,
    sample 61 3 4140641, sample 61 3 4140749, sample 61 3 4153871, sample 61 3 4158083,
    sample 61 3 4163429, sample 61 3 4164131, sample 61 3 4170989, sample 61 3 4174013,
    sample 61 3 4184759, sample 61 3 4190429, sample 61 3 4195883, sample 61 3 4203929,
    sample 61 3 4206791, sample 61 3 4209869, sample 61 3 4216133, sample 61 3 4222343,
    sample 61 3 4235141, sample 61 3 4243619, sample 61 3 4245779, sample 61 3 4247129,
    sample 61 3 4250261, sample 61 3 4250639, sample 61 3 4252421, sample 61 3 4260521]),
  (16947314316736125995057153,[
    sample 62 3 3674863, sample 62 3 3691657, sample 62 3 3694357, sample 62 3 3701377,
    sample 62 3 3701809, sample 62 3 3703969, sample 62 3 3714013, sample 62 3 3730159,
    sample 62 3 3734749, sample 62 3 3736153, sample 62 3 3747547, sample 62 3 3777139,
    sample 62 3 3792637, sample 62 3 3806029, sample 62 3 3807649, sample 62 3 3821689,
    sample 62 3 3822823, sample 62 3 3854467, sample 62 3 3858193, sample 62 3 3859003,
    sample 62 3 3864349, sample 62 3 3891673, sample 62 3 3894859, sample 62 3 3897937,
    sample 62 3 3905119, sample 62 3 3909277, sample 62 3 3909817, sample 62 3 3913543,
    sample 62 3 3927529, sample 62 3 3937357, sample 62 3 3946483, sample 62 3 3947833,
    sample 62 3 3955717, sample 62 3 3957337, sample 62 3 3965383, sample 62 3 3966517,
    sample 62 3 3968947, sample 62 3 3984229, sample 62 3 3995623, sample 62 3 3999727]),
  (32486477977861559657955329,[
    sample 63 3 3522191, sample 63 3 3528347, sample 64 3 1764727, sample 63 3 3532721,
    sample 63 3 3541631, sample 63 3 3542009, sample 64 3 1771261, sample 64 3 1773637,
    sample 64 3 1773853, sample 63 3 3550109, sample 64 3 1778551, sample 63 3 3562259,
    sample 63 3 3562529, sample 64 3 1782061, sample 63 3 3564689, sample 64 3 1782493,
    sample 63 3 3573491, sample 63 3 3577487, sample 63 3 3578837, sample 63 3 3581321,
    sample 63 3 3591311, sample 63 3 3595091, sample 64 3 1799071, sample 64 3 1800637,
    sample 63 3 3611129, sample 63 3 3612047, sample 64 3 1806901, sample 63 3 3615449,
    sample 63 3 3617177, sample 64 3 1811167, sample 63 3 3624521, sample 64 3 1813327,
    sample 63 3 3638777, sample 64 3 1821427, sample 64 3 1830931, sample 63 3 3662591,
    sample 64 3 1831741, sample 64 3 1833631, sample 63 3 3672041, sample 64 3 1836763])]

theorem growth64 {m : ℕ} (hl : 2606067804238583028514817 ≤ m)
    (hu : m < 32486477977861559657955329) : StrongWide m :=
  strong_rows (L:=rows64) (by decide +kernel) hl hu (by omega)

private def rows68 : List (ℕ × List Witness) := [
  (61066525856721794989293569,[
    sample 64 3 3310423, sample 64 3 3317551, sample 64 3 3319171, sample 64 3 3323977,
    sample 64 3 3325867, sample 64 3 3335047, sample 64 3 3336937, sample 64 3 3339043,
    sample 64 3 3341203, sample 64 3 3342877, sample 64 3 3353191, sample 64 3 3361507,
    sample 64 3 3372037, sample 64 3 3374251, sample 64 3 3376141, sample 64 3 3380893,
    sample 64 3 3384943, sample 64 3 3385267, sample 64 3 3387157, sample 64 3 3391963,
    sample 64 3 3399307, sample 64 3 3404923, sample 64 3 3405463, sample 64 3 3415021,
    sample 64 3 3415831, sample 64 3 3423877, sample 64 3 3426091, sample 64 3 3429763,
    sample 64 3 3434677, sample 64 3 3446503, sample 64 3 3452821, sample 64 3 3454873,
    sample 64 3 3460543, sample 64 3 3460867, sample 64 3 3463081, sample 64 3 3465727,
    sample 64 3 3470101, sample 64 3 3482737, sample 64 3 3495643, sample 64 3 3521131]),
  (117093032297624666286063617,[
    sample 65 3 3173813, sample 65 3 3175001, sample 66 3 1591483, sample 65 3 3185531,
    sample 65 3 3186611, sample 66 3 1597747, sample 65 3 3198113, sample 65 3 3198653,
    sample 66 3 1602283, sample 65 3 3208859, sample 65 3 3208913, sample 66 3 1606117,
    sample 65 3 3215339, sample 65 3 3216041, sample 65 3 3225329, sample 65 3 3226031,
    sample 66 3 1620319, sample 66 3 1621723, sample 65 3 3244499, sample 65 3 3251681,
    sample 65 3 3253949, sample 66 3 1627123, sample 66 3 1628203, sample 65 3 3258053,
    sample 65 3 3260321, sample 66 3 1630633, sample 65 3 3267233, sample 65 3 3268799,
    sample 65 3 3271823, sample 66 3 1637437, sample 65 3 3280463, sample 65 3 3284243,
    sample 66 3 1642513, sample 65 3 3291749, sample 65 3 3296339, sample 65 3 3297149,
    sample 65 3 3299579, sample 65 3 3299633, sample 66 3 1650937, sample 66 3 1652773]),
  (221565540169780205738524673,[
    sample 66 3 3002773, sample 66 3 3011629, sample 66 3 3013519, sample 66 3 3018649,
    sample 66 3 3020323, sample 66 3 3020539, sample 67 3 1511201, sample 67 3 1513037,
    sample 67 3 1513091, sample 66 3 3029017, sample 67 3 1515197, sample 66 3 3038467,
    sample 66 3 3043597, sample 66 3 3045109, sample 66 3 3049699, sample 66 3 3050023,
    sample 66 3 3055153, sample 66 3 3064603, sample 66 3 3066169, sample 66 3 3066709,
    sample 67 3 1535717, sample 67 3 1539227, sample 67 3 1542251, sample 66 3 3086527,
    sample 66 3 3087229, sample 66 3 3090253, sample 66 3 3096409, sample 66 3 3099757,
    sample 67 3 1552079, sample 67 3 1552997, sample 66 3 3112987, sample 67 3 1556561,
    sample 66 3 3125299, sample 67 3 1565741, sample 66 3 3135073, sample 66 3 3135883,
    sample 66 3 3136207, sample 67 3 1575677, sample 66 3 3153649, sample 67 3 1580699]),
  (411699746899343001316753409,[
    sample 68 3 1394893, sample 67 3 2798129, sample 68 3 1404181, sample 67 3 2809091,
    sample 67 3 2810981, sample 68 3 1405693, sample 67 3 2813249, sample 67 3 2818649,
    sample 68 3 1410931, sample 68 3 1417573, sample 67 3 2837711, sample 68 3 1420057,
    sample 68 3 1423243, sample 67 3 2849699, sample 67 3 2862227, sample 67 3 2868707,
    sample 67 3 2869301, sample 67 3 2872109, sample 67 3 2873837, sample 67 3 2877239,
    sample 67 3 2892359, sample 68 3 1447273, sample 67 3 2899649, sample 67 3 2903969,
    sample 67 3 2912447, sample 67 3 2915849, sample 67 3 2916281, sample 67 3 2923409,
    sample 67 3 2923787, sample 68 3 1462933, sample 67 3 2943929, sample 67 3 2947331,
    sample 67 3 2948411, sample 68 3 1477081, sample 67 3 2957807, sample 67 3 2957861,
    sample 67 3 2970281, sample 68 3 1492417, sample 67 3 2990369, sample 67 3 3000359])]

theorem growth68 {m : ℕ} (hl : 32486477977861559657955329 ≤ m)
    (hu : m < 411699746899343001316753409) : StrongWide m :=
  strong_rows (L:=rows68) (by decide +kernel) hl hu (by omega)

private def rows72 : List (ℕ × List Witness) := [
  (766718404644327547897643009,[
    sample 68 3 2597743, sample 68 3 2599741, sample 68 3 2602711, sample 68 3 2604601,
    sample 68 3 2611513, sample 69 3 1308011, sample 68 3 2618533, sample 69 3 1311251,
    sample 69 3 1312169, sample 68 3 2627173, sample 69 3 1315463, sample 68 3 2634193,
    sample 69 3 1317461, sample 68 3 2635543, sample 68 3 2636353, sample 68 3 2638567,
    sample 68 3 2639431, sample 68 3 2643427, sample 68 3 2651041, sample 69 3 1330583,
    sample 69 3 1337981, sample 69 3 1345541, sample 68 3 2702233, sample 68 3 2708821,
    sample 68 3 2719027, sample 69 3 1360283, sample 68 3 2721727, sample 69 3 1362551,
    sample 68 3 2728261, sample 68 3 2733931, sample 68 3 2735713, sample 69 3 1376321,
    sample 68 3 2759257, sample 68 3 2761147, sample 68 3 2764171, sample 68 3 2764441,
    sample 68 3 2777293, sample 69 3 1389281, sample 68 3 2780101, sample 68 3 2781073]),
  (1441843559874346533347393537,[
    sample 70 3 1221289, sample 70 3 1224259, sample 70 3 1225879, sample 69 3 2453459,
    sample 69 3 2454161, sample 69 3 2456429, sample 69 3 2456591, sample 70 3 1229443,
    sample 69 3 2459993, sample 69 3 2473871, sample 69 3 2473979, sample 69 3 2475653,
    sample 70 3 1241269, sample 69 3 2482889, sample 70 3 1245589, sample 69 3 2497631,
    sample 70 3 1249477, sample 69 3 2500439, sample 69 3 2507243, sample 69 3 2514263,
    sample 69 3 2521769, sample 70 3 1263247, sample 69 3 2528033, sample 69 3 2530139,
    sample 69 3 2532191, sample 70 3 1266487, sample 69 3 2533379, sample 69 3 2538293,
    sample 69 3 2547689, sample 70 3 1274209, sample 70 3 1275667, sample 69 3 2554763,
    sample 70 3 1277557, sample 70 3 1279177, sample 69 3 2562323, sample 69 3 2562809,
    sample 70 3 1285279, sample 69 3 2571773, sample 69 3 2589053, sample 69 3 2590943]),
  (2716388432655880504414830593,[
    sample 69 3 4601741, sample 69 3 4605791, sample 69 3 4606169, sample 69 3 4609949,
    sample 69 3 4625393, sample 69 3 4631279, sample 69 3 4644131, sample 69 3 4648991,
    sample 69 3 4652771, sample 69 3 4662113, sample 69 3 4664921, sample 69 3 4670753,
    sample 69 3 4671671, sample 69 3 4673939, sample 69 3 4685333, sample 69 3 4693001,
    sample 69 3 4700021, sample 69 3 4710821, sample 69 3 4713791, sample 69 3 4721999,
    sample 69 3 4730909, sample 69 3 4739171, sample 69 3 4774379, sample 69 3 4780751,
    sample 69 3 4781129, sample 69 3 4787339, sample 69 3 4796249, sample 69 3 4798679,
    sample 69 3 4798733, sample 69 3 4802243, sample 69 3 4812503, sample 69 3 4816121,
    sample 69 3 4823033, sample 69 3 4836641, sample 69 3 4837073, sample 69 3 4840151,
    sample 69 3 4841393, sample 69 3 4853921, sample 69 3 4865963, sample 69 3 4882109]),
  (5077107111287950809914933249,[
    sample 70 3 4300477, sample 70 3 4300963, sample 70 3 4315543, sample 70 3 4319863,
    sample 70 3 4324669, sample 70 3 4326559, sample 70 3 4333363, sample 70 3 4346809,
    sample 70 3 4351723, sample 70 3 4352587, sample 70 3 4367059, sample 70 3 4378399,
    sample 70 3 4390657, sample 70 3 4396597, sample 70 3 4407397, sample 70 3 4420627,
    sample 70 3 4436017, sample 70 3 4437259, sample 70 3 4445629, sample 70 3 4462099,
    sample 70 3 4463773, sample 70 3 4466149, sample 70 3 4469767, sample 70 3 4474087,
    sample 70 3 4474303, sample 70 3 4475707, sample 70 3 4481593, sample 70 3 4499683,
    sample 70 3 4506703, sample 70 3 4518907, sample 70 3 4526143, sample 70 3 4529383,
    sample 70 3 4542829, sample 70 3 4546609, sample 70 3 4555249, sample 70 3 4559623,
    sample 70 3 4562917, sample 70 3 4564753, sample 70 3 4576903, sample 70 3 4584787])]

theorem growth72 {m : ℕ} (hl : 411699746899343001316753409 ≤ m)
    (hu : m < 5077107111287950809914933249) : StrongWide m :=
  strong_rows (L:=rows72) (by decide +kernel) hl hu (by omega)

private def rows76 : List (ℕ × List Witness) := [
  (9595558267652422591049629697,[
    sample 71 3 4063877, sample 71 3 4065767, sample 71 3 4066577, sample 71 3 4076027,
    sample 71 3 4078187, sample 71 3 4095359, sample 71 3 4106969, sample 71 3 4119767,
    sample 71 3 4131971, sample 71 3 4133807, sample 71 3 4137587, sample 71 3 4139801,
    sample 71 3 4150007, sample 71 3 4153841, sample 71 3 4157891, sample 71 3 4159889,
    sample 71 3 4159997, sample 71 3 4162049, sample 71 3 4162967, sample 71 3 4167719,
    sample 71 3 4171229, sample 71 3 4181867, sample 71 3 4182947, sample 71 3 4193801,
    sample 71 3 4195421, sample 71 3 4197311, sample 71 3 4204439, sample 71 3 4212161,
    sample 71 3 4221179, sample 71 3 4229117, sample 71 3 4229387, sample 71 3 4230197,
    sample 71 3 4248719, sample 71 3 4261841, sample 71 3 4265081, sample 71 3 4267349,
    sample 71 3 4267889, sample 71 3 4282631, sample 71 3 4293269, sample 71 3 4298507]),
  (17950059734140770941359095809,[
    sample 72 3 3801073, sample 72 3 3823753, sample 72 3 3826723, sample 72 3 3834283,
    sample 72 3 3838927, sample 72 3 3843841, sample 72 3 3855127, sample 72 3 3857233,
    sample 72 3 3860041, sample 72 3 3862147, sample 72 3 3864901, sample 72 3 3879751,
    sample 72 3 3888337, sample 72 3 3890713, sample 72 3 3904591, sample 72 3 3907291,
    sample 72 3 3916903, sample 72 3 3919171, sample 72 3 3921817, sample 72 3 3930727,
    sample 72 3 3931051, sample 72 3 3952651, sample 72 3 3955243, sample 72 3 3957133,
    sample 72 3 3957781, sample 72 3 3964801, sample 72 3 3966583, sample 72 3 3970633,
    sample 72 3 3978031, sample 72 3 3989371, sample 72 3 3999577, sample 72 3 4001197,
    sample 72 3 4005733, sample 72 3 4025551, sample 72 3 4030141, sample 72 3 4030357,
    sample 72 3 4034893, sample 72 3 4042993, sample 72 3 4052767, sample 72 3 4061191]),
  (33972071680655523134870388737,[
    sample 73 3 3596933, sample 73 3 3607841, sample 73 3 3612431, sample 73 3 3616373,
    sample 73 3 3616913, sample 73 3 3619883, sample 73 3 3622583, sample 73 3 3624473,
    sample 73 3 3626309, sample 73 3 3639323, sample 73 3 3639971, sample 73 3 3641591,
    sample 73 3 3642833, sample 73 3 3645749, sample 73 3 3652391, sample 73 3 3654713,
    sample 73 3 3658331, sample 73 3 3669833, sample 73 3 3692081, sample 73 3 3695753,
    sample 73 3 3702449, sample 73 3 3708443, sample 73 3 3709091, sample 73 3 3721673,
    sample 73 3 3724319, sample 73 3 3729989, sample 73 3 3732203, sample 73 3 3737873,
    sample 73 3 3743489, sample 73 3 3744623, sample 73 3 3750833, sample 73 3 3758609,
    sample 73 3 3760121, sample 73 3 3760283, sample 73 3 3760769, sample 73 3 3777401,
    sample 73 3 3779453, sample 73 3 3786203, sample 73 3 3793061, sample 73 3 3793763]),
  (65387756378940324008339439617,[
    sample 74 3 3461599, sample 75 3 1740911, sample 74 3 3486169, sample 74 3 3489517,
    sample 74 3 3496807, sample 74 3 3499183, sample 75 3 1753007, sample 75 3 1753439,
    sample 74 3 3508147, sample 75 3 1754681, sample 74 3 3511819, sample 74 3 3518083,
    sample 74 3 3518353, sample 74 3 3529369, sample 75 3 1764779, sample 75 3 1768181,
    sample 74 3 3539089, sample 74 3 3541033, sample 74 3 3543409, sample 74 3 3546757,
    sample 74 3 3547459, sample 74 3 3549079, sample 75 3 1778927, sample 74 3 3560797,
    sample 74 3 3561499, sample 74 3 3562579, sample 74 3 3563983, sample 74 3 3567007,
    sample 74 3 3567547, sample 74 3 3571759, sample 74 3 3572029, sample 74 3 3574189,
    sample 74 3 3576187, sample 74 3 3576943, sample 74 3 3577699, sample 75 3 1791617,
    sample 74 3 3584017, sample 74 3 3585259, sample 74 3 3594277, sample 74 3 3596599])]

theorem growth76 {m : ℕ} (hl : 5077107111287950809914933249 ≤ m)
    (hu : m < 65387756378940324008339439617) : StrongWide m :=
  strong_rows (L:=rows76) (by decide +kernel) hl hu (by omega)

theorem segmentB {m : ℕ} (hl : 607391251343343617 ≤ m)
    (hu : m < 65387756378940324008339439617) : StrongWide m := by
  by_cases h : m < 8051022161785126913
  · exact growth40 (by omega) h
  by_cases h : m < 100902410779422097409
  · exact growth44 (by omega) h
  by_cases h : m < 1283107340510222614529
  · exact growth48 (by omega) h
  by_cases h : m < 16923523096941420347393
  · exact growth52 (by omega) h
  by_cases h : m < 201986299172378669744129
  · exact growth56 (by omega) h
  by_cases h : m < 2606067804238583028514817
  · exact growth60 (by omega) h
  by_cases h : m < 32486477977861559657955329
  · exact growth64 (by omega) h
  by_cases h : m < 411699746899343001316753409
  · exact growth68 (by omega) h
  by_cases h : m < 5077107111287950809914933249
  · exact growth72 (by omega) h
  exact growth76 (by omega) hu

end A211384Edge
#print axioms A211384Edge.segmentB
