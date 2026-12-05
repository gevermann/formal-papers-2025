module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Avigad, Lior Goldberg, David Levit,
   Yoav Seginer, Alon Titelman, "A Proof-Producing Compiler for Blockchain Applications",
   arXiv:2501.15002, https://arxiv.org/abs/2501.15002. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Cairo Machine Model and Small-Step Assembly Semantics

This module formalizes the Cairo CPU architecture, 63-bit machine instruction encoding, small-step
transition relation, halting traces, partial-correctness predicates `ensures` and `ensuresb`, and
assembly-level transition theorems (including `nextState_call`) from Sections 2–4 of
Jeremy Avigad, Lior Goldberg, David Levit, Yoav Seginer, and Alon Titelman,
*A Proof-Producing Compiler for Blockchain Applications* (`arXiv:2501.15002`, `main.tex:195-444`,
`main.tex:626-662`).

## Main definitions

* `cairoPrime`: the default Cairo field prime `2 ^ 251 + 17 * 2 ^ 192 + 1`.
* `RegisterState`: CPU register triple `(pc, ap, fp)` over a field `F`.
* `Instruction`: three 16-bit biased offsets and 15 one-bit flags, with injective 63-bit encoding
  `Instruction.toNat` and CPU transition relation `Instruction.nextState`.
* `nextState`, `isHaltingState`, `isTrace`, `isHaltingTrace`: machine execution traces ending at a
  halting self-loop `jmp rel 0`.
* `ensures` and `ensuresb`: unbounded and step-bounded partial-correctness predicates.
* `callInstr`, `retInstr`, `assertEqInstr`, `jmpRelInstr`, `jnzInstr`, `apAddInstr`: assembly
  instruction constructors.

## Main results

* `nat_prime_proth` and `cairoPrime_prime`: unconditional primality of `cairoPrime` via Proth's
  theorem under standard Lean axioms.
* `Instruction.toNat_injective` and `Instruction.natCast_toNat_injective`: injectivity of the
  63-bit instruction encoding into fields of characteristic `0` or `> 2 ^ 63`.
* `ensures_iff_forall_ensuresb`, `ensures_of_step`, `ensures_trans`, `ensures_of_ensuresb_ind`:
  soundness rules for symbolic execution, subroutine calls, and induction on trace length.
* `nextState_call`, `nextState_ret`, `nextState_assertEq`, `nextState_jmpRel`, `nextState_jnz`,
  `nextState_apAdd`: exact small-step semantics for Cairo assembly instructions.
-/

public section

namespace Papers.arxiv_2501_15002

/-! ### Proth Primality and the Default Cairo Prime -/

/-- Evaluate the base-16 exponent encoded by the first components of a certificate list. -/
@[expose] def evalNibbles (acc : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => acc
  | (d, _) :: rest => evalNibbles (16 * acc + d) rest

/-- Check a base-16 modular exponentiation certificate: each pair `(d, nxt)` checks
`(cur ^ 16 * a ^ d) % m == nxt` on concrete natural-number literals. -/
@[expose] def checkPow16Chain (a m cur : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], target => cur == target
  | (d, nxt) :: rest, target =>
    ((cur ^ 16 * a ^ d) % m == nxt) && checkPow16Chain a m nxt rest target

/-- Soundness of `checkPow16Chain`: a verified base-16 certificate establishes
`a ^ evalNibbles acc cert % m = target`. -/
public theorem checkPow16Chain_sound (a m cur acc target : ℕ) (cert : List (ℕ × ℕ))
    (hcur : a ^ acc % m = cur) (hchk : checkPow16Chain a m cur cert target = true) :
    a ^ evalNibbles acc cert % m = target := by
  induction cert generalizing cur acc with
  | nil =>
    simp only [checkPow16Chain, beq_iff_eq] at hchk
    exact hcur.trans hchk
  | cons p rest ih =>
    rcases p with ⟨d, nxt⟩
    simp only [checkPow16Chain, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    have hnext : a ^ (16 * acc + d) % m = nxt := by
      calc a ^ (16 * acc + d) % m
          = ((a ^ acc) ^ 16 * a ^ d) % m := by rw [pow_add, mul_comm 16 acc, pow_mul]
        _ = ((a ^ acc) ^ 16 % m * a ^ d) % m := by rw [Nat.mod_mul_mod]
        _ = ((a ^ acc % m) ^ 16 % m * a ^ d) % m := by rw [Nat.pow_mod]
        _ = (cur ^ 16 * a ^ d) % m := by rw [hcur, Nat.mod_mul_mod]
        _ = nxt := hstep
    exact ih nxt (16 * acc + d) hnext hrest

/-- Proth's theorem: if `p = k * 2 ^ e + 1` with `k` odd, `1 ≤ e`, `k < 2 ^ e`, and
`a ^ (k * 2 ^ (e - 1)) % p = p - 1`, then `p` is prime. -/
public theorem nat_prime_proth {k e a : ℕ} (hk_odd : k % 2 = 1) (he : 1 ≤ e) (hk_lt : k < 2 ^ e)
    (hw : a ^ (k * 2 ^ (e - 1)) % (k * 2 ^ e + 1) = k * 2 ^ e) :
    Nat.Prime (k * 2 ^ e + 1) := by
  set p := k * 2 ^ e + 1 with hp_def
  have hk_pos : 0 < k := by omega
  have h2e_pos : 0 < 2 ^ e := Nat.two_pow_pos e
  have hp_ge2 : 2 ≤ p := by
    have : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
    nlinarith
  by_contra hnp
  have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  set q := p.minFac
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    have h2p : 2 ∣ p := hq2 ▸ hq_dvd
    have h2_2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    have h2_k2e : 2 ∣ k * 2 ^ e := dvd_mul_of_dvd_right h2_2e k
    have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right h2_k2e).mp h2p
    omega
  have hp_dvd_succ : p ∣ a ^ (k * 2 ^ (e - 1)) + 1 := by
    have hdiv := Nat.div_add_mod (a ^ (k * 2 ^ (e - 1))) p
    rw [hw] at hdiv
    refine ⟨a ^ (k * 2 ^ (e - 1)) / p + 1, ?_⟩
    linarith
  have hq_dvd_succ : q ∣ a ^ (k * 2 ^ (e - 1)) + 1 := dvd_trans hq_dvd hp_dvd_succ
  have ha_pow : ((a : ZMod q) ^ (k * 2 ^ (e - 1))) = -1 := by
    have hzero : (((a ^ (k * 2 ^ (e - 1)) + 1 : ℕ) : ZMod q)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_succ
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hneg1_ne_one : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h11 : (1 : ZMod q) + 1 = 0 := by
      calc (1 : ZMod q) + 1 = (-1 : ZMod q) + 1 := congrArg (· + 1) h.symm
        _ = 0 := neg_add_cancel 1
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h11
    have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have := Nat.le_of_dvd (by decide) hq_dvd_2
    have := hq_prime.two_le
    omega
  have ha_ne : (a : ZMod q) ≠ 0 := by
    intro h0
    have hpos : 0 < k * 2 ^ (e - 1) := Nat.mul_pos hk_pos (Nat.two_pow_pos _)
    have h0pow : (a : ZMod q) ^ (k * 2 ^ (e - 1)) = 0 := by
      rw [h0, zero_pow (Nat.ne_of_gt hpos)]
    rw [ha_pow] at h0pow
    exact neg_ne_zero.mpr one_ne_zero h0pow
  let u : (ZMod q)ˣ := Units.mk0 (a : ZMod q) ha_ne
  have hu_half : u ^ (k * 2 ^ (e - 1)) ≠ 1 := by
    intro h1
    have hv : (u : ZMod q) ^ (k * 2 ^ (e - 1)) = 1 := by
      simpa using congrArg Units.val h1
    simp only [u, Units.val_mk0, ha_pow] at hv
    exact hneg1_ne_one hv
  have hu_full : u ^ (k * 2 ^ e) = 1 := by
    apply Units.ext
    have hexp : k * 2 ^ e = k * 2 ^ (e - 1) * 2 := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    calc (u : ZMod q) ^ (k * 2 ^ e)
        = ((u : ZMod q) ^ (k * 2 ^ (e - 1))) ^ 2 := by rw [hexp, pow_mul]
      _ = (-1 : ZMod q) ^ 2 := by simp only [u, Units.val_mk0, ha_pow]
      _ = 1 := by norm_num
  have hdvd_full : orderOf u ∣ k * 2 ^ e := orderOf_dvd_iff_pow_eq_one.mpr hu_full
  have hndvd_half : ¬ orderOf u ∣ k * 2 ^ (e - 1) := fun h =>
    hu_half (orderOf_dvd_iff_pow_eq_one.mp h)
  obtain ⟨g₁, g₂, hg₁, hg₂, hd_eq⟩ := Nat.dvd_mul.mp hdvd_full
  obtain ⟨j, hj_le, hg₂_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg₂
  have hj_eq : j = e := by
    by_contra hj_ne
    have hj_le' : j ≤ e - 1 := by omega
    have hg₂' : g₂ ∣ 2 ^ (e - 1) := by
      rw [hg₂_eq]
      exact Nat.pow_dvd_pow 2 hj_le'
    exact hndvd_half (hd_eq ▸ mul_dvd_mul hg₁ hg₂')
  have h2e_dvd_ord : 2 ^ e ∣ orderOf u := by
    rw [← hd_eq, hg₂_eq, hj_eq]
    exact dvd_mul_left _ _
  have hu_fermat : u ^ (q - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    exact ZMod.pow_card_sub_one_eq_one ha_ne
  have hord_dvd_qm1 : orderOf u ∣ q - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_fermat
  have h2e_dvd_qm1 : 2 ^ e ∣ q - 1 := dvd_trans h2e_dvd_ord hord_dvd_qm1
  have hqm1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
  have h2e_le_qm1 : 2 ^ e ≤ q - 1 := Nat.le_of_dvd hqm1_pos h2e_dvd_qm1
  have h2e_lt_q : 2 ^ e < q := by omega
  have hp_lt_sq : p < (2 ^ e) ^ 2 := by
    have hk_le : k + 1 ≤ 2 ^ e := hk_lt
    have h2e_ge2 : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
    nlinarith
  have hsq_lt : (2 ^ e) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left h2e_lt_q (by decide)
  omega

/-- The default Cairo field prime `2 ^ 251 + 17 * 2 ^ 192 + 1` (`main.tex:211`). -/
@[expose] def cairoPrime : ℕ := 2 ^ 251 + 17 * 2 ^ 192 + 1

private def cairoPrimeCert : List (ℕ × ℕ) :=
  [ (4, 81),
    (0, 3433683820292512484657849089281),
    (0, 648212115091333885259011822817767021656378920881782949998976784992508139534),
    (0, 1139073884798411459013003946026083795531267551180775907292469061176336776768),
    (0, 744060039290148472119115211977168218100771409324097188840214477711413142011),
    (0, 3209512596479222591759600015782939512110386564393059480961544619845487158744),
    (0, 1823602279275602704310256158595409679759480538839220980273064234971038699086),
    (0, 2611761693084520479536087083479266548150884593510189619259727534773406558548),
    (0, 2245281518551265352765472115578043861934522286339023762215115494483481907353),
    (0, 956999514996091098724471677037338740940184085071133020042303413588317672823),
    (0, 427472349553249834671697394545758869542084837542977466616643167691942496810),
    (0, 2464053869466896222786342658241688207811131999121128568989137433565109348160),
    (0, 2498071738681922166907728494889454618493559806097289237187453945295716971051),
    (0, 1139661834554995857375682110630728020115316336744735318238274414836060401598),
    (8, 27309329274673737566826462355512228091930028609542790075572735595640344421),
    (8, 3236362853928298064724492248148985984869311218523700967907954594973335906959),
    (0, 2319447989624578791839875370597476384749592498092548938751941385451280960759),
    (0, 957046307035285388579436818084540332842066228124588129783108043872922009519),
    (0, 1608238223884249688844915009433884564045876958980870758635939496621065133486),
    (0, 2724413542263978396630532786901617161942861931103118344587159733174551907973),
    (0, 369339692235784519170181388918201407967771807807805619443488204376510086976),
    (0, 153462198110873752323668841531063176991356606433460236579441477168935471269),
    (0, 2411685274039222965859056870059146104449608605915771513354730646540873355572),
    (0, 846833954453661729080585347989721304391305771423540573781199012538930189142),
    (0, 979839598718655414466798068734056727148413261191878827078901038988396963568),
    (0, 615519010831488134327055973546048060607835636983910531438519036855977321540),
    (0, 1040633896728568248049504157329728918195615554015629401530831238042385234519),
    (0, 3494565292577926977132575319783738864084940196775072588685490193743244380527),
    (0, 2344465220453825374301466795485376056651867915515575838067370393604225025783),
    (0, 1394346800814736046731389775275976520462376187935208131684338451684940796722),
    (0, 1625011074782181411785068362922736296451681900054563520846015533416381851998),
    (0, 1540054143867871818763825243910094979702308211934782734065367632768387879705),
    (0, 59102031053203838707077415503121130751756140659114271472554698868643502848),
    (0, 241044448546233445321311539087349736580225694788194858896820620914259183107),
    (0, 2178837564698102490717778436930098672009618387271674535970671800459502192655),
    (0, 1064099922964933618740285034029711975489599459739809246687648719239751404606),
    (0, 3047899998012075337896322714394797268432568702948399844404910427908829769831),
    (0, 355817427280495419374273574250060922573973104746445949891660905992378903333),
    (0, 2154915919020117611969761350750674361916225920145291221990005326027591276450),
    (0, 426945003336761713201833253667835505040172252156810034594354226121823723949),
    (0, 605753963480838526647910255646149143542477158005328580066774687782030332486),
    (0, 1671714710373743445709401138296880723938948819689834674079358764601637896792),
    (0, 624168419026188547360402247927664075299597934919515177323346498286207625586),
    (0, 60693910230708833785321830239673351251463962941469821442860003199149213481),
    (0, 3471619213970306321974643883450923286316510080982190779121677718270334160410),
    (0, 623540501186373427936674904884250164239142784029447190472735018582950008928),
    (0, 620447013543208709829644615690908332194052185654478696802616910010424565077),
    (0, 1736906538201723380978685532770286969861799505296601225711398655791360144751),
    (0, 441561054205656328981044802483931928702987704633557958831753801122513631590),
    (0, 21674904027705781140393160183569415745807421652138043991886969775018734876),
    (0, 1154804668108513991516968076214883392483580875290749727155826857065449792160),
    (0, 2695871979792953617670148970020986204632052477932492867810013195217420461349),
    (0, 1113178875901063824114491316322134568819036656652349859636841782522226248574),
    (0, 454079519889002904682209345449797907472578748695945936400062271067395487940),
    (0, 633917693793491093438410342303993577239887880640455835956139233879323505096),
    (0, 2671243574039810951864803898612677122151470397775922046811652824862597083452),
    (0, 3125382754445177052723936368432116465243259141967510926474057405479550226428),
    (0, 884767640635888335079619399138397816824468332068211437205303391566300183736),
    (0, 3008896061661996704389990101929484883829232035463363036227102979064119803820),
    (0, 1533340560886622357184336952203971929989931006618142264948672762036027043885),
    (0, 503605588685115615492164649363646553713524688081596594798612835801738386699),
    (0, 3409443867035641044245057348756544640549407421541289951053907001322227935403),
    (0, 3618502788666131213697322783095070105623107215331596699973092056135872020480) ]

/-- Unconditional proof that `cairoPrime` is prime (via Proth's theorem with witness `a = 3`). -/
public theorem cairoPrime_prime : Nat.Prime cairoPrime := by
  have heq : cairoPrime = (2 ^ 59 + 17) * 2 ^ 192 + 1 := by
    unfold cairoPrime
    ring
  rw [heq]
  apply nat_prime_proth (a := 3) (by decide) (by decide) (by decide)
  have hexp : evalNibbles 0 cairoPrimeCert = (2 ^ 59 + 17) * 2 ^ (192 - 1) := by
    unfold cairoPrimeCert
    decide
  rw [← hexp]
  exact checkPow16Chain_sound 3 ((2 ^ 59 + 17) * 2 ^ 192 + 1) 1 0
    ((2 ^ 59 + 17) * 2 ^ 192) cairoPrimeCert (by decide) (by unfold cairoPrimeCert; decide)

/-- `2 ^ 63 < cairoPrime`, ensuring all 63-bit Cairo instructions inject into `ZMod cairoPrime`. -/
public theorem two_pow_63_lt_cairoPrime : 2 ^ 63 < cairoPrime := by
  unfold cairoPrime
  norm_num

/-- `2 ^ 100 < cairoPrime`, preventing wraparound in `squash_dict` count sums (`main.tex:1358`). -/
public theorem two_pow_100_lt_cairoPrime : 2 ^ 100 < cairoPrime := by
  unfold cairoPrime
  norm_num

/-- `2 ^ 128 < cairoPrime`, ensuring 128-bit range-checked integers inject into
`ZMod cairoPrime`. -/
public theorem two_pow_128_lt_cairoPrime : 2 ^ 128 < cairoPrime := by
  unfold cairoPrime
  norm_num

/-- `cairoPrime < 2 ^ 252`. -/
public theorem cairoPrime_lt_two_pow_252 : cairoPrime < 2 ^ 252 := by
  unfold cairoPrime
  norm_num

/-! ### Cairo CPU Architecture and 63-Bit Machine Instructions -/

/-- Cairo CPU register state (`pc`, `ap`, `fp`) over a field `F` (`main.tex:199-202`). -/
@[ext]
public structure RegisterState (F : Type*) where
  /-- Program counter pointing to the current instruction in memory. -/
  pc : F
  /-- Allocation pointer pointing to the next free cell in global working memory. -/
  ap : F
  /-- Frame pointer pointing to the local frame of the current procedure call. -/
  fp : F

/-- Encode a signed 16-bit integer `z ∈ [-2^15, 2^15 - 1]` into a biased 16-bit word in
`Fin (2 ^ 16)`. -/
@[expose] def ofSigned16 (z : ℤ) : Fin (2 ^ 16) :=
  ⟨(z + 2 ^ 15).toNat % 2 ^ 16, Nat.mod_lt _ (by decide)⟩

/-- Interpret a biased 16-bit instruction offset as a signed offset in a ring `F`. -/
@[expose] def biasedOffset {F : Type*} [Ring F] (off : Fin (2 ^ 16)) : F :=
  (off.val : F) - ((2 ^ 15 : ℕ) : F)

/-- For any integer `z ∈ [-2^15, 2^15)`, `biasedOffset (ofSigned16 z) = (z : F)`. -/
public theorem biasedOffset_ofSigned16 {F : Type*} [Ring F] {z : ℤ}
    (hlo : -(2 ^ 15 : ℤ) ≤ z) (hhi : z < 2 ^ 15) :
    (biasedOffset (ofSigned16 z) : F) = (z : F) := by
  unfold biasedOffset ofSigned16
  have hnn : 0 ≤ z + 2 ^ 15 := by omega
  have hlt : (z + 2 ^ 15).toNat < 2 ^ 16 := by omega
  simp only [Nat.mod_eq_of_lt hlt]
  have hz : ((z + 2 ^ 15).toNat : ℤ) = z + 2 ^ 15 := Int.toNat_of_nonneg hnn
  have hcast : (((z + 2 ^ 15).toNat : ℕ) : F) = (z : F) + ((2 ^ 15 : ℕ) : F) := by
    have h1 : (((z + 2 ^ 15).toNat : ℤ) : F) = ((z + 2 ^ 15 : ℤ) : F) := by rw [hz]
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_pow, Nat.cast_ofNat] using h1
  rw [hcast]
  exact add_sub_cancel_right (z : F) ((2 ^ 15 : ℕ) : F)

/-- A Cairo machine instruction consisting of three 16-bit biased offsets and fifteen 1-bit flags
(`main.tex:203-205, 316-319`). -/
@[ext]
public structure Instruction where
  /-- Biased 16-bit offset for the destination operand `dst`. -/
  offDst : Fin (2 ^ 16)
  /-- Biased 16-bit offset for operand `op0`. -/
  offOp0 : Fin (2 ^ 16)
  /-- Biased 16-bit offset for operand `op1`. -/
  offOp1 : Fin (2 ^ 16)
  /-- Destination base register flag (`false` = `ap`, `true` = `fp`). -/
  dstReg : Bool
  /-- `op0` base register flag (`false` = `ap`, `true` = `fp`). -/
  op0Reg : Bool
  /-- `op1` immediate addressing flag (`[pc + offOp1]`). -/
  op1Imm : Bool
  /-- `op1` frame-pointer addressing flag (`[fp + offOp1]`). -/
  op1Fp : Bool
  /-- `op1` allocation-pointer addressing flag (`[ap + offOp1]`). -/
  op1Ap : Bool
  /-- Result addition flag (`res = op0 + op1`). -/
  resAdd : Bool
  /-- Result multiplication flag (`res = op0 * op1`). -/
  resMul : Bool
  /-- Absolute jump flag (`pc' = res`). -/
  pcJumpAbs : Bool
  /-- Relative jump flag (`pc' = pc + res`). -/
  pcJumpRel : Bool
  /-- Conditional jump-if-nonzero flag (`jnz`). -/
  pcJnz : Bool
  /-- Allocation pointer increment-by-`res` flag (`ap' = ap + res`). -/
  apAdd : Bool
  /-- Allocation pointer increment-by-1 flag (`ap' = ap + 1`). -/
  apAdd1 : Bool
  /-- Call opcode flag. -/
  opcodeCall : Bool
  /-- Return opcode flag. -/
  opcodeRet : Bool
  /-- Equality assertion opcode flag. -/
  opcodeAssertEq : Bool
  deriving DecidableEq

/-- The canonical 63-bit natural-number encoding of a Cairo instruction
(`main.tex:317-319, 390-393`). -/
@[expose] def Instruction.toNat (i : Instruction) : ℕ :=
  i.offDst.val +
  2 ^ 16 * i.offOp0.val +
  2 ^ 32 * i.offOp1.val +
  2 ^ 48 * i.dstReg.toNat +
  2 ^ 49 * i.op0Reg.toNat +
  2 ^ 50 * i.op1Imm.toNat +
  2 ^ 51 * i.op1Fp.toNat +
  2 ^ 52 * i.op1Ap.toNat +
  2 ^ 53 * i.resAdd.toNat +
  2 ^ 54 * i.resMul.toNat +
  2 ^ 55 * i.pcJumpAbs.toNat +
  2 ^ 56 * i.pcJumpRel.toNat +
  2 ^ 57 * i.pcJnz.toNat +
  2 ^ 58 * i.apAdd.toNat +
  2 ^ 59 * i.apAdd1.toNat +
  2 ^ 60 * i.opcodeCall.toNat +
  2 ^ 61 * i.opcodeRet.toNat +
  2 ^ 62 * i.opcodeAssertEq.toNat

/-- Every Cairo machine instruction encodes to a 63-bit natural number `< 2 ^ 63`. -/
public theorem Instruction.toNat_lt (i : Instruction) : i.toNat < 2 ^ 63 := by
  unfold Instruction.toNat
  have h0 := i.offDst.isLt
  have h1 := i.offOp0.isLt
  have h2 := i.offOp1.isLt
  have hb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := hb i.dstReg; have := hb i.op0Reg; have := hb i.op1Imm
  have := hb i.op1Fp; have := hb i.op1Ap; have := hb i.resAdd
  have := hb i.resMul; have := hb i.pcJumpAbs; have := hb i.pcJumpRel
  have := hb i.pcJnz; have := hb i.apAdd; have := hb i.apAdd1
  have := hb i.opcodeCall; have := hb i.opcodeRet; have := hb i.opcodeAssertEq
  omega

private lemma bool_toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The 63-bit instruction encoding `Instruction.toNat` is injective. -/
public theorem Instruction.toNat_injective : Function.Injective Instruction.toNat := by
  intro i j hij
  unfold Instruction.toNat at hij
  have h0i := i.offDst.isLt; have h0j := j.offDst.isLt
  have h1i := i.offOp0.isLt; have h1j := j.offOp0.isLt
  have h2i := i.offOp1.isLt; have h2j := j.offOp1.isLt
  have hb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := hb i.dstReg; have := hb j.dstReg
  have := hb i.op0Reg; have := hb j.op0Reg
  have := hb i.op1Imm; have := hb j.op1Imm
  have := hb i.op1Fp; have := hb j.op1Fp
  have := hb i.op1Ap; have := hb j.op1Ap
  have := hb i.resAdd; have := hb j.resAdd
  have := hb i.resMul; have := hb j.resMul
  have := hb i.pcJumpAbs; have := hb j.pcJumpAbs
  have := hb i.pcJumpRel; have := hb j.pcJumpRel
  have := hb i.pcJnz; have := hb j.pcJnz
  have := hb i.apAdd; have := hb j.apAdd
  have := hb i.apAdd1; have := hb j.apAdd1
  have := hb i.opcodeCall; have := hb j.opcodeCall
  have := hb i.opcodeRet; have := hb j.opcodeRet
  have := hb i.opcodeAssertEq; have := hb j.opcodeAssertEq
  ext
  · omega
  · omega
  · omega
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)
  · exact bool_toNat_inj (by omega)

/-- Over any field of characteristic `0` or `> 2 ^ 63`, distinct Cairo instructions map to
distinct field elements. -/
public theorem Instruction.natCast_toNat_injective {F : Type*} [Field F]
    (hchar : ringChar F = 0 ∨ 2 ^ 63 < ringChar F) :
    Function.Injective (fun i : Instruction ↦ (i.toNat : F)) := by
  intro i j hij
  dsimp only at hij
  apply Instruction.toNat_injective
  have hi := i.toNat_lt
  have hj := j.toNat_lt
  rcases le_total i.toNat j.toNat with hle | hle
  · have hsub : ((j.toNat - i.toNat : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hle, hij, sub_self]
    have hdvd : ringChar F ∣ j.toNat - i.toNat := (ringChar.spec F _).mp hsub
    rcases hchar with h0 | hgt
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · by_contra hne
      have hpos : 0 < j.toNat - i.toNat := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
  · have hsub : ((i.toNat - j.toNat : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hle, hij, sub_self]
    have hdvd : ringChar F ∣ i.toNat - j.toNat := (ringChar.spec F _).mp hsub
    rcases hchar with h0 | hgt
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · by_contra hne
      have hpos : 0 < i.toNat - j.toNat := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega

/-- Program-counter increment by instruction size (`2` if immediate operand is present, else `1`).
-/
@[expose] def bumpPc {F : Type*} [Ring F] (s : RegisterState F) (op1Imm : Bool) : F :=
  s.pc + if op1Imm then 2 else 1

/-- `bumpPc` with an immediate word advances `pc` by `2`. -/
@[simp]
public theorem bumpPc_true {F : Type*} [Ring F] (s : RegisterState F) :
    bumpPc s true = s.pc + 2 := rfl

/-- `bumpPc` without an immediate word advances `pc` by `1`. -/
@[simp]
public theorem bumpPc_false {F : Type*} [Ring F] (s : RegisterState F) :
    bumpPc s false = s.pc + 1 := rfl

/-- Jump target calculation: absolute (`v`) if `jumpAbs` is `true`, relative (`s.pc + v`)
otherwise. -/
@[expose] def jumpPc {F : Type*} [Ring F] (s : RegisterState F) (jumpAbs : Bool) (v : F) : F :=
  if jumpAbs then v else s.pc + v

/-- Absolute jump target equals `v`. -/
@[simp]
public theorem jumpPc_true {F : Type*} [Ring F] (s : RegisterState F) (v : F) :
    jumpPc s true v = v := rfl

/-- Relative jump target equals `s.pc + v`. -/
@[simp]
public theorem jumpPc_false {F : Type*} [Ring F] (s : RegisterState F) (v : F) :
    jumpPc s false v = s.pc + v := rfl

/-- Optional `op1` address decoded from an instruction's `op1` addressing flags. Ill-formed flag
combinations return `none` (resulting in nondeterministic transitions per `main.tex:261-265`). -/
def Instruction.op1Val {F : Type*} [Ring F] (i : Instruction) (mem : F → F)
    (s : RegisterState F) (op0 : F) : Option F :=
  match i.op1Imm, i.op1Fp, i.op1Ap with
  | true, false, false => some (mem (s.pc + biasedOffset i.offOp1))
  | false, true, false => some (mem (s.fp + biasedOffset i.offOp1))
  | false, false, true => some (mem (s.ap + biasedOffset i.offOp1))
  | false, false, false => some (mem (op0 + biasedOffset i.offOp1))
  | _, _, _ => none

/-- Optional `res` value decoded from an instruction's `res` and `pcJnz` flags. -/
def Instruction.resVal {F : Type*} [Ring F] (i : Instruction) (op0 : F)
    (op1 : Option F) : Option F :=
  if i.pcJnz then none
  else
    match i.resAdd, i.resMul, op1 with
    | false, false, some v => some v
    | true, false, some v => some (op0 + v)
    | false, true, some v => some (op0 * v)
    | _, _, _ => none

/-- Small-step transition relation for a single decoded Cairo machine instruction `i`
(`main.tex:254-265, 413-418`). Ill-formed flag combinations leave the corresponding component
unconstrained (nondeterministic); failed `assert_eq` or `call` memory checks yield no successor. -/
public def Instruction.nextState {F : Type*} [Field F] (i : Instruction) (mem : F → F)
    (s t : RegisterState F) : Prop :=
  let dst := mem ((if i.dstReg then s.fp else s.ap) + biasedOffset i.offDst)
  let op0 := mem ((if i.op0Reg then s.fp else s.ap) + biasedOffset i.offOp0)
  let op1 := i.op1Val mem s op0
  let res := i.resVal op0 op1
  let pcSpec : Prop :=
    match i.pcJumpAbs, i.pcJumpRel, i.pcJnz with
    | false, false, false => t.pc = bumpPc s i.op1Imm
    | true, false, false => res.elim True (fun r ↦ t.pc = r)
    | false, true, false => res.elim True (fun r ↦ t.pc = s.pc + r)
    | false, false, true =>
      (dst = 0 → t.pc = bumpPc s i.op1Imm) ∧
      (dst ≠ 0 → op1.elim True (fun v ↦ t.pc = s.pc + v))
    | _, _, _ => True
  let apSpec : Prop :=
    match i.opcodeCall, i.apAdd, i.apAdd1 with
    | false, false, false => t.ap = s.ap
    | false, true, false => res.elim True (fun r ↦ t.ap = s.ap + r)
    | false, false, true => t.ap = s.ap + 1
    | true, false, false => t.ap = s.ap + 2
    | _, _, _ => True
  let fpSpec : Prop :=
    match i.opcodeCall, i.opcodeRet, i.opcodeAssertEq with
    | false, false, false => t.fp = s.fp
    | true, false, false => t.fp = s.ap + 2
    | false, true, false => t.fp = dst
    | false, false, true => t.fp = s.fp
    | _, _, _ => True
  let opcodeSpec : Prop :=
    match i.opcodeCall, i.opcodeRet, i.opcodeAssertEq with
    | true, false, false => op0 = bumpPc s i.op1Imm ∧ dst = s.fp
    | false, true, false => True
    | false, false, true => res.elim True (fun r ↦ dst = r)
    | false, false, false => True
    | _, _, _ => True
  pcSpec ∧ apSpec ∧ fpSpec ∧ opcodeSpec

/-- The Cairo CPU next-state relation `next_state mem s t` (`main.tex:256-265`): there exists a
machine instruction stored at `mem s.pc` whose transition takes `s` to `t`. -/
public def nextState {F : Type*} [Field F] (mem : F → F) (s t : RegisterState F) : Prop :=
  ∃ i : Instruction, mem s.pc = (i.toNat : F) ∧ i.nextState mem s t

/-- When `mem s.pc` holds the encoding of `i` over a field of characteristic `0` or `> 2 ^ 63`,
`nextState mem s t` is equivalent to `i.nextState mem s t`. -/
public theorem nextState_iff_of_mem_pc {F : Type*} [Field F]
    (hchar : ringChar F = 0 ∨ 2 ^ 63 < ringChar F)
    (mem : F → F) (s t : RegisterState F) (i : Instruction)
    (hmem : mem s.pc = (i.toNat : F)) :
    nextState mem s t ↔ i.nextState mem s t := by
  constructor
  · rintro ⟨j, hj, hstep⟩
    have hij : j = i := Instruction.natCast_toNat_injective hchar (hj.symm.trans hmem)
    exact hij ▸ hstep
  · intro hstep
    exact ⟨i, hmem, hstep⟩

/-! ### Assembly Instruction Constructors and Small-Step Theorems -/

/-- Specification of the destination operand `[ap + off]` or `[fp + off]`. -/
public inductive DstSpec where
  /-- Destination operand `[ap + off]`. -/
  | apPlus (off : Fin (2 ^ 16))
  /-- Destination operand `[fp + off]`. -/
  | fpPlus (off : Fin (2 ^ 16))
  deriving DecidableEq

/-- Specification of operand `op0`: `[ap + off]` or `[fp + off]`. -/
public inductive Op0Spec where
  /-- Operand `op0 = [ap + off]`. -/
  | apPlus (off : Fin (2 ^ 16))
  /-- Operand `op0 = [fp + off]`. -/
  | fpPlus (off : Fin (2 ^ 16))
  deriving DecidableEq

/-- Specification of operand `op1`: double-dereference `[op0 + off]`, immediate `[pc + 1]`,
`[fp + off]`, or `[ap + off]`. -/
public inductive Op1Spec where
  /-- Double-dereference operand `[[op0_addr] + off]`. -/
  | memOp0Plus (off : Fin (2 ^ 16))
  /-- Immediate operand `[pc + 1]`. -/
  | imm
  /-- Frame-pointer-relative operand `[fp + off]`. -/
  | memFpPlus (off : Fin (2 ^ 16))
  /-- Allocation-pointer-relative operand `[ap + off]`. -/
  | memApPlus (off : Fin (2 ^ 16))
  deriving DecidableEq

/-- Specification of `res`: bare `op1`, `op0 + op1`, or `op0 * op1`. -/
public inductive ResSpec where
  /-- Result equal to `op1`. -/
  | op1 (o : Op1Spec)
  /-- Result equal to `op0 + op1`. -/
  | add (o : Op1Spec)
  /-- Result equal to `op0 * op1`. -/
  | mul (o : Op1Spec)
  deriving DecidableEq

/-- Extract the `op1` specification from a `ResSpec`. -/
@[expose] def ResSpec.toOp1 : ResSpec → Op1Spec
  | .op1 o => o
  | .add o => o
  | .mul o => o

/-- `toOp1` of `ResSpec.op1 o` is `o`. -/
@[simp] public theorem ResSpec.toOp1_op1 (o : Op1Spec) : (ResSpec.op1 o).toOp1 = o := rfl

/-- `toOp1` of `ResSpec.add o` is `o`. -/
@[simp] public theorem ResSpec.toOp1_add (o : Op1Spec) : (ResSpec.add o).toOp1 = o := rfl

/-- `toOp1` of `ResSpec.mul o` is `o`. -/
@[simp] public theorem ResSpec.toOp1_mul (o : Op1Spec) : (ResSpec.mul o).toOp1 = o := rfl

/-- Whether an `Op1Spec` uses an immediate word at `pc + 1`. -/
@[expose] def Op1Spec.op1Imm : Op1Spec → Bool
  | .imm => true
  | _ => false

/-- `Op1Spec.imm` uses an immediate word. -/
@[simp] public theorem Op1Spec.op1Imm_imm : Op1Spec.imm.op1Imm = true := rfl

/-- `Op1Spec.memOp0Plus` does not use an immediate word. -/
@[simp] public theorem Op1Spec.op1Imm_memOp0Plus (off : Fin (2 ^ 16)) :
    (Op1Spec.memOp0Plus off).op1Imm = false := rfl

/-- `Op1Spec.memFpPlus` does not use an immediate word. -/
@[simp] public theorem Op1Spec.op1Imm_memFpPlus (off : Fin (2 ^ 16)) :
    (Op1Spec.memFpPlus off).op1Imm = false := rfl

/-- `Op1Spec.memApPlus` does not use an immediate word. -/
@[simp] public theorem Op1Spec.op1Imm_memApPlus (off : Fin (2 ^ 16)) :
    (Op1Spec.memApPlus off).op1Imm = false := rfl

/-- Biased 16-bit offset of an `Op1Spec`. -/
@[expose] def Op1Spec.off : Op1Spec → Fin (2 ^ 16)
  | .memOp0Plus off => off
  | .imm => ofSigned16 1
  | .memFpPlus off => off
  | .memApPlus off => off

/-- Whether an `Op1Spec` is frame-pointer relative. -/
@[expose] def Op1Spec.op1Fp : Op1Spec → Bool
  | .memFpPlus _ => true
  | _ => false

/-- Whether an `Op1Spec` is allocation-pointer relative. -/
@[expose] def Op1Spec.op1Ap : Op1Spec → Bool
  | .memApPlus _ => true
  | _ => false

/-- Base register flag of a `DstSpec` (`true` for `fp`, `false` for `ap`). -/
@[expose] def DstSpec.reg : DstSpec → Bool
  | .apPlus _ => false
  | .fpPlus _ => true

/-- Biased 16-bit offset of a `DstSpec`. -/
@[expose] def DstSpec.off : DstSpec → Fin (2 ^ 16)
  | .apPlus off => off
  | .fpPlus off => off

/-- Base register flag of an `Op0Spec` (`true` for `fp`, `false` for `ap`). -/
@[expose] def Op0Spec.reg : Op0Spec → Bool
  | .apPlus _ => false
  | .fpPlus _ => true

/-- Biased 16-bit offset of an `Op0Spec`. -/
@[expose] def Op0Spec.off : Op0Spec → Fin (2 ^ 16)
  | .apPlus off => off
  | .fpPlus off => off

/-- Whether a `ResSpec` is an addition. -/
@[expose] def ResSpec.resAdd : ResSpec → Bool
  | .add _ => true
  | _ => false

/-- Whether a `ResSpec` is a multiplication. -/
@[expose] def ResSpec.resMul : ResSpec → Bool
  | .mul _ => true
  | _ => false

/-- Evaluate a `DstSpec` against memory `mem` and register state `s`. -/
@[expose] def computeDst {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F) :
    DstSpec → F
  | .apPlus off => mem (s.ap + biasedOffset off)
  | .fpPlus off => mem (s.fp + biasedOffset off)

/-- Evaluation of `DstSpec.apPlus`. -/
@[simp]
public theorem computeDst_apPlus {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (off : Fin (2 ^ 16)) :
    computeDst mem s (.apPlus off) = mem (s.ap + biasedOffset off) := rfl

/-- Evaluation of `DstSpec.fpPlus`. -/
@[simp]
public theorem computeDst_fpPlus {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (off : Fin (2 ^ 16)) :
    computeDst mem s (.fpPlus off) = mem (s.fp + biasedOffset off) := rfl

/-- Evaluate an `Op0Spec` against memory `mem` and register state `s`. -/
@[expose] def computeOp0 {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F) :
    Op0Spec → F
  | .apPlus off => mem (s.ap + biasedOffset off)
  | .fpPlus off => mem (s.fp + biasedOffset off)

/-- Evaluation of `Op0Spec.apPlus`. -/
@[simp]
public theorem computeOp0_apPlus {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (off : Fin (2 ^ 16)) :
    computeOp0 mem s (.apPlus off) = mem (s.ap + biasedOffset off) := rfl

/-- Evaluation of `Op0Spec.fpPlus`. -/
@[simp]
public theorem computeOp0_fpPlus {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (off : Fin (2 ^ 16)) :
    computeOp0 mem s (.fpPlus off) = mem (s.fp + biasedOffset off) := rfl

/-- Evaluate an `Op1Spec` against memory `mem`, register state `s`, and `op0`. -/
@[expose] def computeOp1 {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) : Op1Spec → F
  | .memOp0Plus off => mem (computeOp0 mem s op0 + biasedOffset off)
  | .imm => mem (s.pc + 1)
  | .memFpPlus off => mem (s.fp + biasedOffset off)
  | .memApPlus off => mem (s.ap + biasedOffset off)

/-- Evaluation of `Op1Spec.memOp0Plus`. -/
@[simp]
public theorem computeOp1_memOp0Plus {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) (off : Fin (2 ^ 16)) :
    computeOp1 mem s op0 (.memOp0Plus off) = mem (computeOp0 mem s op0 + biasedOffset off) := rfl

/-- Evaluation of `Op1Spec.imm`. -/
@[simp]
public theorem computeOp1_imm {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) :
    computeOp1 mem s op0 .imm = mem (s.pc + 1) := rfl

/-- Evaluation of `Op1Spec.memFpPlus`. -/
@[simp]
public theorem computeOp1_memFpPlus {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) (off : Fin (2 ^ 16)) :
    computeOp1 mem s op0 (.memFpPlus off) = mem (s.fp + biasedOffset off) := rfl

/-- Evaluation of `Op1Spec.memApPlus`. -/
@[simp]
public theorem computeOp1_memApPlus {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) (off : Fin (2 ^ 16)) :
    computeOp1 mem s op0 (.memApPlus off) = mem (s.ap + biasedOffset off) := rfl

/-- Evaluate a `ResSpec` against memory `mem`, register state `s`, and `op0`. -/
@[expose] def computeRes {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) : ResSpec → F
  | .op1 o => computeOp1 mem s op0 o
  | .add o => computeOp0 mem s op0 + computeOp1 mem s op0 o
  | .mul o => computeOp0 mem s op0 * computeOp1 mem s op0 o

/-- Evaluation of `ResSpec.op1`. -/
@[simp]
public theorem computeRes_op1 {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) (o : Op1Spec) :
    computeRes mem s op0 (.op1 o) = computeOp1 mem s op0 o := rfl

/-- Evaluation of `ResSpec.add`. -/
@[simp]
public theorem computeRes_add {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) (o : Op1Spec) :
    computeRes mem s op0 (.add o) = computeOp0 mem s op0 + computeOp1 mem s op0 o := rfl

/-- Evaluation of `ResSpec.mul`. -/
@[simp]
public theorem computeRes_mul {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F)
    (op0 : Op0Spec) (o : Op1Spec) :
    computeRes mem s op0 (.mul o) = computeOp0 mem s op0 * computeOp1 mem s op0 o := rfl

/-- Construct a Cairo `call` instruction (absolute if `callAbs = true`, relative otherwise)
(`main.tex:413`). -/
@[expose] def callInstr (callAbs : Bool) (res : ResSpec) : Instruction where
  offDst := ofSigned16 0
  offOp0 := ofSigned16 1
  offOp1 := res.toOp1.off
  dstReg := false
  op0Reg := false
  op1Imm := res.toOp1.op1Imm
  op1Fp := res.toOp1.op1Fp
  op1Ap := res.toOp1.op1Ap
  resAdd := res.resAdd
  resMul := res.resMul
  pcJumpAbs := callAbs
  pcJumpRel := !callAbs
  pcJnz := false
  apAdd := false
  apAdd1 := false
  opcodeCall := true
  opcodeRet := false
  opcodeAssertEq := false

/-- Construct the Cairo `ret` instruction (`pc' = [fp - 1]`, `fp' = [fp - 2]`). -/
@[expose] def retInstr : Instruction where
  offDst := ofSigned16 (-2)
  offOp0 := ofSigned16 (-1)
  offOp1 := ofSigned16 (-1)
  dstReg := true
  op0Reg := true
  op1Imm := false
  op1Fp := true
  op1Ap := false
  resAdd := false
  resMul := false
  pcJumpAbs := true
  pcJumpRel := false
  pcJnz := false
  apAdd := false
  apAdd1 := false
  opcodeCall := false
  opcodeRet := true
  opcodeAssertEq := false

/-- Construct a Cairo `assert_eq` instruction (`dst = res`, optionally incrementing `ap`). -/
@[expose] def assertEqInstr (dst : DstSpec) (op0 : Op0Spec) (res : ResSpec)
    (apInc : Bool) : Instruction where
  offDst := dst.off
  offOp0 := op0.off
  offOp1 := res.toOp1.off
  dstReg := dst.reg
  op0Reg := op0.reg
  op1Imm := res.toOp1.op1Imm
  op1Fp := res.toOp1.op1Fp
  op1Ap := res.toOp1.op1Ap
  resAdd := res.resAdd
  resMul := res.resMul
  pcJumpAbs := false
  pcJumpRel := false
  pcJnz := false
  apAdd := false
  apAdd1 := apInc
  opcodeCall := false
  opcodeRet := false
  opcodeAssertEq := true

/-- Construct a Cairo relative jump instruction (`jmp rel res`, optionally incrementing `ap`). -/
@[expose] def jmpRelInstr (op0 : Op0Spec) (res : ResSpec) (apInc : Bool) : Instruction where
  offDst := ofSigned16 0
  offOp0 := op0.off
  offOp1 := res.toOp1.off
  dstReg := false
  op0Reg := op0.reg
  op1Imm := res.toOp1.op1Imm
  op1Fp := res.toOp1.op1Fp
  op1Ap := res.toOp1.op1Ap
  resAdd := res.resAdd
  resMul := res.resMul
  pcJumpAbs := false
  pcJumpRel := true
  pcJnz := false
  apAdd := false
  apAdd1 := apInc
  opcodeCall := false
  opcodeRet := false
  opcodeAssertEq := false

/-- Construct a Cairo conditional jump instruction (`jmp rel op1 if dst != 0`). -/
@[expose] def jnzInstr (dst : DstSpec) (op0 : Op0Spec) (op1 : Op1Spec)
    (apInc : Bool) : Instruction where
  offDst := dst.off
  offOp0 := op0.off
  offOp1 := op1.off
  dstReg := dst.reg
  op0Reg := op0.reg
  op1Imm := op1.op1Imm
  op1Fp := op1.op1Fp
  op1Ap := op1.op1Ap
  resAdd := false
  resMul := false
  pcJumpAbs := false
  pcJumpRel := false
  pcJnz := true
  apAdd := false
  apAdd1 := apInc
  opcodeCall := false
  opcodeRet := false
  opcodeAssertEq := false

/-- Construct a Cairo `ap += res` instruction. -/
@[expose] def apAddInstr (op0 : Op0Spec) (res : ResSpec) : Instruction where
  offDst := ofSigned16 0
  offOp0 := op0.off
  offOp1 := res.toOp1.off
  dstReg := false
  op0Reg := op0.reg
  op1Imm := res.toOp1.op1Imm
  op1Fp := res.toOp1.op1Fp
  op1Ap := res.toOp1.op1Ap
  resAdd := res.resAdd
  resMul := res.resMul
  pcJumpAbs := false
  pcJumpRel := false
  pcJnz := false
  apAdd := true
  apAdd1 := false
  opcodeCall := false
  opcodeRet := false
  opcodeAssertEq := false

private lemma biasedOffset_zero {F : Type*} [Ring F] :
    (biasedOffset (ofSigned16 0) : F) = 0 := by
  simpa using biasedOffset_ofSigned16 (F := F) (z := 0) (by norm_num) (by norm_num)

private lemma biasedOffset_one {F : Type*} [Ring F] :
    (biasedOffset (ofSigned16 1) : F) = 1 := by
  simpa using biasedOffset_ofSigned16 (F := F) (z := 1) (by norm_num) (by norm_num)

private lemma biasedOffset_neg_one {F : Type*} [Ring F] :
    (biasedOffset (ofSigned16 (-1)) : F) = -1 := by
  simpa using biasedOffset_ofSigned16 (F := F) (z := -1) (by norm_num) (by norm_num)

private lemma biasedOffset_neg_two {F : Type*} [Ring F] :
    (biasedOffset (ofSigned16 (-2)) : F) = -2 := by
  simpa using biasedOffset_ofSigned16 (F := F) (z := -2) (by norm_num) (by norm_num)

private lemma op1Val_of_spec {F : Type*} [Ring F] (i : Instruction) (mem : F → F)
    (s : RegisterState F) (op0 : Op0Spec) (o : Op1Spec)
    (hoff : i.offOp1 = o.off) (himm : i.op1Imm = o.op1Imm)
    (hfp : i.op1Fp = o.op1Fp) (hap : i.op1Ap = o.op1Ap) :
    i.op1Val mem s (computeOp0 mem s op0) = some (computeOp1 mem s op0 o) := by
  unfold Instruction.op1Val
  rw [hoff, himm, hfp, hap]
  cases o with
  | memOp0Plus off => simp [Op1Spec.off, Op1Spec.op1Imm, Op1Spec.op1Fp, Op1Spec.op1Ap, computeOp1]
  | imm =>
    simp [Op1Spec.off, Op1Spec.op1Imm, Op1Spec.op1Fp, Op1Spec.op1Ap, computeOp1, biasedOffset_one]
  | memFpPlus off => simp [Op1Spec.off, Op1Spec.op1Imm, Op1Spec.op1Fp, Op1Spec.op1Ap, computeOp1]
  | memApPlus off => simp [Op1Spec.off, Op1Spec.op1Imm, Op1Spec.op1Fp, Op1Spec.op1Ap, computeOp1]

private lemma resVal_of_spec {F : Type*} [Ring F] (i : Instruction) (mem : F → F)
    (s : RegisterState F) (op0 : Op0Spec) (res : ResSpec)
    (hjnz : i.pcJnz = false) (hadd : i.resAdd = res.resAdd) (hmul : i.resMul = res.resMul)
    (hop1 : i.op1Val mem s (computeOp0 mem s op0) = some (computeOp1 mem s op0 res.toOp1)) :
    i.resVal (computeOp0 mem s op0) (i.op1Val mem s (computeOp0 mem s op0)) =
      some (computeRes mem s op0 res) := by
  unfold Instruction.resVal
  rw [hjnz, hadd, hmul, hop1]
  cases res with
  | op1 o => simp [ResSpec.resAdd, ResSpec.resMul, ResSpec.toOp1, computeRes]
  | add o => simp [ResSpec.resAdd, ResSpec.resMul, ResSpec.toOp1, computeRes]
  | mul o => simp [ResSpec.resAdd, ResSpec.resMul, ResSpec.toOp1, computeRes]

/-- Small-step semantics of the Cairo `call` instruction (`main.tex:410-418`,
`theorem next_state_call`). -/
public theorem nextState_call {F : Type*} [Field F] (mem : F → F)
    (s t : RegisterState F) (res : ResSpec) (callAbs : Bool) :
    (callInstr callAbs res).nextState mem s t ↔
      (t.pc = jumpPc s callAbs (computeRes mem s (Op0Spec.apPlus (ofSigned16 1)) res) ∧
        t.ap = s.ap + 2 ∧
        t.fp = s.ap + 2 ∧
        mem (s.ap + 1) = bumpPc s res.toOp1.op1Imm ∧
        mem s.ap = s.fp) := by
  unfold Instruction.nextState
  have hdst :
      mem ((if (callInstr callAbs res).dstReg then s.fp else s.ap) +
        biasedOffset (callInstr callAbs res).offDst) = mem s.ap := by
    simp [callInstr, biasedOffset_zero]
  have hop0 :
      mem ((if (callInstr callAbs res).op0Reg then s.fp else s.ap) +
        biasedOffset (callInstr callAbs res).offOp0) =
      computeOp0 mem s (Op0Spec.apPlus (ofSigned16 1)) := by
    simp [callInstr, computeOp0]
  have hop0_val : computeOp0 mem s (Op0Spec.apPlus (ofSigned16 1)) = mem (s.ap + 1) := by
    simp [computeOp0, biasedOffset_one]
  have hop1 := op1Val_of_spec (callInstr callAbs res) mem s (Op0Spec.apPlus (ofSigned16 1))
    res.toOp1 rfl rfl rfl rfl
  have hres := resVal_of_spec (callInstr callAbs res) mem s (Op0Spec.apPlus (ofSigned16 1))
    res rfl rfl rfl hop1
  dsimp only
  rw [hdst, hop0, hres]
  cases callAbs <;> simp [callInstr, jumpPc, hop0_val]

/-- Small-step semantics of the Cairo `ret` instruction. -/
public theorem nextState_ret {F : Type*} [Field F] (mem : F → F)
    (s t : RegisterState F) :
    retInstr.nextState mem s t ↔
      (t.pc = mem (s.fp - 1) ∧ t.ap = s.ap ∧ t.fp = mem (s.fp - 2)) := by
  unfold Instruction.nextState Instruction.resVal Instruction.op1Val
  simp only [retInstr, Bool.false_eq_true, ↓reduceIte, biasedOffset_neg_two, biasedOffset_neg_one,
    Option.elim_some, and_true, ← sub_eq_add_neg]

/-- Small-step semantics of the Cairo `assert_eq` instruction. -/
public theorem nextState_assertEq {F : Type*} [Field F] (mem : F → F)
    (s t : RegisterState F) (dst : DstSpec) (op0 : Op0Spec) (res : ResSpec) (apInc : Bool) :
    (assertEqInstr dst op0 res apInc).nextState mem s t ↔
      (t.pc = bumpPc s res.toOp1.op1Imm ∧
        t.ap = (if apInc then s.ap + 1 else s.ap) ∧
        t.fp = s.fp ∧
        computeDst mem s dst = computeRes mem s op0 res) := by
  unfold Instruction.nextState
  have hdst :
      mem ((if (assertEqInstr dst op0 res apInc).dstReg then s.fp else s.ap) +
        biasedOffset (assertEqInstr dst op0 res apInc).offDst) = computeDst mem s dst := by
    cases dst <;> simp [assertEqInstr, DstSpec.reg, DstSpec.off, computeDst]
  have hop0 :
      mem ((if (assertEqInstr dst op0 res apInc).op0Reg then s.fp else s.ap) +
        biasedOffset (assertEqInstr dst op0 res apInc).offOp0) = computeOp0 mem s op0 := by
    cases op0 <;> simp [assertEqInstr, Op0Spec.reg, Op0Spec.off, computeOp0]
  have hop1 := op1Val_of_spec (assertEqInstr dst op0 res apInc) mem s op0 res.toOp1
    rfl rfl rfl rfl
  have hres := resVal_of_spec (assertEqInstr dst op0 res apInc) mem s op0 res
    rfl rfl rfl hop1
  dsimp only
  rw [hdst, hop0, hres]
  cases apInc <;> simp [assertEqInstr]

/-- Small-step semantics of the Cairo relative jump instruction `jmp rel`. -/
public theorem nextState_jmpRel {F : Type*} [Field F] (mem : F → F)
    (s t : RegisterState F) (op0 : Op0Spec) (res : ResSpec) (apInc : Bool) :
    (jmpRelInstr op0 res apInc).nextState mem s t ↔
      (t.pc = s.pc + computeRes mem s op0 res ∧
        t.ap = (if apInc then s.ap + 1 else s.ap) ∧
        t.fp = s.fp) := by
  unfold Instruction.nextState
  have hop0 :
      mem ((if (jmpRelInstr op0 res apInc).op0Reg then s.fp else s.ap) +
        biasedOffset (jmpRelInstr op0 res apInc).offOp0) = computeOp0 mem s op0 := by
    cases op0 <;> simp [jmpRelInstr, Op0Spec.reg, Op0Spec.off, computeOp0]
  have hop1 := op1Val_of_spec (jmpRelInstr op0 res apInc) mem s op0 res.toOp1 rfl rfl rfl rfl
  have hres := resVal_of_spec (jmpRelInstr op0 res apInc) mem s op0 res rfl rfl rfl hop1
  dsimp only
  rw [hop0, hres]
  cases apInc <;> simp [jmpRelInstr]

/-- Small-step semantics of the Cairo conditional jump instruction `jnz`. -/
public theorem nextState_jnz {F : Type*} [Field F] (mem : F → F)
    (s t : RegisterState F) (dst : DstSpec) (op0 : Op0Spec) (op1 : Op1Spec) (apInc : Bool) :
    (jnzInstr dst op0 op1 apInc).nextState mem s t ↔
      ((computeDst mem s dst = 0 → t.pc = bumpPc s op1.op1Imm) ∧
        (computeDst mem s dst ≠ 0 → t.pc = s.pc + computeOp1 mem s op0 op1) ∧
        t.ap = (if apInc then s.ap + 1 else s.ap) ∧
        t.fp = s.fp) := by
  unfold Instruction.nextState
  have hdst :
      mem ((if (jnzInstr dst op0 op1 apInc).dstReg then s.fp else s.ap) +
        biasedOffset (jnzInstr dst op0 op1 apInc).offDst) = computeDst mem s dst := by
    cases dst <;> simp [jnzInstr, DstSpec.reg, DstSpec.off, computeDst]
  have hop0 :
      mem ((if (jnzInstr dst op0 op1 apInc).op0Reg then s.fp else s.ap) +
        biasedOffset (jnzInstr dst op0 op1 apInc).offOp0) = computeOp0 mem s op0 := by
    cases op0 <;> simp [jnzInstr, Op0Spec.reg, Op0Spec.off, computeOp0]
  have hop1 := op1Val_of_spec (jnzInstr dst op0 op1 apInc) mem s op0 op1 rfl rfl rfl rfl
  dsimp only
  rw [hdst, hop0, hop1]
  cases apInc <;> simp [jnzInstr, and_assoc]

/-- Small-step semantics of the Cairo `ap += res` instruction. -/
public theorem nextState_apAdd {F : Type*} [Field F] (mem : F → F)
    (s t : RegisterState F) (op0 : Op0Spec) (res : ResSpec) :
    (apAddInstr op0 res).nextState mem s t ↔
      (t.pc = bumpPc s res.toOp1.op1Imm ∧
        t.ap = s.ap + computeRes mem s op0 res ∧
        t.fp = s.fp) := by
  unfold Instruction.nextState
  have hop0 :
      mem ((if (apAddInstr op0 res).op0Reg then s.fp else s.ap) +
        biasedOffset (apAddInstr op0 res).offOp0) = computeOp0 mem s op0 := by
    cases op0 <;> simp [apAddInstr, Op0Spec.reg, Op0Spec.off, computeOp0]
  have hop1 := op1Val_of_spec (apAddInstr op0 res) mem s op0 res.toOp1 rfl rfl rfl rfl
  have hres := resVal_of_spec (apAddInstr op0 res) mem s op0 res rfl rfl rfl hop1
  dsimp only
  rw [hop0, hres]
  simp [apAddInstr]

/-! ### Halting Traces, `ensures`, and `ensuresb` -/

/-- The canonical Cairo halting instruction `jmp rel [pc + 1]` (paired with immediate `0`, forming
the self-loop `jmp rel 0` per `main.tex:266-267`). -/
@[expose] def haltInstr : Instruction :=
  jmpRelInstr (Op0Spec.apPlus (ofSigned16 0)) (ResSpec.op1 Op1Spec.imm) false

/-- A register state `s` is halting if `mem s.pc` stores `jmp rel [pc + 1]` with immediate `0`. -/
public def isHaltingState {F : Type*} [Ring F] (mem : F → F) (s : RegisterState F) : Prop :=
  mem s.pc = (haltInstr.toNat : F) ∧ mem (s.pc + 1) = 0

/-- Every halting state is a fixed point of `nextState` (an infinite self-loop). -/
public theorem nextState_self_of_isHaltingState {F : Type*} [Field F] {mem : F → F}
    {s : RegisterState F} (h : isHaltingState mem s) :
    nextState mem s s := by
  refine ⟨haltInstr, h.1, ?_⟩
  rw [haltInstr, nextState_jmpRel]
  simp [computeRes, computeOp1, h.2]

/-- If `mem s.pc` holds an instruction distinct from `haltInstr` over a field of characteristic `0`
or `> 2 ^ 63`, then `s` is not a halting state. -/
public theorem not_isHaltingState_of_mem_pc {F : Type*} [Field F]
    (hchar : ringChar F = 0 ∨ 2 ^ 63 < ringChar F)
    {mem : F → F} {s : RegisterState F} {i : Instruction}
    (hmem : mem s.pc = (i.toNat : F)) (hne : i ≠ haltInstr) :
    ¬ isHaltingState mem s := by
  rintro ⟨hhalt, _⟩
  exact hne (Instruction.natCast_toNat_injective hchar (hmem.symm.trans hhalt))

/-- A finite execution trace `exec : Fin (n + 1) → RegisterState F` respects `nextState` at every
step. -/
public def isTrace {F : Type*} [Field F] (mem : F → F) {n : ℕ}
    (exec : Fin (n + 1) → RegisterState F) : Prop :=
  ∀ i : Fin n, nextState mem (exec i.castSucc) (exec i.succ)

/-- A halting execution trace is a valid trace whose final state is halting (`main.tex:286`). -/
public def isHaltingTrace {F : Type*} [Field F] (mem : F → F) {n : ℕ}
    (exec : Fin (n + 1) → RegisterState F) : Prop :=
  isTrace mem exec ∧ isHaltingState mem (exec (Fin.last n))

/-- The Cairo partial-correctness predicate `ensures` (`main.tex:283-288`): every halting trace
starting at `σ` reaches some index `i` and step lower bound `κ ≤ i` satisfying `P κ (exec i)`. -/
public def ensures {F : Type*} [Field F] (mem : F → F) (σ : RegisterState F)
    (P : ℕ → RegisterState F → Prop) : Prop :=
  ∀ n : ℕ, ∀ exec : Fin (n + 1) → RegisterState F,
    isHaltingTrace mem exec → exec 0 = σ →
      ∃ i : Fin (n + 1), ∃ κ ≤ i.val, P κ (exec i)

/-- The step-bounded partial-correctness predicate `ensuresb` (`main.tex:630-635`): every halting
trace of length at most `b` starting at `σ` reaches a state satisfying `P`. -/
public def ensuresb {F : Type*} [Field F] (b : ℕ) (mem : F → F) (σ : RegisterState F)
    (P : ℕ → RegisterState F → Prop) : Prop :=
  ∀ n ≤ b, ∀ exec : Fin (n + 1) → RegisterState F,
    isHaltingTrace mem exec → exec 0 = σ →
      ∃ i : Fin (n + 1), ∃ κ ≤ i.val, P κ (exec i)

/-- Equivalence of `ensures` and bounded `ensuresb` (`main.tex:630-632`). -/
public theorem ensures_iff_forall_ensuresb {F : Type*} [Field F] (mem : F → F)
    (σ : RegisterState F) (P : ℕ → RegisterState F → Prop) :
    ensures mem σ P ↔ ∀ b : ℕ, ensuresb b mem σ P := by
  constructor
  · intro h b n _ exec htr h0
    exact h n exec htr h0
  · intro h n exec htr h0
    exact h n n le_rfl exec htr h0

/-- Reflexivity: `ensures mem σ P` holds immediately if `P 0 σ` holds. -/
public theorem ensures_of_now {F : Type*} [Field F] {mem : F → F} {σ : RegisterState F}
    {P : ℕ → RegisterState F → Prop} (h : P 0 σ) :
    ensures mem σ P := by
  intro n exec _ h0
  exact ⟨0, 0, le_rfl, h0.symm ▸ h⟩

/-- Monotonicity of `ensures` in the postcondition `P`. -/
public theorem ensures_mono {F : Type*} [Field F] {mem : F → F} {σ : RegisterState F}
    {P Q : ℕ → RegisterState F → Prop}
    (hPQ : ∀ κ τ, P κ τ → Q κ τ) (h : ensures mem σ P) :
    ensures mem σ Q := by
  intro n exec htr h0
  obtain ⟨i, κ, hκ, hP⟩ := h n exec htr h0
  exact ⟨i, κ, hκ, hPQ κ (exec i) hP⟩

/-- Single-step symbolic execution rule for `ensures`: if `σ` is non-halting and every successor `τ`
of `σ` ensures `P (κ + 1) _`, then `σ` ensures `P`. -/
public theorem ensures_of_step {F : Type*} [Field F] {mem : F → F} {σ : RegisterState F}
    {P : ℕ → RegisterState F → Prop}
    (hnh : ¬ isHaltingState mem σ)
    (hstep : ∀ τ, nextState mem σ τ → ensures mem τ (fun κ ρ ↦ P (κ + 1) ρ)) :
    ensures mem σ P := by
  intro n exec ⟨htr, hhalt⟩ h0
  cases n with
  | zero =>
    have : exec (Fin.last 0) = σ := h0
    exact absurd (this ▸ hhalt) hnh
  | succ m =>
    have h01 : nextState mem σ (exec (Fin.succ 0)) := by
      have := htr 0
      simpa [h0] using this
    let tail : Fin (m + 1) → RegisterState F := fun k ↦ exec k.succ
    have htail_tr : isHaltingTrace mem tail := by
      refine ⟨fun k ↦ ?_, ?_⟩
      · dsimp only [tail]
        rw [Fin.succ_castSucc]
        exact htr k.succ
      · dsimp only [tail]
        rw [Fin.succ_last]
        exact hhalt
    obtain ⟨j, κ, hκ, hP⟩ := hstep (exec (Fin.succ 0)) h01 m tail htail_tr rfl
    exact ⟨j.succ, κ + 1, Nat.succ_le_succ hκ, hP⟩

/-- Transitivity (subroutine call composition) for `ensures`, adding the step lower bounds
`κ₁ + κ₂`. -/
public theorem ensures_trans {F : Type*} [Field F] {mem : F → F} {σ : RegisterState F}
    {Q P : ℕ → RegisterState F → Prop}
    (h1 : ensures mem σ Q)
    (h2 : ∀ κ₁ τ, Q κ₁ τ → ensures mem τ (fun κ₂ ρ ↦ P (κ₁ + κ₂) ρ)) :
    ensures mem σ P := by
  intro n exec ⟨htr, hhalt⟩ h0
  obtain ⟨i₁, κ₁, hκ₁, hQ⟩ := h1 n exec ⟨htr, hhalt⟩ h0
  have hi₁_le : i₁.val ≤ n := Nat.le_of_lt_succ i₁.isLt
  let m := n - i₁.val
  let suffix : Fin (m + 1) → RegisterState F := fun k ↦
    exec ⟨i₁.val + k.val, by dsimp only [m]; omega⟩
  have hsuffix_tr : isHaltingTrace mem suffix := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hidx : i₁.val + k.val < n := by dsimp only [m] at k; omega
      have hstep := htr ⟨i₁.val + k.val, hidx⟩
      have hleft : exec (⟨i₁.val + k.val, hidx⟩ : Fin n).castSucc = suffix k.castSucc := rfl
      have hright : exec (⟨i₁.val + k.val, hidx⟩ : Fin n).succ = suffix k.succ := by
        dsimp only [suffix]
        congr 1
      rwa [hleft, hright] at hstep
    · have hlast : suffix (Fin.last m) = exec (Fin.last n) := by
        dsimp only [suffix]
        congr 1
        ext
        simp only [Fin.val_last, m]
        omega
      rwa [hlast]
  have hsuffix0 : suffix 0 = exec i₁ := by
    simp only [suffix, Fin.val_zero, add_zero, Fin.eta]
  obtain ⟨i₂, κ₂, hκ₂, hP⟩ := h2 κ₁ (exec i₁) hQ m suffix hsuffix_tr hsuffix0
  exact ⟨⟨i₁.val + i₂.val, by dsimp only [m] at i₂; omega⟩, κ₁ + κ₂,
    Nat.add_le_add hκ₁ hκ₂, hP⟩

/-- Base case for `ensuresb`: at bound `0`, any non-halting state vacuously satisfies `ensuresb 0`.
-/
public theorem ensuresb_zero_of_not_halting {F : Type*} [Field F] {mem : F → F}
    {σ : RegisterState F} {P : ℕ → RegisterState F → Prop}
    (hnh : ¬ isHaltingState mem σ) :
    ensuresb 0 mem σ P := by
  intro n hn exec ⟨_, hhalt⟩ h0
  have hn0 : n = 0 := Nat.le_zero.mp hn
  subst hn0
  exact absurd (h0 ▸ hhalt) hnh

/-- Single-step rule for `ensuresb`, decreasing the trace bound from `b + 1` to `b`
(`main.tex:634-661`). -/
public theorem ensuresb_step {F : Type*} [Field F] {b : ℕ} {mem : F → F} {σ : RegisterState F}
    {P : ℕ → RegisterState F → Prop}
    (hnh : ¬ isHaltingState mem σ)
    (hstep : ∀ τ, nextState mem σ τ → ensuresb b mem τ (fun κ ρ ↦ P (κ + 1) ρ)) :
    ensuresb (b + 1) mem σ P := by
  intro n hn exec ⟨htr, hhalt⟩ h0
  cases n with
  | zero =>
    exact absurd (h0 ▸ hhalt) hnh
  | succ m =>
    have hm : m ≤ b := Nat.succ_le_succ_iff.mp hn
    have h01 : nextState mem σ (exec (Fin.succ 0)) := by
      simpa [h0] using htr 0
    let tail : Fin (m + 1) → RegisterState F := fun k ↦ exec k.succ
    have htail_tr : isHaltingTrace mem tail := by
      refine ⟨fun k ↦ ?_, ?_⟩
      · dsimp only [tail]
        rw [Fin.succ_castSucc]
        exact htr k.succ
      · dsimp only [tail]
        rw [Fin.succ_last]
        exact hhalt
    obtain ⟨j, κ, hκ, hP⟩ := hstep (exec (Fin.succ 0)) h01 m hm tail htail_tr rfl
    exact ⟨j.succ, κ + 1, Nat.succ_le_succ hκ, hP⟩

/-- Induction principle for recursive functions and loops (`main.tex:630-661`): if a family of
specifications `P σ` holds at bound `0` and is preserved from bound `b` to `b + 1` across all
entry states `σ`, then `ensures mem σ (P σ)` holds for every `σ`. -/
public theorem ensures_of_ensuresb_ind {F : Type*} [Field F] (mem : F → F)
    (P : RegisterState F → ℕ → RegisterState F → Prop)
    (hbase : ∀ σ, ensuresb 0 mem σ (P σ))
    (hsucc : ∀ b, (∀ σ, ensuresb b mem σ (P σ)) → ∀ σ, ensuresb (b + 1) mem σ (P σ)) :
    ∀ σ, ensures mem σ (P σ) := by
  have hall : ∀ b σ, ensuresb b mem σ (P σ) := by
    intro b
    induction b with
    | zero => exact hbase
    | succ b ih => exact hsucc b ih
  intro σ
  exact (ensures_iff_forall_ensuresb mem σ (P σ)).mpr (fun b ↦ hall b σ)

end Papers.arxiv_2501_15002

end
