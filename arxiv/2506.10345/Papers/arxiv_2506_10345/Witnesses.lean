module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Moe T. Wynn, Sander J. J.
   Leemans, "Technical Report with Proofs for A Full Picture in Conformance Checking:
   Efficiently Summarizing All Optimal Alignments", arXiv:2506.10345 (v1),
   https://arxiv.org/abs/2506.10345v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10345.AStarSearch

/-!
# Concrete Non-Degenerate Witnesses for `arXiv:2506.10345v1`

This module constructs a single non-degenerate composite SBWF-net `benchmarkNet` containing all six
block constructors (`and`, `xor`, `seq`, `loop`, `act`, `tau`) together with a non-trivial trace
`benchmarkTrace = ["c", "x"]`, and explicitly verifies every major predicate, rewrite relation,
and headline theorem of the formalization on this instance:

1. Exact shortest execution cost `benchmarkNet.shortestCost = 3` attained by `benchmarkExec`.
2. A genuine standard alignment `benchmarkAlignment` (`IsAlignment`) transformed by explicit
   `TransformStep` applications (`L2` and `L4`) to `benchmarkSkipAlignPre` (`IsSkipAlignment`).
3. Explicit `ReductionStep` reductions illustrating all three rules (`R1`, `R2`, and `R3`) to the
   normal-form skip alignment `benchmarkCanonicalAlign`, verifying `CoincidesWithAlignment` and
   uniqueness of `canonicalSkipAlignment`.
4. Exact optimality (`IsOptimalNormalFormSkipAlignment`) and membership in both
   `extendedAStarSearch` and the explicit finite-quiver A* output `alg1AStarAlignments` using
   `Quiver.astarRun`.
-/

public section

namespace Papers.arxiv_2506_10345

universe u
variable {A : Type u}

/-- Non-degenerate composite SBWF-net combining `and`, `xor`, `seq`, `loop`, `act`, and `tau`. -/
def benchmarkNet : SBWFNet String :=
  .and (.xor (.act "a") (.act "b")) (.seq (.act "c") (.loop (.act "d") .tau))

/-- Non-trivial event trace with one matching activity (`"c"`) and one log-only activity (`"x"`). -/
def benchmarkTrace : Trace String := ["c", "x"]

/-- Shortest complete execution of `benchmarkNet` (three visible model skips). -/
def benchmarkExec : List (ModelStep String) :=
  [.skip [false, false], .skip [true, false], .skip [true, true, false]]

/-- Standard alignment of `benchmarkTrace` on `benchmarkNet`. -/
def benchmarkAlignment : List (AlignMove String) :=
  [.model [false, false], .sync "c" [true, false], .log "x", .model [true, true, false]]

/-- Intermediate mix alignment after applying `(L2)` on the left `xor` branch. -/
def benchmarkMixMid : List (SkipAlignMove String) :=
  [.skip [false], .sync "c" [true, false], .log "x", .skip [true, true, false]]

/-- Skip alignment obtained after applying `(L4)` on the right `loop` sub-block. -/
def benchmarkSkipAlignPre : List (SkipAlignMove String) :=
  [.skip [false], .sync "c" [true, false], .log "x", .skip [true, true]]

/-- Intermediate skip alignment after applying `(R2)` across parallel branches. -/
def benchmarkSkipAlignR2 : List (SkipAlignMove String) :=
  [.sync "c" [true, false], .skip [false], .log "x", .skip [true, true]]

/-- Out-of-order parallel skip alignment illustrating rule `(R3)`. -/
def benchmarkSkipAlignR3 : List (SkipAlignMove String) :=
  [.sync "c" [true, false], .log "x", .skip [true, true], .skip [false]]

/-- Canonical normal-form optimal skip alignment for `(benchmarkNet, benchmarkTrace)`. -/
def benchmarkCanonicalAlign : List (SkipAlignMove String) :=
  [.sync "c" [true, false], .log "x", .skip [false], .skip [true, true]]

private lemma benchmarkNet_blockAt_false :
    benchmarkNet.blockAt [false] = some (.xor (.act "a") (.act "b")) := by rfl

private lemma benchmarkNet_blockAt_false_false :
    benchmarkNet.blockAt [false, false] = some (.act "a") := by rfl

private lemma benchmarkNet_blockAt_false_true :
    benchmarkNet.blockAt [false, true] = some (.act "b") := by rfl

private lemma benchmarkNet_blockAt_true :
    benchmarkNet.blockAt [true] = some (.seq (.act "c") (.loop (.act "d") .tau)) := by rfl

private lemma benchmarkNet_blockAt_true_false :
    benchmarkNet.blockAt [true, false] = some (.act "c") := by rfl

private lemma benchmarkNet_blockAt_true_true :
    benchmarkNet.blockAt [true, true] = some (.loop (.act "d") .tau) := by rfl

private lemma benchmarkNet_blockAt_true_true_false :
    benchmarkNet.blockAt [true, true, false] = some (.act "d") := by rfl

/-- `benchmarkNet.shortestCost = 3`. -/
theorem shortestCost_benchmarkNet : benchmarkNet.shortestCost = 3 := by
  simp [benchmarkNet]

/-- `benchmarkExec` belongs to `ExecLang benchmarkNet` and attains `benchmarkNet.shortestCost`. -/
theorem benchmarkExec_mem_execLang_and_cost :
    benchmarkExec ∈ ExecLang benchmarkNet ∧
      execVisibleCount benchmarkNet benchmarkExec = benchmarkNet.shortestCost := by
  refine ⟨?_, ?_⟩
  · rw [execLang_def]
    refine ⟨[.skip [false, false]], Or.inl (Or.inr rfl),
      [.skip [true, false], .skip [true, true, false]],
      ⟨[.skip [true, false]], Or.inr rfl, [.skip [true, true, false]],
        ⟨[.skip [true, true, false]], Or.inr rfl, [], (fun _ h ↦ by cases h), rfl⟩, rfl⟩,
      ?_⟩
    exact IsInterleaving.left _ (.right _ (.right _ .nil))
  · simp [benchmarkExec, shortestCost_benchmarkNet, leafVisibleCost_skip_def,
      benchmarkNet_blockAt_false_false, benchmarkNet_blockAt_true_false,
      benchmarkNet_blockAt_true_true_false]

/-- `benchmarkAlignment` is a valid standard alignment for `(benchmarkNet, benchmarkTrace)`. -/
theorem benchmarkAlignment_isAlignment :
    IsAlignment benchmarkNet benchmarkTrace benchmarkAlignment := by
  refine ⟨rfl, ?_⟩
  rw [execLang_def]
  refine ⟨[.skip [false, false]], Or.inl (Or.inr rfl),
    [.sync [true, false] "c", .skip [true, true, false]],
    ⟨[.sync [true, false] "c"], Or.inl rfl, [.skip [true, true, false]],
      ⟨[.skip [true, true, false]], Or.inr rfl, [], (fun _ h ↦ by cases h), rfl⟩, rfl⟩,
    ?_⟩
  exact IsInterleaving.left _ (.right _ (.right _ .nil))

/-- Transformation step 1 (`L2`): lifts `[false, false]` to `[false]` inside the `xor` branch. -/
theorem transformStep_benchmark_l2 :
    TransformStep benchmarkNet (toMixAlignment benchmarkAlignment) benchmarkMixMid := by
  refine ⟨rfl, ?_⟩
  have h1 : ModelTransformStepAt (.xor (.act "a") (.act "b")) [false]
      [.skip [false, false]] [.skip [false]] :=
    ModelTransformStepAt.l2_xor_left (.act "a") (.act "b") [false]
  have h2 : [.sync [true, false] "c", .skip [true, true, false]] ∈
      MixLangAt (.seq (.act "c") (.loop (.act "d") .tau)) [true] :=
    Or.inr ⟨[.sync [true, false] "c"], Or.inl rfl, [.skip [true, true, false]],
      Or.inr ⟨[.skip [true, true, false]], Or.inr rfl, [], (fun _ h ↦ by cases h), rfl⟩, rfl⟩
  exact ModelTransformStepAt.and_left _ _ [] h1 h2
    (IsInterleaving.left _ (.right _ (.right _ .nil)))
    (IsInterleaving.left _ (.right _ (.right _ .nil))) rfl

/-- Transformation step 2 (`L4`): lifts `[true, true, false]` to `[true, true]` inside `loop`. -/
theorem transformStep_benchmark_l4 :
    TransformStep benchmarkNet benchmarkMixMid benchmarkSkipAlignPre := by
  refine ⟨rfl, ?_⟩
  have hloop : ModelTransformStepAt (.loop (.act "d") .tau) [true, true]
      [.skip [true, true, false]] [.skip [true, true]] :=
    ModelTransformStepAt.l4_loop (.act "d") .tau [true, true]
  have hseq : ModelTransformStepAt (.seq (.act "c") (.loop (.act "d") .tau)) [true]
      ([.sync [true, false] "c"] ++ [.skip [true, true, false]])
      ([.sync [true, false] "c"] ++ [.skip [true, true]]) :=
    ModelTransformStepAt.seq_right _ _ [true] (Or.inl rfl) hloop
  exact ModelTransformStepAt.and_right _ _ [] (Or.inl (Or.inl rfl)) hseq
    (IsInterleaving.left _ (.right _ (.right _ .nil)))
    (IsInterleaving.left _ (.right _ (.right _ .nil))) rfl

/-- `benchmarkSkipAlignPre` is a valid skip alignment for `(benchmarkNet, benchmarkTrace)`. -/
theorem benchmarkSkipAlignPre_isSkipAlignment :
    IsSkipAlignment benchmarkNet benchmarkTrace benchmarkSkipAlignPre := by
  refine ⟨rfl, ?_⟩
  rw [skipLang_def]
  refine Or.inr ⟨[.skip [false]], Or.inl (Or.inl rfl),
    [.sync [true, false] "c", .skip [true, true]],
    Or.inr ⟨[.sync [true, false] "c"], Or.inl rfl, [.skip [true, true]], Or.inl rfl,
      by decide, rfl⟩,
    by decide, IsInterleaving.left _ (.right _ (.right _ .nil))⟩

private lemma not_modelTransformStepAt_singleton_skip {N : SBWFNet A} {pref : BlockAddr}
    {u' : List (ModelStep A)} (h : ModelTransformStepAt N pref [.skip pref] u') : False := by
  rcases h.properties with ⟨_, hu', hsync, hlt⟩
  have h1 : 1 ≤ u'.length := one_le_length_of_mem_mixLangAt hu'
  cases u' with
  | nil => simp at h1
  | cons m rest =>
    have hpref : pref <+: m.addr := prefix_addr_of_mem_mixLangAt hu' List.mem_cons_self
    have hlen : pref.length ≤ m.addr.length := hpref.length_le
    cases m with
    | sync p e =>
      simp only [List.filter_cons, ModelStep.isSync_sync, List.filter_nil,
        ModelStep.isSync_skip, Bool.false_eq_true, ↓reduceIte] at hsync
      cases hsync
    | skip p =>
      simp only [modelSkipWeight_cons, modelSkipWeight_nil, Nat.add_zero] at hlt
      have hsw1 : (ModelStep.skip (A := A) pref).skipWeight = 1 + pref.length := rfl
      have hsw2 : (ModelStep.skip (A := A) p).skipWeight = 1 + p.length := rfl
      have had : (ModelStep.skip (A := A) p).addr = p := rfl
      rw [had] at hlen
      omega

private lemma benchmarkSkipAlignPre_isNormalForm_transformStep :
    Relation.IsNormalForm (TransformStep benchmarkNet) benchmarkSkipAlignPre := by
  intro δ' hstep
  have hm := hstep.2
  change ModelTransformStepAt benchmarkNet []
    [.skip [false], .sync [true, false] "c", .skip [true, true]] (modelProj δ') at hm
  generalize hu : [ModelStep.skip [false], ModelStep.sync [true, false] "c",
    ModelStep.skip [true, true]] = u at hm
  generalize hv : modelProj δ' = v at hm
  cases hm with
  | l3_and _ _ _ w hw =>
    have hlen := hw.length_eq
    rw [← hu] at hlen; simp at hlen
  | and_left _ _ _ hleft _ hw _ _ =>
    have hmem : ∀ m ∈ _, m ∈ [ModelStep.skip [false], ModelStep.sync [true, false] "c",
        ModelStep.skip [true, true]] := fun m hm ↦ by
      rw [hu]; exact (hw.mem_iff m).mpr (Or.inl hm)
    have hlen_le : ∀ {u₁ : List (ModelStep String)},
        u₁ ∈ MixLangAt (.xor (.act "a") (.act "b")) [false] →
        (∀ m ∈ u₁, m ∈ [ModelStep.skip [false], ModelStep.sync [true, false] "c",
          ModelStep.skip [true, true]]) →
        u₁ = [.skip [false]] := by
      intro u₁ hu₁ hmem₁
      rcases hu₁ with (rfl | ha) | hb
      · rfl
      · rcases ha with rfl | rfl <;> (have := hmem₁ _ List.mem_cons_self; simp at this)
      · rcases hb with rfl | rfl <;> (have := hmem₁ _ List.mem_cons_self; simp at this)
    have heq := hlen_le hleft.properties.1 hmem
    subst heq
    exact not_modelTransformStepAt_singleton_skip hleft
  | @and_right _ _ _ _ u₂ u₂' _ _ hu₁ hright hw _ _ =>
    have hmem₁ : ∀ m ∈ _, m ∈ [ModelStep.skip [false], ModelStep.sync [true, false] "c",
        ModelStep.skip [true, true]] := fun m hm ↦ by
      rw [hu]; exact (hw.mem_iff m).mpr (Or.inl hm)
    have hu₁_eq : ∀ {w : List (ModelStep String)},
        w ∈ MixLangAt (.xor (.act "a") (.act "b")) [false] →
        (∀ m ∈ w, m ∈ [ModelStep.skip [false], ModelStep.sync [true, false] "c",
          ModelStep.skip [true, true]]) →
        w = [.skip [false]] := by
      intro w hwm hmw
      rcases hwm with (rfl | ha) | hb
      · rfl
      · rcases ha with rfl | rfl <;> (have := hmw _ List.mem_cons_self; simp at this)
      · rcases hb with rfl | rfl <;> (have := hmw _ List.mem_cons_self; simp at this)
    have h1 := hu₁_eq hu₁ hmem₁
    subst h1
    rw [← hu] at hw
    have hu₂_eq : u₂ = [ModelStep.sync [true, false] "c", ModelStep.skip [true, true]] := by
      cases hw with
      | left _ hw' =>
        cases hw' with
        | right _ hw'' =>
          cases hw'' with
          | right _ hw''' => cases hw'''; rfl
      | right _ hw' =>
        have hm := (hw'.mem_iff (ModelStep.skip [false])).mpr (Or.inl List.mem_cons_self)
        simp at hm
    rw [hu₂_eq] at hright
    generalize hu2 : [ModelStep.sync [true, false] "c", ModelStep.skip [true, true]] = w2 at hright
    generalize hv2 : u₂' = v2 at hright
    cases hright with
    | l1_seq => simp at hu2
    | seq_left _ _ _ hcl _ =>
      cases hcl
    | seq_right _ _ _ hcl hloop =>
      rcases hcl with rfl | rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hu2
        subst hu2
        exact not_modelTransformStepAt_singleton_skip hloop
      · simp at hu2

/-- `benchmarkSkipAlignPre` belongs to `CorrespondingSkipAlignments` of `benchmarkAlignment`. -/
theorem benchmarkSkipAlignPre_mem_corresponding :
    benchmarkSkipAlignPre ∈ CorrespondingSkipAlignments benchmarkNet benchmarkAlignment :=
  mem_correspondingSkipAlignments_iff.mpr
    ⟨Relation.ReflTransGen.tail (Relation.ReflTransGen.single transformStep_benchmark_l2)
      transformStep_benchmark_l4, benchmarkSkipAlignPre_isNormalForm_transformStep⟩

/-- Parallelism between `[false]` and `[true, false]` in `benchmarkNet`. -/
theorem areParallel_benchmark_left_sync :
    AreParallel benchmarkNet [false] [true, false] :=
  ⟨by decide, by decide, _, _, rfl⟩

/-- Parallelism between `[false]` and `[true, true]` in `benchmarkNet`. -/
theorem areParallel_benchmark_left_loop :
    AreParallel benchmarkNet [false] [true, true] :=
  ⟨by decide, by decide, _, _, rfl⟩

/-- Reduction step `(R2)`: moves `.skip [false]` past parallel `.sync "c" [true, false]`. -/
theorem reductionStep_benchmark_r2 :
    ReductionStep benchmarkNet benchmarkSkipAlignPre benchmarkSkipAlignR2 :=
  ReductionStep.r2 [] [.log "x", .skip [true, true]] [false] [true, false] [] "c"
    areParallel_benchmark_left_sync (fun _ h ↦ by cases h)

/-- Reduction step `(R1)`: moves `.skip [false]` past `.log "x"`. -/
theorem reductionStep_benchmark_r1 :
    ReductionStep benchmarkNet benchmarkSkipAlignR2 benchmarkCanonicalAlign :=
  ReductionStep.r1 [.sync "c" [true, false]] [.skip [true, true]] [false] "x"

/-- Reduction step `(R3)`: reorders parallel skips `[true, true]` and `[false]` by `BlockLt`. -/
theorem reductionStep_benchmark_r3 :
    ReductionStep benchmarkNet benchmarkSkipAlignR3 benchmarkCanonicalAlign :=
  ReductionStep.r3 [.sync "c" [true, false], .log "x"] [] [true, true] [false]
    areParallel_benchmark_left_loop.symm (by decide)

/-- `benchmarkCanonicalAlign` is a normal form under `ReductionStep benchmarkNet`. -/
theorem benchmarkCanonicalAlign_isNormalForm :
    Relation.IsNormalForm (ReductionStep benchmarkNet) benchmarkCanonicalAlign := by
  intro δ' hstep
  generalize hs : benchmarkCanonicalAlign = s at hstep
  cases hstep with
  | r1 pre suf p e =>
    rcases pre with _ | ⟨m₁, _ | ⟨m₂, _ | ⟨m₃, _ | ⟨m₄, _⟩⟩⟩⟩ <;>
      simp [benchmarkCanonicalAlign] at hs
  | r2 pre suf p t ws e hpar _ =>
    rcases pre with _ | ⟨m₁, _ | ⟨m₂, _ | ⟨m₃, _ | ⟨m₄, _⟩⟩⟩⟩ <;>
      simp only [benchmarkCanonicalAlign, List.cons_append, List.nil_append, List.cons.injEq,
        SkipAlignMove.skip.injEq, reduceCtorEq, false_and, and_false] at hs
    · rcases ws with _ | ⟨w, ws⟩ <;> simp at hs
    · simp at hs
    · simp at hs
  | r3 pre suf p₁ p₂ _ hlt =>
    rcases pre with _ | ⟨m₁, _ | ⟨m₂, _ | ⟨m₃, _ | ⟨m₄, _⟩⟩⟩⟩ <;>
      simp only [benchmarkCanonicalAlign, List.cons_append, List.nil_append, List.cons.injEq,
        SkipAlignMove.skip.injEq, reduceCtorEq, false_and, and_false] at hs
    · rcases hs with ⟨_, _, h1, h2, _⟩
      subst h1 h2
      exact absurd hlt (by decide)
    · simp at hs

/-- `benchmarkCanonicalAlign` is a normal-form skip alignment coinciding with `benchmarkAlignment`
and equal to `canonicalSkipAlignment benchmarkNet benchmarkAlignment`. -/
theorem benchmarkCanonicalAlign_coincides_and_canonical :
    IsNormalFormSkipAlignment benchmarkNet benchmarkTrace benchmarkCanonicalAlign ∧
      CoincidesWithAlignment benchmarkNet benchmarkAlignment benchmarkCanonicalAlign ∧
      canonicalSkipAlignment benchmarkNet benchmarkAlignment = benchmarkCanonicalAlign := by
  have hred : Relation.ReflTransGen (ReductionStep benchmarkNet)
      benchmarkSkipAlignPre benchmarkCanonicalAlign :=
    Relation.ReflTransGen.tail (Relation.ReflTransGen.single reductionStep_benchmark_r2)
      reductionStep_benchmark_r1
  have hcoinc : CoincidesWithAlignment benchmarkNet benchmarkAlignment benchmarkCanonicalAlign :=
    coincidesWithAlignment_of_reflTransGen_reductionStep
      (coincidesWithAlignment_of_mem_correspondingSkipAlignments
        benchmarkSkipAlignPre_mem_corresponding) hred
  have hskip : IsSkipAlignment benchmarkNet benchmarkTrace benchmarkCanonicalAlign :=
    (isSkipAlignment_of_coincidesWithAlignment benchmarkAlignment_isAlignment hcoinc).1
  have hnf : IsNormalFormSkipAlignment benchmarkNet benchmarkTrace benchmarkCanonicalAlign :=
    isNormalFormSkipAlignment_iff.mpr ⟨hskip, benchmarkCanonicalAlign_isNormalForm⟩
  have huniq := (existsUnique_normalForm_coincidesWithAlignment benchmarkAlignment_isAlignment).1
  rcases canonicalSkipAlignment_spec benchmarkNet benchmarkAlignment with ⟨hcan_nf, hcan_coinc⟩
  exact ⟨hnf, hcoinc,
    huniq.unique ⟨hcan_coinc, hcan_nf.2⟩ ⟨hcoinc, benchmarkCanonicalAlign_isNormalForm⟩⟩

private lemma exists_log_x_of_mem_logProj {δ : List (SkipAlignMove String)}
    (hx : "x" ∈ logProj δ)
    (hno : ∀ p, SkipAlignMove.sync "x" p ∉ δ) :
    SkipAlignMove.log "x" ∈ δ := by
  induction δ with
  | nil => simp at hx
  | cons m rest ih =>
    cases m with
    | log e =>
      have hl : logProj (SkipAlignMove.log e :: rest) = e :: logProj rest := rfl
      rw [hl, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx' (fun p hp ↦ hno p (List.mem_cons_of_mem _ hp)))
    | sync e p =>
      have hl : logProj (SkipAlignMove.sync e p :: rest) = e :: logProj rest := rfl
      rw [hl, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact False.elim (hno p List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (ih hx' (fun q hq ↦ hno q (List.mem_cons_of_mem _ hq)))
    | skip p =>
      have hl : logProj (SkipAlignMove.skip (A := String) p :: rest) = logProj rest := rfl
      rw [hl] at hx
      exact List.mem_cons_of_mem _ (ih hx (fun q hq ↦ hno q (List.mem_cons_of_mem _ hq)))

private lemma modelAlignCost_le_skipAlignCost {N : SBWFNet A} (δ : List (SkipAlignMove A)) :
    modelAlignCost N (modelProj δ) ≤ skipAlignCost N δ := by
  induction δ with
  | nil => simp
  | cons m rest ih =>
    cases m with
    | log e =>
      have hmp : modelProj (SkipAlignMove.log e :: rest) = modelProj rest := rfl
      rw [hmp, skipAlignCost_cons, moveCost_log]
      omega
    | sync e p =>
      have hmp : modelProj (SkipAlignMove.sync e p :: rest) =
          ModelStep.sync p e :: modelProj rest := rfl
      rw [hmp, skipAlignCost_cons, moveCost_sync, modelAlignCost_cons, modelStepCost_sync]
      omega
    | skip p =>
      have hmp : modelProj (SkipAlignMove.skip (A := A) p :: rest) =
          ModelStep.skip p :: modelProj rest := rfl
      rw [hmp, skipAlignCost_cons, moveCost_skip, modelAlignCost_cons, modelStepCost_skip]
      omega

private lemma modelAlignCost_add_log_le_skipAlignCost {N : SBWFNet A}
    {δ : List (SkipAlignMove A)} {e : A} (hlog : SkipAlignMove.log e ∈ δ) :
    1 + modelAlignCost N (modelProj δ) ≤ skipAlignCost N δ := by
  induction δ with
  | nil => cases hlog
  | cons hd rest ih =>
    rcases List.mem_cons.mp hlog with rfl | hmem
    · have hle := modelAlignCost_le_skipAlignCost (N := N) rest
      have hmp : modelProj (SkipAlignMove.log e :: rest) = modelProj rest := rfl
      rw [hmp, skipAlignCost_cons, moveCost_log]
      omega
    · have := ih hmem
      cases hd with
      | log e' =>
        have hmp : modelProj (SkipAlignMove.log e' :: rest) = modelProj rest := rfl
        rw [hmp, skipAlignCost_cons, moveCost_log]
        omega
      | sync e' p =>
        have hmp : modelProj (SkipAlignMove.sync e' p :: rest) =
            ModelStep.sync p e' :: modelProj rest := rfl
        rw [hmp, skipAlignCost_cons, moveCost_sync, modelAlignCost_cons, modelStepCost_sync]
        omega
      | skip p =>
        have hmp : modelProj (SkipAlignMove.skip (A := A) p :: rest) =
            ModelStep.skip p :: modelProj rest := rfl
        rw [hmp, skipAlignCost_cons, moveCost_skip, modelAlignCost_cons, modelStepCost_skip]
        omega

private lemma benchmark_no_sync_x {u : List (ModelStep String)}
    (hu : u ∈ SkipLang benchmarkNet) (p : BlockAddr) :
    ModelStep.sync p "x" ∉ u := by
  intro hm
  rw [skipLang_def] at hu
  rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, _, hint⟩
  · simp at hm
  · rcases (hint.mem_iff _).mp hm with h1 | h2
    · rcases hu₁ with (rfl | ⟨h1a, _⟩) | ⟨h1b, _⟩
      · simp at h1
      · rcases h1a with rfl | rfl <;> simp at h1
      · rcases h1b with rfl | rfl <;> simp at h1
    · rcases hu₂ with rfl | ⟨u₂₁, hu₂₁, u₂₂, hu₂₂, _, rfl⟩
      · simp at h2
      · rcases List.mem_append.mp h2 with h21 | h22
        · rcases hu₂₁ with rfl | rfl <;> simp at h21
        · rcases hu₂₂ with rfl | ⟨u₀, hu₀, pairs, hpairs, _, _, rfl⟩
          · simp at h22
          · rcases List.mem_append.mp h22 with h0 | hp
            · rcases hu₀ with rfl | rfl <;> simp at h0
            · rcases List.mem_flatMap.mp hp with ⟨pr, hpr, hmem⟩
              rcases pr with ⟨v, w⟩
              rcases List.mem_append.mp hmem with hr | hb
              · have hv : v = [ModelStep.skip ([true, true, true])] := (hpairs (v, w) hpr).1
                rw [hv] at hr; simp at hr
              · rcases (hpairs (v, w) hpr).2 with hw | hw <;> (rw [hw] at hb; simp at hb)

private lemma benchmark_left_cost_ge_one {u₁ : List (ModelStep String)}
    (hu₁ : u₁ ∈ SkipLangAt (.xor (.act "a") (.act "b")) [false])
    (hnoa : ∀ p, ModelStep.sync p "a" ∉ u₁)
    (hnob : ∀ p, ModelStep.sync p "b" ∉ u₁) :
    1 ≤ modelAlignCost benchmarkNet u₁ := by
  rcases hu₁ with (rfl | ⟨ha, _⟩) | ⟨hb, _⟩
  · simp [benchmarkNet_blockAt_false]
  · rcases ha with rfl | rfl
    · exact False.elim (hnoa [false, false] List.mem_cons_self)
    · simp [benchmarkNet_blockAt_false_false]
  · rcases hb with rfl | rfl
    · exact False.elim (hnob [false, true] List.mem_cons_self)
    · simp [benchmarkNet_blockAt_false_true]

private lemma benchmark_loop_cost_ge_one {u₂₂ : List (ModelStep String)}
    (hu₂₂ : u₂₂ ∈ SkipLangAt (.loop (.act "d") .tau) [true, true])
    (hnod : ∀ p, ModelStep.sync p "d" ∉ u₂₂) :
    1 ≤ modelAlignCost benchmarkNet u₂₂ := by
  rcases hu₂₂ with rfl | ⟨u₀, hu₀, _, _, _, _, rfl⟩
  · simp [benchmarkNet_blockAt_true_true]
  · rcases hu₀ with rfl | rfl
    · exact False.elim (hnod [true, true, false] (List.mem_append_left _ List.mem_cons_self))
    · simp [benchmarkNet_blockAt_true_true_false]

/-- `benchmarkCanonicalAlign` is an optimal normal-form skip alignment for
`(benchmarkNet, benchmarkTrace)`, with optimal cost `3`. -/
theorem benchmarkCanonicalAlign_isOptimal :
    IsOptimalNormalFormSkipAlignment benchmarkNet benchmarkTrace benchmarkCanonicalAlign := by
  refine isOptimalNormalFormSkipAlignment_iff.mpr
    ⟨benchmarkCanonicalAlign_coincides_and_canonical.1, fun δ' hδ' ↦ ?_⟩
  have hskip' : IsSkipAlignment benchmarkNet benchmarkTrace δ' :=
    (isNormalFormSkipAlignment_iff.mp hδ').1
  have hcost_can : skipAlignCost benchmarkNet benchmarkCanonicalAlign = 3 := by
    simp [benchmarkCanonicalAlign, benchmarkNet_blockAt_false, benchmarkNet_blockAt_true_true]
  rw [hcost_can]
  have hlogx : SkipAlignMove.log "x" ∈ δ' := by
    refine exists_log_x_of_mem_logProj (by rw [hskip'.1]; simp [benchmarkTrace]) fun p hp ↦ ?_
    have hm := (mem_logProj_and_modelProj_of_mem hp).2.1 "x" p rfl
    exact benchmark_no_sync_x hskip'.2 p hm.2
  have hle := modelAlignCost_add_log_le_skipAlignCost (N := benchmarkNet) hlogx
  have hsync_in_trace : ∀ e p, ModelStep.sync p e ∈ modelProj δ' → e ∈ benchmarkTrace := by
    intro e p hm
    have hmem : SkipAlignMove.sync e p ∈ δ' := by
      clear hle hlogx hskip' hδ'
      induction δ' with
      | nil => simp at hm
      | cons m rest ih =>
        cases m with
        | log e' =>
          have hmp : modelProj (SkipAlignMove.log e' :: rest) = modelProj rest := rfl
          rw [hmp] at hm
          exact List.mem_cons_of_mem _ (ih hm)
        | skip p' =>
          have hmp : modelProj (SkipAlignMove.skip (A := String) p' :: rest) =
              ModelStep.skip p' :: modelProj rest := rfl
          rw [hmp, List.mem_cons] at hm
          rcases hm with h | h'
          · cases h
          · exact List.mem_cons_of_mem _ (ih h')
        | sync e' p' =>
          have hmp : modelProj (SkipAlignMove.sync e' p' :: rest) =
              ModelStep.sync p' e' :: modelProj rest := rfl
          rw [hmp, List.mem_cons, ModelStep.sync.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h')
    rw [← hskip'.1]
    exact (mem_logProj_and_modelProj_of_mem hmem).2.1 e p rfl |>.1
  have hmod : 2 ≤ modelAlignCost benchmarkNet (modelProj δ') := by
    have hskip := hskip'.2
    rw [skipLang_def] at hskip
    rcases hskip with hroot | ⟨u₁, hu₁, u₂, hu₂, _, hint⟩
    · rw [hroot]; simp [benchmarkNet]
    · rw [hint.modelAlignCost_eq benchmarkNet]
      have h1 : 1 ≤ modelAlignCost benchmarkNet u₁ :=
        benchmark_left_cost_ge_one hu₁
          (fun p hp ↦ by
            have := hsync_in_trace "a" p ((hint.mem_iff _).mpr (Or.inl hp))
            simp [benchmarkTrace] at this)
          (fun p hp ↦ by
            have := hsync_in_trace "b" p ((hint.mem_iff _).mpr (Or.inl hp))
            simp [benchmarkTrace] at this)
      have h2 : 1 ≤ modelAlignCost benchmarkNet u₂ := by
        rcases hu₂ with rfl | ⟨u₂₁, _, u₂₂, hu₂₂, _, rfl⟩
        · simp [benchmarkNet_blockAt_true]
        · rw [modelAlignCost_append]
          have hloop : 1 ≤ modelAlignCost benchmarkNet u₂₂ :=
            benchmark_loop_cost_ge_one hu₂₂ fun p hp ↦ by
              have := hsync_in_trace "d" p
                ((hint.mem_iff _).mpr (Or.inr (List.mem_append_right _ hp)))
              simp [benchmarkTrace] at this
          omega
      omega
  omega

/-- `benchmarkCanonicalAlign` is returned by both `extendedAStarSearch` and the explicit
`Quiver.astarRun` instantiation `alg1AStarAlignments` (with zero heuristic). -/
theorem benchmarkCanonicalAlign_mem_alg1AStarAlignments :
    benchmarkCanonicalAlign ∈ extendedAStarSearch benchmarkNet benchmarkTrace ∧
      benchmarkCanonicalAlign ∈
        alg1AStarAlignments benchmarkNet benchmarkTrace
          (alg1ZeroHeuristic benchmarkNet benchmarkTrace) := by
  refine ⟨(mem_extendedAStarSearch_iff benchmarkNet benchmarkTrace _).mpr
    benchmarkCanonicalAlign_isOptimal, ?_⟩
  rw [alg1AStarAlignments_zeroHeuristic_eq_optimalNormalFormSkipAlignments]
  exact benchmarkCanonicalAlign_isOptimal

end Papers.arxiv_2506_10345

end
