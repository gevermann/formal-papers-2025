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

public import Papers.arxiv_2506_10345.CanonicalNormalForm

/-!
# Cost Fidelity, Algorithm 1 Search Space, and Completeness/Soundness (Lemma 16)

This module formalizes Section 4.5 ("Computing All Optimal Skip Alignments in Normal Form") of
`arXiv:2506.10345v1` under standard Lean axioms:

1. **Shortest execution cost $\kappa(N')$ and cost fidelity (`SBWFNet.shortestCost`,
   `SBWFNet.blockCost`, `leafVisibleCost`, `execVisibleCount`, `shortestCost_le_execVisibleCount`,
   `exists_execLang_execVisibleCount_eq_shortestCost`)**:
   proves that the recursive cost `SBWFNet.shortestCost N` equals the exact minimum number of
   visible activity transitions over all complete executions in `ExecLang N`.
2. **Move cost $\bar{\kappa}$, transformation monotonicity, and reduction invariance (`moveCost`,
   `skipAlignCost`, `alignCost`, `skipAlignCost_toMixAlignment`, `TransformStep.skipAlignCost_le`,
   `ReductionStep.skipAlignCost_eq`, `CoincidingSkipAlignments.skipAlignCost_eq`,
   `IsNormalFormSkipAlignment`, `IsOptimalSkipAlignment`, `IsOptimalNormalFormSkipAlignment`)**:
   proves that `TransformStep` is non-increasing in `skipAlignCost`, that `ReductionStep` and
   `CoincidingSkipAlignments` preserve `skipAlignCost`, and that optimality among all skip
   alignments agrees with optimality among normal-form skip alignments.
3. **Trace-independent Algorithm 1 transitions (T1, T2, T3) and normal-form preservation
   (`SearchState`, `initialSearchState`, `IsSearchGoal`, `endsWithSkip`,
   `CanExtendToNormalForm`, `canExtendToNormalForm_append_log`, `Alg1Transition`, `SearchPath`,
   `ReachesGoalWithCost`, `extendedAStarSearch`)**:
   defines the trace-independent normal-form extendability test $\mathrm{r}$
   (`CanExtendToNormalForm N δ`), omits any normal-form premise from rule `(T3)`, and proves
   genuinely that appending a log move when `endsWithSkip δ = false` preserves
   `CanExtendToNormalForm`.
4. **Correctness and completeness of Algorithm 1 search
   (`isNormalFormSkipAlignment_and_cost_of_reachesGoalWithCost`,
   `reachesGoalWithCost_of_isNormalFormSkipAlignment`, `mem_extendedAStarSearch_iff`,
   `extendedAStarSearch_eq_optimalNormalFormSkipAlignments`)**:
   proves that cost-minimal goal states in Algorithm 1's search space coincide with all optimal
   skip alignments in normal form; `AStarSearch.lean` connects this search
   space directly to `Quiver.astarRun` on the finite reachable quiver.

## Main declarations
* `Papers.arxiv_2506_10345.SBWFNet.shortestCost`,
  `Papers.arxiv_2506_10345.SBWFNet.blockCost`,
  `Papers.arxiv_2506_10345.shortestCost_le_execVisibleCount`,
  `Papers.arxiv_2506_10345.exists_execLang_execVisibleCount_eq_shortestCost`.
* `Papers.arxiv_2506_10345.moveCost`, `Papers.arxiv_2506_10345.skipAlignCost`,
  `Papers.arxiv_2506_10345.alignCost`,
  `Papers.arxiv_2506_10345.TransformStep.skipAlignCost_le`,
  `Papers.arxiv_2506_10345.isOptimalNormalFormSkipAlignment_iff`.
* `Papers.arxiv_2506_10345.SearchState`,
  `Papers.arxiv_2506_10345.CanExtendToNormalForm`,
  `Papers.arxiv_2506_10345.canExtendToNormalForm_append_log`,
  `Papers.arxiv_2506_10345.Alg1Transition`,
  `Papers.arxiv_2506_10345.SearchPath`,
  `Papers.arxiv_2506_10345.extendedAStarSearch`.
* `Papers.arxiv_2506_10345.mem_extendedAStarSearch_iff`,
  `Papers.arxiv_2506_10345.extendedAStarSearch_eq_optimalNormalFormSkipAlignments`.

## Source correspondence
* `sections/proofs.tex`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_10345

variable {A : Type*}

/-! ### 1. Shortest Execution Cost $\kappa(N')$ and Execution-Language Fidelity -/

/-- Shortest execution cost $\kappa(N)$ (`SBWFNet.shortestCost N`), giving the minimum number of
visible activity transitions in any complete execution of an SBWF-net `N`. -/
def SBWFNet.shortestCost : SBWFNet A → ℕ
  | .act _ => 1
  | .tau => 0
  | .seq L R => L.shortestCost + R.shortestCost
  | .xor L R => min L.shortestCost R.shortestCost
  | .and L R => L.shortestCost + R.shortestCost
  | .loop L _ => L.shortestCost

@[simp, grind =] theorem SBWFNet.shortestCost_act (a : A) :
    (SBWFNet.act a).shortestCost = 1 := by rfl

@[simp, grind =] theorem SBWFNet.shortestCost_tau :
    (SBWFNet.tau : SBWFNet A).shortestCost = 0 := by rfl

@[simp, grind =] theorem SBWFNet.shortestCost_seq (L R : SBWFNet A) :
    (SBWFNet.seq L R).shortestCost = L.shortestCost + R.shortestCost := by rfl

@[simp, grind =] theorem SBWFNet.shortestCost_xor (L R : SBWFNet A) :
    (SBWFNet.xor L R).shortestCost = min L.shortestCost R.shortestCost := by rfl

@[simp, grind =] theorem SBWFNet.shortestCost_and (L R : SBWFNet A) :
    (SBWFNet.and L R).shortestCost = L.shortestCost + R.shortestCost := by rfl

@[simp, grind =] theorem SBWFNet.shortestCost_loop (L R : SBWFNet A) :
    (SBWFNet.loop L R).shortestCost = L.shortestCost := by rfl

/-- Shortest execution cost $\kappa(N')$ of the sub-block `N'` at block address `p` in `N`
(`0` if `p` is not a valid block address in `N`). -/
def SBWFNet.blockCost (N : SBWFNet A) (p : BlockAddr) : ℕ :=
  match N.blockAt p with
  | some N' => N'.shortestCost
  | none => 0

/-- Definitional expansion of `SBWFNet.blockCost`. -/
theorem SBWFNet.blockCost_def (N : SBWFNet A) (p : BlockAddr) :
    N.blockCost p =
      match N.blockAt p with
      | some N' => N'.shortestCost
      | none => 0 := by rfl

/-- `N.blockCost []` equals `N.shortestCost`. -/
@[grind =] theorem SBWFNet.blockCost_nil (N : SBWFNet A) :
    N.blockCost [] = N.shortestCost := by rfl

/-- When `N.blockAt p = some N'`, `N.blockCost p = N'.shortestCost`. -/
@[simp] theorem SBWFNet.blockCost_of_blockAt_eq_some {N N' : SBWFNet A} {p : BlockAddr}
    (h : N.blockAt p = some N') : N.blockCost p = N'.shortestCost := by
  simp [blockCost, h]

/-- Visible-transition indicator for a leaf execution step `m` in an SBWF-net `N`: `1` if `m`
executes a visible activity leaf (`.sync` or a `.skip` at an `.act` leaf), `0` otherwise. -/
def leafVisibleCost (N : SBWFNet A) : ModelStep A → ℕ
  | .sync _ _ => 1
  | .skip p =>
      match N.blockAt p with
      | some (.act _) => 1
      | _ => 0

@[simp, grind =] theorem leafVisibleCost_sync (N : SBWFNet A) (p : BlockAddr) (a : A) :
    leafVisibleCost N (.sync p a) = 1 := by rfl

/-- Definitional expansion of `leafVisibleCost` on `.skip p`. -/
theorem leafVisibleCost_skip_def (N : SBWFNet A) (p : BlockAddr) :
    leafVisibleCost N (.skip p) =
      match N.blockAt p with
      | some (.act _) => 1
      | _ => 0 := by rfl

/-- Number of visible activity transitions executed in a leaf-level model execution `u`. -/
def execVisibleCount (N : SBWFNet A) (u : List (ModelStep A)) : ℕ :=
  (u.map (leafVisibleCost N)).sum

/-- Definitional expansion of `execVisibleCount`. -/
theorem execVisibleCount_def (N : SBWFNet A) (u : List (ModelStep A)) :
    execVisibleCount N u = (u.map (leafVisibleCost N)).sum := by rfl

@[simp, grind =] theorem execVisibleCount_nil (N : SBWFNet A) :
    execVisibleCount N ([] : List (ModelStep A)) = 0 := by rfl

@[simp, grind =] theorem execVisibleCount_cons (N : SBWFNet A) (m : ModelStep A)
    (u : List (ModelStep A)) :
    execVisibleCount N (m :: u) = leafVisibleCost N m + execVisibleCount N u := by rfl

@[simp, grind =] theorem execVisibleCount_append (N : SBWFNet A)
    (u v : List (ModelStep A)) :
    execVisibleCount N (u ++ v) = execVisibleCount N u + execVisibleCount N v := by
  simp [execVisibleCount]

/-- `execVisibleCount` is additive across any interleaving. -/
theorem IsInterleaving.execVisibleCount_eq (N : SBWFNet A) {u₁ u₂ w : List (ModelStep A)}
    (h : IsInterleaving u₁ u₂ w) :
    execVisibleCount N w = execVisibleCount N u₁ + execVisibleCount N u₂ := by
  induction h with
  | nil => rfl
  | left _ _ ih | right _ _ ih => simp [ih]; omega

private lemma blockAt_append_child {N N' : SBWFNet A} {pref : BlockAddr}
    (h : N.blockAt pref = some N') (b : Bool) {C : SBWFNet A}
    (hb : N'.blockAt [b] = some C) : N.blockAt (pref ++ [b]) = some C := by
  rw [N.blockAt_append, h, Option.bind_some, hb]

/-- Every execution in `ExecLangAt N' pref` of a sub-block `N.blockAt pref = some N'` executes at
least `N'.shortestCost` visible activity transitions. -/
theorem shortestCost_le_execVisibleCount_of_mem_execLangAt {N N' : SBWFNet A} {pref : BlockAddr}
    (hblk : N.blockAt pref = some N') {u : List (ModelStep A)} (hu : u ∈ ExecLangAt N' pref) :
    N'.shortestCost ≤ execVisibleCount N u := by
  induction N' generalizing pref u with
  | act a =>
    rcases hu with rfl | rfl
    · simp [SBWFNet.shortestCost]
    · simp [SBWFNet.shortestCost, leafVisibleCost_skip_def, hblk]
  | tau => exact Nat.zero_le _
  | seq L R ihL ihR =>
    rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hL := ihL (blockAt_append_child hblk false rfl) hu₁
    have hR := ihR (blockAt_append_child hblk true rfl) hu₂
    simp only [SBWFNet.shortestCost_seq, execVisibleCount_append]
    omega
  | xor L R ihL ihR =>
    rcases hu with huL | huR
    · exact (Nat.min_le_left _ _).trans (ihL (blockAt_append_child hblk false rfl) huL)
    · exact (Nat.min_le_right _ _).trans (ihR (blockAt_append_child hblk true rfl) huR)
  | and L R ihL ihR =>
    rcases hu with ⟨u₁, hu₁, u₂, hu₂, hw⟩
    have hL := ihL (blockAt_append_child hblk false rfl) hu₁
    have hR := ihR (blockAt_append_child hblk true rfl) hu₂
    rw [hw.execVisibleCount_eq N, SBWFNet.shortestCost_and]
    omega
  | loop L _ ihL _ =>
    rcases hu with ⟨u₀, hu₀, pairs, _, rfl⟩
    have hL := ihL (blockAt_append_child hblk false rfl) hu₀
    simp only [SBWFNet.shortestCost_loop, execVisibleCount_append]
    omega

/-- **Shortest-cost lower bound**: every execution `u ∈ ExecLang N` executes at least
`N.shortestCost` visible activity transitions. -/
theorem shortestCost_le_execVisibleCount {N : SBWFNet A} {u : List (ModelStep A)}
    (hu : u ∈ ExecLang N) : N.shortestCost ≤ execVisibleCount N u :=
  shortestCost_le_execVisibleCount_of_mem_execLangAt N.blockAt_nil hu

/-- Every sub-block `N.blockAt pref = some N'` admits a model-only execution in `ExecLangAt N' pref`
executing exactly `N'.shortestCost` visible activity transitions. -/
theorem exists_execLangAt_execVisibleCount_eq_shortestCost {N N' : SBWFNet A} {pref : BlockAddr}
    (hblk : N.blockAt pref = some N') :
    ∃ u ∈ ExecLangAt N' pref, syncCount u = 0 ∧ execVisibleCount N u = N'.shortestCost := by
  induction N' generalizing pref with
  | act a =>
    exact ⟨[.skip pref], Or.inr rfl, rfl, by simp [leafVisibleCost_skip_def, hblk]⟩
  | tau =>
    exact ⟨[.skip pref], rfl, rfl, by simp [leafVisibleCost_skip_def, hblk]⟩
  | seq L R ihL ihR =>
    rcases ihL (blockAt_append_child hblk false rfl) with ⟨u₁, hu₁, hs₁, hc₁⟩
    rcases ihR (blockAt_append_child hblk true rfl) with ⟨u₂, hu₂, hs₂, hc₂⟩
    exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, by simp [hs₁, hs₂], by simp [hc₁, hc₂]⟩
  | xor L R ihL ihR =>
    by_cases hle : L.shortestCost ≤ R.shortestCost
    · rcases ihL (blockAt_append_child hblk false rfl) with ⟨u₁, hu₁, hs₁, hc₁⟩
      exact ⟨u₁, Or.inl hu₁, hs₁, by simp [hc₁, Nat.min_eq_left hle]⟩
    · rcases ihR (blockAt_append_child hblk true rfl) with ⟨u₂, hu₂, hs₂, hc₂⟩
      exact ⟨u₂, Or.inr hu₂, hs₂, by simp [hc₂, Nat.min_eq_right (Nat.le_of_not_le hle)]⟩
  | and L R ihL ihR =>
    rcases ihL (blockAt_append_child hblk false rfl) with ⟨u₁, hu₁, hs₁, hc₁⟩
    rcases ihR (blockAt_append_child hblk true rfl) with ⟨u₂, hu₂, hs₂, hc₂⟩
    have hint : IsInterleaving u₁ u₂ (u₁ ++ u₂) := by
      clear hu₁ hu₂ hs₁ hs₂ hc₁ hc₂ hblk
      induction u₁ with
      | nil => exact IsInterleaving.nil_left u₂
      | cons x _ ih => exact .left x ih
    exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, hint⟩, by simp [hs₁, hs₂], by simp [hc₁, hc₂]⟩
  | loop L R ihL _ =>
    rcases ihL (blockAt_append_child hblk false rfl) with ⟨u₀, hu₀, hs₀, hc₀⟩
    exact ⟨u₀, ⟨u₀, hu₀, [], by simp, by simp⟩, hs₀, by simpa using hc₀⟩

/-- **Shortest-cost attainment**: every SBWF-net `N` admits a model-only execution `u ∈ ExecLang N`
whose visible-transition count equals `N.shortestCost`. -/
theorem exists_execLang_execVisibleCount_eq_shortestCost (N : SBWFNet A) :
    ∃ u ∈ ExecLang N, syncCount u = 0 ∧ execVisibleCount N u = N.shortestCost :=
  exists_execLangAt_execVisibleCount_eq_shortestCost N.blockAt_nil

/-! ### 2. Move Cost $\bar{\kappa}$, Cost Monotonicity under Transformation, and Optimality -/

/-- Cost of a single `ModelStep` in a mix or skip execution (`0` on `.sync`, `N.blockCost p` on
`.skip p`). -/
def modelStepCost (N : SBWFNet A) : ModelStep A → ℕ
  | .sync _ _ => 0
  | .skip p => N.blockCost p

@[simp, grind =] theorem modelStepCost_sync (N : SBWFNet A) (p : BlockAddr) (a : A) :
    modelStepCost N (.sync p a) = 0 := by rfl

@[simp, grind =] theorem modelStepCost_skip (N : SBWFNet A) (p : BlockAddr) :
    modelStepCost N (.skip p) = N.blockCost p := by rfl

/-- Total model-skip cost of a model step sequence `u` on `N`. -/
def modelAlignCost (N : SBWFNet A) (u : List (ModelStep A)) : ℕ :=
  (u.map (modelStepCost N)).sum

/-- Definitional expansion of `modelAlignCost`. -/
theorem modelAlignCost_def (N : SBWFNet A) (u : List (ModelStep A)) :
    modelAlignCost N u = (u.map (modelStepCost N)).sum := by rfl

@[simp, grind =] theorem modelAlignCost_nil (N : SBWFNet A) :
    modelAlignCost N ([] : List (ModelStep A)) = 0 := by rfl

@[simp, grind =] theorem modelAlignCost_cons (N : SBWFNet A) (m : ModelStep A)
    (u : List (ModelStep A)) :
    modelAlignCost N (m :: u) = modelStepCost N m + modelAlignCost N u := by rfl

@[simp, grind =] theorem modelAlignCost_append (N : SBWFNet A)
    (u v : List (ModelStep A)) :
    modelAlignCost N (u ++ v) = modelAlignCost N u + modelAlignCost N v := by
  simp [modelAlignCost]

/-- `modelAlignCost` is additive across any interleaving. -/
theorem IsInterleaving.modelAlignCost_eq (N : SBWFNet A) {u₁ u₂ w : List (ModelStep A)}
    (h : IsInterleaving u₁ u₂ w) :
    modelAlignCost N w = modelAlignCost N u₁ + modelAlignCost N u₂ := by
  induction h with
  | nil => rfl
  | left _ _ ih | right _ _ ih => simp [ih]; omega

/-- Cost $\bar{\kappa}(m)$ (`moveCost N m`) of a skip alignment move `m` on an SBWF-net `N`:
`1` for a log move, `0` for a synchronous move, and $\kappa(N')$ (`N.blockCost p`) for a skip move
skipping block `p`. -/
def moveCost (N : SBWFNet A) : SkipAlignMove A → ℕ
  | .log _ => 1
  | .sync _ _ => 0
  | .skip p => N.blockCost p

@[simp, grind =] theorem moveCost_log (N : SBWFNet A) (e : A) :
    moveCost N (.log e) = 1 := by rfl

@[simp, grind =] theorem moveCost_sync (N : SBWFNet A) (e : A) (p : BlockAddr) :
    moveCost N (.sync e p) = 0 := by rfl

@[simp, grind =] theorem moveCost_skip (N : SBWFNet A) (p : BlockAddr) :
    moveCost N (.skip p) = N.blockCost p := by rfl

/-- Total cost $\bar{\kappa}(\delta)$ (`skipAlignCost N δ`) of a skip alignment move sequence `δ`
on an SBWF-net `N`. -/
def skipAlignCost (N : SBWFNet A) (δ : List (SkipAlignMove A)) : ℕ :=
  (δ.map (moveCost N)).sum

/-- Definitional expansion of `skipAlignCost`. -/
theorem skipAlignCost_def (N : SBWFNet A) (δ : List (SkipAlignMove A)) :
    skipAlignCost N δ = (δ.map (moveCost N)).sum := by rfl

@[simp, grind =] theorem skipAlignCost_nil (N : SBWFNet A) :
    skipAlignCost N ([] : List (SkipAlignMove A)) = 0 := by rfl

@[simp, grind =] theorem skipAlignCost_cons (N : SBWFNet A) (m : SkipAlignMove A)
    (δ : List (SkipAlignMove A)) :
    skipAlignCost N (m :: δ) = moveCost N m + skipAlignCost N δ := by
  simp [skipAlignCost]

@[grind =] theorem skipAlignCost_singleton (N : SBWFNet A) (m : SkipAlignMove A) :
    skipAlignCost N [m] = moveCost N m := by
  simp [skipAlignCost]

@[simp, grind =] theorem skipAlignCost_append (N : SBWFNet A)
    (δ₁ δ₂ : List (SkipAlignMove A)) :
    skipAlignCost N (δ₁ ++ δ₂) = skipAlignCost N δ₁ + skipAlignCost N δ₂ := by
  simp [skipAlignCost]

/-- Decomposition of `skipAlignCost` into non-skip cost plus model-skip cost. -/
theorem skipAlignCost_eq_nonSkipProj_add_modelAlignCost (N : SBWFNet A)
    (δ : List (SkipAlignMove A)) :
    skipAlignCost N δ =
      skipAlignCost N (nonSkipProj δ) + modelAlignCost N (modelProj δ) := by
  induction δ with
  | nil => rfl
  | cons m rest ih =>
    cases m <;> simp [ih] <;> omega

/-- Standard cost of a single alignment move (`1` for `.log`, `0` for `.sync`, `N.blockCost p` for
`.model p`, which equals `1` on visible leaves and `0` on silent leaves). -/
def alignMoveCost (N : SBWFNet A) : AlignMove A → ℕ
  | .log _ => 1
  | .sync _ _ => 0
  | .model p => N.blockCost p

@[simp, grind =] theorem alignMoveCost_log (N : SBWFNet A) (e : A) :
    alignMoveCost N (.log e) = 1 := by rfl

@[simp, grind =] theorem alignMoveCost_sync (N : SBWFNet A) (e : A) (p : BlockAddr) :
    alignMoveCost N (.sync e p) = 0 := by rfl

@[simp, grind =] theorem alignMoveCost_model (N : SBWFNet A) (p : BlockAddr) :
    alignMoveCost N (.model p) = N.blockCost p := by rfl

/-- Standard total cost of an alignment `γ` on an SBWF-net `N`. -/
def alignCost (N : SBWFNet A) (γ : List (AlignMove A)) : ℕ :=
  (γ.map (alignMoveCost N)).sum

/-- Definitional expansion of `alignCost`. -/
theorem alignCost_def (N : SBWFNet A) (γ : List (AlignMove A)) :
    alignCost N γ = (γ.map (alignMoveCost N)).sum := by rfl

/-- Replacing model moves by leaf skip moves preserves exact alignment cost. -/
@[simp, grind =] theorem skipAlignCost_toMixAlignment (N : SBWFNet A) (γ : List (AlignMove A)) :
    skipAlignCost N (toMixAlignment γ) = alignCost N γ := by
  induction γ with
  | nil => rfl
  | cons m rest ih =>
    rw [alignCost_def, List.map_cons, List.sum_cons, ← alignCost_def]
    cases m <;> simp [toMixAlignment_def, skipAlignCost_def] <;>
      simpa [toMixAlignment_def, skipAlignCost_def] using ih

private lemma loopFlat_nil : loopFlat (A := A) [] = [] := by rfl

private lemma loopFlat_cons (p : List (ModelStep A) × List (ModelStep A))
    (rest : List (List (ModelStep A) × List (ModelStep A))) :
    loopFlat (p :: rest) = p.1 ++ p.2 ++ loopFlat rest := by rfl

private lemma loopFlat_append
    (l₁ l₂ : List (List (ModelStep A) × List (ModelStep A))) :
    loopFlat (l₁ ++ l₂) = loopFlat l₁ ++ loopFlat l₂ := by
  exact List.flatMap_append

/-- Every model-level transformation step `(L1–L4, C1–C2)` is non-increasing in `modelAlignCost`. -/
theorem ModelTransformStepAt.modelAlignCost_le {N N' : SBWFNet A} {pref : BlockAddr}
    {u u' : List (ModelStep A)} (hstep : ModelTransformStepAt N' pref u u')
    (hblk : N.blockAt pref = some N') :
    modelAlignCost N u' ≤ modelAlignCost N u := by
  induction hstep with
  | l1_seq L R p =>
    have hL := blockAt_append_child hblk false rfl
    have hR := blockAt_append_child hblk true rfl
    simp [hblk, hL, hR]
  | l2_xor_left L R p =>
    have hL := blockAt_append_child hblk false rfl
    simp [hblk, hL]
  | l2_xor_right L R p =>
    have hR := blockAt_append_child hblk true rfl
    simp [hblk, hR]
  | l3_and L R p w hw =>
    have hL := blockAt_append_child hblk false rfl
    have hR := blockAt_append_child hblk true rfl
    rw [hw.modelAlignCost_eq N]
    simp [hblk, hL, hR]
  | l4_loop L R p =>
    have hL := blockAt_append_child hblk false rfl
    simp [hblk, hL]
  | c1_loop_head L R p u₁ rest _ _ =>
    simp only [loopFlat_cons, modelAlignCost_append, modelAlignCost_cons,
      modelStepCost_skip]
    omega
  | c1_loop_inner L R p u₀ vᵢ uNext pre suf _ _ _ _ _ =>
    simp only [loopFlat_append, loopFlat_cons, loopFlat_nil, List.append_nil,
      modelAlignCost_append, modelAlignCost_cons, modelStepCost_skip]
    omega
  | c2_loop L R p u₀ pre suf _ _ _ =>
    simp only [loopFlat_append, loopFlat_cons, loopFlat_nil, List.append_nil,
      modelAlignCost_append, modelAlignCost_cons, modelStepCost_skip]
    omega
  | seq_left L R p _ _ ih =>
    have := ih (blockAt_append_child hblk false rfl)
    simp only [modelAlignCost_append]
    omega
  | seq_right L R p _ _ ih =>
    have := ih (blockAt_append_child hblk true rfl)
    simp only [modelAlignCost_append]
    omega
  | xor_left L R p _ ih => exact ih (blockAt_append_child hblk false rfl)
  | xor_right L R p _ ih => exact ih (blockAt_append_child hblk true rfl)
  | and_left L R p _ _ hw hw' _ ih =>
    have := ih (blockAt_append_child hblk false rfl)
    rw [hw.modelAlignCost_eq N, hw'.modelAlignCost_eq N]
    omega
  | and_right L R p _ _ hw hw' _ ih =>
    have := ih (blockAt_append_child hblk true rfl)
    rw [hw.modelAlignCost_eq N, hw'.modelAlignCost_eq N]
    omega
  | loop_head L R p _ _ _ ih =>
    have := ih (blockAt_append_child hblk false rfl)
    simp only [modelAlignCost_append]
    omega
  | loop_pair_redo L R p _ _ _ _ _ _ _ _ _ ih =>
    have := ih (blockAt_append_child hblk true rfl)
    simp only [loopFlat_append, loopFlat_cons, loopFlat_nil, List.append_nil,
      modelAlignCost_append]
    omega
  | loop_pair_body L R p _ _ _ _ _ _ _ _ _ ih =>
    have := ih (blockAt_append_child hblk false rfl)
    simp only [loopFlat_append, loopFlat_cons, loopFlat_nil, List.append_nil,
      modelAlignCost_append]
    omega

/-- Every alignment-level transformation step `TransformStep N` is non-increasing in
`skipAlignCost N`. -/
theorem TransformStep.skipAlignCost_le {N : SBWFNet A} {γ₁ γ₂ : List (SkipAlignMove A)}
    (h : TransformStep N γ₁ γ₂) :
    skipAlignCost N γ₂ ≤ skipAlignCost N γ₁ := by
  rw [skipAlignCost_eq_nonSkipProj_add_modelAlignCost N γ₁,
    skipAlignCost_eq_nonSkipProj_add_modelAlignCost N γ₂, h.1]
  exact Nat.add_le_add_left (h.2.modelAlignCost_le N.blockAt_nil) _

/-- Multi-step transformation `Relation.ReflTransGen (TransformStep N)` is non-increasing in
`skipAlignCost N`. -/
theorem skipAlignCost_le_of_reflTransGen_transformStep {N : SBWFNet A}
    {γ₁ γ₂ : List (SkipAlignMove A)}
    (h : Relation.ReflTransGen (TransformStep N) γ₁ γ₂) :
    skipAlignCost N γ₂ ≤ skipAlignCost N γ₁ := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact hstep.skipAlignCost_le.trans ih

/-- Every corresponding skip alignment `δ ∈ CorrespondingSkipAlignments N γ` has cost at most the
standard alignment cost `alignCost N γ`. -/
theorem skipAlignCost_le_alignCost_of_mem_correspondingSkipAlignments {N : SBWFNet A}
    {γ : List (AlignMove A)} {δ : List (SkipAlignMove A)}
    (hδ : δ ∈ CorrespondingSkipAlignments N γ) :
    skipAlignCost N δ ≤ alignCost N γ := by
  rw [← skipAlignCost_toMixAlignment N γ]
  exact skipAlignCost_le_of_reflTransGen_transformStep (mem_correspondingSkipAlignments_iff.mp hδ).1

/-- `skipAlignCost N` is invariant under list permutations (`List.Perm`). -/
theorem List.Perm.skipAlignCost_eq {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : δ₁.Perm δ₂) : skipAlignCost N δ₁ = skipAlignCost N δ₂ :=
  (h.map (moveCost N)).sum_eq

/-- Single-step reduction `ReductionStep N` preserves `skipAlignCost N`. -/
theorem ReductionStep.skipAlignCost_eq {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : ReductionStep N δ₁ δ₂) : skipAlignCost N δ₂ = skipAlignCost N δ₁ :=
  List.Perm.skipAlignCost_eq h.perm

/-- Multi-step reduction `Relation.ReflTransGen (ReductionStep N)` preserves `skipAlignCost N`. -/
theorem skipAlignCost_eq_of_reflTransGen_reductionStep {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : Relation.ReflTransGen (ReductionStep N) δ₁ δ₂) :
    skipAlignCost N δ₂ = skipAlignCost N δ₁ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.skipAlignCost_eq.trans ih

/-- Coinciding skip alignments (`CoincidingSkipAlignments N`) have identical `skipAlignCost N`. -/
theorem CoincidingSkipAlignments.skipAlignCost_eq {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : CoincidingSkipAlignments N δ₁ δ₂) :
    skipAlignCost N δ₁ = skipAlignCost N δ₂ :=
  List.Perm.skipAlignCost_eq h.properties.1

/-- A move sequence `δ` is a skip alignment in normal form for trace `σ` on SBWF-net `N`. -/
def IsNormalFormSkipAlignment (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) : Prop :=
  IsSkipAlignment N σ δ ∧ Relation.IsNormalForm (ReductionStep N) δ

/-- Definitional expansion of `IsNormalFormSkipAlignment`. -/
theorem isNormalFormSkipAlignment_def (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) :
    IsNormalFormSkipAlignment N σ δ =
      (IsSkipAlignment N σ δ ∧ Relation.IsNormalForm (ReductionStep N) δ) := by rfl

@[simp, grind =] theorem isNormalFormSkipAlignment_iff {N : SBWFNet A} {σ : Trace A}
    {δ : List (SkipAlignMove A)} :
    IsNormalFormSkipAlignment N σ δ ↔
      IsSkipAlignment N σ δ ∧ Relation.IsNormalForm (ReductionStep N) δ := Iff.rfl

/-- A move sequence `δ` is an optimal skip alignment for trace `σ` on SBWF-net `N`. -/
def IsOptimalSkipAlignment (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) : Prop :=
  IsSkipAlignment N σ δ ∧
    ∀ δ', IsSkipAlignment N σ δ' → skipAlignCost N δ ≤ skipAlignCost N δ'

/-- Definitional expansion of `IsOptimalSkipAlignment`. -/
theorem isOptimalSkipAlignment_def (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) :
    IsOptimalSkipAlignment N σ δ =
      (IsSkipAlignment N σ δ ∧
        ∀ δ', IsSkipAlignment N σ δ' → skipAlignCost N δ ≤ skipAlignCost N δ') := by rfl

@[simp, grind =] theorem isOptimalSkipAlignment_iff {N : SBWFNet A} {σ : Trace A}
    {δ : List (SkipAlignMove A)} :
    IsOptimalSkipAlignment N σ δ ↔
      IsSkipAlignment N σ δ ∧
        ∀ δ', IsSkipAlignment N σ δ' → skipAlignCost N δ ≤ skipAlignCost N δ' := Iff.rfl

/-- A move sequence `δ` is an optimal skip alignment in normal form for trace `σ` on `N`. -/
def IsOptimalNormalFormSkipAlignment (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) : Prop :=
  IsNormalFormSkipAlignment N σ δ ∧
    ∀ δ', IsSkipAlignment N σ δ' → skipAlignCost N δ ≤ skipAlignCost N δ'

/-- Definitional expansion of `IsOptimalNormalFormSkipAlignment`. -/
theorem isOptimalNormalFormSkipAlignment_def (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) :
    IsOptimalNormalFormSkipAlignment N σ δ =
      (IsNormalFormSkipAlignment N σ δ ∧
        ∀ δ', IsSkipAlignment N σ δ' → skipAlignCost N δ ≤ skipAlignCost N δ') := by rfl

/-- Every optimal normal-form skip alignment is an optimal skip alignment. -/
theorem IsOptimalNormalFormSkipAlignment.isOptimalSkipAlignment
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (h : IsOptimalNormalFormSkipAlignment N σ δ) :
    IsOptimalSkipAlignment N σ δ :=
  ⟨h.1.1, h.2⟩

/-- Every skip alignment `δ` for `σ` on `N` reduces under `ReductionStep N` to a normal-form skip
alignment `δ'` with the same cost `skipAlignCost N δ' = skipAlignCost N δ`. -/
theorem exists_normalFormSkipAlignment_of_isSkipAlignment
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (hδ : IsSkipAlignment N σ δ) :
    ∃ δ', Relation.HasNormalForm (ReductionStep N) δ δ' ∧
      IsNormalFormSkipAlignment N σ δ' ∧
      skipAlignCost N δ' = skipAlignCost N δ := by
  rcases Relation.exists_hasNormalForm_of_isTerminating (isTerminating_reductionStep N) δ with
    ⟨δ', hnf⟩
  exact ⟨δ', hnf,
    ⟨(isSkipAlignment_and_nonSkipProj_of_reflTransGen_reductionStep hδ hnf.1).1, hnf.2⟩,
    skipAlignCost_eq_of_reflTransGen_reductionStep hnf.1⟩

/-- Because reduction preserves `skipAlignCost N`, a normal-form skip alignment is optimal among
all skip alignments if and only if it is optimal among all normal-form skip alignments. -/
theorem isOptimalNormalFormSkipAlignment_iff {N : SBWFNet A} {σ : Trace A}
    {δ : List (SkipAlignMove A)} :
    IsOptimalNormalFormSkipAlignment N σ δ ↔
      IsNormalFormSkipAlignment N σ δ ∧
        ∀ δ', IsNormalFormSkipAlignment N σ δ' → skipAlignCost N δ ≤ skipAlignCost N δ' := by
  refine ⟨fun ⟨hnf, hopt⟩ ↦ ⟨hnf, fun δ' hnf' ↦ hopt δ' hnf'.1⟩, fun ⟨hnf, hopt⟩ ↦ ⟨hnf, ?_⟩⟩
  intro δ' hskip'
  rcases exists_normalFormSkipAlignment_of_isSkipAlignment hskip' with ⟨δ'', _, hnf'', hcost⟩
  rw [← hcost]
  exact hopt δ'' hnf''

private lemma logProj_map_log (σ : Trace A) :
    logProj (σ.map SkipAlignMove.log) = σ := by
  induction σ with
  | nil => rfl
  | cons e σ ih => simp [ih]

private lemma modelProj_map_log (σ : Trace A) :
    modelProj (σ.map SkipAlignMove.log) = [] := by
  induction σ with
  | nil => rfl
  | cons e σ ih => simp [ih]

private lemma t1Count_map_log_append_skip (σ : Trace A) (p : BlockAddr) :
    t1Count (σ.map SkipAlignMove.log ++ [.skip p]) = 0 := by
  induction σ with
  | nil => rfl
  | cons e σ ih => simpa using ih

private lemma t2Count_map_log_append_skip (σ : Trace A) (p : BlockAddr) :
    t2Count (σ.map SkipAlignMove.log ++ [.skip p]) = 0 := by
  induction σ with
  | nil => rfl
  | cons e σ ih => simpa using ih

/-- For any SBWF-net `N` and trace `σ`, `σ.map SkipAlignMove.log ++ [.skip []]` is a valid
normal-form skip alignment for `σ` on `N`. -/
theorem isNormalFormSkipAlignment_map_log_append_root_skip (N : SBWFNet A) (σ : Trace A) :
    IsNormalFormSkipAlignment N σ (σ.map SkipAlignMove.log ++ [.skip []]) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [logProj_map_log]
  · rw [modelProj_append, modelProj_map_log, List.nil_append]
    exact skip_mem_skipLangAt N []
  · intro δ' hstep
    have hlt := hstep.reductionWeight_lt
    have hzero : reductionWeight (σ.map SkipAlignMove.log ++ [.skip []]) = 0 := by
      rw [reductionWeight_def, t1Count_map_log_append_skip, t2Count_map_log_append_skip,
        Nat.mul_zero, Nat.add_zero]
    omega

/-- Every trace `σ` and SBWF-net `N` admit at least one normal-form skip alignment. -/
theorem exists_isNormalFormSkipAlignment (N : SBWFNet A) (σ : Trace A) :
    ∃ δ : List (SkipAlignMove A), IsNormalFormSkipAlignment N σ δ :=
  ⟨σ.map SkipAlignMove.log ++ [.skip []], isNormalFormSkipAlignment_map_log_append_root_skip N σ⟩

/-- Every trace `σ` and SBWF-net `N` admit at least one optimal normal-form skip alignment. -/
theorem exists_isOptimalNormalFormSkipAlignment (N : SBWFNet A) (σ : Trace A) :
    ∃ δ : List (SkipAlignMove A), IsOptimalNormalFormSkipAlignment N σ δ := by
  classical
  have hex : ∃ c : ℕ, ∃ δ, IsNormalFormSkipAlignment N σ δ ∧ skipAlignCost N δ = c := by
    rcases exists_isNormalFormSkipAlignment N σ with ⟨δ₀, hδ₀⟩
    exact ⟨skipAlignCost N δ₀, δ₀, hδ₀, rfl⟩
  rcases Nat.find_spec hex with ⟨δ, hδ_nf, hδ_cost⟩
  refine ⟨δ, isOptimalNormalFormSkipAlignment_iff.mpr ⟨hδ_nf, fun δ' hδ'_nf ↦ ?_⟩⟩
  rw [hδ_cost]
  exact Nat.find_min' hex ⟨δ', hδ'_nf, rfl⟩

/-! ### 3. Algorithm 1 Search Space, Trace-Independent Test `r`, and Genuine `(T3)` Proof -/

/-- Any prefix `δ₁` of a `ReductionStep N`-normal form `δ₁ ++ δ₂` is itself in
`ReductionStep N`-normal form. -/
theorem isNormalForm_of_append_left {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (hnf : Relation.IsNormalForm (ReductionStep N) (δ₁ ++ δ₂)) :
    Relation.IsNormalForm (ReductionStep N) δ₁ :=
  fun _ hstep ↦ hnf _ (hstep.append_right δ₂)

/-- Any suffix `δ₂` of a `ReductionStep N`-normal form `δ₁ ++ δ₂` is itself in
`ReductionStep N`-normal form. -/
theorem isNormalForm_of_append_right {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (hnf : Relation.IsNormalForm (ReductionStep N) (δ₁ ++ δ₂)) :
    Relation.IsNormalForm (ReductionStep N) δ₂ :=
  fun _ hstep ↦ hnf _ (hstep.append_left δ₁)

/-- A search state $(\delta, \sigma')$ in the state space of Algorithm 1. -/
@[ext]
structure SearchState (A : Type*) where
  /-- The partial skip alignment $\delta$ constructed so far. -/
  partialAlign : List (SkipAlignMove A)
  /-- The remaining suffix $\sigma'$ of the trace $\sigma$ still to be aligned. -/
  remainingTrace : Trace A
  deriving DecidableEq, Repr

/-- The initial search state $(\langle\rangle, \sigma)$ for a trace $\sigma$. -/
def initialSearchState (σ : Trace A) : SearchState A := ⟨[], σ⟩

/-- Definitional expansion of `initialSearchState`. -/
theorem initialSearchState_def (σ : Trace A) : initialSearchState σ = ⟨[], σ⟩ := by rfl

@[simp, grind =] theorem initialSearchState_partialAlign (σ : Trace A) :
    (initialSearchState σ).partialAlign = [] := by rfl

@[simp, grind =] theorem initialSearchState_remainingTrace (σ : Trace A) :
    (initialSearchState σ).remainingTrace = σ := by rfl

/-- A search state `s = (δ, σ')` is a goal state for `N` if `σ' = []` and
`modelProj δ ∈ SkipLang N`. -/
def IsSearchGoal (N : SBWFNet A) (s : SearchState A) : Prop :=
  s.remainingTrace = [] ∧ modelProj s.partialAlign ∈ SkipLang N

/-- Definitional expansion of `IsSearchGoal`. -/
theorem isSearchGoal_def (N : SBWFNet A) (s : SearchState A) :
    IsSearchGoal N s = (s.remainingTrace = [] ∧ modelProj s.partialAlign ∈ SkipLang N) := by rfl

@[simp, grind =] theorem isSearchGoal_iff {N : SBWFNet A} {s : SearchState A} :
    IsSearchGoal N s ↔ s.remainingTrace = [] ∧ modelProj s.partialAlign ∈ SkipLang N := Iff.rfl

/-- Boolean check whether a partial skip alignment `δ` ends with a skip move `.skip _`. -/
def endsWithSkip (δ : List (SkipAlignMove A)) : Bool :=
  match δ.getLast? with
  | some (.skip _) => true
  | _ => false

/-- Definitional expansion of `endsWithSkip`. -/
theorem endsWithSkip_def (δ : List (SkipAlignMove A)) :
    endsWithSkip δ =
      match δ.getLast? with
      | some (.skip _) => true
      | _ => false := by rfl

@[simp, grind =] theorem endsWithSkip_nil : endsWithSkip (A := A) [] = false := by rfl

@[simp, grind =] theorem endsWithSkip_append_singleton_log
    (δ : List (SkipAlignMove A)) (e : A) :
    endsWithSkip (δ ++ [.log e]) = false := by
  simp [endsWithSkip]

@[simp, grind =] theorem endsWithSkip_append_singleton_sync
    (δ : List (SkipAlignMove A)) (e : A) (t : BlockAddr) :
    endsWithSkip (δ ++ [.sync e t]) = false := by
  simp [endsWithSkip]

@[simp, grind =] theorem endsWithSkip_append_singleton_skip
    (δ : List (SkipAlignMove A)) (p : BlockAddr) :
    endsWithSkip (δ ++ [.skip p]) = true := by
  simp [endsWithSkip]

/-- Trace-independent normal-form extendability predicate `CanExtendToNormalForm N δ` formalizing
Algorithm 1's Boolean test $\mathrm{r}(\delta)$: the partial skip alignment `δ` can be extended by
a suffix `suffix` to a sequence `δ ++ suffix` whose model projection lies in `SkipLang N` and which
is in `ReductionStep N`-normal form. -/
def CanExtendToNormalForm (N : SBWFNet A) (δ : List (SkipAlignMove A)) : Prop :=
  ∃ suffix : List (SkipAlignMove A),
    modelProj (δ ++ suffix) ∈ SkipLang N ∧
    Relation.IsNormalForm (ReductionStep N) (δ ++ suffix)

/-- Definitional expansion of `CanExtendToNormalForm`. -/
theorem canExtendToNormalForm_def (N : SBWFNet A) (δ : List (SkipAlignMove A)) :
    CanExtendToNormalForm N δ =
      (∃ suffix : List (SkipAlignMove A),
        modelProj (δ ++ suffix) ∈ SkipLang N ∧
        Relation.IsNormalForm (ReductionStep N) (δ ++ suffix)) := by rfl

@[simp, grind =] theorem canExtendToNormalForm_iff {N : SBWFNet A} {δ : List (SkipAlignMove A)} :
    CanExtendToNormalForm N δ ↔
      ∃ suffix : List (SkipAlignMove A),
        modelProj (δ ++ suffix) ∈ SkipLang N ∧
        Relation.IsNormalForm (ReductionStep N) (δ ++ suffix) := Iff.rfl

/-- The empty partial alignment `[]` satisfies `CanExtendToNormalForm N`. -/
theorem canExtendToNormalForm_nil (N : SBWFNet A) :
    CanExtendToNormalForm N ([] : List (SkipAlignMove A)) := by
  have hnf := isNormalFormSkipAlignment_map_log_append_root_skip N ([] : Trace A)
  exact ⟨[.skip []], by simpa using hnf.1.2, by simpa using hnf.2⟩

/-- Any partial alignment satisfying `CanExtendToNormalForm N δ` is in `ReductionStep N`-normal
form. -/
theorem CanExtendToNormalForm.isNormalForm {N : SBWFNet A} {δ : List (SkipAlignMove A)}
    (h : CanExtendToNormalForm N δ) : Relation.IsNormalForm (ReductionStep N) δ := by
  rcases h with ⟨_, _, hnf⟩
  exact isNormalForm_of_append_left hnf

/-- Any partial alignment satisfying `CanExtendToNormalForm N δ` has `modelProj δ` extendable to a
complete execution in `SkipLang N`. -/
theorem CanExtendToNormalForm.exists_skipLang_prefix {N : SBWFNet A} {δ : List (SkipAlignMove A)}
    (h : CanExtendToNormalForm N δ) : ∃ u ∈ SkipLang N, modelProj δ <+: u := by
  rcases h with ⟨suffix, hskip, _⟩
  exact ⟨modelProj (δ ++ suffix), hskip, ⟨modelProj suffix, (modelProj_append δ suffix).symm⟩⟩

private lemma take_eq_append_of_le {α : Type*} {a b u v : List α}
    (heq : a ++ b = u ++ v) (hle : u.length ≤ a.length) :
    a = u ++ v.take (a.length - u.length) := by
  have htake := congrArg (List.take a.length) heq
  rw [List.take_left, List.take_append, List.take_of_length_le hle] at htake
  exact htake

private lemma drop_eq_append_of_le {α : Type*} {a b u v : List α}
    (heq : a ++ b = u ++ v) (hle : a.length ≤ u.length) :
    b = u.drop a.length ++ v := by
  have hdrop := congrArg (List.drop a.length) heq
  rw [List.drop_left, List.drop_append_of_le_length hle] at hdrop
  exact hdrop

private lemma split_redex_around_elem {α : Type*} {a b pre mid suf : List α} {x : α}
    (heq : a ++ x :: b = pre ++ mid ++ suf) (hx : x ∉ mid) :
    (∃ r, a = pre ++ mid ++ r) ∨ (∃ l, b = l ++ mid ++ suf) := by
  by_cases hle : pre.length + mid.length ≤ a.length
  · left
    have htake := take_eq_append_of_le (a := a) (b := x :: b) (u := pre ++ mid) (v := suf)
      heq (by simpa using hle)
    exact ⟨suf.take (a.length - (pre ++ mid).length), htake⟩
  · by_cases hge : a.length + 1 ≤ pre.length
    · right
      have heq' : (a ++ [x]) ++ b = pre ++ (mid ++ suf) := by
        simpa [List.append_assoc] using heq
      have hdrop := drop_eq_append_of_le heq' (by simpa using hge)
      exact ⟨pre.drop (a.length + 1), by simpa [List.append_assoc] using hdrop⟩
    · exfalso
      have hlo : pre.length ≤ a.length := by omega
      have hhi : a.length < pre.length + mid.length := by omega
      have hidx : a.length - pre.length < mid.length := by omega
      have hget : (a ++ x :: b)[a.length]'(by simp) =
          (pre ++ (mid ++ suf))[a.length]'(by
            rw [← List.append_assoc, ← heq]; simp) := by
        simp [← List.append_assoc, heq]
      have hl : (a ++ x :: b)[a.length]'(by simp) = x := by simp
      have hr : (pre ++ (mid ++ suf))[a.length]'(by
          rw [← List.append_assoc, ← heq]; simp) = mid[a.length - pre.length]'hidx := by
        rw [List.getElem_append_right hlo, List.getElem_append_left hidx]
      rw [hl, hr] at hget
      exact hx (hget ▸ List.getElem_mem hidx)

/-- **Genuine `(T3)` normal-form preservation lemma**: appending a log move `.log e` to a partial
skip alignment `δ` with `CanExtendToNormalForm N δ` and `endsWithSkip δ = false` preserves
`CanExtendToNormalForm N` without invoking the test $\mathrm{r}$. -/
theorem canExtendToNormalForm_append_log {N : SBWFNet A} {δ : List (SkipAlignMove A)}
    (hcan : CanExtendToNormalForm N δ) (hends : endsWithSkip δ = false) (e : A) :
    CanExtendToNormalForm N (δ ++ [.log e]) := by
  rcases hcan with ⟨suffix, hskip, hnf⟩
  refine ⟨suffix, ?_, ?_⟩
  · simpa [modelProj_append] using hskip
  · intro δ' hstep
    have hnfL := isNormalForm_of_append_left hnf
    have hnfR := isNormalForm_of_append_right hnf
    generalize hs : (δ ++ [.log e]) ++ suffix = s at hstep
    cases hstep with
    | r1 pre suf p e' =>
      have heq' : δ ++ SkipAlignMove.log e :: suffix =
          pre ++ [SkipAlignMove.skip p, SkipAlignMove.log e'] ++ suf := by
        simpa [List.append_assoc] using hs
      by_cases hle : pre.length + 2 ≤ δ.length
      · have htake := take_eq_append_of_le (a := δ) (b := SkipAlignMove.log e :: suffix)
          (u := pre ++ [SkipAlignMove.skip p, SkipAlignMove.log e']) (v := suf)
          heq' (by simpa using hle)
        exact hnfL _ (htake.symm ▸ ReductionStep.r1 pre
          (suf.take (δ.length - (pre ++ [SkipAlignMove.skip p, SkipAlignMove.log e']).length))
          p e')
      · by_cases hge : δ.length + 1 ≤ pre.length
        · have heq'' : (δ ++ [SkipAlignMove.log e]) ++ suffix =
              pre ++ ([SkipAlignMove.skip p, SkipAlignMove.log e'] ++ suf) := by
            simpa [List.append_assoc] using heq'
          have hdrop := drop_eq_append_of_le heq'' (by simpa using hge)
          exact hnfR _ ((by simpa [List.append_assoc] using hdrop :
            suffix = pre.drop (δ.length + 1) ++
              [SkipAlignMove.skip p, SkipAlignMove.log e'] ++ suf).symm ▸
                ReductionStep.r1 (pre.drop (δ.length + 1)) suf p e')
        · by_cases hpre : pre.length = δ.length
          · have hheq : δ ++ SkipAlignMove.log e :: suffix =
                pre ++ ([SkipAlignMove.skip p, SkipAlignMove.log e'] ++ suf) := by
              simpa [List.append_assoc] using heq'
            have hget : (δ ++ SkipAlignMove.log e :: suffix)[δ.length]'(by simp) =
                (pre ++ ([SkipAlignMove.skip p, SkipAlignMove.log e'] ++ suf))[δ.length]'(by
                  rw [← hheq]; simp) := by
              simp [hheq]
            have hl : (δ ++ SkipAlignMove.log e :: suffix)[δ.length]'(by simp) =
                SkipAlignMove.log e := by simp
            have hr : (pre ++ ([SkipAlignMove.skip p, SkipAlignMove.log e'] ++ suf))[δ.length]'(by
                rw [← hheq]; simp) = SkipAlignMove.skip p := by
              rw [List.getElem_append_right (Nat.le_of_eq hpre)]
              simp [hpre]
            rw [hl, hr] at hget
            cases hget
          · have hpre1 : pre.length + 1 = δ.length := by omega
            have heq'' : δ ++ (SkipAlignMove.log e :: suffix) =
                (pre ++ [SkipAlignMove.skip p]) ++ (SkipAlignMove.log e' :: suf) := by
              simpa [List.append_assoc] using heq'
            have htake := take_eq_append_of_le heq'' (by simp [hpre1])
            have hδeq : δ = pre ++ [SkipAlignMove.skip p] := by simpa [hpre1] using htake
            rw [hδeq, endsWithSkip_append_singleton_skip] at hends
            exact Bool.noConfusion hends
    | r2 pre suf p t ws e' hpar hws =>
      have heq' : δ ++ SkipAlignMove.log e :: suffix =
          pre ++ (SkipAlignMove.skip p :: ws.map SkipAlignMove.skip ++
            [SkipAlignMove.sync e' t]) ++ suf := by
        simpa [List.append_assoc] using hs
      have hnotmem : SkipAlignMove.log e ∉
          (SkipAlignMove.skip p :: ws.map SkipAlignMove.skip ++
            [SkipAlignMove.sync e' t]) := by
        simp
      rcases split_redex_around_elem heq' hnotmem with ⟨r, hδ⟩ | ⟨l, hsuf⟩
      · have hstep' : ReductionStep N δ
            (pre ++ (ws.map SkipAlignMove.skip ++
              [SkipAlignMove.sync e' t, SkipAlignMove.skip p]) ++ r) := by
          rw [hδ]
          simpa [List.append_assoc] using ReductionStep.r2 pre r p t ws e' hpar hws
        exact hnfL _ hstep'
      · have hstep' : ReductionStep N suffix
            (l ++ (ws.map SkipAlignMove.skip ++
              [SkipAlignMove.sync e' t, SkipAlignMove.skip p]) ++ suf) := by
          rw [hsuf]
          simpa [List.append_assoc] using ReductionStep.r2 l suf p t ws e' hpar hws
        exact hnfR _ hstep'
    | r3 pre suf p₁ p₂ hpar hlt =>
      have heq' : δ ++ SkipAlignMove.log e :: suffix =
          pre ++ [SkipAlignMove.skip p₁, SkipAlignMove.skip p₂] ++ suf := by
        simpa [List.append_assoc] using hs
      have hnotmem : SkipAlignMove.log e ∉
          [SkipAlignMove.skip p₁, SkipAlignMove.skip p₂] := by simp
      rcases split_redex_around_elem heq' hnotmem with ⟨r, hδ⟩ | ⟨l, hsuf⟩
      · exact hnfL _ (hδ.symm ▸ ReductionStep.r3 pre r p₁ p₂ hpar hlt)
      · exact hnfR _ (hsuf.symm ▸ ReductionStep.r3 l suf p₁ p₂ hpar hlt)

/-- Trace-independent single transition step `Alg1Transition N s₁ s₂ c` of Algorithm 1 with step
cost `c`, consisting of rules (T1), (T2), and (T3). Rule `(T3)` does NOT invoke
`CanExtendToNormalForm`: normal-form preservation for `(T3)` is proved genuinely in
`canExtendToNormalForm_append_log`. -/
inductive Alg1Transition (N : SBWFNet A) :
    SearchState A → SearchState A → ℕ → Prop where
  /-- Rule (T1): when the remaining trace is empty and `δ` does not end with a skip move, append a
  non-empty sequence of skip moves `p.map SkipAlignMove.skip` completing a skip execution in
  `SkipLang N` and passing Algorithm 1's test `r` (`CanExtendToNormalForm N`). -/
  | t1 (δ : List (SkipAlignMove A)) (p : List BlockAddr) :
      endsWithSkip δ = false →
      p ≠ [] →
      (∀ addr ∈ p, addr ∈ N.blocks) →
      modelProj (δ ++ p.map SkipAlignMove.skip) ∈ SkipLang N →
      CanExtendToNormalForm N (δ ++ p.map SkipAlignMove.skip) →
      Alg1Transition N ⟨δ, []⟩ ⟨δ ++ p.map SkipAlignMove.skip, []⟩
        (skipAlignCost N (p.map SkipAlignMove.skip))
  /-- Rule (T2): when the remaining trace starts with `e` and `δ` does not end with a skip move,
  append a sequence of skip moves `p.map SkipAlignMove.skip` followed by a matching synchronous
  move `.sync e t` (`(t, e) ∈ N.ltrans`) passing Algorithm 1's test `r`. -/
  | t2 (δ : List (SkipAlignMove A)) (e : A) (σ'' : Trace A)
      (t : BlockAddr) (p : List BlockAddr) :
      endsWithSkip δ = false →
      (t, e) ∈ N.ltrans →
      (∀ addr ∈ p, addr ∈ N.blocks) →
      CanExtendToNormalForm N (δ ++ (p.map SkipAlignMove.skip ++ [.sync e t])) →
      Alg1Transition N ⟨δ, e :: σ''⟩
        ⟨δ ++ (p.map SkipAlignMove.skip ++ [.sync e t]), σ''⟩
        (skipAlignCost N (p.map SkipAlignMove.skip ++ [.sync e t]))
  /-- Rule (T3): when the remaining trace starts with `e` and `δ` does not end with a skip move,
  append the log move `.log e`. -/
  | t3 (δ : List (SkipAlignMove A)) (e : A) (σ'' : Trace A) :
      endsWithSkip δ = false →
      Alg1Transition N ⟨δ, e :: σ''⟩ ⟨δ ++ [.log e], σ''⟩ (moveCost N (.log e))

private lemma logProj_map_skip (p : List BlockAddr) :
    logProj (p.map (SkipAlignMove.skip (A := A))) = [] := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- Every `Alg1Transition` step starting from a state satisfying `CanExtendToNormalForm N` preserves
`CanExtendToNormalForm N`, trace coverage, and accumulates exact `skipAlignCost N`. -/
theorem Alg1Transition.invariants {N : SBWFNet A}
    {s₁ s₂ : SearchState A} {c : ℕ} (h : Alg1Transition N s₁ s₂ c)
    (hcan₁ : CanExtendToNormalForm N s₁.partialAlign) :
    skipAlignCost N s₂.partialAlign = skipAlignCost N s₁.partialAlign + c ∧
      CanExtendToNormalForm N s₂.partialAlign ∧
      logProj s₂.partialAlign ++ s₂.remainingTrace =
        logProj s₁.partialAlign ++ s₁.remainingTrace := by
  cases h with
  | t1 δ p _ _ _ _ hcan₂ =>
    exact ⟨by simp, hcan₂, by simp [logProj_map_skip]⟩
  | t2 δ e σ'' t p _ _ _ hcan₂ =>
    exact ⟨by simp, hcan₂, by simp [logProj_map_skip, List.append_assoc]⟩
  | t3 δ e σ'' hends =>
    exact ⟨by simp, canExtendToNormalForm_append_log hcan₁ hends e, by simp [List.append_assoc]⟩

/-- Multi-step search path `SearchPath N s₁ s₂ c` in the Algorithm 1 state space with total
accumulated edge cost `c`. -/
inductive SearchPath (N : SBWFNet A) :
    SearchState A → SearchState A → ℕ → Prop where
  | refl (s : SearchState A) : SearchPath N s s 0
  | step {s₁ s₂ s₃ : SearchState A} {c₁ c₂ : ℕ} :
      Alg1Transition N s₁ s₂ c₁ →
      SearchPath N s₂ s₃ c₂ →
      SearchPath N s₁ s₃ (c₁ + c₂)

/-- Concatenation of two search paths sums their costs. -/
theorem SearchPath.trans {N : SBWFNet A} {s₁ s₂ s₃ : SearchState A} {c₁ c₂ : ℕ}
    (h₁ : SearchPath N s₁ s₂ c₁) (h₂ : SearchPath N s₂ s₃ c₂) :
    SearchPath N s₁ s₃ (c₁ + c₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hstep _ ih =>
    rw [Nat.add_assoc]
    exact .step hstep (ih h₂)

/-- **Search path invariants**: along any `SearchPath N s₁ s₂ c` starting from a state `s₁` with
`CanExtendToNormalForm N s₁.partialAlign`, the target state `s₂` accumulates exact
`skipAlignCost N`, satisfies `CanExtendToNormalForm N s₂.partialAlign`, preserves trace coverage,
and has `s₂.partialAlign` in `ReductionStep N`-normal form. -/
theorem SearchPath.invariants {N : SBWFNet A} {s₁ s₂ : SearchState A} {c : ℕ}
    (hpath : SearchPath N s₁ s₂ c) (hcan₁ : CanExtendToNormalForm N s₁.partialAlign) :
    skipAlignCost N s₂.partialAlign = skipAlignCost N s₁.partialAlign + c ∧
      CanExtendToNormalForm N s₂.partialAlign ∧
      logProj s₂.partialAlign ++ s₂.remainingTrace =
        logProj s₁.partialAlign ++ s₁.remainingTrace ∧
      Relation.IsNormalForm (ReductionStep N) s₂.partialAlign := by
  induction hpath with
  | refl s =>
    exact ⟨by simp, hcan₁, rfl, hcan₁.isNormalForm⟩
  | step hstep _ ih =>
    rcases hstep.invariants hcan₁ with ⟨hcost₁, hcan_mid, htrace₁⟩
    rcases ih hcan_mid with ⟨hcost₂, hcan₂, htrace₂, hnf₂⟩
    exact ⟨by omega, hcan₂, htrace₂.trans htrace₁, hnf₂⟩

/-- A skip alignment `δ` reaches a goal state from `initialSearchState σ` with total cost `c`. -/
def ReachesGoalWithCost (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) (c : ℕ) : Prop :=
  SearchPath N (initialSearchState σ) ⟨δ, []⟩ c ∧ IsSearchGoal N ⟨δ, []⟩

/-- Definitional expansion of `ReachesGoalWithCost`. -/
theorem reachesGoalWithCost_def (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) (c : ℕ) :
    ReachesGoalWithCost N σ δ c =
      (SearchPath N (initialSearchState σ) ⟨δ, []⟩ c ∧ IsSearchGoal N ⟨δ, []⟩) := by rfl

@[simp, grind =] theorem reachesGoalWithCost_iff {N : SBWFNet A} {σ : Trace A}
    {δ : List (SkipAlignMove A)} {c : ℕ} :
    ReachesGoalWithCost N σ δ c ↔
      SearchPath N (initialSearchState σ) ⟨δ, []⟩ c ∧ IsSearchGoal N ⟨δ, []⟩ := Iff.rfl

/-- The set of all move sequences `δ` reached cost-minimally at goal states in Algorithm 1's
search space. -/
def extendedAStarSearch (N : SBWFNet A) (σ : Trace A) : Set (List (SkipAlignMove A)) :=
  {δ | ∃ c, ReachesGoalWithCost N σ δ c ∧
    ∀ δ' c', ReachesGoalWithCost N σ δ' c' → c ≤ c'}

/-- Definitional expansion of `extendedAStarSearch`. -/
theorem extendedAStarSearch_def (N : SBWFNet A) (σ : Trace A) :
    extendedAStarSearch N σ =
      {δ | ∃ c, ReachesGoalWithCost N σ δ c ∧
        ∀ δ' c', ReachesGoalWithCost N σ δ' c' → c ≤ c'} := by rfl

/-! ### 4. Lemma 16: Soundness and Completeness of Search Paths -/

/-- **Soundness of goal reachability**: every goal state `ReachesGoalWithCost N σ δ c` reached from
`initialSearchState σ` is a valid normal-form skip alignment for `σ` on `N` with cost
`c = skipAlignCost N δ`. -/
theorem isNormalFormSkipAlignment_and_cost_of_reachesGoalWithCost
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)} {c : ℕ}
    (h : ReachesGoalWithCost N σ δ c) :
    IsNormalFormSkipAlignment N σ δ ∧ c = skipAlignCost N δ := by
  rcases h with ⟨hpath, hgoal⟩
  rcases hpath.invariants (canExtendToNormalForm_nil N) with ⟨hcost, _, htrace, hnf⟩
  have hlog0 : logProj ([] : List (SkipAlignMove A)) = [] := rfl
  simp only [initialSearchState_partialAlign, initialSearchState_remainingTrace,
    skipAlignCost_nil, Nat.zero_add, List.append_nil, hlog0, List.nil_append] at hcost htrace
  exact ⟨⟨⟨htrace, hgoal.2⟩, hnf⟩, hcost.symm⟩

private lemma sync_valid_of_mem_mixLangAt {N : SBWFNet A} {pref t : BlockAddr} {e : A}
    {u : List (ModelStep A)} (hu : u ∈ MixLangAt N pref) (hm : ModelStep.sync t e ∈ u) :
    ∃ q, t = pref ++ q ∧ N.blockAt q = some (.act e) := by
  induction N generalizing pref u with
  | act a =>
    rcases hu with rfl | rfl
    · simp only [List.mem_singleton, ModelStep.sync.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨[], by simp, rfl⟩
    · simp at hm
  | tau =>
    rcases hu with rfl
    simp at hm
  | seq N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    · simp at hm
    · rcases List.mem_append.mp hm with hm₁ | hm₂
      · rcases ih₁ hu₁ hm₁ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
      · rcases ih₂ hu₂ hm₂ with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
  | xor N₁ N₂ ih₁ ih₂ =>
    rcases hu with (rfl | hu₁) | hu₂
    · simp at hm
    · rcases ih₁ hu₁ hm with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
    · rcases ih₂ hu₂ hm with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
  | and N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, hw⟩
    · simp at hm
    · rcases (hw.mem_iff _).mp hm with hm₁ | hm₂
      · rcases ih₁ hu₁ hm₁ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
      · rcases ih₂ hu₂ hm₂ with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
  | loop N₁ N₂ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₀, hu₀, pairs, hpairs, rfl⟩
    · simp at hm
    · rcases List.mem_append.mp hm with hm₀ | hmp
      · rcases ih₁ hu₀ hm₀ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
      · rcases List.mem_flatMap.mp hmp with ⟨p, hp, hmp'⟩
        rcases List.mem_append.mp hmp' with hm₁ | hm₂
        · rcases ih₂ (hpairs p hp).1 hm₁ with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
        · rcases ih₁ (hpairs p hp).2 hm₂ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩

private lemma sync_mem_modelProj_of_mem {δ : List (SkipAlignMove A)} {e : A} {t : BlockAddr}
    (hm : SkipAlignMove.sync e t ∈ δ) : ModelStep.sync t e ∈ modelProj δ := by
  induction δ with
  | nil => cases hm
  | cons m rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · cases m <;> simp [ih hm']

private lemma skip_mem_modelProj_of_mem {δ : List (SkipAlignMove A)} {addr : BlockAddr}
    (hm : SkipAlignMove.skip addr ∈ δ) : ModelStep.skip addr ∈ modelProj δ := by
  induction δ with
  | nil => cases hm
  | cons m rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · cases m <;> simp [ih hm']

private lemma mem_ltrans_of_sync_mem_skipAlignment
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (hδ : IsSkipAlignment N σ δ) {e : A} {t : BlockAddr}
    (hm : SkipAlignMove.sync e t ∈ δ) : (t, e) ∈ N.ltrans := by
  have hmod := sync_mem_modelProj_of_mem hm
  rcases sync_valid_of_mem_mixLangAt (skipLang_subset_mixLang N hδ.2) hmod with ⟨q, hq, hblk⟩
  rw [List.nil_append] at hq
  subst hq
  exact (N.mem_ltrans_iff t e).mpr hblk

private lemma mem_blocks_of_skip_mem_skipAlignment
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (hδ : IsSkipAlignment N σ δ) {addr : BlockAddr}
    (hm : SkipAlignMove.skip addr ∈ δ) : addr ∈ N.blocks :=
  addr_mem_blocks_of_mem_skipLang hδ.2 (skip_mem_modelProj_of_mem hm)

private def splitLeadingSkips :
    List (SkipAlignMove A) → List BlockAddr × List (SkipAlignMove A)
  | [] => ([], [])
  | .skip addr :: rest =>
      let (p, tail) := splitLeadingSkips rest
      (addr :: p, tail)
  | m :: rest => ([], m :: rest)

private lemma splitLeadingSkips_spec (δ'' : List (SkipAlignMove A)) :
    let (p, tail) := splitLeadingSkips δ''
    δ'' = p.map SkipAlignMove.skip ++ tail ∧
      (tail = [] ∨
        (∃ e rest, tail = .log e :: rest) ∨
        (∃ e t rest, tail = .sync e t :: rest)) := by
  induction δ'' with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons m rest ih =>
    cases m with
    | log e => exact ⟨rfl, Or.inr (Or.inl ⟨e, rest, rfl⟩)⟩
    | sync e t => exact ⟨rfl, Or.inr (Or.inr ⟨e, t, rest, rfl⟩)⟩
    | skip addr =>
      simp only [splitLeadingSkips]
      rcases ih with ⟨heq, htail⟩
      refine ⟨?_, htail⟩
      simp only [List.map_cons, List.cons_append]
      exact congrArg (SkipAlignMove.skip addr :: ·) heq

private lemma not_isNormalForm_of_skip_prefix_cons_log
    {N : SBWFNet A} (δ' : List (SkipAlignMove A)) (p : List BlockAddr)
    (hp : p ≠ []) (e : A) (rest : List (SkipAlignMove A)) :
    ¬Relation.IsNormalForm (ReductionStep N)
      (δ' ++ (p.map SkipAlignMove.skip ++ (.log e :: rest))) := by
  intro hnf
  cases p with
  | nil => exact hp rfl
  | cons p₁ ws =>
    rcases isReducible_r1_of_skip_block_log N δ' p₁ ws e rest with ⟨δ₂, hstep⟩
    exact hnf δ₂ (by simpa [List.append_assoc] using hstep)

/-- **Completeness suffix decomposition lemma**: for any normal-form skip alignment `δ` for `σ` on
`N` and any split `δ = δ' ++ δ''` with `endsWithSkip δ' = false`, there is a `SearchPath` from
`⟨δ', logProj δ''⟩` to `⟨δ, []⟩` with cost `skipAlignCost N δ''`. -/
theorem searchPath_of_isNormalFormSkipAlignment_split
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (hδ : IsNormalFormSkipAlignment N σ δ) :
    ∀ (n : ℕ) (δ' δ'' : List (SkipAlignMove A)),
      δ''.length ≤ n →
      δ = δ' ++ δ'' →
      endsWithSkip δ' = false →
      SearchPath N ⟨δ', logProj δ''⟩ ⟨δ, []⟩ (skipAlignCost N δ'') := by
  intro n
  induction n with
  | zero =>
    intro δ' δ'' hlen hsplit _
    have hnil : δ'' = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    rw [List.append_nil] at hsplit
    subst hsplit
    exact .refl ⟨δ, []⟩
  | succ n ih =>
    intro δ' δ'' hlen hsplit hends
    by_cases hnil : δ'' = []
    · subst hnil
      rw [List.append_nil] at hsplit
      subst hsplit
      exact .refl ⟨δ, []⟩
    · have hspec := splitLeadingSkips_spec δ''
      rcases hpt : splitLeadingSkips δ'' with ⟨p, tail⟩
      rw [hpt] at hspec
      rcases hspec with ⟨hδ''_eq, htail⟩
      have hp_blocks : ∀ addr ∈ p, addr ∈ N.blocks := by
        intro addr haddr
        apply mem_blocks_of_skip_mem_skipAlignment hδ.1
        rw [hsplit, hδ''_eq]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem haddr))
      rcases htail with rfl | ⟨e, rest, rfl⟩ | ⟨e, t, rest, rfl⟩
      · have hδ''_skips : δ'' = p.map SkipAlignMove.skip := by simpa using hδ''_eq
        have hp_ne : p ≠ [] := by
          intro hp0; apply hnil; simpa [hp0] using hδ''_skips
        have hlog : logProj δ'' = [] := by rw [hδ''_skips, logProj_map_skip]
        have hδ_eq : δ = δ' ++ p.map SkipAlignMove.skip := by rw [hsplit, hδ''_skips]
        have hcan : CanExtendToNormalForm N (δ' ++ p.map SkipAlignMove.skip) :=
          ⟨[], by simpa [← hδ_eq] using hδ.1.2, by simpa [← hδ_eq] using hδ.2⟩
        have hstep : Alg1Transition N ⟨δ', []⟩ ⟨δ' ++ p.map SkipAlignMove.skip, []⟩
            (skipAlignCost N (p.map SkipAlignMove.skip)) :=
          .t1 δ' p hends hp_ne hp_blocks (hδ_eq ▸ hδ.1.2) hcan
        rw [hlog, hδ''_skips, hδ_eq]
        simpa using SearchPath.step hstep (.refl ⟨δ' ++ p.map SkipAlignMove.skip, []⟩)
      · have hp_nil : p = [] := by
          by_contra hp_ne
          apply not_isNormalForm_of_skip_prefix_cons_log (N := N) δ' p hp_ne e rest
          have hδ_eq : δ = δ' ++ (p.map SkipAlignMove.skip ++ (.log e :: rest)) := by
            rw [hsplit, hδ''_eq]
          exact hδ_eq ▸ hδ.2
        have hδ''_log : δ'' = .log e :: rest := by simpa [hp_nil] using hδ''_eq
        have hrest_len : rest.length ≤ n := by
          rw [hδ''_log, List.length_cons] at hlen; omega
        have hsplit' : δ = (δ' ++ [.log e]) ++ rest := by
          simpa [hδ''_log, List.append_assoc] using hsplit
        have hstep : Alg1Transition N ⟨δ', e :: logProj rest⟩
            ⟨δ' ++ [.log e], logProj rest⟩ (moveCost N (.log e)) :=
          .t3 δ' e (logProj rest) hends
        have hpath_rest : SearchPath N ⟨δ' ++ [.log e], logProj rest⟩ ⟨δ, []⟩
            (skipAlignCost N rest) :=
          ih (δ' ++ [.log e]) rest hrest_len hsplit' (endsWithSkip_append_singleton_log δ' e)
        rw [hδ''_log]
        exact .step hstep hpath_rest
      · have hδ''_sync : δ'' = (p.map SkipAlignMove.skip ++ [.sync e t]) ++ rest := by
          simpa [List.append_assoc] using hδ''_eq
        have hrest_len : rest.length ≤ n := by
          have hpos :
              1 ≤ (p.map (SkipAlignMove.skip (A := A)) ++ [SkipAlignMove.sync e t]).length := by
            simp
          rw [hδ''_sync, List.length_append] at hlen; omega
        have hsplit' : δ = (δ' ++ (p.map SkipAlignMove.skip ++ [.sync e t])) ++ rest := by
          simpa [hδ''_sync, List.append_assoc] using hsplit
        have hte : (t, e) ∈ N.ltrans := by
          apply mem_ltrans_of_sync_mem_skipAlignment hδ.1
          rw [hsplit']; simp
        have hcan : CanExtendToNormalForm N (δ' ++ (p.map SkipAlignMove.skip ++ [.sync e t])) :=
          ⟨rest, hsplit' ▸ hδ.1.2, hsplit' ▸ hδ.2⟩
        have hstep : Alg1Transition N ⟨δ', e :: logProj rest⟩
            ⟨δ' ++ (p.map SkipAlignMove.skip ++ [.sync e t]), logProj rest⟩
            (skipAlignCost N (p.map SkipAlignMove.skip ++ [.sync e t])) :=
          .t2 δ' e (logProj rest) t p hends hte hp_blocks hcan
        have hends' : endsWithSkip (δ' ++ (p.map SkipAlignMove.skip ++ [.sync e t])) = false := by
          rw [← List.append_assoc]
          exact endsWithSkip_append_singleton_sync (δ' ++ p.map SkipAlignMove.skip) e t
        have hpath_rest : SearchPath N
            ⟨δ' ++ (p.map SkipAlignMove.skip ++ [.sync e t]), logProj rest⟩ ⟨δ, []⟩
            (skipAlignCost N rest) :=
          ih (δ' ++ (p.map SkipAlignMove.skip ++ [.sync e t])) rest hrest_len hsplit' hends'
        have hlog : logProj δ'' = e :: logProj rest := by
          simp [hδ''_sync, logProj_map_skip]
        have hcost : skipAlignCost N δ'' =
            skipAlignCost N (p.map SkipAlignMove.skip ++ [.sync e t]) + skipAlignCost N rest := by
          rw [hδ''_sync, skipAlignCost_append]
        rw [hlog, hcost]
        exact .step hstep hpath_rest

/-- **Completeness of goal reachability**: every normal-form skip alignment `δ` for `σ` on `N`
reaches the goal state `⟨δ, []⟩` from `initialSearchState σ` with cost `skipAlignCost N δ`. -/
theorem reachesGoalWithCost_of_isNormalFormSkipAlignment
    {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (hδ : IsNormalFormSkipAlignment N σ δ) :
    ReachesGoalWithCost N σ δ (skipAlignCost N δ) := by
  refine ⟨?_, rfl, hδ.1.2⟩
  have hpath := searchPath_of_isNormalFormSkipAlignment_split hδ δ.length [] δ le_rfl
    (by simp) endsWithSkip_nil
  simpa [initialSearchState, hδ.1.1] using hpath

/-- For any trace `σ` and SBWF-net `N`, a move sequence `δ` belongs to `extendedAStarSearch N σ`
if and only if `δ` is an optimal skip alignment in normal form for `σ` on `N`. -/
theorem mem_extendedAStarSearch_iff (N : SBWFNet A) (σ : Trace A)
    (δ : List (SkipAlignMove A)) :
    δ ∈ extendedAStarSearch N σ ↔ IsOptimalNormalFormSkipAlignment N σ δ := by
  constructor
  · rintro ⟨c, hreach, hmin⟩
    rcases isNormalFormSkipAlignment_and_cost_of_reachesGoalWithCost hreach with ⟨hnf, rfl⟩
    refine isOptimalNormalFormSkipAlignment_iff.mpr ⟨hnf, fun δ' hnf' ↦ ?_⟩
    exact hmin δ' (skipAlignCost N δ') (reachesGoalWithCost_of_isNormalFormSkipAlignment hnf')
  · intro hopt
    refine ⟨skipAlignCost N δ, reachesGoalWithCost_of_isNormalFormSkipAlignment hopt.1, ?_⟩
    intro δ' c' hreach'
    rcases isNormalFormSkipAlignment_and_cost_of_reachesGoalWithCost hreach' with ⟨hnf', rfl⟩
    exact hopt.2 δ' hnf'.1

/-- The cost-minimal goal states of Algorithm 1's search space equal the exact set of all optimal
skip alignments in normal form for `σ` on `N`. -/
theorem extendedAStarSearch_eq_optimalNormalFormSkipAlignments
    (N : SBWFNet A) (σ : Trace A) :
    extendedAStarSearch N σ = {δ | IsOptimalNormalFormSkipAlignment N σ δ} := by
  ext δ
  exact mem_extendedAStarSearch_iff N σ δ

/-- For any trace `σ` and SBWF-net `N`, `extendedAStarSearch N σ` is finite. -/
theorem finite_extendedAStarSearch (N : SBWFNet A) (σ : Trace A) :
    (extendedAStarSearch N σ).Finite :=
  (finite_skipAlignments N σ).subset fun _ hδ ↦
    ((mem_extendedAStarSearch_iff N σ _).mp hδ).1.1

/-- For any trace `σ` and SBWF-net `N`, `extendedAStarSearch N σ` is non-empty. -/
theorem nonempty_extendedAStarSearch (N : SBWFNet A) (σ : Trace A) :
    (extendedAStarSearch N σ).Nonempty := by
  rcases exists_isOptimalNormalFormSkipAlignment N σ with ⟨δ, hδ⟩
  exact ⟨δ, (mem_extendedAStarSearch_iff N σ δ).mpr hδ⟩

end Papers.arxiv_2506_10345

end
