module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Li, Xinsheng Wang, Jianjie Zhao, "Mean
   Li-Yorke chaos for a sequence of operators on Banach spaces", arXiv:2511.06207,
   https://arxiv.org/abs/2511.06207v1, DOI: https://doi.org/10.1007/s10473-026-0308-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06207.CesaroNorm

/-!
# Dynamical Definitions for Operator Sequences on Normed and Banach Spaces

This module formalizes the dynamical notions for sequences of bounded linear operators between
normed spaces from Sections 2, 3, and 4 of `main.tex`
(`arXiv:2511.06207v1`) under standard Lean axioms:

- **Section 2**: mean equicontinuity (`IsMeanEquicontinuous`), mean sensitivity (`IsMeanSensitive`),
  and absolute Cesàro boundedness (`IsAbsCesaroBounded`).
- **Section 3**: mean asymptotic and mean proximal pairs, relations, and cells
  (`IsMeanAsymptoticPair`, `IsMeanProximalPair`, `MAsym`, `MProx`, `MAsymCell`, `MProxCell`),
  mean Li-Yorke pairs, `δ`-pairs, extreme pairs, scrambled sets, and (densely) chaotic operator
  sequences, absolutely mean semi-irregular and irregular vectors (`IsAbsMeanSemiIrregular`,
  `IsAbsMeanIrregular`), absolutely mean irregular manifolds (`IsAbsMeanIrregularManifold`), and
  proximal pairs (`IsProximalPair`, `IsMeanProximalPair.isProximalPair`).
- **Section 4**: submultiplicative positive scalar and operator sequences
  (`IsSubmultiplicativeScalarSeq`, `IsSubmultiplicativeOpSeq`), almost-commuting operator sequences
  (`IsAlmostCommutingOpSeq`), and the mean Li-Yorke chaos criterion
  (`HasMeanLiYorkeChaosCriterion`).

## Main declarations

- `Papers.arxiv_2511_06207.IsMeanEquicontinuous`,
  `Papers.arxiv_2511_06207.IsMeanSensitive`,
  `Papers.arxiv_2511_06207.IsAbsCesaroBounded`
- `Papers.arxiv_2511_06207.IsMeanAsymptoticPair`,
  `Papers.arxiv_2511_06207.IsMeanProximalPair`,
  `Papers.arxiv_2511_06207.MAsym`, `Papers.arxiv_2511_06207.MProx`,
  `Papers.arxiv_2511_06207.MAsymCell`, `Papers.arxiv_2511_06207.MProxCell`
- `Papers.arxiv_2511_06207.IsMeanLiYorkePair`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeDeltaPair`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeExtremePair`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeScrambled`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeDeltaScrambled`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeExtremeScrambled`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeChaotic`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeDeltaChaotic`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeExtremeChaotic`,
  `Papers.arxiv_2511_06207.IsDenselyMeanLiYorkeChaotic`,
  `Papers.arxiv_2511_06207.IsDenselyMeanLiYorkeDeltaChaotic`,
  `Papers.arxiv_2511_06207.IsDenselyMeanLiYorkeExtremeChaotic`
- `Papers.arxiv_2511_06207.IsAbsMeanSemiIrregular`,
  `Papers.arxiv_2511_06207.IsAbsMeanIrregular`,
  `Papers.arxiv_2511_06207.IsAbsMeanIrregularManifold`,
  `Papers.arxiv_2511_06207.IsProximalPair`,
  `Papers.arxiv_2511_06207.IsMeanProximalPair.isProximalPair`
- `Papers.arxiv_2511_06207.IsSubmultiplicativeScalarSeq`,
  `Papers.arxiv_2511_06207.IsSubmultiplicativeOpSeq`,
  `Papers.arxiv_2511_06207.IsAlmostCommutingOpSeq`,
  `Papers.arxiv_2511_06207.HasMeanLiYorkeChaosCriterion`

## Source correspondence

Definitions correspond to `main.tex` (`arXiv:2511.06207v1`):
- Section 2 (`\label{sec:me&ms}`, lines 136–162): `IsMeanEquicontinuous`, `IsMeanSensitive`,
  `IsAbsCesaroBounded`.
- Section 3 (`\label{sec:MlY}`, lines 424–440, 538–574, 799–801): `IsMeanAsymptoticPair`,
  `IsMeanProximalPair`, `MAsym`, `MProx`, `MAsymCell`, `MProxCell`, `IsMeanLiYorkePair`,
  `IsMeanLiYorkeDeltaPair`, `IsMeanLiYorkeExtremePair`, scrambled and chaotic variants,
  `IsAbsMeanSemiIrregular`, `IsAbsMeanIrregular`, `IsAbsMeanIrregularManifold`.
- Section 4 (`\label{sec:LYsub}`, lines 973–986, 1067–1072, 1155–1165):
  `IsSubmultiplicativeScalarSeq`, `IsSubmultiplicativeOpSeq`, `IsProximalPair`,
  `IsAlmostCommutingOpSeq`, `HasMeanLiYorkeChaosCriterion`.

## Formalization Notes

In `HasMeanLiYorkeChaosCriterion` (`main.tex`, lines 1155–1165),
condition (2) explicitly includes `y k ≠ 0`, matching the normalization `y_k / ‖y_k‖` used in the
proof on line 1172; without `y k ≠ 0`, `X₀ = {0}` and `y k = 0` would satisfy condition (2) for
every operator sequence. See `README.md#formalization-notes`.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2511_06207

section Operators

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-! ### Core paper definitions: Section 2 -/

/-- A sequence of bounded linear operators `T` is *mean equicontinuous* if for every `ε > 0`,
there exists `δ > 0` such that `‖x - y‖ < δ` implies `meanLimsup T (x - y) < ENNReal.ofReal ε`. -/
def IsMeanEquicontinuous (T : ℕ+ → X →L[𝕜] Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ‖x - y‖ < δ → meanLimsup T (x - y) < ENNReal.ofReal ε

/-- A sequence of bounded linear operators `T` is *mean sensitive* if there exists `δ > 0` such
that for every `x` and `ε > 0`, there is `y` with `‖x - y‖ < ε` and
`ENNReal.ofReal δ < meanLimsup T (x - y)`. -/
def IsMeanSensitive (T : ℕ+ → X →L[𝕜] Y) : Prop :=
  ∃ δ > 0, ∀ x : X, ∀ ε > 0, ∃ y : X, ‖x - y‖ < ε ∧ ENNReal.ofReal δ < meanLimsup T (x - y)

/-- A sequence of bounded linear operators `T` is *absolutely Cesàro bounded* if there exists
`C > 0` such that `meanSup T x ≤ ENNReal.ofReal (C * ‖x‖)` for all `x`. -/
def IsAbsCesaroBounded (T : ℕ+ → X →L[𝕜] Y) : Prop :=
  ∃ C > 0, ∀ x : X, meanSup T x ≤ ENNReal.ofReal (C * ‖x‖)

/-- Definitional unfolding of `IsMeanEquicontinuous`. -/
theorem isMeanEquicontinuous_def (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ‖x - y‖ < δ → meanLimsup T (x - y) < ENNReal.ofReal ε := by
  unfold IsMeanEquicontinuous
  rfl

@[simp, grind =]
theorem isMeanEquicontinuous_iff (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ‖x - y‖ < δ → meanLimsup T (x - y) < ENNReal.ofReal ε :=
  isMeanEquicontinuous_def T

/-- Definitional unfolding of `IsMeanSensitive`. -/
theorem isMeanSensitive_def (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanSensitive T ↔
      ∃ δ > 0, ∀ x : X, ∀ ε > 0, ∃ y : X, ‖x - y‖ < ε ∧
        ENNReal.ofReal δ < meanLimsup T (x - y) := by
  unfold IsMeanSensitive
  rfl

@[simp, grind =]
theorem isMeanSensitive_iff (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanSensitive T ↔
      ∃ δ > 0, ∀ x : X, ∀ ε > 0, ∃ y : X, ‖x - y‖ < ε ∧
        ENNReal.ofReal δ < meanLimsup T (x - y) :=
  isMeanSensitive_def T

/-- Definitional unfolding of `IsAbsCesaroBounded`. -/
theorem isAbsCesaroBounded_def (T : ℕ+ → X →L[𝕜] Y) :
    IsAbsCesaroBounded T ↔ ∃ C > 0, ∀ x : X, meanSup T x ≤ ENNReal.ofReal (C * ‖x‖) := by
  unfold IsAbsCesaroBounded
  rfl

@[simp, grind =]
theorem isAbsCesaroBounded_iff (T : ℕ+ → X →L[𝕜] Y) :
    IsAbsCesaroBounded T ↔ ∃ C > 0, ∀ x : X, meanSup T x ≤ ENNReal.ofReal (C * ‖x‖) :=
  isAbsCesaroBounded_def T

/-! ### Core paper definitions: Section 3 -/

/-- A pair `(x, y)` is *mean asymptotic* for `T` if the Cesàro norm averages of `x - y` tend to
`0`. -/
def IsMeanAsymptoticPair (T : ℕ+ → X →L[𝕜] Y) (x y : X) : Prop :=
  Filter.Tendsto (fun n : ℕ+ ↦ cesaroNormAvg T n (x - y)) Filter.atTop (nhds 0)

/-- A pair `(x, y)` is *mean proximal* for `T` if `meanLiminf T (x - y) = 0`. -/
def IsMeanProximalPair (T : ℕ+ → X →L[𝕜] Y) (x y : X) : Prop :=
  meanLiminf T (x - y) = 0

/-- The mean asymptotic relation of `T` on `X × X`. -/
def MAsym (T : ℕ+ → X →L[𝕜] Y) : Set (X × X) :=
  {p | IsMeanAsymptoticPair T p.1 p.2}

/-- The mean proximal relation of `T` on `X × X`. -/
def MProx (T : ℕ+ → X →L[𝕜] Y) : Set (X × X) :=
  {p | IsMeanProximalPair T p.1 p.2}

/-- The mean asymptotic cell of `x` for `T`. -/
def MAsymCell (T : ℕ+ → X →L[𝕜] Y) (x : X) : Set X :=
  {y | (x, y) ∈ MAsym T}

/-- The mean proximal cell of `x` for `T`. -/
def MProxCell (T : ℕ+ → X →L[𝕜] Y) (x : X) : Set X :=
  {y | (x, y) ∈ MProx T}

/-- A pair `(x, y)` is a *mean Li-Yorke pair* for `T` if it is mean proximal and has strictly
positive upper Cesàro norm limit. -/
def IsMeanLiYorkePair (T : ℕ+ → X →L[𝕜] Y) (x y : X) : Prop :=
  meanLiminf T (x - y) = 0 ∧ 0 < meanLimsup T (x - y)

/-- A pair `(x, y)` is a *mean Li-Yorke `δ`-pair* for `T` if `meanLiminf T (x - y) = 0` and
`ENNReal.ofReal δ ≤ meanLimsup T (x - y)`. -/
def IsMeanLiYorkeDeltaPair (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) (x y : X) : Prop :=
  meanLiminf T (x - y) = 0 ∧ ENNReal.ofReal δ ≤ meanLimsup T (x - y)

/-- A pair `(x, y)` is a *mean Li-Yorke extreme pair* for `T` if `meanLiminf T (x - y) = 0` and
`meanLimsup T (x - y) = ⊤`. -/
def IsMeanLiYorkeExtremePair (T : ℕ+ → X →L[𝕜] Y) (x y : X) : Prop :=
  meanLiminf T (x - y) = 0 ∧ meanLimsup T (x - y) = ⊤

/-- A subset `K` of `X` is *mean Li-Yorke scrambled* if distinct points of `K` form mean
Li-Yorke pairs. -/
def IsMeanLiYorkeScrambled (T : ℕ+ → X →L[𝕜] Y) (K : Set X) : Prop :=
  K.Pairwise (IsMeanLiYorkePair T)

/-- A subset `K` of `X` is *mean Li-Yorke `δ`-scrambled* if distinct points of `K` form mean
Li-Yorke `δ`-pairs. -/
def IsMeanLiYorkeDeltaScrambled (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) (K : Set X) : Prop :=
  K.Pairwise (IsMeanLiYorkeDeltaPair T δ)

/-- A subset `K` of `X` is *mean Li-Yorke extremely scrambled* if distinct points of `K` form mean
Li-Yorke extreme pairs. -/
def IsMeanLiYorkeExtremeScrambled (T : ℕ+ → X →L[𝕜] Y) (K : Set X) : Prop :=
  K.Pairwise (IsMeanLiYorkeExtremePair T)

/-- An operator sequence `T` is *mean Li-Yorke chaotic* if it admits an uncountable mean Li-Yorke
scrambled subset. -/
def IsMeanLiYorkeChaotic (T : ℕ+ → X →L[𝕜] Y) : Prop :=
  ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeScrambled T K

/-- An operator sequence `T` is *mean Li-Yorke `δ`-chaotic* if it admits an uncountable mean
Li-Yorke `δ`-scrambled subset. -/
def IsMeanLiYorkeDeltaChaotic (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) : Prop :=
  ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeDeltaScrambled T δ K

/-- An operator sequence `T` is *mean Li-Yorke extremely chaotic* if it admits an uncountable mean
Li-Yorke extremely scrambled subset. -/
def IsMeanLiYorkeExtremeChaotic (T : ℕ+ → X →L[𝕜] Y) : Prop :=
  ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeExtremeScrambled T K

/-- An operator sequence `T` is *densely mean Li-Yorke chaotic* if it admits a dense uncountable
mean Li-Yorke scrambled subset. -/
def IsDenselyMeanLiYorkeChaotic (T : ℕ+ → X →L[𝕜] Y) : Prop :=
  ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeScrambled T K

/-- An operator sequence `T` is *densely mean Li-Yorke `δ`-chaotic* if it admits a dense
uncountable mean Li-Yorke `δ`-scrambled subset. -/
def IsDenselyMeanLiYorkeDeltaChaotic (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) : Prop :=
  ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeDeltaScrambled T δ K

/-- An operator sequence `T` is *densely mean Li-Yorke extremely chaotic* if it admits a dense
uncountable mean Li-Yorke extremely scrambled subset. -/
def IsDenselyMeanLiYorkeExtremeChaotic (T : ℕ+ → X →L[𝕜] Y) : Prop :=
  ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeExtremeScrambled T K

/-- A vector `x` is *absolutely mean semi-irregular* for `T` if `meanLiminf T x = 0` and
`0 < meanLimsup T x`. -/
def IsAbsMeanSemiIrregular (T : ℕ+ → X →L[𝕜] Y) (x : X) : Prop :=
  meanLiminf T x = 0 ∧ 0 < meanLimsup T x

/-- A vector `x` is *absolutely mean irregular* for `T` if `meanLiminf T x = 0` and
`meanLimsup T x = ⊤`. -/
def IsAbsMeanIrregular (T : ℕ+ → X →L[𝕜] Y) (x : X) : Prop :=
  meanLiminf T x = 0 ∧ meanLimsup T x = ⊤

/-- A linear subspace `Z` of `X` is an *absolutely mean irregular manifold* for `T` if every
nonzero vector in `Z` is absolutely mean irregular. -/
def IsAbsMeanIrregularManifold (T : ℕ+ → X →L[𝕜] Y) (Z : Submodule 𝕜 X) : Prop :=
  ∀ z ∈ Z, z ≠ 0 → IsAbsMeanIrregular T z

/-- A pair `(x, y)` is *proximal* for `T` if `‖T k x - T k y‖` is arbitrarily small along
arbitrarily large indices `k : ℕ+`. -/
def IsProximalPair (T : ℕ+ → X →L[𝕜] Y) (x y : X) : Prop :=
  ∀ δ > 0, ∀ N : ℕ+, ∃ k ≥ N, ‖T k x - T k y‖ < δ

/-- Definitional unfolding of `IsMeanAsymptoticPair`. -/
theorem isMeanAsymptoticPair_def (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanAsymptoticPair T x y ↔
      Filter.Tendsto (fun n : ℕ+ ↦ cesaroNormAvg T n (x - y)) Filter.atTop (nhds 0) := by
  unfold IsMeanAsymptoticPair
  rfl

@[simp, grind =]
theorem isMeanAsymptoticPair_iff (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanAsymptoticPair T x y ↔
      Filter.Tendsto (fun n : ℕ+ ↦ cesaroNormAvg T n (x - y)) Filter.atTop (nhds 0) :=
  isMeanAsymptoticPair_def T x y

/-- Definitional unfolding of `IsMeanProximalPair`. -/
theorem isMeanProximalPair_def (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanProximalPair T x y ↔ meanLiminf T (x - y) = 0 := by
  unfold IsMeanProximalPair
  rfl

@[simp, grind =]
theorem isMeanProximalPair_iff (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanProximalPair T x y ↔ meanLiminf T (x - y) = 0 :=
  isMeanProximalPair_def T x y

/-- Definitional unfolding of `MAsym`. -/
theorem MAsym_def (T : ℕ+ → X →L[𝕜] Y) :
    MAsym T = {p | IsMeanAsymptoticPair T p.1 p.2} := by
  unfold MAsym
  rfl

@[simp, grind =]
theorem mem_MAsym_iff (T : ℕ+ → X →L[𝕜] Y) (p : X × X) :
    p ∈ MAsym T ↔ IsMeanAsymptoticPair T p.1 p.2 := by
  rw [MAsym_def, Set.mem_ofPred_eq]

/-- Definitional unfolding of `MProx`. -/
theorem MProx_def (T : ℕ+ → X →L[𝕜] Y) :
    MProx T = {p | IsMeanProximalPair T p.1 p.2} := by
  unfold MProx
  rfl

@[simp, grind =]
theorem mem_MProx_iff (T : ℕ+ → X →L[𝕜] Y) (p : X × X) :
    p ∈ MProx T ↔ IsMeanProximalPair T p.1 p.2 := by
  rw [MProx_def, Set.mem_ofPred_eq]

/-- Definitional unfolding of `MAsymCell`. -/
theorem MAsymCell_def (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    MAsymCell T x = {y | (x, y) ∈ MAsym T} := by
  unfold MAsymCell
  rfl

@[simp, grind =]
theorem mem_MAsymCell_iff (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    y ∈ MAsymCell T x ↔ IsMeanAsymptoticPair T x y := by
  rw [MAsymCell_def, Set.mem_ofPred_eq, mem_MAsym_iff]

/-- Definitional unfolding of `MProxCell`. -/
theorem MProxCell_def (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    MProxCell T x = {y | (x, y) ∈ MProx T} := by
  unfold MProxCell
  rfl

@[simp, grind =]
theorem mem_MProxCell_iff (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    y ∈ MProxCell T x ↔ IsMeanProximalPair T x y := by
  rw [MProxCell_def, Set.mem_ofPred_eq, mem_MProx_iff]

/-- Definitional unfolding of `IsMeanLiYorkePair`. -/
theorem isMeanLiYorkePair_def (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanLiYorkePair T x y ↔ meanLiminf T (x - y) = 0 ∧ 0 < meanLimsup T (x - y) := by
  unfold IsMeanLiYorkePair
  rfl

@[simp, grind =]
theorem isMeanLiYorkePair_iff (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanLiYorkePair T x y ↔ meanLiminf T (x - y) = 0 ∧ 0 < meanLimsup T (x - y) :=
  isMeanLiYorkePair_def T x y

/-- Definitional unfolding of `IsMeanLiYorkeDeltaPair`. -/
theorem isMeanLiYorkeDeltaPair_def (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) (x y : X) :
    IsMeanLiYorkeDeltaPair T δ x y ↔
      meanLiminf T (x - y) = 0 ∧ ENNReal.ofReal δ ≤ meanLimsup T (x - y) := by
  unfold IsMeanLiYorkeDeltaPair
  rfl

@[simp, grind =]
theorem isMeanLiYorkeDeltaPair_iff (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) (x y : X) :
    IsMeanLiYorkeDeltaPair T δ x y ↔
      meanLiminf T (x - y) = 0 ∧ ENNReal.ofReal δ ≤ meanLimsup T (x - y) :=
  isMeanLiYorkeDeltaPair_def T δ x y

/-- Definitional unfolding of `IsMeanLiYorkeExtremePair`. -/
theorem isMeanLiYorkeExtremePair_def (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanLiYorkeExtremePair T x y ↔
      meanLiminf T (x - y) = 0 ∧ meanLimsup T (x - y) = ⊤ := by
  unfold IsMeanLiYorkeExtremePair
  rfl

@[simp, grind =]
theorem isMeanLiYorkeExtremePair_iff (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsMeanLiYorkeExtremePair T x y ↔
      meanLiminf T (x - y) = 0 ∧ meanLimsup T (x - y) = ⊤ :=
  isMeanLiYorkeExtremePair_def T x y

/-- Definitional unfolding of `IsMeanLiYorkeScrambled`. -/
theorem isMeanLiYorkeScrambled_def (T : ℕ+ → X →L[𝕜] Y) (K : Set X) :
    IsMeanLiYorkeScrambled T K ↔ K.Pairwise (IsMeanLiYorkePair T) := by
  unfold IsMeanLiYorkeScrambled
  rfl

@[simp, grind =]
theorem isMeanLiYorkeScrambled_iff (T : ℕ+ → X →L[𝕜] Y) (K : Set X) :
    IsMeanLiYorkeScrambled T K ↔ K.Pairwise (IsMeanLiYorkePair T) :=
  isMeanLiYorkeScrambled_def T K

/-- Definitional unfolding of `IsMeanLiYorkeDeltaScrambled`. -/
theorem isMeanLiYorkeDeltaScrambled_def (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) (K : Set X) :
    IsMeanLiYorkeDeltaScrambled T δ K ↔ K.Pairwise (IsMeanLiYorkeDeltaPair T δ) := by
  unfold IsMeanLiYorkeDeltaScrambled
  rfl

@[simp, grind =]
theorem isMeanLiYorkeDeltaScrambled_iff (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) (K : Set X) :
    IsMeanLiYorkeDeltaScrambled T δ K ↔ K.Pairwise (IsMeanLiYorkeDeltaPair T δ) :=
  isMeanLiYorkeDeltaScrambled_def T δ K

/-- Definitional unfolding of `IsMeanLiYorkeExtremeScrambled`. -/
theorem isMeanLiYorkeExtremeScrambled_def (T : ℕ+ → X →L[𝕜] Y) (K : Set X) :
    IsMeanLiYorkeExtremeScrambled T K ↔ K.Pairwise (IsMeanLiYorkeExtremePair T) := by
  unfold IsMeanLiYorkeExtremeScrambled
  rfl

@[simp, grind =]
theorem isMeanLiYorkeExtremeScrambled_iff (T : ℕ+ → X →L[𝕜] Y) (K : Set X) :
    IsMeanLiYorkeExtremeScrambled T K ↔ K.Pairwise (IsMeanLiYorkeExtremePair T) :=
  isMeanLiYorkeExtremeScrambled_def T K

/-- Definitional unfolding of `IsMeanLiYorkeChaotic`. -/
theorem isMeanLiYorkeChaotic_def (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeChaotic T ↔ ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeScrambled T K := by
  unfold IsMeanLiYorkeChaotic
  rfl

@[simp, grind =]
theorem isMeanLiYorkeChaotic_iff (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeChaotic T ↔ ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeScrambled T K :=
  isMeanLiYorkeChaotic_def T

/-- Definitional unfolding of `IsMeanLiYorkeDeltaChaotic`. -/
theorem isMeanLiYorkeDeltaChaotic_def (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) :
    IsMeanLiYorkeDeltaChaotic T δ ↔
      ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeDeltaScrambled T δ K := by
  unfold IsMeanLiYorkeDeltaChaotic
  rfl

@[simp, grind =]
theorem isMeanLiYorkeDeltaChaotic_iff (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) :
    IsMeanLiYorkeDeltaChaotic T δ ↔
      ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeDeltaScrambled T δ K :=
  isMeanLiYorkeDeltaChaotic_def T δ

/-- Definitional unfolding of `IsMeanLiYorkeExtremeChaotic`. -/
theorem isMeanLiYorkeExtremeChaotic_def (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeExtremeChaotic T ↔
      ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeExtremeScrambled T K := by
  unfold IsMeanLiYorkeExtremeChaotic
  rfl

@[simp, grind =]
theorem isMeanLiYorkeExtremeChaotic_iff (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeExtremeChaotic T ↔
      ∃ K : Set X, ¬ K.Countable ∧ IsMeanLiYorkeExtremeScrambled T K :=
  isMeanLiYorkeExtremeChaotic_def T

/-- Definitional unfolding of `IsDenselyMeanLiYorkeChaotic`. -/
theorem isDenselyMeanLiYorkeChaotic_def (T : ℕ+ → X →L[𝕜] Y) :
    IsDenselyMeanLiYorkeChaotic T ↔
      ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeScrambled T K := by
  unfold IsDenselyMeanLiYorkeChaotic
  rfl

@[simp, grind =]
theorem isDenselyMeanLiYorkeChaotic_iff (T : ℕ+ → X →L[𝕜] Y) :
    IsDenselyMeanLiYorkeChaotic T ↔
      ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeScrambled T K :=
  isDenselyMeanLiYorkeChaotic_def T

/-- Definitional unfolding of `IsDenselyMeanLiYorkeDeltaChaotic`. -/
theorem isDenselyMeanLiYorkeDeltaChaotic_def (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) :
    IsDenselyMeanLiYorkeDeltaChaotic T δ ↔
      ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeDeltaScrambled T δ K := by
  unfold IsDenselyMeanLiYorkeDeltaChaotic
  rfl

@[simp, grind =]
theorem isDenselyMeanLiYorkeDeltaChaotic_iff (T : ℕ+ → X →L[𝕜] Y) (δ : ℝ) :
    IsDenselyMeanLiYorkeDeltaChaotic T δ ↔
      ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeDeltaScrambled T δ K :=
  isDenselyMeanLiYorkeDeltaChaotic_def T δ

/-- Definitional unfolding of `IsDenselyMeanLiYorkeExtremeChaotic`. -/
theorem isDenselyMeanLiYorkeExtremeChaotic_def (T : ℕ+ → X →L[𝕜] Y) :
    IsDenselyMeanLiYorkeExtremeChaotic T ↔
      ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeExtremeScrambled T K := by
  unfold IsDenselyMeanLiYorkeExtremeChaotic
  rfl

@[simp, grind =]
theorem isDenselyMeanLiYorkeExtremeChaotic_iff (T : ℕ+ → X →L[𝕜] Y) :
    IsDenselyMeanLiYorkeExtremeChaotic T ↔
      ∃ K : Set X, Dense K ∧ ¬ K.Countable ∧ IsMeanLiYorkeExtremeScrambled T K :=
  isDenselyMeanLiYorkeExtremeChaotic_def T

/-- Definitional unfolding of `IsAbsMeanSemiIrregular`. -/
theorem isAbsMeanSemiIrregular_def (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    IsAbsMeanSemiIrregular T x ↔ meanLiminf T x = 0 ∧ 0 < meanLimsup T x := by
  unfold IsAbsMeanSemiIrregular
  rfl

@[simp, grind =]
theorem isAbsMeanSemiIrregular_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    IsAbsMeanSemiIrregular T x ↔ meanLiminf T x = 0 ∧ 0 < meanLimsup T x :=
  isAbsMeanSemiIrregular_def T x

/-- Definitional unfolding of `IsAbsMeanIrregular`. -/
theorem isAbsMeanIrregular_def (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    IsAbsMeanIrregular T x ↔ meanLiminf T x = 0 ∧ meanLimsup T x = ⊤ := by
  unfold IsAbsMeanIrregular
  rfl

@[simp, grind =]
theorem isAbsMeanIrregular_iff (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    IsAbsMeanIrregular T x ↔ meanLiminf T x = 0 ∧ meanLimsup T x = ⊤ :=
  isAbsMeanIrregular_def T x

/-- Definitional unfolding of `IsAbsMeanIrregularManifold`. -/
theorem isAbsMeanIrregularManifold_def (T : ℕ+ → X →L[𝕜] Y) (Z : Submodule 𝕜 X) :
    IsAbsMeanIrregularManifold T Z ↔ ∀ z ∈ Z, z ≠ 0 → IsAbsMeanIrregular T z := by
  unfold IsAbsMeanIrregularManifold
  rfl

@[simp, grind =]
theorem isAbsMeanIrregularManifold_iff (T : ℕ+ → X →L[𝕜] Y) (Z : Submodule 𝕜 X) :
    IsAbsMeanIrregularManifold T Z ↔ ∀ z ∈ Z, z ≠ 0 → IsAbsMeanIrregular T z :=
  isAbsMeanIrregularManifold_def T Z

/-- Definitional unfolding of `IsProximalPair`. -/
theorem isProximalPair_def (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsProximalPair T x y ↔ ∀ δ > 0, ∀ N : ℕ+, ∃ k ≥ N, ‖T k x - T k y‖ < δ := by
  unfold IsProximalPair
  rfl

@[simp, grind =]
theorem isProximalPair_iff (T : ℕ+ → X →L[𝕜] Y) (x y : X) :
    IsProximalPair T x y ↔ ∀ δ > 0, ∀ N : ℕ+, ∃ k ≥ N, ‖T k x - T k y‖ < δ :=
  isProximalPair_def T x y

/-- Every mean proximal pair is proximal. -/
theorem IsMeanProximalPair.isProximalPair {T : ℕ+ → X →L[𝕜] Y} {x y : X}
    (h : IsMeanProximalPair T x y) : IsProximalPair T x y := by
  rw [isProximalPair_iff]
  intro δ hδ N
  rw [isMeanProximalPair_iff, meanLiminf_eq_zero_iff] at h
  obtain ⟨n, hn, havg⟩ := h (δ / 2) (half_pos hδ) (N + N)
  by_contra hnone
  push Not at hnone
  have hsub : Finset.Icc N n ⊆ Finset.Icc (1 : ℕ+) n := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    exact ⟨one_le, hi.2⟩
  have hsum_ge : (∑ i ∈ Finset.Icc N n, δ) ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n, ‖T i x - T i y‖ := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)
    exact Finset.sum_le_sum fun i hi ↦ hnone i (Finset.mem_Icc.mp hi).1
  rw [Finset.sum_const, nsmul_eq_mul, PNat.card_Icc] at hsum_ge
  have hcard_ge : ((n : ℕ) : ℝ) / 2 ≤ (((n : ℕ) + 1 - (N : ℕ) : ℕ) : ℝ) := by
    have h2N : (N : ℕ) + (N : ℕ) ≤ (n : ℕ) := hn
    have hnat : (n : ℕ) ≤ 2 * ((n : ℕ) + 1 - (N : ℕ)) := by omega
    have hreal : ((n : ℕ) : ℝ) ≤ 2 * (((n : ℕ) + 1 - (N : ℕ) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have havg_ge : δ / 2 ≤ cesaroNormAvg T n (x - y) := by
    rw [cesaroNormAvg_sub_eq_sum_norm_sub]
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    rw [le_div_iff₀ hn_pos]
    have h1 : δ / 2 * ((n : ℕ) : ℝ) = ((n : ℕ) : ℝ) / 2 * δ := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hcard_ge hδ.le).trans hsum_ge
  linarith

end Operators

section Endomorphisms

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### Core paper definitions: Section 4 -/

/-- A sequence `c : ℕ+ → ℝ` of positive real numbers is *submultiplicative* if
`c (n + m) ≤ c n * c m` for all `n m : ℕ+`. -/
def IsSubmultiplicativeScalarSeq (c : ℕ+ → ℝ) : Prop :=
  (∀ n : ℕ+, 0 < c n) ∧ ∀ n m : ℕ+, c (n + m) ≤ c n * c m

/-- Definitional unfolding of `IsSubmultiplicativeScalarSeq`. -/
theorem isSubmultiplicativeScalarSeq_def (c : ℕ+ → ℝ) :
    IsSubmultiplicativeScalarSeq c ↔
      (∀ n : ℕ+, 0 < c n) ∧ ∀ n m : ℕ+, c (n + m) ≤ c n * c m := by
  unfold IsSubmultiplicativeScalarSeq
  rfl

@[simp, grind =]
theorem isSubmultiplicativeScalarSeq_iff (c : ℕ+ → ℝ) :
    IsSubmultiplicativeScalarSeq c ↔
      (∀ n : ℕ+, 0 < c n) ∧ ∀ n m : ℕ+, c (n + m) ≤ c n * c m :=
  isSubmultiplicativeScalarSeq_def c

/-- A sequence of bounded linear operators `T` on `X` is *submultiplicative* if there exists
`C > 0` such that `‖T (i + m) z‖ ≤ C * ‖T i (T m z)‖` for all `z : X` and `i m : ℕ+`. -/
def IsSubmultiplicativeOpSeq (T : ℕ+ → X →L[𝕜] X) : Prop :=
  ∃ C > 0, ∀ (z : X) (i m : ℕ+), ‖T (i + m) z‖ ≤ C * ‖T i (T m z)‖

/-- A sequence of bounded linear operators `T` on `X` is *almost-commuting* if
`(T i (T k x) - T k (T i x)) → 0` as `i → ∞` for every `x : X` and `k : ℕ+`. -/
def IsAlmostCommutingOpSeq (T : ℕ+ → X →L[𝕜] X) : Prop :=
  ∀ (x : X) (k : ℕ+),
    Filter.Tendsto (fun i : ℕ+ ↦ T i (T k x) - T k (T i x)) Filter.atTop (nhds 0)

/-- A sequence of bounded linear operators `T` on `X` satisfies the *mean Li-Yorke chaos criterion*
if there exists `X₀ : Set X` whose points have lower Cesàro norm limit `0` and sequences
`y : ℕ+ → X` in `closure (span 𝕜 X₀)` (with nonzero terms) and `N : ℕ+ → ℕ+` such that
`(k : ℕ) * ‖y k‖ ≤ cesaroNormAvg T (N k) (y k)` for every `k : ℕ+`. -/
def HasMeanLiYorkeChaosCriterion (T : ℕ+ → X →L[𝕜] X) : Prop :=
  ∃ X₀ : Set X, (∀ x ∈ X₀, meanLiminf T x = 0) ∧
    ∃ (y : ℕ+ → X) (N : ℕ+ → ℕ+),
      (∀ k : ℕ+, y k ∈ (Submodule.span 𝕜 X₀).topologicalClosure ∧ y k ≠ 0) ∧
      ∀ k : ℕ+, ((k : ℕ) : ℝ) * ‖y k‖ ≤ cesaroNormAvg T (N k) (y k)

/-- Definitional unfolding of `IsSubmultiplicativeOpSeq`. -/
theorem isSubmultiplicativeOpSeq_def (T : ℕ+ → X →L[𝕜] X) :
    IsSubmultiplicativeOpSeq T ↔
      ∃ C > 0, ∀ (z : X) (i m : ℕ+), ‖T (i + m) z‖ ≤ C * ‖T i (T m z)‖ := by
  unfold IsSubmultiplicativeOpSeq
  rfl

@[simp, grind =]
theorem isSubmultiplicativeOpSeq_iff (T : ℕ+ → X →L[𝕜] X) :
    IsSubmultiplicativeOpSeq T ↔
      ∃ C > 0, ∀ (z : X) (i m : ℕ+), ‖T (i + m) z‖ ≤ C * ‖T i (T m z)‖ :=
  isSubmultiplicativeOpSeq_def T

/-- Definitional unfolding of `IsAlmostCommutingOpSeq`. -/
theorem isAlmostCommutingOpSeq_def (T : ℕ+ → X →L[𝕜] X) :
    IsAlmostCommutingOpSeq T ↔
      ∀ (x : X) (k : ℕ+),
        Filter.Tendsto (fun i : ℕ+ ↦ T i (T k x) - T k (T i x)) Filter.atTop (nhds 0) := by
  unfold IsAlmostCommutingOpSeq
  rfl

@[simp, grind =]
theorem isAlmostCommutingOpSeq_iff (T : ℕ+ → X →L[𝕜] X) :
    IsAlmostCommutingOpSeq T ↔
      ∀ (x : X) (k : ℕ+),
        Filter.Tendsto (fun i : ℕ+ ↦ T i (T k x) - T k (T i x)) Filter.atTop (nhds 0) :=
  isAlmostCommutingOpSeq_def T

/-- Definitional unfolding of `HasMeanLiYorkeChaosCriterion`. -/
theorem hasMeanLiYorkeChaosCriterion_def (T : ℕ+ → X →L[𝕜] X) :
    HasMeanLiYorkeChaosCriterion T ↔
      ∃ X₀ : Set X, (∀ x ∈ X₀, meanLiminf T x = 0) ∧
        ∃ (y : ℕ+ → X) (N : ℕ+ → ℕ+),
          (∀ k : ℕ+, y k ∈ (Submodule.span 𝕜 X₀).topologicalClosure ∧ y k ≠ 0) ∧
          ∀ k : ℕ+, ((k : ℕ) : ℝ) * ‖y k‖ ≤ cesaroNormAvg T (N k) (y k) := by
  unfold HasMeanLiYorkeChaosCriterion
  rfl

@[simp, grind =]
theorem hasMeanLiYorkeChaosCriterion_iff (T : ℕ+ → X →L[𝕜] X) :
    HasMeanLiYorkeChaosCriterion T ↔
      ∃ X₀ : Set X, (∀ x ∈ X₀, meanLiminf T x = 0) ∧
        ∃ (y : ℕ+ → X) (N : ℕ+ → ℕ+),
          (∀ k : ℕ+, y k ∈ (Submodule.span 𝕜 X₀).topologicalClosure ∧ y k ≠ 0) ∧
          ∀ k : ℕ+, ((k : ℕ) : ℝ) * ‖y k‖ ≤ cesaroNormAvg T (N k) (y k) :=
  hasMeanLiYorkeChaosCriterion_def T

end Endomorphisms

end Papers.arxiv_2511_06207
