module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, "A Quotient Homology Theory
   of Representation in Neural Networks", arXiv:2502.01360 (v4),
   https://arxiv.org/abs/2502.01360. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.VietorisRips
public import PaperLib.Geometry.Convex.MixedPolyhedron
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Topology.EMetricSpace.ExtendedPseudometricCat
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Order.Basic

/-!
# Neural Network Decompositions, Polyhedral Regions, and Equivalence Relations

Core definitions and structural properties for `arXiv:2502.01360v4` ("A Quotient Homology Theory
of Representation in Neural Networks", Kosio Beshkov, TMLR 05/2026), built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

- ReLU multilayer perceptrons (`reluSpec`, `TauCeti.Neuromanifold.MLPSpec`), continuity of prefix
  and output realizations (`continuous_evalPrefix`, `continuous_realize`).
- Binary activation codewords (`codewordSign`, `localCodeword`, `preCodeword`, `globalCodeword`),
  local layer decompositions (`localCodewordSet`, `localLayerDecomposition`), and polyhedral
  decompositions (`globalCodewordSet`, `polyhedralDecomposition`).
- Explicit piecewise-affine maps on global codeword regions (`diagBool`, `prefixAffineMap`,
  `networkAffineMap`, `evalPrefix_eq_prefixAffineMap`, `evalPrefix_eq_networkAffineMap`,
  `realize_eq_affine_on_globalCodewordSet`) and mixed halfspace polyhedron convexity
  (`isMixedPolyhedron_globalCodewordSet_univ`, `convex_globalCodewordSet`).
- H-representation polyhedra (`hPolyhedron`, bridging to `Matrix.halfspacePolyhedron`),
  hyperplane arrangements in general position (`affineHyperplane`, `IsGeneralPosition`), fiber
  equivalence relations (`fiberSetoid`, `coarseFiberSetoid`), overlap decompositions
  (`IsOverlapPoint`, `overlapDecomposition`, `overlapSetoid`, `coarseOverlapDecomposition`,
  `coarseOverlapRel`, `coarseOverlapSetoid`), rank decompositions (`rankDecomposition`), quotient
  pseudometrics (`quotientPseudometricEdist`), and Vietoris–Rips complexes (`vietorisRipsComplex`,
  `vietorisRipsComplex_mono_two`).

## Source correspondence

Compiled `main.tex`:
- Section 2 (`\label{decompositions}`, `main.tex:112-146`): `reluSpec`, `localCodeword`,
  `preCodeword` (helper for `T_{i+1} ∘ Φ^i` at `main.tex:115`), `globalCodeword`, Definition 2.1
  (`localCodewordSet`, `localLayerDecomposition`, `main.tex:122-128`), Definition 2.2
  (`globalCodewordSet`, `polyhedralDecomposition`, `main.tex:132-138`), Equation (3)
  (`\label{eq: Phi rank}`, `main.tex:141-144`, with `main.tex:115` omitting ReLU on final layer
  `L`: `prefixAffineMap`, `networkAffineMap`, `evalPrefix_eq_prefixAffineMap`,
  `evalPrefix_eq_networkAffineMap`).
- Section 2.2: Definition 2.3 (`\label{Overlap definition}`, `\label{eq_class}`,
  `main.tex:158-171`): `fiberSetoid`, `fiberClass`, `fiberPartition`, `IsOverlapPoint`
  (`\label{overlap decomp equation}`, `main.tex:168`), `overlapDecomposition`, `overlapSetoid`.
- Section A.1–A.5: Section A.1 (`halfSpace`, `hPolyhedron`, `affineHyperplane`, `IsGeneralPosition`,
  `main.tex:338-349`), Section A.3 (`vietorisRipsComplex`, `vietorisRipsComplex_mono_two`,
  `main.tex:364-366`), Section A.4 (`fiberSetoid`, Definition A.2 `Setoid`/`Equivalence`,
  `main.tex:372-381`), Section A.5.1 (`quotientPseudometricEdist`, `main.tex:438-442`).
- Appendix B: `rankDecomposition`, `pairwiseInter` (`main.tex:473-493`), `coarseFiberSetoid`,
  `coarseFiberClass`, `coarseOverlapDecomposition`, `coarseOverlapRel`, `coarseOverlapSetoid`
  (Equation (7), `\label{coarse overlap decomp}`, `main.tex:593-598`).

## Source notes

- Equation (3) (`main.tex:143`) applies `Q_{J_k}` through index `l`, which matches every hidden
  ReLU layer `l < L`, whereas by `main.tex:115` the final layer `L` omits ReLU
  (`evalPrefix_eq_networkAffineMap` and `realize_eq_affine_on_globalCodewordSet` record the exact
  output-layer affine map).
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_01360

open TauCeti.Neuromanifold

/-! ### 1. ReLU Multilayer Perceptrons and Continuity -/

/-- ReLU MLP specification of depth `L` with layer widths `width : Fin (L + 1) → ℕ` and ReLU
activation `t ↦ max 0 t` on every hidden layer `0 ≤ j < L - 1` (the final layer `L` has no
activation, matching `MLPSpec.layerActivation_last`). Declared as an `abbrev` so dependent
parameter and domain types reduce directly to `width`. -/
abbrev reluSpec {L : ℕ} (width : Fin (L + 1) → ℕ) : MLPSpec ℝ L :=
  ⟨width, fun _ t ↦ max 0 t⟩

theorem reluSpec_layerActivation_of_lt {L : ℕ} (width : Fin (L + 1) → ℕ) (i : Fin L)
    (hi : i.val + 1 < L) :
    (reluSpec width).layerActivation i = fun t ↦ max 0 t := by
  rw [MLPSpec.layerActivation_of_lt _ i hi]

theorem reluSpec_layerActivation_last {L : ℕ} (width : Fin (L + 2) → ℕ) :
    (reluSpec width).layerActivation (Fin.last L) = id :=
  MLPSpec.layerActivation_last _

/-- Preactivation affine map `T_{i+1}(z) = W_i *ᵥ z + b_i` at layer `i : Fin L`. -/
def preactivation {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (z : Fin (A.width i.castSucc) → ℝ) : Fin (A.width i.succ) → ℝ :=
  (θ i).1 *ᵥ z + (θ i).2

theorem preactivation_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (z : Fin (A.width i.castSucc) → ℝ) :
    preactivation A θ i z = (θ i).1 *ᵥ z + (θ i).2 := by rfl

@[simp] theorem preactivation_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (z : Fin (A.width i.castSucc) → ℝ) (r : Fin (A.width i.succ)) :
    preactivation A θ i z r = ((θ i).1 *ᵥ z) r + (θ i).2 r := by rfl

/-- Continuity of `preactivation`. -/
theorem continuous_preactivation {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L) :
    Continuous (preactivation A θ i) := by
  refine Continuous.add ?_ continuous_const
  refine continuous_pi fun r ↦ ?_
  change Continuous fun z : Fin (A.width i.castSucc) → ℝ ↦ ∑ c, (θ i).1 r c * z c
  fun_prop

/-- Every prefix evaluation `x ↦ A.evalPrefix θ x k` of a ReLU MLP is continuous. -/
theorem continuous_evalPrefix {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (k : Fin (L + 1)) :
    Continuous fun x ↦ (reluSpec width).evalPrefix θ x k := by
  induction k using Fin.induction with
  | zero =>
    simp only [MLPSpec.evalPrefix_zero]
    exact continuous_id
  | succ i ih =>
    simp only [MLPSpec.evalPrefix_succ]
    refine continuous_pi fun r ↦ ?_
    have hact : Continuous ((reluSpec width).layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [reluSpec_layerActivation_of_lt _ i hi]
        exact continuous_const.max continuous_id
      · rw [MLPSpec.layerActivation_of_val_add_one_eq _ i (by omega)]
        exact continuous_id
    exact hact.comp (continuous_apply r |>.comp ((continuous_preactivation _ θ i).comp ih))

/-- The full realization `x ↦ (reluSpec width).realize θ x` of a ReLU MLP is continuous. -/
theorem continuous_realize {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) :
    Continuous ((reluSpec width).realize θ) := by
  have h : (reluSpec width).realize θ = fun x ↦ (reluSpec width).evalPrefix θ x (Fin.last L) :=
    funext fun x ↦ MLPSpec.realize_def _ _ x
  rw [h]
  exact continuous_evalPrefix width θ (Fin.last L)

/-! ### 2. Codewords, Local Decompositions, and Polyhedral Decompositions -/

/-- Binary activation sign `c(t) ∈ Bool`: `true` (`1`) for active `t > 0`, `false` (`0`) for
inactive `t ≤ 0`. -/
def codewordSign (t : ℝ) : Bool := decide (0 < t)

theorem codewordSign_def (t : ℝ) : codewordSign t = decide (0 < t) := by rfl

@[simp] theorem codewordSign_eq_true {t : ℝ} : codewordSign t = true ↔ 0 < t := by
  simp [codewordSign]

@[simp] theorem codewordSign_eq_false {t : ℝ} : codewordSign t = false ↔ t ≤ 0 := by
  simp [codewordSign]

@[simp] theorem codewordSign_max_zero (t : ℝ) : codewordSign (max 0 t) = codewordSign t := by
  simp [codewordSign]

/-- Layer-`k` local codeword vector `c_k(x) = sign(Φ^k(x)) ∈ {0, 1}^{n_k}`. -/
def localCodeword {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (k : Fin (L + 1))
    (x : Fin (A.width 0) → ℝ) : Fin (A.width k) → Bool :=
  fun r ↦ codewordSign (A.evalPrefix θ x k r)

theorem localCodeword_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (k : Fin (L + 1))
    (x : Fin (A.width 0) → ℝ) :
    localCodeword A θ k x = fun r ↦ codewordSign (A.evalPrefix θ x k r) := by rfl

@[simp] theorem localCodeword_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (k : Fin (L + 1))
    (x : Fin (A.width 0) → ℝ) (r : Fin (A.width k)) :
    localCodeword A θ k x r = codewordSign (A.evalPrefix θ x k r) := by rfl

/-- Layer-`i` precodeword vector `p_{i+1}(x) = sign(T_{i+1}(Φ^i(x)))` (helper for `T_{i+1} ∘ Φ^i`
at `main.tex:115`). -/
def preCodeword {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (x : Fin (A.width 0) → ℝ) : Fin (A.width i.succ) → Bool :=
  fun r ↦ codewordSign (preactivation A θ i (A.evalPrefix θ x i.castSucc) r)

theorem preCodeword_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (x : Fin (A.width 0) → ℝ) :
    preCodeword A θ i x =
      fun r ↦ codewordSign (preactivation A θ i (A.evalPrefix θ x i.castSucc) r) := by rfl

@[simp] theorem preCodeword_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (x : Fin (A.width 0) → ℝ) (r : Fin (A.width i.succ)) :
    preCodeword A θ i x r =
      codewordSign (preactivation A θ i (A.evalPrefix θ x i.castSucc) r) := by rfl

/-- On any hidden ReLU layer `i + 1 < L`, `localCodeword` and `preCodeword` coincide. -/
theorem localCodeword_succ_eq_preCodeword {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (i : Fin L) (hi : i.val + 1 < L)
    (x : Fin (width 0) → ℝ) :
    localCodeword (reluSpec width) θ i.succ x = preCodeword (reluSpec width) θ i x := by
  funext r
  rw [localCodeword_apply, preCodeword_apply, MLPSpec.evalPrefix_succ,
    reluSpec_layerActivation_of_lt width i hi, preactivation_apply, codewordSign_max_zero]

/-- Stacked global codeword vector `C_l(x) = [c_1(x), ..., c_l(x)]` up to layer `l : ℕ`
(recording `localCodeword` for each stage `j < l` with `j + 1 ≤ L`). -/
def globalCodeword {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ) (hl : l ≤ L)
    (x : Fin (A.width 0) → ℝ) :
    (j : Fin l) → Fin (A.width ⟨j.val + 1, by omega⟩) → Bool :=
  fun j ↦ localCodeword A θ ⟨j.val + 1, by omega⟩ x

theorem globalCodeword_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ) (hl : l ≤ L)
    (x : Fin (A.width 0) → ℝ) :
    globalCodeword A θ l hl x =
      fun (j : Fin l) ↦ localCodeword A θ ⟨j.val + 1, by omega⟩ x := by rfl

@[simp] theorem globalCodeword_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ)
    (hl : l ≤ L) (x : Fin (A.width 0) → ℝ) (j : Fin l) :
    globalCodeword A θ l hl x j = localCodeword A θ ⟨j.val + 1, by omega⟩ x := by rfl

/-- Definition 2.1 (`main.tex:122-128`): local codeword region `L^l_J|_R`. -/
def localCodewordSet {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : Fin (L + 1))
    (R : Set (Fin (A.width 0) → ℝ)) (J : Fin (A.width l) → Bool) :
    Set (Fin (A.width 0) → ℝ) :=
  {x ∈ R | localCodeword A θ l x = J}

theorem localCodewordSet_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : Fin (L + 1))
    (R : Set (Fin (A.width 0) → ℝ)) (J : Fin (A.width l) → Bool) :
    localCodewordSet A θ l R J = {x ∈ R | localCodeword A θ l x = J} := by rfl

@[simp] theorem mem_localCodewordSet_iff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (l : Fin (L + 1)) (R : Set (Fin (A.width 0) → ℝ)) (J : Fin (A.width l) → Bool)
    {x : Fin (A.width 0) → ℝ} :
    x ∈ localCodewordSet A θ l R J ↔ x ∈ R ∧ localCodeword A θ l x = J := by rfl

/-- Definition 2.1 (`main.tex:122-128`): local layer decomposition `L^l|_R`. -/
def localLayerDecomposition {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : Fin (L + 1))
    (R : Set (Fin (A.width 0) → ℝ)) :
    Set (Set (Fin (A.width 0) → ℝ)) :=
  Set.range (localCodewordSet A θ l R)

theorem localLayerDecomposition_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (l : Fin (L + 1)) (R : Set (Fin (A.width 0) → ℝ)) :
    localLayerDecomposition A θ l R = Set.range (localCodewordSet A θ l R) := by rfl

@[simp] theorem mem_localLayerDecomposition_iff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (l : Fin (L + 1)) (R : Set (Fin (A.width 0) → ℝ)) {S : Set (Fin (A.width 0) → ℝ)} :
    S ∈ localLayerDecomposition A θ l R ↔ ∃ J, localCodewordSet A θ l R J = S := by
  rw [localLayerDecomposition_def, Set.mem_range]

/-- Definition 2.2 (`main.tex:132-138`): global codeword region `G^l_J|_R`. -/
def globalCodewordSet {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ) (hl : l ≤ L)
    (R : Set (Fin (A.width 0) → ℝ))
    (J : (j : Fin l) → Fin (A.width ⟨j.val + 1, by omega⟩) → Bool) :
    Set (Fin (A.width 0) → ℝ) :=
  {x ∈ R | globalCodeword A θ l hl x = J}

theorem globalCodewordSet_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ) (hl : l ≤ L)
    (R : Set (Fin (A.width 0) → ℝ))
    (J : (j : Fin l) → Fin (A.width ⟨j.val + 1, by omega⟩) → Bool) :
    globalCodewordSet A θ l hl R J = {x ∈ R | globalCodeword A θ l hl x = J} := by rfl

@[simp] theorem mem_globalCodewordSet_iff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (l : ℕ) (hl : l ≤ L) (R : Set (Fin (A.width 0) → ℝ))
    (J : (j : Fin l) → Fin (A.width ⟨j.val + 1, by omega⟩) → Bool)
    {x : Fin (A.width 0) → ℝ} :
    x ∈ globalCodewordSet A θ l hl R J ↔ x ∈ R ∧ globalCodeword A θ l hl x = J := by rfl

/-- Definition 2.2 (`main.tex:132-138`): polyhedral decomposition `G^l|_R`. -/
def polyhedralDecomposition {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ) (hl : l ≤ L)
    (R : Set (Fin (A.width 0) → ℝ)) :
    Set (Set (Fin (A.width 0) → ℝ)) :=
  Set.range (globalCodewordSet A θ l hl R)

theorem polyhedralDecomposition_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ)
    (hl : l ≤ L) (R : Set (Fin (A.width 0) → ℝ)) :
    polyhedralDecomposition A θ l hl R = Set.range (globalCodewordSet A θ l hl R) := by rfl

@[simp] theorem mem_polyhedralDecomposition_iff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (l : ℕ) (hl : l ≤ L) (R : Set (Fin (A.width 0) → ℝ)) {S : Set (Fin (A.width 0) → ℝ)} :
    S ∈ polyhedralDecomposition A θ l hl R ↔ ∃ J, globalCodewordSet A θ l hl R J = S := by
  rw [polyhedralDecomposition_def, Set.mem_range]

/-- The polyhedral decomposition `G^l|_R` covers `R` and its cells are pairwise disjoint. -/
theorem iUnion_globalCodewordSet {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (l : ℕ) (hl : l ≤ L)
    (R : Set (Fin (A.width 0) → ℝ)) :
    (⋃ J, globalCodewordSet A θ l hl R J) = R := by
  ext x
  simp only [mem_iUnion, mem_globalCodewordSet_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨globalCodeword A θ l hl x, hx, rfl⟩⟩

theorem pairwise_disjoint_globalCodewordSet {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (l : ℕ) (hl : l ≤ L) (R : Set (Fin (A.width 0) → ℝ)) :
    Pairwise (Function.onFun Disjoint (globalCodewordSet A θ l hl R)) := by
  intro J₁ J₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_globalCodewordSet_iff] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-! ### 3. Explicit Affine Map Formula (Eq. 3) and Convexity of Polyhedral Regions -/

/-- Diagonal indicator matrix `Q_J = diag(J)` for a Boolean codeword `J : Fin n → Bool`. -/
def diagBool {n : ℕ} (J : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun r ↦ if J r then 1 else 0

theorem diagBool_def {n : ℕ} (J : Fin n → Bool) :
    diagBool J = Matrix.diagonal fun r ↦ if J r then 1 else 0 := by rfl

@[simp] theorem diagBool_mulVec_apply {n : ℕ} (J : Fin n → Bool) (v : Fin n → ℝ) (r : Fin n) :
    (diagBool J *ᵥ v) r = if J r then v r else 0 := by
  rw [diagBool, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- Continuous affine map `Φ^l_J : ℝ^{n₀} →ᴬ[ℝ] ℝ^{n_l}` of Equation (3) (`\label{eq: Phi rank}`,
`main.tex:141-144`), multiplying by `Q_{J_k}` at every stage `k = 1, ..., l`. Matches `evalPrefix`
on `G^l_J` for every hidden ReLU layer `l < L` (`main.tex:115` omits ReLU on layer `L`). -/
def prefixAffineMap {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) :
    (l : ℕ) → (hl : l ≤ L) →
    ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) →
    ((Fin (width 0) → ℝ) →ᴬ[ℝ] (Fin (width ⟨l, by omega⟩) → ℝ))
  | 0, _, _ => ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ)
  | l + 1, hl, J =>
    let prev := prefixAffineMap width θ l (by omega) fun j ↦ J j.castSucc
    let i : Fin L := ⟨l, by omega⟩
    let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
      diagBool (J ⟨l, Nat.lt_succ_self l⟩)
    let W : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).1
    let b : Fin (width i.succ) → ℝ := (θ i).2
    let stepLin : (Fin (width i.castSucc) → ℝ) →L[ℝ] (Fin (width i.succ) → ℝ) :=
      (Q * W).mulVecLin.toContinuousLinearMap
    let stepAff : (Fin (width i.castSucc) → ℝ) →ᴬ[ℝ] (Fin (width i.succ) → ℝ) :=
      stepLin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (Q *ᵥ b)
    stepAff.comp prev

theorem prefixAffineMap_zero {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (hl : 0 ≤ L) (J) :
    prefixAffineMap width θ 0 hl J = ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ) := by rfl

theorem prefixAffineMap_succ_apply {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l + 1 ≤ L)
    (J : (j : Fin (l + 1)) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    (x : Fin (width 0) → ℝ) :
    prefixAffineMap width θ (l + 1) hl J x =
      diagBool (J (Fin.last l)) *ᵥ
        ((θ ⟨l, by omega⟩).1 *ᵥ
          prefixAffineMap width θ l (by omega) (fun j ↦ J j.castSucc) x +
          (θ ⟨l, by omega⟩).2) := by
  let i : Fin L := ⟨l, by omega⟩
  let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
    diagBool (J ⟨l, Nat.lt_succ_self l⟩)
  let W : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).1
  let b : Fin (width i.succ) → ℝ := (θ i).2
  change (Q * W) *ᵥ (prefixAffineMap width θ l (by omega) (fun j ↦ J j.castSucc) x) + Q *ᵥ b = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
  rfl

/-- Exact affine map on `G^l_J` at any layer `l ≤ L`: applies `diagBool (J (Fin.last k))` on
hidden ReLU layers `k + 1 < L` and omits ReLU on the final output layer `k + 1 = L`
(`main.tex:115`). -/
def networkAffineMap {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    (Fin (width 0) → ℝ) →ᴬ[ℝ] (Fin (width ⟨l, by omega⟩) → ℝ) :=
  match l with
  | 0 => ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ)
  | k + 1 =>
    let prev := prefixAffineMap width θ k (by omega) fun j ↦ J j.castSucc
    let i : Fin L := ⟨k, by omega⟩
    let Q : Matrix (Fin (width i.succ)) (Fin (width i.succ)) ℝ :=
      if k + 1 < L then diagBool (J ⟨k, Nat.lt_succ_self k⟩) else 1
    let W : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).1
    let b : Fin (width i.succ) → ℝ := (θ i).2
    let stepLin : (Fin (width i.castSucc) → ℝ) →L[ℝ] (Fin (width i.succ) → ℝ) :=
      (Q * W).mulVecLin.toContinuousLinearMap
    let stepAff : (Fin (width i.castSucc) → ℝ) →ᴬ[ℝ] (Fin (width i.succ) → ℝ) :=
      stepLin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (Q *ᵥ b)
    stepAff.comp prev

theorem networkAffineMap_of_lt {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l < L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    networkAffineMap width θ l hl.le J = prefixAffineMap width θ l hl.le J := by
  cases l with
  | zero => rfl
  | succ k =>
    ext x r
    simp [networkAffineMap, prefixAffineMap, hl]

theorem networkAffineMap_succ_last_apply {L : ℕ} (width : Fin (L + 2) → ℕ)
    (θ : (reluSpec width).Parameters)
    (J : (j : Fin (L + 1)) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    (x : Fin (width 0) → ℝ) :
    networkAffineMap width θ (L + 1) le_rfl J x =
      (θ (Fin.last L)).1 *ᵥ
        prefixAffineMap width θ L (Nat.le_succ L) (fun j ↦ J j.castSucc) x +
        (θ (Fin.last L)).2 := by
  simp [networkAffineMap, Fin.last]

/-- Equation (3) (`\label{eq: Phi rank}`, `main.tex:141-144`): on every hidden codeword region
`G^l_J` (`l < L`), `evalPrefix` equals the affine map `prefixAffineMap width θ l hl J`. -/
theorem evalPrefix_eq_prefixAffineMap {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l < L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {x : Fin (width 0) → ℝ} (hx : x ∈ globalCodewordSet (reluSpec width) θ l hl.le univ J) :
    (reluSpec width).evalPrefix θ x ⟨l, by omega⟩ = prefixAffineMap width θ l hl.le J x := by
  induction l with
  | zero =>
    change (reluSpec width).evalPrefix θ x 0 =
      ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ) x
    rw [MLPSpec.evalPrefix_zero]
    simp
  | succ k ih =>
    have hkL : k < L := by omega
    have hxprev :
        x ∈ globalCodewordSet (reluSpec width) θ k hkL.le univ (fun j ↦ J j.castSucc) := by
      refine ⟨mem_univ x, funext fun j ↦ ?_⟩
      have hj := congrFun hx.2 j.castSucc
      simpa [globalCodeword] using hj
    have ihx := ih hkL (fun j ↦ J j.castSucc) hxprev
    have hcur : localCodeword (reluSpec width) θ ⟨k + 1, by omega⟩ x = J (Fin.last k) := by
      have hlast := congrFun hx.2 (Fin.last k)
      simpa [globalCodeword] using hlast
    rw [prefixAffineMap_succ_apply]
    funext r
    change (reluSpec width).evalPrefix θ x (⟨k, hkL⟩ : Fin L).succ r = _
    rw [MLPSpec.evalPrefix_succ]
    have hact : (reluSpec width).layerActivation ⟨k, hkL⟩ = fun t ↦ max 0 t :=
      reluSpec_layerActivation_of_lt width ⟨k, hkL⟩ hl
    rw [hact]
    have ihx' : (reluSpec width).evalPrefix θ x (⟨k, hkL⟩ : Fin L).castSucc =
        prefixAffineMap width θ k hkL.le (fun j ↦ J j.castSucc) x := ihx
    rw [ihx']
    have hr := congrFun hcur r
    change codewordSign ((reluSpec width).evalPrefix θ x (⟨k, hkL⟩ : Fin L).succ r) =
      J (Fin.last k) r at hr
    rw [MLPSpec.evalPrefix_succ, hact, ihx'] at hr
    rw [diagBool_mulVec_apply]
    cases hJ : J (Fin.last k) r with
    | true =>
      simp only [hJ, codewordSign_eq_true, lt_max_iff, lt_irrefl, false_or] at hr
      simp [max_eq_right hr.le]
    | false =>
      simp only [hJ, codewordSign_eq_false, max_le_iff, le_refl, true_and] at hr
      simp [max_eq_left hr]

/-- Output-layer affine representation (`main.tex:115`): on `G^{L+1}_J` for depth `L + 1`,
`(reluSpec width).realize θ x = W_L *ᵥ prefixAffineMap ... L x + b_L`. -/
theorem realize_eq_affine_on_globalCodewordSet {L : ℕ} (width : Fin (L + 2) → ℕ)
    (θ : (reluSpec width).Parameters)
    (J : (j : Fin (L + 1)) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {x : Fin (width 0) → ℝ} (hx : x ∈ globalCodewordSet (reluSpec width) θ (L + 1) le_rfl univ J) :
    (reluSpec width).realize θ x =
      (θ (Fin.last L)).1 *ᵥ
        prefixAffineMap width θ L (Nat.le_succ L) (fun j ↦ J j.castSucc) x +
        (θ (Fin.last L)).2 := by
  have hxL :
      x ∈ globalCodewordSet (reluSpec width) θ L (Nat.le_succ L) univ (fun j ↦ J j.castSucc) :=
    ⟨mem_univ x, funext fun j ↦ by simpa [globalCodeword] using congrFun hx.2 j.castSucc⟩
  have heq : (reluSpec width).evalPrefix θ x (Fin.last L).castSucc =
      prefixAffineMap width θ L (Nat.le_succ L) (fun j ↦ J j.castSucc) x :=
    evalPrefix_eq_prefixAffineMap width θ L (Nat.lt_succ_self L) _ hxL
  rw [MLPSpec.realize_succ]
  exact congrArg (fun z ↦ (θ (Fin.last L)).1 *ᵥ z + (θ (Fin.last L)).2) heq

/-- On every global codeword region `G^l_J` (`0 ≤ l ≤ L`), `evalPrefix` equals
`networkAffineMap width θ l hl J`. -/
theorem evalPrefix_eq_networkAffineMap {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    {x : Fin (width 0) → ℝ} (hx : x ∈ globalCodewordSet (reluSpec width) θ l hl univ J) :
    (reluSpec width).evalPrefix θ x ⟨l, by omega⟩ = networkAffineMap width θ l hl J x := by
  by_cases hlt : l < L
  · rw [networkAffineMap_of_lt width θ l hlt J]
    exact evalPrefix_eq_prefixAffineMap width θ l hlt J hx
  · have heq : l = L := by omega
    subst heq
    cases l with
    | zero =>
      change (reluSpec width).evalPrefix θ x 0 =
        ContinuousAffineMap.id ℝ (Fin (width 0) → ℝ) x
      rw [MLPSpec.evalPrefix_zero]
      simp
    | succ L' =>
      have hx_eq :
          (reluSpec width).evalPrefix θ x ⟨L' + 1, Nat.lt_succ_self (L' + 1)⟩ =
            (reluSpec width).realize θ x :=
        (MLPSpec.realize_def (reluSpec width) θ x).symm
      rw [hx_eq, realize_eq_affine_on_globalCodewordSet width θ J hx,
        networkAffineMap_succ_last_apply]

/-- Every ambient global codeword region `G^l_J|_{univ}` is a mixed halfspace polyhedron
(`Convex.IsMixedPolyhedron`) and therefore convex (`Convex ℝ`). -/
theorem isMixedPolyhedron_globalCodewordSet_univ {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    Convex.IsMixedPolyhedron (globalCodewordSet (reluSpec width) θ l hl univ J) := by
  induction l with
  | zero =>
    have heq : globalCodewordSet (reluSpec width) θ 0 hl univ J = Set.univ := by
      ext x
      refine ⟨fun _ ↦ mem_univ x, fun hx ↦ ⟨hx, funext fun j ↦ Fin.elim0 j⟩⟩
    rw [heq]
    exact Convex.isMixedPolyhedron_univ
  | succ k ih =>
    have hkL : k < L := by omega
    have ihk := ih hkL.le (fun j ↦ J j.castSucc)
    let Jprev : (j : Fin k) → Fin (width ⟨j.val + 1, by omega⟩) → Bool := fun j ↦ J j.castSucc
    let i : Fin L := ⟨k, hkL⟩
    let W : Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ := (θ i).1
    let b : Fin (width i.succ) → ℝ := (θ i).2
    let lin : (Fin (width 0) → ℝ) →L[ℝ] (Fin (width ⟨k + 1, by omega⟩) → ℝ) :=
      W.mulVecLin.toContinuousLinearMap.comp
        (prefixAffineMap width θ k hkL.le Jprev).contLinear
    let A : (Fin (width 0) → ℝ) →ᴬ[ℝ] (Fin (width ⟨k + 1, by omega⟩) → ℝ) :=
      lin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _
        (W *ᵥ (prefixAffineMap width θ k hkL.le Jprev 0) + b)
    have hA : ∀ x, A x = W *ᵥ prefixAffineMap width θ k hkL.le Jprev x + b := by
      intro x
      change (W *ᵥ (prefixAffineMap width θ k hkL.le Jprev).contLinear x) +
        (W *ᵥ prefixAffineMap width θ k hkL.le Jprev 0 + b) = _
      have hdecomp : (prefixAffineMap width θ k hkL.le Jprev).contLinear x +
          prefixAffineMap width θ k hkL.le Jprev 0 =
          prefixAffineMap width θ k hkL.le Jprev x := by
        simpa [add_comm] using
          (congrFun ((prefixAffineMap width θ k hkL.le Jprev).decomp) x).symm
      rw [← add_assoc, ← Matrix.mulVec_add, hdecomp]
    let g : Fin (width ⟨k + 1, by omega⟩) → ((Fin (width 0) → ℝ) →ᴬ[ℝ] ℝ) :=
      fun r ↦ if J (Fin.last k) r then ContinuousAffineMap.const ℝ _ 0
        else (ContinuousLinearMap.proj (R := ℝ) r).toContinuousAffineMap.comp A
    let h : Fin (width ⟨k + 1, by omega⟩) → ((Fin (width 0) → ℝ) →ᴬ[ℝ] ℝ) :=
      fun r ↦ if J (Fin.last k) r
        then -((ContinuousLinearMap.proj (R := ℝ) r).toContinuousAffineMap.comp A)
        else ContinuousAffineMap.const ℝ _ (-1)
    have heq : globalCodewordSet (reluSpec width) θ (k + 1) hl univ J =
        globalCodewordSet (reluSpec width) θ k hkL.le univ Jprev ∩
          {x | (∀ r, g r x ≤ 0) ∧ (∀ r, h r x < 0)} := by
      ext x
      rw [mem_globalCodewordSet_iff, mem_inter_iff, mem_globalCodewordSet_iff]
      simp only [mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · intro hxeq
        have hxprev : globalCodeword (reluSpec width) θ k hkL.le x = Jprev := by
          funext j
          simpa [Jprev, globalCodeword] using congrFun hxeq j.castSucc
        refine ⟨hxprev, ?_⟩
        have hlast : localCodeword (reluSpec width) θ ⟨k + 1, by omega⟩ x = J (Fin.last k) := by
          simpa [globalCodeword] using congrFun hxeq (Fin.last k)
        have heval := evalPrefix_eq_prefixAffineMap width θ k hkL Jprev ⟨mem_univ x, hxprev⟩
        have hAx : ∀ r, A x r = ((θ i).1 *ᵥ
            (reluSpec width).evalPrefix θ x i.castSucc) r + (θ i).2 r := by
          intro r
          rw [hA x, ← heval]
          rfl
        have hsign : ∀ r, codewordSign (A x r) = J (Fin.last k) r := by
          intro r
          have hr := congrFun hlast r
          change codewordSign ((reluSpec width).evalPrefix θ x i.succ r) = J (Fin.last k) r at hr
          rw [MLPSpec.evalPrefix_succ] at hr
          dsimp only at hr
          by_cases hkl : k + 1 < L
          · have hact := reluSpec_layerActivation_of_lt width i hkl
            rw [hact] at hr
            dsimp only at hr
            rw [← hAx r] at hr
            cases hb : J (Fin.last k) r <;> simpa [hb] using hr
          · have hlastL : i.val + 1 = L := by dsimp [i]; omega
            have hact := MLPSpec.layerActivation_of_val_add_one_eq (reluSpec width) i hlastL
            rw [hact] at hr
            rw [← hAx r] at hr
            exact hr
        refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · simp only [g]
          split_ifs with hJ
          · simp
          · have hrJ := hsign r
            simp only [hJ, codewordSign_eq_false] at hrJ
            exact hrJ
        · simp only [h]
          split_ifs with hJ
          · have hrJ := hsign r
            simp only [hJ, codewordSign_eq_true] at hrJ
            simpa using hrJ
          · norm_num
      · rintro ⟨hxprev, hg, hh⟩
        have heval := evalPrefix_eq_prefixAffineMap width θ k hkL Jprev ⟨mem_univ x, hxprev⟩
        have hAx : ∀ r, A x r = (W *ᵥ
            (reluSpec width).evalPrefix θ x i.castSucc) r + b r := by
          intro r
          rw [hA x, ← heval]
          rfl
        funext j
        cases j using Fin.lastCases with
        | cast j =>
          simpa [Jprev, globalCodeword] using congrFun hxprev j
        | last =>
          funext r
          simp only [globalCodeword_apply, localCodeword_apply]
          change codewordSign ((reluSpec width).evalPrefix θ x i.succ r) = J (Fin.last k) r
          rw [MLPSpec.evalPrefix_succ]
          have hgr := hg r
          have hhr := hh r
          cases hJ : J (Fin.last k) r with
          | true =>
            simp only [h, hJ, ↓reduceIte, ContinuousAffineMap.neg_apply,
              ContinuousAffineMap.comp_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
              ContinuousLinearMap.proj_apply, neg_lt_zero] at hhr
            rw [hAx r] at hhr
            by_cases hkl : k + 1 < L
            · rw [reluSpec_layerActivation_of_lt width i hkl]
              simpa [lt_max_iff] using hhr
            · have hlastL : i.val + 1 = L := by dsimp [i]; omega
              rw [MLPSpec.layerActivation_of_val_add_one_eq _ i hlastL]
              simpa using hhr
          | false =>
            simp only [g, hJ, Bool.false_eq_true, ↓reduceIte, ContinuousAffineMap.comp_apply,
              ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply] at hgr
            rw [hAx r] at hgr
            by_cases hkl : k + 1 < L
            · rw [reluSpec_layerActivation_of_lt width i hkl]
              simpa [max_le_iff] using hgr
            · have hlastL : i.val + 1 = L := by dsimp [i]; omega
              rw [MLPSpec.layerActivation_of_val_add_one_eq _ i hlastL]
              simpa using hgr
    rw [heq]
    exact ihk.inter (Convex.isMixedPolyhedron_setOf_forall g h)

theorem convex_globalCodewordSet_univ {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    Convex ℝ (globalCodewordSet (reluSpec width) θ l hl univ J) :=
  (isMixedPolyhedron_globalCodewordSet_univ width θ l hl J).convex

/-- On any convex supporting set `R`, each region `G^l_J|_R` is convex. -/
theorem convex_globalCodewordSet {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    {R : Set (Fin (width 0) → ℝ)} (hR : Convex ℝ R)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) :
    Convex ℝ (globalCodewordSet (reluSpec width) θ l hl R J) := by
  have heq : globalCodewordSet (reluSpec width) θ l hl R J =
      R ∩ globalCodewordSet (reluSpec width) θ l hl univ J := by
    ext x
    rw [mem_globalCodewordSet_iff, mem_inter_iff, mem_globalCodewordSet_iff]
    simp
  rw [heq]
  exact hR.inter (convex_globalCodewordSet_univ width θ l hl J)

/-! ### 4. H-Representation Polyhedra and General-Position Hyperplanes (Section A.1) -/

/-- Closed affine halfspace `{x | a ⬝ᵥ x ≤ b}` (`main.tex:338-341`). -/
def halfSpace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | a ⬝ᵥ x ≤ b}

theorem halfSpace_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    halfSpace a b = {x | a ⬝ᵥ x ≤ b} := by rfl

@[simp] theorem mem_halfSpace_iff {n : ℕ} {a x : Fin n → ℝ} {b : ℝ} :
    x ∈ halfSpace a b ↔ a ⬝ᵥ x ≤ b := by rfl

/-- H-representation polyhedron `P = {x | A *ᵥ x ≤ b}` (`main.tex:343-346`), identified with
`Matrix.halfspacePolyhedron` from `PaperLib.Optimization.IntegerProgramming.Basic`. -/
abbrev hPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  Matrix.halfspacePolyhedron A b

theorem hPolyhedron_eq_iInter_halfSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    hPolyhedron A b = ⋂ i, halfSpace (A i) (b i) := by
  ext x
  simp [hPolyhedron, halfSpace, Pi.le_def, Matrix.mulVec]

/-- Every H-representation polyhedron `P = {x | A *ᵥ x ≤ b}` is convex. -/
theorem convex_hPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (hPolyhedron A b) :=
  Matrix.convex_halfspacePolyhedron A b

/-- Supporting affine hyperplane `{x | a ⬝ᵥ x = b}` (`main.tex:349`). -/
def affineHyperplane {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | a ⬝ᵥ x = b}

theorem affineHyperplane_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    affineHyperplane a b = {x | a ⬝ᵥ x = b} := by rfl

@[simp] theorem mem_affineHyperplane_iff {n : ℕ} {a x : Fin n → ℝ} {b : ℝ} :
    x ∈ affineHyperplane a b ↔ a ⬝ᵥ x = b := by rfl

/-- Hyperplane arrangement `{H_i}` in `ℝ^m` is in general position (`main.tex:349`) when every
`k`-fold intersection has affine dimension `m - k` for `k ≤ m` and is empty for `m < k`. -/
def IsGeneralPosition {m k : ℕ} (H : Fin k → Set (Fin m → ℝ)) : Prop :=
  ∀ (s : Finset (Fin k)),
    (s.card ≤ m →
      ∃ x₀ : Fin m → ℝ, x₀ ∈ ⋂ i ∈ s, H i ∧
        Module.finrank ℝ (vectorSpan ℝ (⋂ i ∈ s, H i)) = m - s.card) ∧
    (m < s.card → (⋂ i ∈ s, H i) = ∅)

theorem isGeneralPosition_def {m k : ℕ} (H : Fin k → Set (Fin m → ℝ)) :
    IsGeneralPosition H =
      ∀ (s : Finset (Fin k)),
        (s.card ≤ m →
          ∃ x₀ : Fin m → ℝ, x₀ ∈ ⋂ i ∈ s, H i ∧
            Module.finrank ℝ (vectorSpan ℝ (⋂ i ∈ s, H i)) = m - s.card) ∧
        (m < s.card → (⋂ i ∈ s, H i) = ∅) := by rfl

/-! ### 5. Fiber Equivalence, Overlap Decomposition, and Rank Decomposition (Def 2.3 & App. B) -/

/-- Fiber equivalence relation `x ~_f y ↔ f x = f y` induced by a map `f : X → Y`
(`main.tex:160, 381`). -/
abbrev fiberSetoid {X Y : Type*} (f : X → Y) : Setoid X :=
  Setoid.ker f

theorem fiberSetoid_iff {X Y : Type*} (f : X → Y) {x y : X} :
    (fiberSetoid f).r x y ↔ f x = f y := by rfl

/-- Equivalence class `[x] = {y | f x = f y}` (`main.tex:160, 381`). -/
def fiberClass {X Y : Type*} (f : X → Y) (x : X) : Set X :=
  {y | f x = f y}

theorem fiberClass_def {X Y : Type*} (f : X → Y) (x : X) :
    fiberClass f x = {y | f x = f y} := by rfl

@[simp] theorem mem_fiberClass_iff {X Y : Type*} {f : X → Y} {x y : X} :
    y ∈ fiberClass f x ↔ f x = f y := by rfl

/-- Set of all fiber equivalence classes `~_Φ` (`main.tex:163, 381, 474`). -/
def fiberPartition {X Y : Type*} (f : X → Y) : Set (Set X) :=
  Set.range (fiberClass f)

theorem fiberPartition_def {X Y : Type*} (f : X → Y) :
    fiberPartition f = Set.range (fiberClass f) := by rfl

@[simp] theorem mem_fiberPartition_iff {X Y : Type*} {f : X → Y} {S : Set X} :
    S ∈ fiberPartition f ↔ ∃ x, fiberClass f x = S := by
  rw [fiberPartition_def, Set.mem_range]

/-- Set of non-singleton fiber equivalence classes `{[x] | ∃ y ≠ x, f x = f y}`. -/
def nonSingletonFiberPartition {X Y : Type*} (f : X → Y) : Set (Set X) :=
  {S ∈ fiberPartition f | ∃ x y : X, x ≠ y ∧ S = fiberClass f x ∧ f x = f y}

theorem nonSingletonFiberPartition_def {X Y : Type*} (f : X → Y) :
    nonSingletonFiberPartition f =
      {S ∈ fiberPartition f | ∃ x y : X, x ≠ y ∧ S = fiberClass f x ∧ f x = f y} := by rfl

@[simp] theorem mem_nonSingletonFiberPartition_iff {X Y : Type*} {f : X → Y} {S : Set X} :
    S ∈ nonSingletonFiberPartition f ↔
      ∃ x y : X, x ≠ y ∧ S = fiberClass f x ∧ f x = f y := by
  rw [nonSingletonFiberPartition_def]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨x, y, hne, hS, hxy⟩ ↦ ⟨⟨x, hS.symm⟩, x, y, hne, hS, hxy⟩⟩

/-- Predicate (Definition 2.3, `\label{overlap decomp equation}`, `main.tex:168`) characterizing
when a point `x : X` belongs to the overlap decomposition `O_Φ` relative to a family of regions
`G : ι → Set X`: `f x` lies in `⋂_{i ∈ I} f '' G i` for some `I : Finset ι` with `1 < I.card`. -/
def IsOverlapPoint {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (x : X) : Prop :=
  ∃ I : Finset ι, 1 < I.card ∧ ∀ i ∈ I, f x ∈ f '' G i

theorem isOverlapPoint_def {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (x : X) :
    IsOverlapPoint f G x = ∃ I : Finset ι, 1 < I.card ∧ ∀ i ∈ I, f x ∈ f '' G i := by rfl

/-- Equivalence (`main.tex:168`): `IsOverlapPoint` holds if and only if `f x` lies in the images
of at least two distinct regions `G i₁` and `G i₂`. -/
theorem isOverlapPoint_iff_exists_ne {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (x : X) :
    IsOverlapPoint f G x ↔ ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ f x ∈ f '' G i₁ ∧ f x ∈ f '' G i₂ := by
  classical
  constructor
  · rintro ⟨I, hcard, hmem⟩
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
    exact ⟨i₁, i₂, hne, hmem i₁ hi₁, hmem i₂ hi₂⟩
  · rintro ⟨i₁, i₂, hne, h₁, h₂⟩
    refine ⟨{i₁, i₂}, ?_, fun i hi ↦ ?_⟩
    · rw [Finset.card_pair hne]
      exact Nat.one_lt_two
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact h₁
      · rw [Finset.mem_singleton.mp hi']
        exact h₂

/-- Maximality equivalence (`main.tex:170`): over a finite region index `ι`, `IsOverlapPoint`
is equivalent to admitting a maximal index subset `I : Finset ι` with `1 < I.card` and
`f x ∈ ⋂_{i ∈ I} f '' G i`. -/
theorem isOverlapPoint_iff_maximal {X Y ι : Type*} [Finite ι] (f : X → Y) (G : ι → Set X)
    (x : X) :
    IsOverlapPoint f G x ↔
      ∃ I : Finset ι, 1 < I.card ∧ (∀ i ∈ I, f x ∈ f '' G i) ∧
        ∀ K : Finset ι, I ⊂ K → ¬ ∀ i ∈ K, f x ∈ f '' G i := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨I, hcard, hmem⟩
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
    let I₀ : Finset ι := Finset.univ.filter fun i ↦ f x ∈ f '' G i
    refine ⟨I₀, ?_, fun i hi ↦ (Finset.mem_filter.mp hi).2, fun K hIK hK ↦ ?_⟩
    · have h₁ : i₁ ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem i₁ hi₁⟩
      have h₂ : i₂ ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem i₂ hi₂⟩
      exact Finset.one_lt_card.mpr ⟨i₁, h₁, i₂, h₂, hne⟩
    · obtain ⟨j, hjK, hjI⟩ := Finset.exists_of_ssubset hIK
      exact hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK j hjK⟩)
  · rintro ⟨I, hcard, hmem, _⟩
    exact ⟨I, hcard, hmem⟩

/-- Definition 2.3 (`main.tex:158-171`): the overlap decomposition `O_Φ` as the set of fiber
equivalence classes `[x]` whose points satisfy `IsOverlapPoint`. -/
def overlapDecomposition {X Y ι : Type*} (f : X → Y) (G : ι → Set X) : Set (Set X) :=
  {S ∈ fiberPartition f | ∃ x, S = fiberClass f x ∧ IsOverlapPoint f G x}

theorem overlapDecomposition_def {X Y ι : Type*} (f : X → Y) (G : ι → Set X) :
    overlapDecomposition f G =
      {S ∈ fiberPartition f | ∃ x, S = fiberClass f x ∧ IsOverlapPoint f G x} := by rfl

@[simp] theorem mem_overlapDecomposition_iff {X Y ι : Type*} {f : X → Y} {G : ι → Set X}
    {S : Set X} :
    S ∈ overlapDecomposition f G ↔ ∃ x, S = fiberClass f x ∧ IsOverlapPoint f G x := by
  rw [overlapDecomposition_def]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨x, hS, hox⟩ ↦ ⟨⟨x, hS.symm⟩, x, hS, hox⟩⟩

/-- Induced equivalence relation on `X` identifying points that share a fiber belonging to the
overlap decomposition `O_Φ` (`main.tex:221, 533`). -/
def overlapSetoid {X Y ι : Type*} (f : X → Y) (G : ι → Set X) : Setoid X where
  r x y := x = y ∨ (f x = f y ∧ IsOverlapPoint f G x)
  iseqv := by
    refine ⟨fun x ↦ Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hxy, hx⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨hxy.symm, ?_⟩
        obtain ⟨I, hc, hm⟩ := hx
        exact ⟨I, hc, fun i hi ↦ hxy ▸ hm i hi⟩
    · rintro x y z (rfl | ⟨hxy, hx⟩) (rfl | ⟨hyz, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hyz, hy⟩
      · exact Or.inr ⟨hxy, hx⟩
      · exact Or.inr ⟨hxy.trans hyz, hx⟩

@[simp] theorem overlapSetoid_iff {X Y ι : Type*} (f : X → Y) (G : ι → Set X) {x y : X} :
    (overlapSetoid f G).r x y ↔ x = y ∨ (f x = f y ∧ IsOverlapPoint f G x) := by rfl

/-- Coarse equivalence relation `x ~_C y` (`main.tex:593-595`): for every finite subset
`I' : Finset ι`, `f x ∈ ⋂_{i ∈ I'} f '' G i ↔ f y ∈ ⋂_{i ∈ I'} f '' G i`. -/
def coarseFiberSetoid {X Y ι : Type*} (f : X → Y) (G : ι → Set X) : Setoid X where
  r x y := ∀ I' : Finset ι, (∀ i ∈ I', f x ∈ f '' G i) ↔ (∀ i ∈ I', f y ∈ f '' G i)
  iseqv :=
    ⟨fun _ _ ↦ Iff.rfl, fun h I' ↦ (h I').symm, fun hxy hyz I' ↦ (hxy I').trans (hyz I')⟩

theorem coarseFiberSetoid_iff {X Y ι : Type*} (f : X → Y) (G : ι → Set X) {x y : X} :
    (coarseFiberSetoid f G).r x y ↔
      ∀ I' : Finset ι, (∀ i ∈ I', f x ∈ f '' G i) ↔ (∀ i ∈ I', f y ∈ f '' G i) := by
  rfl

theorem coarseFiberSetoid_iff_forall_mem {X Y ι : Type*} (f : X → Y) (G : ι → Set X) {x y : X} :
    (coarseFiberSetoid f G).r x y ↔ ∀ i : ι, f x ∈ f '' G i ↔ f y ∈ f '' G i := by
  constructor
  · intro h i
    exact ⟨fun hx ↦ (h {i}).mp (fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ hx) i
        (Finset.mem_singleton_self i),
      fun hy ↦ (h {i}).mpr (fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ hy) i
        (Finset.mem_singleton_self i)⟩
  · intro h I'
    exact ⟨fun hx i hi ↦ (h i).mp (hx i hi), fun hy i hi ↦ (h i).mpr (hy i hi)⟩

/-- Coarse equivalence class `[x]_C = {y | (coarseFiberSetoid f G).r x y}` (`main.tex:593-597`).
-/
def coarseFiberClass {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (x : X) : Set X :=
  {y | (coarseFiberSetoid f G).r x y}

theorem coarseFiberClass_def {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (x : X) :
    coarseFiberClass f G x = {y | (coarseFiberSetoid f G).r x y} := by rfl

@[simp] theorem mem_coarseFiberClass_iff {X Y ι : Type*} {f : X → Y} {G : ι → Set X} {x y : X} :
    y ∈ coarseFiberClass f G x ↔ (coarseFiberSetoid f G).r x y := by rfl

/-- Coarse overlap decomposition `\hat{O}_Φ` (Equation (7), `\label{coarse overlap decomp}`,
`main.tex:597`): set of `~_C`-equivalence classes whose representatives satisfy `IsOverlapPoint`.
-/
def coarseOverlapDecomposition {X Y ι : Type*} (f : X → Y) (G : ι → Set X) : Set (Set X) :=
  {S | ∃ x, S = {y | (coarseFiberSetoid f G).r x y} ∧ IsOverlapPoint f G x}

theorem coarseOverlapDecomposition_def {X Y ι : Type*} (f : X → Y) (G : ι → Set X) :
    coarseOverlapDecomposition f G =
      {S | ∃ x, S = {y | (coarseFiberSetoid f G).r x y} ∧ IsOverlapPoint f G x} := by rfl

@[simp] theorem mem_coarseOverlapDecomposition_iff {X Y ι : Type*} {f : X → Y} {G : ι → Set X}
    {S : Set X} :
    S ∈ coarseOverlapDecomposition f G ↔
      ∃ x, S = {y | (coarseFiberSetoid f G).r x y} ∧ IsOverlapPoint f G x := by
  rfl

/-- Equivalence relation on `X` induced by the coarse overlap decomposition `\hat{O}_Φ`
(`main.tex:593-598`): identifies distinct points iff they are `~_C`-equivalent and satisfy
`IsOverlapPoint`. -/
def coarseOverlapRel {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (x y : X) : Prop :=
  x = y ∨ ((coarseFiberSetoid f G).r x y ∧ IsOverlapPoint f G x)

theorem coarseOverlapRel_def {X Y ι : Type*} (f : X → Y) (G : ι → Set X) (x y : X) :
    coarseOverlapRel f G x y =
      (x = y ∨ ((coarseFiberSetoid f G).r x y ∧ IsOverlapPoint f G x)) := by rfl

/-- Setoid induced by the coarse overlap equivalence relation `coarseOverlapRel`. -/
def coarseOverlapSetoid {X Y ι : Type*} (f : X → Y) (G : ι → Set X) : Setoid X where
  r := coarseOverlapRel f G
  iseqv := by
    refine ⟨fun x ↦ Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hC, hov⟩)
      · exact Or.inl rfl
      · obtain ⟨I, hcard, hmem⟩ := hov
        exact Or.inr
          ⟨(coarseFiberSetoid f G).symm hC, I, hcard, ((coarseFiberSetoid_iff f G).mp hC I).mp hmem⟩
    · rintro x y z (rfl | ⟨hCxy, hx⟩) (rfl | ⟨hCyz, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hCyz, hy⟩
      · exact Or.inr ⟨hCxy, hx⟩
      · exact Or.inr ⟨(coarseFiberSetoid f G).trans hCxy hCyz, hx⟩

@[simp] theorem coarseOverlapSetoid_iff {X Y ι : Type*} (f : X → Y) (G : ι → Set X) {x y : X} :
    (coarseOverlapSetoid f G).r x y ↔ coarseOverlapRel f G x y := by rfl

theorem overlapSetoid_le_coarseOverlapSetoid {X Y ι : Type*} (f : X → Y) (G : ι → Set X) :
    overlapSetoid f G ≤ coarseOverlapSetoid f G := by
  rintro x y (rfl | ⟨hxy, hov⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨(coarseFiberSetoid_iff f G).mpr fun _ ↦ by rw [hxy], hov⟩

/-- Over a finite index type `ι`, `coarseOverlapRel` is equivalent to identifying points that
belong to the exact same maximal overlap intersection `⋂_{i ∈ I} f '' G i` (`1 < |I|`). -/
theorem coarseOverlapRel_iff_maximal {X Y ι : Type*} [Finite ι]
    (f : X → Y) (G : ι → Set X) (x y : X) :
    coarseOverlapRel f G x y ↔
      x = y ∨ ∃ I : Finset ι, 1 < I.card ∧
        (∀ i ∈ I, f x ∈ f '' G i) ∧ (∀ K : Finset ι, I ⊂ K → ¬ ∀ i ∈ K, f x ∈ f '' G i) ∧
        (∀ i ∈ I, f y ∈ f '' G i) ∧ (∀ K : Finset ι, I ⊂ K → ¬ ∀ i ∈ K, f y ∈ f '' G i) := by
  classical
  constructor
  · rintro (rfl | ⟨hC, hov⟩)
    · exact Or.inl rfl
    · obtain ⟨I, hcard, hx1, hx2⟩ := (isOverlapPoint_iff_maximal f G x).mp hov
      exact Or.inr ⟨I, hcard, hx1, hx2, ((coarseFiberSetoid_iff f G).mp hC I).mp hx1,
        fun K hK hKy ↦ hx2 K hK (((coarseFiberSetoid_iff f G).mp hC K).mpr hKy)⟩
  · rintro (rfl | ⟨I, hcard, hx1, hx2, hy1, hy2⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨(coarseFiberSetoid_iff_forall_mem f G).mpr fun i ↦ ?_, ⟨I, hcard, hx1⟩⟩
      by_cases hi : i ∈ I
      · exact ⟨fun _ ↦ hy1 i hi, fun _ ↦ hx1 i hi⟩
      · constructor
        · intro hxi
          exfalso
          refine hx2 (insert i I) (Finset.ssubset_insert hi) fun j hj ↦ ?_
          rcases Finset.mem_insert.mp hj with rfl | hjI
          · exact hxi
          · exact hx1 j hjI
        · intro hyi
          exfalso
          refine hy2 (insert i I) (Finset.ssubset_insert hi) fun j hj ↦ ?_
          rcases Finset.mem_insert.mp hj with rfl | hjI
          · exact hyi
          · exact hy1 j hjI

/-- Rank decomposition `R_Φ` (`main.tex:474`): fiber classes `[x]` of `M` whose points lie in a
region `G_J` on which the affine rank is strictly below `d`. -/
def rankDecomposition {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) (d : ℕ) : Set (Set M) :=
  let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
    fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
  {S ∈ fiberPartition f |
    ∃ (x : M) (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool),
      S = fiberClass f x ∧
      x.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J ∧
      Matrix.rank (networkAffineMap width θ l hl J).contLinear.toLinearMap.toMatrix' < d}

theorem rankDecomposition_def {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) (d : ℕ) :
    rankDecomposition width θ l hl M d =
      let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
        fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
      {S ∈ fiberPartition f |
        ∃ (x : M) (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool),
          S = fiberClass f x ∧
          x.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J ∧
          Matrix.rank (networkAffineMap width θ l hl J).contLinear.toLinearMap.toMatrix' < d} := by
  rfl

@[simp] theorem mem_rankDecomposition_iff {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (M : Set (Fin (width 0) → ℝ)) (d : ℕ) {S : Set M} :
    S ∈ rankDecomposition width θ l hl M d ↔
      let f : M → Fin (width ⟨l, by omega⟩) → ℝ :=
        fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
      ∃ (x : M) (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool),
        S = fiberClass f x ∧
        x.1 ∈ globalCodewordSet (reluSpec width) θ l hl M J ∧
        Matrix.rank (networkAffineMap width θ l hl J).contLinear.toLinearMap.toMatrix' < d := by
  rw [rankDecomposition_def]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨x, J, hS, hx, hr⟩ ↦ ⟨⟨x, hS.symm⟩, x, J, hS, hx, hr⟩⟩

/-- Pairwise intersection `A ∩_pair B = {S₁ ∩ S₂ | S₁ ∈ A, S₂ ∈ B}` (`main.tex:489`). -/
def pairwiseInter {α : Type*} (A B : Set (Set α)) : Set (Set α) :=
  {S | ∃ S₁ ∈ A, ∃ S₂ ∈ B, S = S₁ ∩ S₂}

theorem pairwiseInter_def {α : Type*} (A B : Set (Set α)) :
    pairwiseInter A B = {S | ∃ S₁ ∈ A, ∃ S₂ ∈ B, S = S₁ ∩ S₂} := by rfl

@[simp] theorem mem_pairwiseInter_iff {α : Type*} {A B : Set (Set α)} {S : Set α} :
    S ∈ pairwiseInter A B ↔ ∃ S₁ ∈ A, ∃ S₂ ∈ B, S = S₁ ∩ S₂ := by rfl

/-! ### 6. Quotient Pseudometric (Section A.4 / A.5.1) -/

/-- Quotient extended pseudometric (`main.tex:438-442`) on equivalence classes `X / s`,
reusing `Metric.QuotPseudoEMetric.quotEdist` from
`PaperLib.Topology.EMetricSpace.ExtendedPseudometricCat`. -/
abbrev quotientPseudometricEdist {X : Type*} [PseudoMetricSpace X] (s : Setoid X) :
    Metric.QuotPseudoEMetric s → Metric.QuotPseudoEMetric s → ℝ≥0∞ :=
  Metric.QuotPseudoEMetric.quotEdist s

/-! ### 7. Vietoris–Rips Complex (Section A.3) -/

/-- Vietoris–Rips complex `V_ε(S)` (`main.tex:364`) on a finite metric point cloud `S : Finset V`,
reusing `PreAbstractSimplicialComplex.vietorisRipsSubcomplex`. -/
abbrev vietorisRipsComplex {V : Type*} [PseudoMetricSpace V]
    (S : Finset V) (ε : ℝ) : PreAbstractSimplicialComplex V :=
  PreAbstractSimplicialComplex.vietorisRipsSubcomplex S ε

theorem mem_vietorisRipsComplex_iff {V : Type*} [PseudoMetricSpace V]
    {S : Finset V} {ε : ℝ} {σ : Finset V} :
    σ ∈ vietorisRipsComplex S ε ↔
      σ.Nonempty ∧ σ ⊆ S ∧ 0 ≤ ε ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ε :=
  PreAbstractSimplicialComplex.mem_vietorisRipsSubcomplex_iff

/-- Filtration monotonicity `V_ε(S) ⊆ V_{2ε}(S)` (`main.tex:366`) for `0 ≤ ε`. -/
theorem vietorisRipsComplex_mono_two {V : Type*} [PseudoMetricSpace V]
    (S : Finset V) {ε : ℝ} (hε : 0 ≤ ε) :
    vietorisRipsComplex S ε ≤ vietorisRipsComplex S (2 * ε) :=
  PreAbstractSimplicialComplex.vietorisRipsSubcomplex_mono S (by linarith)

end Papers.arxiv_2502_01360
