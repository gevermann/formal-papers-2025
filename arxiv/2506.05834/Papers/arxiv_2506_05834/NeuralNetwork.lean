module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Preto, Marcelo Finger, "Regional,
   Lattice and Logical Representations of Neural Networks", arXiv:2506.05834,
   https://arxiv.org/abs/2506.05834, DOI: https://doi.org/10.4204/EPTCS.421.4. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2506_05834.LukasiewiczModSat
public import Papers.arxiv_2506_05834.RegionalFormat
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feedforward ReLU–TId Neural Networks and Regional Translation (`nn2pwl`)

This module formalizes feedforward ReLU–TId neural networks, their recursive translation into the
pre-closed regional format, exact regional correctness, rational McNaughton representability, and
representation modulo satisfiability in Łukasiewicz infinitely-valued logic from Preto and Finger,
*Regional, Lattice and Logical Representations of Neural Networks* (`arXiv:2506.05834v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_05834.reluMLPSpec`, `Papers.arxiv_2506_05834.ReluTIdNetwork`,
  `Papers.arxiv_2506_05834.reluTIdNetworkEquivNodeAffines`,
  `Papers.arxiv_2506_05834.ReluTIdNetwork.evalUpTo_castSucc_eq_mlp_evalPrefix`,
  `Papers.arxiv_2506_05834.ReluTIdNetwork.eval_eq_tid_mlp_realize`: feedforward ReLU–TId neural
  networks of hidden depth `L` (total depth `Λ = L + 1`) built on `TauCeti.Neuromanifold.MLPSpec`,
  bijection with node affine maps, continuity, `[0, 1]` range bounds, rationality predicates, and
  canonical evaluation bridges to `MLPSpec.evalPrefix` and `MLPSpec.realize`.
- `Papers.arxiv_2506_05834.exampleNetworkE`,
  `Papers.arxiv_2506_05834.exampleNetworkE_isRationalNetwork`,
  `Papers.arxiv_2506_05834.exampleNetworkE_evalLayer_zero`,
  `Papers.arxiv_2506_05834.exampleNetworkE_eval`: concrete 2-2-1 ReLU–TId benchmark network and
  pointwise layer evaluations at `(1 / 8, 1 / 2)`.
- `Papers.arxiv_2506_05834.SignRel`, `Papers.arxiv_2506_05834.OutputSign`,
  `Papers.arxiv_2506_05834.nn2pwlRec`, `Papers.arxiv_2506_05834.nn2pwlRecWithInit`,
  `Papers.arxiv_2506_05834.nn2pwl`, `Papers.arxiv_2506_05834.HiddenConfig`,
  `Papers.arxiv_2506_05834.configPair`, `Papers.arxiv_2506_05834.nn2pwl_eq_image_configPair`,
  `Papers.arxiv_2506_05834.card_configSpace`: recursive regional translation routines, pass-by-
  reference union characterization, explicit symbol-configuration indexing, and configuration
  cardinality formulas.
- `Papers.arxiv_2506_05834.nn2pwl_iUnion_eq_unitCube`,
  `Papers.arxiv_2506_05834.nn2pwl_pairwise_disjoint_cubeInterior`,
  `Papers.arxiv_2506_05834.nn2pwl_eval_eq_piece`,
  `Papers.arxiv_2506_05834.nn2pwl_isPreClosedRegionalSetFor`,
  `Papers.arxiv_2506_05834.nn2pwl_correct`,
  `Papers.arxiv_2506_05834.isRationalMcNaughtonNetwork_of_isRationalNetwork`: unconditional unit-
  cube covering, interior disjointness, and piece evaluation for all real ReLU–TId networks, plus
  rational regional and rational McNaughton correctness for rational-weight networks.
- `Papers.arxiv_2506_05834.irrationalReluTIdNetwork`,
  `Papers.arxiv_2506_05834.not_isRationalMcNaughtonNetwork_irrationalReluTIdNetwork`: positive-
  depth ReLU–TId network with weight `√2 / 2` witnessing the necessity of `IsRationalNetwork` for
  rational McNaughton representability.
- `Papers.arxiv_2506_05834.exists_representsModSat_of_isRationalMcNaughton`,
  `Papers.arxiv_2506_05834.exists_representsModSat_reluTIdNetwork`: finite-axiom
  `\text{\L}_\infty\text{-MODSAT}` representations for rational McNaughton functions and for every
  output node of a rational ReLU–TId neural network.

## Source correspondence

All anchors refer to `latlognn.tex` (`arXiv:2506.05834v1`):
- Section 2 (`\label{sec:preliminaries}`, lines 89–109, 170): `reluMLPSpec`, `ReluTIdNetwork`,
  `layerAct`, `ReluTIdNetwork.evalLayer`, `ReluTIdNetwork.evalUpTo`, `ReluTIdNetwork.eval`,
  `ReluTIdNetwork.IsRationalNetwork`, and `ReluTIdNetwork.IsRationalMcNaughtonNetwork`.
- Section 2, Example 1 and Figure 1 (`\label{ex:example}`, lines 111–163):
  `exampleNetworkE`, `exampleInputE`, `exampleNetworkE_evalLayer_zero`, and `exampleNetworkE_eval`.
- Section 2 (line 317): `exists_representsModSat_of_isRationalMcNaughton` and
  `exists_representsModSat_reluTIdNetwork`.
- Section 3, Algorithms 1 and 2 (`\label{alg:nn2pwl}`, lines 336–464,
  512): `SignRel`, `OutputSign`, `chiPiece`, `scaleByChi`, `signConstraint`, `outputConstraints`,
  `outputPiece`, `nn2pwlRec`, `nn2pwlRecWithInit`, `nn2pwl`, `HiddenConfig`, `configPair`,
  `nn2pwl_eq_image_configPair`, `card_configSpace`, and `card_nn2pwl_le`.
- Section 3, Lemma 1 (`\label{thm:nn2pwl-omega}`, lines 466–475),
  Lemma 2 (`\label{thm:nn2pwl-eval}`, lines 477–498),
  Theorem 3 (`\label{thm:nn2pwl-correct}`, lines 500–505), and Corollary 4 (lines 507–509):
  `nn2pwl_iUnion_eq_unitCube`, `nn2pwl_pairwise_disjoint_cubeInterior`, `nn2pwl_eval_eq_piece`,
  `nn2pwl_isPreClosedRegionalSetFor`, `nn2pwl_correct`, and
  `isRationalMcNaughtonNetwork_of_isRationalNetwork`.

## Formalization Notes

In `arXiv:2506.05834v1`, Section 2 (lines 89–109) defines ReLU–TId neural networks with arbitrary
real-coefficient affine node maps $f_j^i : \mathbb{R}^{|L_{i-1}|} \to \mathbb{R}$, whereas Section 2
(lines 165–179) requires rational coefficients $\gamma_{ij} \in \mathbb{Q}$ for rational McNaughton
functions and regional formats. Consequently, Lemma 1, Lemma 2, and real pre-closed regional
correctness
(`nn2pwl_isPreClosedRegionalSetFor`) hold unconditionally for all real ReLU–TId neural networks,
while the rational regional and rational McNaughton conclusions in Theorem 3
(`\label{thm:nn2pwl-correct}`, lines 500–505) and Corollary 4 (lines 507–509) require rational node
weights and biases (`ReluTIdNetwork.IsRationalNetwork`). Without rationality of node parameters, the
depth-2 ReLU–TId network `irrationalReluTIdNetwork` with hidden map $x_0 \mapsto (\sqrt{2}/2)x_0$
and output map $y_0 \mapsto y_0$ evaluates at $1 \in [0, 1]$ to $\sqrt{2}/2 \notin \mathbb{Q}$ and
is therefore not a rational McNaughton neural network
(`not_isRationalMcNaughtonNetwork_irrationalReluTIdNetwork`). In addition, the caption of
Algorithm 1 (`\label{alg:nn2pwl}`, line 425) writes "closed regional format", whereas the section
text (line 338) and Theorem 3 (line 501) accurately state that `\textsc{nn2pwl}` outputs encodings
in the pre-closed regional format.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2506_05834

/-! ### Part 1: Feedforward ReLU–TId Neural Networks on `TauCeti.Neuromanifold.MLPSpec` -/

/-- Underlying `TauCeti.Neuromanifold.MLPSpec` of depth `L + 1` over `ℝ` with layer widths `width`
and `relu` on all `L` hidden layers. -/
@[reducible] def reluMLPSpec {L : ℕ} (width : Fin (L + 2) → ℕ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) where
  width := width
  activation _ := relu
/-- Definitional unfolding of `reluMLPSpec`. -/
theorem reluMLPSpec_def {L : ℕ} (width : Fin (L + 2) → ℕ) :
    reluMLPSpec width = { width := width, activation := fun _ ↦ relu } := rfl
/-- Layer widths of `reluMLPSpec width` equal `width`. -/
theorem reluMLPSpec_width {L : ℕ} (width : Fin (L + 2) → ℕ) :
    (reluMLPSpec width).width = width := rfl
/-- Hidden-layer activations of `reluMLPSpec width` equal `relu`. -/
theorem reluMLPSpec_activation {L : ℕ} (width : Fin (L + 2) → ℕ) (j : Fin L) :
    (reluMLPSpec width).activation j = relu := rfl

/-- Feedforward ReLU–TId neural network with `L` hidden layers (total depth `Λ = L + 1 ≥ 1`) and
layer widths `width : Fin (L + 2) → ℕ`, parameterized by `(reluMLPSpec width).Parameters`. -/
@[ext]
structure ReluTIdNetwork (L : ℕ) (width : Fin (L + 2) → ℕ) where
  /-- Layerwise weight matrices and bias vectors of the network. -/
  params : (reluMLPSpec width).Parameters

/-- Scalar activation applied at layer `i + 1` (`i : Fin (L + 1)`): `relu` on hidden layers
(`i.val < L`) and truncated identity `tid` on the output layer (`i.val = L`). -/
def layerAct (L : ℕ) (i : Fin (L + 1)) : ℝ → ℝ := if i.val < L then relu else tid
/-- Definitional unfolding of `layerAct`. -/
theorem layerAct_def (L : ℕ) (i : Fin (L + 1)) :
    layerAct L i = if i.val < L then relu else tid := rfl
/-- On hidden layers (`i.val < L`), `layerAct L i` equals `relu`. -/
@[simp, grind =] theorem layerAct_of_lt {L : ℕ} {i : Fin (L + 1)} (h : i.val < L) :
    layerAct L i = relu := by simp [layerAct, h]
/-- At `i.castSucc` (`i : Fin L`), `layerAct L i.castSucc` equals `relu`. -/
@[grind =] theorem layerAct_castSucc {L : ℕ} (i : Fin L) :
    layerAct L i.castSucc = relu := by simp [layerAct, Fin.val_castSucc]
/-- At the output layer `Fin.last L`, `layerAct L (Fin.last L)` equals `tid`. -/
@[simp, grind =] theorem layerAct_last (L : ℕ) : layerAct L (Fin.last L) = tid := by
  simp [layerAct]
/-- Continuity of `layerAct L i` for every layer index `i : Fin (L + 1)`. -/
@[fun_prop] theorem continuous_layerAct (L : ℕ) (i : Fin (L + 1)) : Continuous (layerAct L i) := by
  unfold layerAct; split_ifs
  · exact continuous_relu
  · exact continuous_tid

namespace ReluTIdNetwork
variable {L : ℕ} {width : Fin (L + 2) → ℕ}

/-- Zero-parameter default inhabitant of `ReluTIdNetwork L width`. -/
instance instInhabited : Inhabited (ReluTIdNetwork L width) := ⟨⟨fun _ ↦ (0, 0)⟩⟩
/-- Number of input nodes `|L_0| = width 0`. -/
def inputWidth (_ : ReluTIdNetwork L width) : ℕ := width 0
/-- Definitional unfolding of `ReluTIdNetwork.inputWidth`. -/
@[simp, grind =] theorem inputWidth_def (N : ReluTIdNetwork L width) : N.inputWidth = width 0 := rfl
/-- Number of output nodes `|L_Λ| = width (Fin.last (L + 1))`. -/
def outputWidth (_ : ReluTIdNetwork L width) : ℕ := width (Fin.last (L + 1))
/-- Definitional unfolding of `ReluTIdNetwork.outputWidth`. -/
@[simp, grind =] theorem outputWidth_def (N : ReluTIdNetwork L width) :
    N.outputWidth = width (Fin.last (L + 1)) := rfl

/-- Affine map $f_j^{i+1} : (\mathrm{Fin}(\mathrm{width}\,i) \to \mathbb{R}) \to^{\mathrm{a}}
\mathbb{R}$ associated to node `j` of layer `i + 1` in `N`. -/
noncomputable def nodeAffine (N : ReluTIdNetwork L width) (i : Fin (L + 1))
    (j : Fin (width i.succ)) : (Fin (width i.castSucc) → ℝ) →ᵃ[ℝ] ℝ :=
  affinePieceOfCoeffs ((N.params i).2 j) (fun r ↦ (N.params i).1 j r)
/-- Definitional unfolding of `ReluTIdNetwork.nodeAffine`. -/
theorem nodeAffine_def (N : ReluTIdNetwork L width) (i : Fin (L + 1)) (j : Fin (width i.succ)) :
    N.nodeAffine i j = affinePieceOfCoeffs ((N.params i).2 j) (fun r ↦ (N.params i).1 j r) := rfl
/-- Pointwise evaluation of `N.nodeAffine i j` as matrix-vector multiplication plus bias. -/
@[simp, grind =] theorem nodeAffine_apply (N : ReluTIdNetwork L width) (i : Fin (L + 1))
    (j : Fin (width i.succ)) (v : Fin (width i.castSucc) → ℝ) :
    N.nodeAffine i j v = ((N.params i).1 *ᵥ v) j + (N.params i).2 j := by
  rw [nodeAffine_def, affinePieceOfCoeffs_apply, add_comm]; rfl
/-- Evaluating `N.nodeAffine i j` at `0` recovers the bias `(N.params i).2 j`. -/
@[grind =] theorem nodeAffine_zero (N : ReluTIdNetwork L width) (i : Fin (L + 1))
    (j : Fin (width i.succ)) : N.nodeAffine i j 0 = (N.params i).2 j := by
  simp [nodeAffine_def]
/-- Evaluating `(N.nodeAffine i j).linear` at `Pi.single r 1` recovers `(N.params i).1 j r`. -/
@[simp, grind =] theorem nodeAffine_linear_single (N : ReluTIdNetwork L width) (i : Fin (L + 1))
    (j : Fin (width i.succ)) (r : Fin (width i.castSucc)) :
    (N.nodeAffine i j).linear (Pi.single r 1) = (N.params i).1 j r := by
  rw [nodeAffine_def, affinePieceOfCoeffs_linear_apply]; simp [Pi.single_apply]

/-- Construct a `ReluTIdNetwork L width` from an arbitrary family of node affine maps. -/
noncomputable def ofNodeAffines
    (F : (i : Fin (L + 1)) → Fin (width i.succ) → ((Fin (width i.castSucc) → ℝ) →ᵃ[ℝ] ℝ)) :
    ReluTIdNetwork L width where
  params i := (Matrix.of fun j r ↦ (F i j).linear (Pi.single r 1), fun j ↦ F i j 0)
/-- Node affine map of `ofNodeAffines F` recovers `F i j`. -/
@[simp, grind =] theorem nodeAffine_ofNodeAffines
    (F : (i : Fin (L + 1)) → Fin (width i.succ) → ((Fin (width i.castSucc) → ℝ) →ᵃ[ℝ] ℝ))
    (i : Fin (L + 1)) (j : Fin (width i.succ)) :
    (ofNodeAffines F).nodeAffine i j = F i j := by
  ext v; rw [nodeAffine_def, affinePieceOfCoeffs_apply]
  exact (affinePiece_eq_sum_single (F i j) v).symm
/-- Reconstructing a network from its own `nodeAffine` family yields the original network. -/
@[simp, grind =] theorem ofNodeAffines_nodeAffine (N : ReluTIdNetwork L width) :
    ofNodeAffines N.nodeAffine = N := by
  ext i : 2; refine Prod.ext ?_ ?_
  · ext j r; exact N.nodeAffine_linear_single i j r
  · ext j; exact N.nodeAffine_zero i j

/-- Single-layer map $L_{i+1} : \mathbb{R}^{|L_i|} \to \mathbb{R}^{|L_{i+1}|}$ applying `layerAct`
coordinatewise to `N.nodeAffine i j`. -/
noncomputable def evalLayer (N : ReluTIdNetwork L width) (i : Fin (L + 1))
    (v : Fin (width i.castSucc) → ℝ) : Fin (width i.succ) → ℝ :=
  fun j ↦ layerAct L i (N.nodeAffine i j v)
/-- Definitional unfolding of `ReluTIdNetwork.evalLayer`. -/
theorem evalLayer_def (N : ReluTIdNetwork L width) (i : Fin (L + 1))
    (v : Fin (width i.castSucc) → ℝ) :
    N.evalLayer i v = fun j ↦ layerAct L i (N.nodeAffine i j v) := rfl
/-- Coordinatewise evaluation of `N.evalLayer i v`. -/
@[simp, grind =] theorem evalLayer_apply (N : ReluTIdNetwork L width) (i : Fin (L + 1))
    (v : Fin (width i.castSucc) → ℝ) (j : Fin (width i.succ)) :
    N.evalLayer i v j = layerAct L i (N.nodeAffine i j v) := rfl
/-- Continuity of each layer map `N.evalLayer i`. -/
@[fun_prop] theorem continuous_evalLayer (N : ReluTIdNetwork L width) (i : Fin (L + 1)) :
    Continuous (N.evalLayer i) :=
  continuous_pi fun j ↦ (continuous_layerAct L i).comp (continuous_affinePiece (N.nodeAffine i j))

/-- Prefix evaluation of `N` on input `x` across all layers `0, …, L + 1`. -/
noncomputable def evalUpTo (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ) :
    (i : Fin (L + 2)) → Fin (width i) → ℝ :=
  Fin.induction x (fun i h ↦ N.evalLayer i h)
/-- Definitional unfolding of `ReluTIdNetwork.evalUpTo`. -/
theorem evalUpTo_def (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ) :
    N.evalUpTo x = Fin.induction x (fun i h ↦ N.evalLayer i h) := rfl
/-- Layer-`0` evaluation of `N.evalUpTo` is the input vector `x`. -/
@[simp, grind =] theorem evalUpTo_zero (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ) :
    N.evalUpTo x 0 = x := Fin.induction_zero ..
/-- Layer-`i.succ` evaluation of `N.evalUpTo` applies `N.evalLayer i`. -/
@[simp, grind =] theorem evalUpTo_succ (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ)
    (i : Fin (L + 1)) :
    N.evalUpTo x i.succ = N.evalLayer i (N.evalUpTo x i.castSucc) := Fin.induction_succ ..

/-- Full input-to-output map $N(\mathbf{x}) = L_\Lambda \circ \dots \circ L_1(\mathbf{x})$. -/
noncomputable def eval (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ) :
    Fin (width (Fin.last (L + 1))) → ℝ :=
  N.evalUpTo x (Fin.last (L + 1))
/-- Definitional unfolding of `ReluTIdNetwork.eval`. -/
theorem eval_def (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ) :
    N.eval x = N.evalUpTo x (Fin.last (L + 1)) := rfl
/-- Expressing `N.eval x k` as `tid` applied to the output-layer node affine map on the last hidden
representation. -/
theorem eval_apply (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ)
    (k : Fin (width (Fin.last (L + 1)))) :
    N.eval x k = tid (N.nodeAffine (Fin.last L) k (N.evalUpTo x (Fin.last L).castSucc)) := by
  change N.evalUpTo x (Fin.last L).succ k = _
  rw [evalUpTo_succ, evalLayer_apply, layerAct_last]

/-- Canonical bridge to `TauCeti.Neuromanifold.MLPSpec.evalPrefix`: on all input and hidden layers
`i.castSucc` (`i : Fin (L + 1)`), `N.evalUpTo` agrees identically with `MLPSpec.evalPrefix`. -/
theorem evalUpTo_castSucc_eq_mlp_evalPrefix (N : ReluTIdNetwork L width)
    (x : Fin (width 0) → ℝ) (i : Fin (L + 1)) :
    N.evalUpTo x i.castSucc = (reluMLPSpec width).evalPrefix N.params x i.castSucc := by
  induction i using Fin.induction with
  | zero => simp
  | succ m ih =>
    change N.evalUpTo x m.castSucc.succ =
      (reluMLPSpec width).evalPrefix N.params x m.castSucc.succ
    rw [evalUpTo_succ, TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, ih]
    ext j; simp [evalLayer_apply]

/-- Canonical bridge to `TauCeti.Neuromanifold.MLPSpec.realize`: the output of `N` equals
coordinatewise truncated identity `tid` applied to the affine-output MLP realization. -/
theorem eval_eq_tid_mlp_realize (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ) :
    N.eval x = fun k ↦ tid ((reluMLPSpec width).realize N.params x k) := by
  ext k
  rw [eval_apply, evalUpTo_castSucc_eq_mlp_evalPrefix, nodeAffine_apply,
    TauCeti.Neuromanifold.MLPSpec.realize_succ, Pi.add_apply]

/-- Continuity of `x ↦ N.evalUpTo x i` at every layer `i : Fin (L + 2)`. -/
@[fun_prop] theorem continuous_evalUpTo (N : ReluTIdNetwork L width) (i : Fin (L + 2)) :
    Continuous (fun x ↦ N.evalUpTo x i) := by
  induction i using Fin.induction with
  | zero => exact continuous_id
  | succ m ih => exact (N.continuous_evalLayer m).comp ih

/-- Continuity of the full ReLU–TId network realization `N.eval`. -/
@[fun_prop] theorem continuous_eval (N : ReluTIdNetwork L width) : Continuous N.eval :=
  N.continuous_evalUpTo (Fin.last (L + 1))

/-- Every output coordinate `N.eval x k` lies in `[0, 1]` for all `x : Fin (width 0) → ℝ`. -/
theorem eval_mem_Icc (N : ReluTIdNetwork L width) (x : Fin (width 0) → ℝ)
    (k : Fin (width (Fin.last (L + 1)))) :
    0 ≤ N.eval x k ∧ N.eval x k ≤ 1 := by
  rw [N.eval_eq_tid_mlp_realize x]; exact tid_mem_Icc _

/-- Predicate asserting that every node affine map of `N` has rational weights and rational bias. -/
def IsRationalNetwork (N : ReluTIdNetwork L width) : Prop :=
  ∀ (i : Fin (L + 1)) (j : Fin (width i.succ)), IsRationalAffine (N.nodeAffine i j)
/-- Definitional unfolding of `ReluTIdNetwork.IsRationalNetwork`. -/
theorem isRationalNetwork_def (N : ReluTIdNetwork L width) :
    N.IsRationalNetwork =
      ∀ (i : Fin (L + 1)) (j : Fin (width i.succ)), IsRationalAffine (N.nodeAffine i j) := rfl
/-- Characterization of `N.IsRationalNetwork` directly in terms of rational matrix entries
`(N.params i).1 j r` and rational bias entries `(N.params i).2 j`. -/
@[simp] theorem isRationalNetwork_iff (N : ReluTIdNetwork L width) :
    N.IsRationalNetwork ↔
      ∀ (i : Fin (L + 1)) (j : Fin (width i.succ)),
        (N.params i).2 j ∈ Set.range ((↑) : ℚ → ℝ) ∧
          ∀ r : Fin (width i.castSucc), (N.params i).1 j r ∈ Set.range ((↑) : ℚ → ℝ) := by
  simp [IsRationalNetwork]

/-- Predicate asserting that `N` is a $\nu$-rational McNaughton neural network: every output node
computes a rational McNaughton function of the input nodes on `[0, 1]^{width 0}`. -/
def IsRationalMcNaughtonNetwork (N : ReluTIdNetwork L width) : Prop :=
  ∀ k : Fin (width (Fin.last (L + 1))), IsRationalMcNaughton (width 0) (fun x ↦ N.eval x k)
/-- Definitional unfolding of `ReluTIdNetwork.IsRationalMcNaughtonNetwork`. -/
theorem isRationalMcNaughtonNetwork_def (N : ReluTIdNetwork L width) :
    N.IsRationalMcNaughtonNetwork =
      ∀ k : Fin (width (Fin.last (L + 1))),
        IsRationalMcNaughton (width 0) (fun x ↦ N.eval x k) := rfl

end ReluTIdNetwork

/-- Canonical bijection between `ReluTIdNetwork L width` and families of node affine maps
`(i : Fin (L + 1)) → Fin (width i.succ) → ((Fin (width i.castSucc) → ℝ) →ᵃ[ℝ] ℝ)`. -/
noncomputable def reluTIdNetworkEquivNodeAffines {L : ℕ} {width : Fin (L + 2) → ℕ} :
    ReluTIdNetwork L width ≃
      ((i : Fin (L + 1)) → Fin (width i.succ) → ((Fin (width i.castSucc) → ℝ) →ᵃ[ℝ] ℝ)) where
  toFun N := N.nodeAffine
  invFun := ReluTIdNetwork.ofNodeAffines
  left_inv := ReluTIdNetwork.ofNodeAffines_nodeAffine
  right_inv F := by funext i j; exact ReluTIdNetwork.nodeAffine_ofNodeAffines F i j
/-- Forward direction of `reluTIdNetworkEquivNodeAffines`. -/
@[simp, grind =] theorem reluTIdNetworkEquivNodeAffines_apply {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) :
    reluTIdNetworkEquivNodeAffines N = N.nodeAffine := rfl
/-- Inverse direction of `reluTIdNetworkEquivNodeAffines`. -/
@[simp, grind =] theorem reluTIdNetworkEquivNodeAffines_symm_apply {L : ℕ}
    {width : Fin (L + 2) → ℕ}
    (F : (i : Fin (L + 1)) → Fin (width i.succ) → ((Fin (width i.castSucc) → ℝ) →ᵃ[ℝ] ℝ)) :
    reluTIdNetworkEquivNodeAffines.symm F = ReluTIdNetwork.ofNodeAffines F := rfl

/-! ### Part 2: Concrete 2-2-1 ReLU–TId Benchmark Network `E` -/

/-- Scoped `NeZero` base instance on `Matrix.vecEmpty` for literal indexing of vector widths. -/
scoped instance instNeZeroVecEmpty (i : Fin 0) : NeZero (@Matrix.vecEmpty ℕ i) := Fin.elim0 i
/-- Scoped `NeZero` step instance on `Matrix.vecCons` for positive-width vector specifications. -/
scoped instance instNeZeroVecCons {n a : ℕ} {v : Fin n → ℕ} [NeZero a]
    [∀ j : Fin n, NeZero (v j)] (i : Fin (n + 1)) :
    NeZero (Matrix.vecCons a v i) :=
  ⟨by cases i using Fin.cases with | zero => exact NeZero.ne a | succ j => exact NeZero.ne (v j)⟩

/-- Concrete 2-2-1 ReLU–TId neural network `E` with hidden node maps
$f_1^1(x_0, x_1) = \frac{4}{3}x_0 - x_1$, $f_2^1(x_0, x_1) = x_0 - x_1 + \frac{1}{2}$, and output
node map $f_1^2(y_0, y_1) = y_0 + y_1 + \frac{1}{2}$. -/
noncomputable def exampleNetworkE : ReluTIdNetwork 1 ![2, 2, 1] where
  params :=
    Fin.cases
      (Matrix.of ![![(4 / 3 : ℝ), -1], ![1, -1]], ![(0 : ℝ), 1 / 2])
      (Fin.cases (Matrix.of ![![(1 : ℝ), 1]], ![(1 / 2 : ℝ)]) (fun i ↦ Fin.elim0 i))

/-- Benchmark input tuple $\mathbf{e} = \langle 1/8, 1/2 \rangle \in [0, 1]^2$ for
`exampleNetworkE`. -/
noncomputable def exampleInputE : Fin 2 → ℝ := ![1 / 8, 1 / 2]
/-- Definitional unfolding of `exampleInputE`. -/
theorem exampleInputE_def : exampleInputE = ![(1 / 8 : ℝ), 1 / 2] := rfl

/-- Evaluation of the first hidden node affine map $f_1^1$ of `exampleNetworkE`. -/
@[grind =] theorem exampleNetworkE_nodeAffine_zero_zero (x : Fin 2 → ℝ) :
    exampleNetworkE.nodeAffine 0 0 x = (4 / 3 : ℝ) * x 0 - x 1 :=
  (exampleNetworkE.nodeAffine_apply 0 0 x).trans <| by
    change (Matrix.of ![![(4 / 3 : ℝ), -1], ![1, -1]] *ᵥ x) 0 +
      (![(0 : ℝ), 1 / 2] : Fin 2 → ℝ) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Evaluation of the second hidden node affine map $f_2^1$ of `exampleNetworkE`. -/
@[grind =] theorem exampleNetworkE_nodeAffine_zero_one (x : Fin 2 → ℝ) :
    exampleNetworkE.nodeAffine 0 1 x = x 0 - x 1 + 1 / 2 :=
  (exampleNetworkE.nodeAffine_apply 0 1 x).trans <| by
    change (Matrix.of ![![(4 / 3 : ℝ), -1], ![1, -1]] *ᵥ x) 1 +
      (![(0 : ℝ), 1 / 2] : Fin 2 → ℝ) 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Evaluation of the output node affine map $f_1^2$ of `exampleNetworkE`. -/
@[grind =] theorem exampleNetworkE_nodeAffine_one_zero (y : Fin 2 → ℝ) :
    exampleNetworkE.nodeAffine 1 0 y = y 0 + y 1 + 1 / 2 :=
  (exampleNetworkE.nodeAffine_apply 1 0 y).trans <| by
    change (Matrix.of ![![(1 : ℝ), 1]] *ᵥ y) 0 + (![(1 / 2 : ℝ)] : Fin 1 → ℝ) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `exampleNetworkE` has rational weights and rational biases in every node. -/
theorem exampleNetworkE_isRationalNetwork : exampleNetworkE.IsRationalNetwork := by
  intro i j
  fin_cases i
  · fin_cases j
    · refine ⟨0, ![4 / 3, -1], fun (x : Fin 2 → ℝ) ↦
        (exampleNetworkE_nodeAffine_zero_zero x).trans ?_⟩
      change _ = ((0 : ℚ) : ℝ) + ∑ r : Fin 2, ((![4 / 3, -1] r : ℚ) : ℝ) * x r
      simp [Fin.sum_univ_two]; ring
    · refine ⟨1 / 2, ![1, -1], fun (x : Fin 2 → ℝ) ↦
        (exampleNetworkE_nodeAffine_zero_one x).trans ?_⟩
      change _ = ((1 / 2 : ℚ) : ℝ) + ∑ r : Fin 2, ((![1, -1] r : ℚ) : ℝ) * x r
      simp [Fin.sum_univ_two]; ring
  · fin_cases j
    refine ⟨1 / 2, ![1, 1], fun (y : Fin 2 → ℝ) ↦
      (exampleNetworkE_nodeAffine_one_zero y).trans ?_⟩
    change _ = ((1 / 2 : ℚ) : ℝ) + ∑ r : Fin 2, ((![1, 1] r : ℚ) : ℝ) * y r
    simp [Fin.sum_univ_two]; ring

/-- Hidden-layer evaluation $L_1(\mathbf{e}) = \langle 0, 1/8 \rangle$ of `exampleNetworkE` at
`exampleInputE = (1 / 8, 1 / 2)`. -/
theorem exampleNetworkE_evalLayer_zero :
    exampleNetworkE.evalLayer 0 exampleInputE = ![0, 1 / 8] := by
  ext j; fin_cases j
  · refine (exampleNetworkE.evalLayer_apply 0 exampleInputE 0).trans ?_
    have hact : layerAct 1 (0 : Fin 2) = relu := layerAct_castSucc (0 : Fin 1)
    rw [hact, exampleNetworkE_nodeAffine_zero_zero exampleInputE, exampleInputE_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact relu_of_le (by norm_num)
  · refine (exampleNetworkE.evalLayer_apply 0 exampleInputE 1).trans ?_
    have hact : layerAct 1 (0 : Fin 2) = relu := layerAct_castSucc (0 : Fin 1)
    rw [hact, exampleNetworkE_nodeAffine_zero_one exampleInputE, exampleInputE_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [relu_of_nonneg (by norm_num)]
    change (1 / 8 : ℝ) - 1 / 2 + 1 / 2 = ![0, 1 / 8] 1
    simp

/-- Full evaluation $E(\mathbf{e})_0 = 5 / 8$ of `exampleNetworkE` at
`exampleInputE = (1 / 8, 1 / 2)`. -/
theorem exampleNetworkE_eval : exampleNetworkE.eval exampleInputE 0 = 5 / 8 := by
  refine (exampleNetworkE.eval_apply exampleInputE 0).trans ?_
  have h1 : exampleNetworkE.evalUpTo exampleInputE (Fin.last 1).castSucc = ![0, 1 / 8] :=
    (exampleNetworkE.evalUpTo_succ exampleInputE 0).trans
      ((congrArg (exampleNetworkE.evalLayer 0)
        (exampleNetworkE.evalUpTo_zero exampleInputE)).trans exampleNetworkE_evalLayer_zero)
  have hout : exampleNetworkE.nodeAffine (Fin.last 1) 0
      (exampleNetworkE.evalUpTo exampleInputE (Fin.last 1).castSucc) = 5 / 8 := by
    rw [h1]
    exact (exampleNetworkE_nodeAffine_one_zero ![0, 1 / 8]).trans (by simp; norm_num)
  rw [hout, tid_of_mem_Icc ⟨by norm_num, by norm_num⟩]

/-! ### Part 3: Regional Translation Routines (`nn2pwl`, `nn2pwlRec`) and Symbol Configurations -/

/-- Binary sign symbol (`≤` or `≥`) associated to a hidden ReLU neuron relative to hyperplane
`g x = 0`. -/
inductive SignRel : Type
  | /-- Nonpositive half-space symbol `≤` (`g x ≤ 0`). -/
    le
  | /-- Nonnegative half-space symbol `≥` (`0 ≤ g x`). -/
    ge
  deriving DecidableEq

/-- `SignRel` is a two-element `Fintype`. -/
instance instFintypeSignRel : Fintype SignRel where
  elems := {.le, .ge}
  complete s := by cases s <;> simp
/-- Exact cardinality `Fintype.card SignRel = 2`. -/
@[simp] theorem card_signRel : Fintype.card SignRel = 2 := rfl

/-- Ternary position symbol (`≤`, `≶`, or `≥`) associated to an output TId neuron relative to
hyperplanes `h x = 0` and `h x = 1`. -/
inductive OutputSign : Type
  | /-- Lower saturation half-space symbol `≤` (`h x ≤ 0`). -/
    le
  | /-- Active unit strip symbol `≶` (`0 ≤ h x ≤ 1`). -/
    between
  | /-- Upper saturation half-space symbol `≥` (`1 ≤ h x`). -/
    ge
  deriving DecidableEq

/-- `OutputSign` is a three-element `Fintype`. -/
instance instFintypeOutputSign : Fintype OutputSign where
  elems := {.le, .between, .ge}
  complete s := by cases s <;> simp
/-- Exact cardinality `Fintype.card OutputSign = 3`. -/
@[simp] theorem card_outputSign : Fintype.card OutputSign = 3 := rfl

/-- Selector map $\chi_n : \{\le, \ge\} \to \{\kappa_0^n, \kappa_1^n\}$ sending `le` to
`constAffine0 n` and `ge` to `constAffine1 n`. -/
def chiPiece (n : ℕ) : SignRel → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)
  | .le => constAffine0 n
  | .ge => constAffine1 n
/-- `chiPiece n .le` is `constAffine0 n`. -/
@[simp, grind =] theorem chiPiece_le (n : ℕ) : chiPiece n .le = constAffine0 n := rfl
/-- `chiPiece n .ge` is `constAffine1 n`. -/
@[simp, grind =] theorem chiPiece_ge (n : ℕ) : chiPiece n .ge = constAffine1 n := rfl

/-- Affine piece $\chi_n(s) \cdot g$ returning `constAffine0 n` for `s = .le` and `g` for
`s = .ge`. -/
def scaleByChi {n : ℕ} (s : SignRel) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  match s with
  | .le => constAffine0 n
  | .ge => g
/-- `scaleByChi .le g` equals `constAffine0 n`. -/
@[simp, grind =] theorem scaleByChi_le {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    scaleByChi .le g = constAffine0 n := rfl
/-- `scaleByChi .ge g` equals `g`. -/
@[simp, grind =] theorem scaleByChi_ge {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    scaleByChi .ge g = g := rfl
/-- Pointwise identity `scaleByChi s g x = chiPiece n s x * g x`. -/
@[simp, grind =] theorem scaleByChi_apply {n : ℕ} (s : SignRel)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    scaleByChi s g x = chiPiece n s x * g x := by cases s <;> simp
/-- `scaleByChi s` preserves rationality of affine pieces. -/
theorem IsRationalAffine.scaleByChi {n : ℕ} (s : SignRel) {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hg : IsRationalAffine g) :
    IsRationalAffine (Papers.arxiv_2506_05834.scaleByChi s g) := by
  cases s
  · exact IsRationalAffine.constAffine0 n
  · exact hg

/-- Half-space constraint affine map associated to `s : SignRel` and `g`: `-g` for `le` (encoding
`g x ≤ 0` via `0 ≤ -g x`) and `g` for `ge` (encoding `0 ≤ g x`). -/
def signConstraint {n : ℕ} (s : SignRel) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  match s with
  | .le => -g
  | .ge => g
/-- `signConstraint .le g` equals `-g`. -/
@[simp, grind =] theorem signConstraint_le {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    signConstraint .le g = -g := rfl
/-- `signConstraint .ge g` equals `g`. -/
@[simp, grind =] theorem signConstraint_ge {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    signConstraint .ge g = g := rfl
/-- Whenever `0 ≤ signConstraint s g x`, `relu (g x)` equals `scaleByChi s g x`. -/
theorem relu_eq_scaleByChi_of_nonneg_signConstraint {n : ℕ} {s : SignRel}
    {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ} {x : Fin n → ℝ} (h : 0 ≤ signConstraint s g x) :
    relu (g x) = scaleByChi s g x := by
  cases s
  · simp only [signConstraint_le, FunLike.coe_neg, Pi.neg_apply] at h
    rw [relu_of_le (by linarith), scaleByChi_le, constAffine0_apply]
  · simp only [signConstraint_ge] at h
    rw [relu_of_nonneg h, scaleByChi_ge]
/-- `signConstraint s` preserves rationality of affine pieces. -/
theorem IsRationalAffine.signConstraint {n : ℕ} (s : SignRel) {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hg : IsRationalAffine g) :
    IsRationalAffine (Papers.arxiv_2506_05834.signConstraint s g) := by
  cases s
  · exact hg.neg
  · exact hg

/-- Finite set of hidden-layer half-space constraints added at layer `i` for sign tuple `bowtie`. -/
noncomputable def hiddenStepConstraints {L n : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (i : Fin (L + 1)) (bowtie : Fin (width i.succ) → SignRel)
    (f : Fin (width i.castSucc) → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
  let _ : DecidableEq ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := Classical.typeDecidableEq _
  Finset.univ.image fun j : Fin (width i.succ) ↦
    signConstraint (bowtie j) (compAffineTuple (N.nodeAffine i j) f)
/-- Membership characterization for `hiddenStepConstraints`. -/
@[simp] theorem mem_hiddenStepConstraints_iff {L n : ℕ} {width : Fin (L + 2) → ℕ}
    {N : ReluTIdNetwork L width} {i : Fin (L + 1)} {bowtie : Fin (width i.succ) → SignRel}
    {f : Fin (width i.castSucc) → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)} {c : (Fin n → ℝ) →ᵃ[ℝ] ℝ} :
    c ∈ hiddenStepConstraints N i bowtie f ↔
      ∃ j : Fin (width i.succ),
        signConstraint (bowtie j) (compAffineTuple (N.nodeAffine i j) f) = c := by
  simp [hiddenStepConstraints]

/-- Finite set of output-layer half-space inequalities `0 ≤ c x` associated to `s : OutputSign` and
affine map `h`: `{-h}` (`h x ≤ 0`), `{h, 1 - h}` (`0 ≤ h x ≤ 1`), or `{h - 1}` (`1 ≤ h x`). -/
noncomputable def outputConstraints {n : ℕ} (s : OutputSign)
    (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
  let _ : DecidableEq ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := Classical.typeDecidableEq _
  match s with
  | .le => {-h}
  | .between => {h, constAffine1 n - h}
  | .ge => {h - constAffine1 n}

/-- Output linear piece associated to `s : OutputSign` and `h`: `constAffine0 n` for `le`, `h` for
`between`, and `constAffine1 n` for `ge`. -/
def outputPiece {n : ℕ} (s : OutputSign) (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  match s with
  | .le => constAffine0 n
  | .between => h
  | .ge => constAffine1 n
/-- `outputPiece .le h` equals `constAffine0 n`. -/
@[simp, grind =] theorem outputPiece_le {n : ℕ} (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    outputPiece .le h = constAffine0 n := rfl
/-- `outputPiece .between h` equals `h`. -/
@[simp, grind =] theorem outputPiece_between {n : ℕ} (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    outputPiece .between h = h := rfl
/-- `outputPiece .ge h` equals `constAffine1 n`. -/
@[simp, grind =] theorem outputPiece_ge {n : ℕ} (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    outputPiece .ge h = constAffine1 n := rfl

/-- Satisfaction of `outputConstraints .le h` at `x` is equivalent to `h x ≤ 0`. -/
@[simp] theorem forall_mem_outputConstraints_le {n : ℕ} (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin n → ℝ) :
    (∀ g ∈ outputConstraints .le h, 0 ≤ g x) ↔ h x ≤ 0 := by
  simp only [outputConstraints, Finset.mem_singleton, forall_eq, FunLike.coe_neg, Pi.neg_apply]
  exact ⟨fun h0 ↦ by linarith, fun h0 ↦ by linarith⟩

/-- Satisfaction of `outputConstraints .between h` at `x` is equivalent to `0 ≤ h x ∧ h x ≤ 1`. -/
@[simp] theorem forall_mem_outputConstraints_between {n : ℕ} (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin n → ℝ) :
    (∀ g ∈ outputConstraints .between h, 0 ≤ g x) ↔ 0 ≤ h x ∧ h x ≤ 1 := by
  simp only [outputConstraints, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hall ↦ ⟨hall h (Or.inl rfl), ?_⟩, fun ⟨h0, h1⟩ g hg ↦ ?_⟩
  · have hsub := hall (constAffine1 n - h) (Or.inr rfl)
    simp only [FunLike.coe_sub, Pi.sub_apply, constAffine1_apply] at hsub; linarith
  · rcases hg with rfl | rfl
    · exact h0
    · simp only [FunLike.coe_sub, Pi.sub_apply, constAffine1_apply]; linarith

/-- Satisfaction of `outputConstraints .ge h` at `x` is equivalent to `1 ≤ h x`. -/
@[simp] theorem forall_mem_outputConstraints_ge {n : ℕ} (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin n → ℝ) :
    (∀ g ∈ outputConstraints .ge h, 0 ≤ g x) ↔ 1 ≤ h x := by
  simp only [outputConstraints, Finset.mem_singleton, forall_eq, FunLike.coe_sub, Pi.sub_apply,
    constAffine1_apply]
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- Whenever `x` satisfies all inequalities in `outputConstraints s h`, `tid (h x)` equals
`outputPiece s h x`. -/
theorem tid_eq_outputPiece_of_outputConstraints {n : ℕ} {s : OutputSign}
    {h : (Fin n → ℝ) →ᵃ[ℝ] ℝ} {x : Fin n → ℝ}
    (hsat : ∀ g ∈ outputConstraints s h, 0 ≤ g x) :
    tid (h x) = outputPiece s h x := by
  cases s
  · rw [forall_mem_outputConstraints_le] at hsat
    rw [tid_of_nonpos hsat, outputPiece_le, constAffine0_apply]
  · rw [forall_mem_outputConstraints_between] at hsat
    rw [tid_of_mem_Icc hsat, outputPiece_between]
  · rw [forall_mem_outputConstraints_ge] at hsat
    rw [tid_of_one_le hsat, outputPiece_ge, constAffine1_apply]

/-- For every `h` and `x`, at least one `s : OutputSign` satisfies `outputConstraints s h` at `x`.
-/
theorem exists_outputSign_outputConstraints {n : ℕ} (h : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    ∃ s : OutputSign, ∀ g ∈ outputConstraints s h, 0 ≤ g x := by
  rcases le_total (h x) 0 with hle0 | hge0
  · exact ⟨.le, (forall_mem_outputConstraints_le h x).mpr hle0⟩
  · rcases le_total (h x) 1 with hle1 | hge1
    · exact ⟨.between, (forall_mem_outputConstraints_between h x).mpr ⟨hge0, hle1⟩⟩
    · exact ⟨.ge, (forall_mem_outputConstraints_ge h x).mpr hge1⟩

/-- Every constraint in `outputConstraints s h` is rational whenever `h` is rational. -/
theorem IsRationalAffine.of_mem_outputConstraints {n : ℕ} {s : OutputSign}
    {h g : (Fin n → ℝ) →ᵃ[ℝ] ℝ} (hh : IsRationalAffine h) (hg : g ∈ outputConstraints s h) :
    IsRationalAffine g := by
  cases s
  · simp only [outputConstraints, Finset.mem_singleton] at hg; exact hg ▸ hh.neg
  · simp only [outputConstraints, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hh
    · exact (IsRationalAffine.constAffine1 n).sub hh
  · simp only [outputConstraints, Finset.mem_singleton] at hg
    exact hg ▸ hh.sub (IsRationalAffine.constAffine1 n)

/-- `outputPiece s` preserves rationality of affine pieces. -/
theorem IsRationalAffine.outputPiece {n : ℕ} (s : OutputSign) {h : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hh : IsRationalAffine h) :
    IsRationalAffine (Papers.arxiv_2506_05834.outputPiece s h) := by
  cases s
  · exact IsRationalAffine.constAffine0 n
  · exact hh
  · exact IsRationalAffine.constAffine1 n

/-- Recursive regional translation routine `\textsc{nn2pwl-r}` generating the regional set at layer
`i : Fin (L + 1)` from current polyhedron `Ω` and intermediate affine tuple `f`. -/
noncomputable def nn2pwlRec {L : ℕ} {width : Fin (L + 2) → ℕ} (N : ReluTIdNetwork L width)
    (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ)) :
    Fin (width (Fin.last (L + 1))) → RegionalSet (width 0) :=
  let _ : DecidableEq ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) := Classical.typeDecidableEq _
  let _ : DecidableEq (CubePolyhedron (width 0)) := Classical.typeDecidableEq _
  if h : i.val < L then
    fun k ↦
      (Finset.univ : Finset (Fin (width i.succ) → SignRel)).biUnion fun bowtie ↦
        nn2pwlRec N ⟨i.val + 1, by omega⟩
          (Ω.extend (hiddenStepConstraints N i bowtie f))
          (fun j ↦ scaleByChi (bowtie j) (compAffineTuple (N.nodeAffine i j) f)) k
  else
    fun k ↦
      let hk := compAffineTuple (N.nodeAffine i (k.cast (by congr 2; ext; simp; omega))) f
      (Finset.univ : Finset OutputSign).image fun s ↦
        (outputPiece s hk, Ω.extend (outputConstraints s hk))
termination_by L - i.val
decreasing_by omega

/-- Recursive step membership characterization for `nn2pwlRec` when `i.val < L`. -/
theorem mem_nn2pwlRec_of_lt {L : ℕ} {width : Fin (L + 2) → ℕ} (N : ReluTIdNetwork L width)
    {i : Fin (L + 1)} (h : i.val < L) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
    (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} :
    pr ∈ nn2pwlRec N i Ω f k ↔
      ∃ bowtie : Fin (width i.succ) → SignRel,
        pr ∈ nn2pwlRec N ⟨i.val + 1, by omega⟩ (Ω.extend (hiddenStepConstraints N i bowtie f))
          (fun j ↦ scaleByChi (bowtie j) (compAffineTuple (N.nodeAffine i j) f)) k := by
  rw [nn2pwlRec]; simp [h]
/-- Base-case membership characterization for `nn2pwlRec` when `¬ i.val < L`. -/
theorem mem_nn2pwlRec_of_not_lt {L : ℕ} {width : Fin (L + 2) → ℕ} (N : ReluTIdNetwork L width)
    {i : Fin (L + 1)} (h : ¬ i.val < L) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
    (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} :
    pr ∈ nn2pwlRec N i Ω f k ↔
      let hk := compAffineTuple (N.nodeAffine i (k.cast (by congr 2; ext; simp; omega))) f
      ∃ s : OutputSign, (outputPiece s hk, Ω.extend (outputConstraints s hk)) = pr := by
  rw [nn2pwlRec]; simp [h]

/-- Pass-by-reference accumulator formulation of `\textsc{nn2pwl-r}` threading and updating an
initial regional tuple `Ξ` across all recursive calls. -/
noncomputable def nn2pwlRecWithInit {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (Ξ : Fin (width (Fin.last (L + 1))) → RegionalSet (width 0))
    (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ)) :
    Fin (width (Fin.last (L + 1))) → RegionalSet (width 0) :=
  let _ : DecidableEq ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) := Classical.typeDecidableEq _
  let _ : DecidableEq (CubePolyhedron (width 0)) := Classical.typeDecidableEq _
  if h : i.val < L then
    ((Finset.univ : Finset (Fin (width i.succ) → SignRel)).toList).foldl
      (fun acc bowtie ↦
        nn2pwlRecWithInit N acc ⟨i.val + 1, by omega⟩
          (Ω.extend (hiddenStepConstraints N i bowtie f))
          (fun j ↦ scaleByChi (bowtie j) (compAffineTuple (N.nodeAffine i j) f))) Ξ
  else
    fun k ↦
      let hk := compAffineTuple (N.nodeAffine i (k.cast (by congr 2; ext; simp; omega))) f
      Ξ k ∪ (Finset.univ : Finset OutputSign).image fun s ↦
        (outputPiece s hk, Ω.extend (outputConstraints s hk))
termination_by L - i.val
decreasing_by omega

private lemma mem_foldl_union_iff {α β γ : Type*} (step : (β → Finset γ) → α → (β → Finset γ))
    (pureStep : α → β → Finset γ)
    (hstep : ∀ acc a b x, x ∈ step acc a b ↔ x ∈ acc b ∨ x ∈ pureStep a b)
    (l : List α) (init : β → Finset γ) (b : β) (x : γ) :
    x ∈ (l.foldl step init) b ↔ x ∈ init b ∨ ∃ a ∈ l, x ∈ pureStep a b := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.mem_cons]; rw [ih (step init a), hstep init a b]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun ha ↦ Or.inr ⟨a, Or.inl rfl, ha⟩)
      (fun ⟨a', ha', hx⟩ ↦ Or.inr ⟨a', Or.inr ha', hx⟩),
      fun h ↦ h.elim (fun h0 ↦ Or.inl (Or.inl h0)) fun ⟨a', ha', hx⟩ ↦
        ha'.elim (fun hEq ↦ Or.inl (Or.inr (hEq ▸ hx))) fun htl ↦ Or.inr ⟨a', htl, hx⟩⟩

/-- Pass-by-reference accumulation in `nn2pwlRecWithInit` equals componentwise union of `Ξ` with
`nn2pwlRec`. -/
@[simp] theorem nn2pwlRecWithInit_eq_union {L : ℕ} {width : Fin (L + 2) → ℕ}
    [DecidableEq (((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0))]
    (N : ReluTIdNetwork L width) (Ξ : Fin (width (Fin.last (L + 1))) → RegionalSet (width 0))
    (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
    (k : Fin (width (Fin.last (L + 1)))) :
    nn2pwlRecWithInit N Ξ i Ω f k = Ξ k ∪ nn2pwlRec N i Ω f k := by
  suffices ∀ (d : ℕ) (j : Fin (L + 1))
      (Ξ' : Fin (width (Fin.last (L + 1))) → RegionalSet (width 0))
      (Ω' : CubePolyhedron (width 0))
      (f' : Fin (width j.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
      (m : Fin (width (Fin.last (L + 1))))
      (pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)), L - j.val = d →
      (pr ∈ nn2pwlRecWithInit N Ξ' j Ω' f' m ↔ pr ∈ Ξ' m ∨ pr ∈ nn2pwlRec N j Ω' f' m) by
    ext pr; rw [Finset.mem_union]; exact this (L - i.val) i Ξ Ω f k pr rfl
  intro d; induction d with
  | zero =>
    intro j Ξ' Ω' f' m pr hd; have hj : ¬ j.val < L := by omega
    rw [nn2pwlRecWithInit, nn2pwlRec]; simp only [hj, ↓reduceDIte, Finset.mem_union]
  | succ d ih =>
    intro j Ξ' Ω' f' m pr hd; have hj : j.val < L := by omega
    rw [nn2pwlRecWithInit, nn2pwlRec]
    simp only [hj, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and]
    let stepAcc (acc : Fin (width (Fin.last (L + 1))) → RegionalSet (width 0))
        (bowtie : Fin (width j.succ) → SignRel) :=
      nn2pwlRecWithInit N acc ⟨j.val + 1, by omega⟩
        (Ω'.extend (hiddenStepConstraints N j bowtie f'))
        (fun r ↦ scaleByChi (bowtie r) (compAffineTuple (N.nodeAffine j r) f'))
    let stepPure (bowtie : Fin (width j.succ) → SignRel) :=
      nn2pwlRec N ⟨j.val + 1, by omega⟩ (Ω'.extend (hiddenStepConstraints N j bowtie f'))
        (fun r ↦ scaleByChi (bowtie r) (compAffineTuple (N.nodeAffine j r) f'))
    have hstep : ∀ acc b m' x, x ∈ stepAcc acc b m' ↔ x ∈ acc m' ∨ x ∈ stepPure b m' :=
      fun acc b m' x ↦ ih ⟨j.val + 1, by omega⟩ acc _ _ m' x (by simp; omega)
    simpa [stepAcc, stepPure] using mem_foldl_union_iff stepAcc stepPure hstep
      (Finset.univ : Finset (Fin (width j.succ) → SignRel)).toList Ξ' m pr

/-- Top-level regional translation `\textsc{nn2pwl}` initializing `Ω` to
`CubePolyhedron.unitCube (width 0)` and `f` to coordinate projections `projAffine (width 0)`. -/
noncomputable def nn2pwl {L : ℕ} {width : Fin (L + 2) → ℕ} (N : ReluTIdNetwork L width) :
    Fin (width (Fin.last (L + 1))) → RegionalSet (width 0) :=
  nn2pwlRec N 0 (CubePolyhedron.unitCube (width 0)) (projAffine (width 0))
/-- Definitional unfolding of `nn2pwl`. -/
theorem nn2pwl_def {L : ℕ} {width : Fin (L + 2) → ℕ} (N : ReluTIdNetwork L width) :
    nn2pwl N = nn2pwlRec N 0 (CubePolyhedron.unitCube (width 0)) (projAffine (width 0)) := rfl
/-- `nn2pwl N` coincides with `nn2pwlRecWithInit` started from `fun _ ↦ ∅`. -/
theorem nn2pwl_eq_nn2pwlRecWithInit_empty {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) :
    nn2pwl N = nn2pwlRecWithInit N (fun _ ↦ ∅) 0
      (CubePolyhedron.unitCube (width 0)) (projAffine (width 0)) := by
  classical
  funext k
  exact ((nn2pwlRecWithInit_eq_union N (fun _ ↦ ∅) 0
    (CubePolyhedron.unitCube (width 0)) (projAffine (width 0)) k).trans
    (Finset.empty_union _)).symm

/-- Type of hidden-layer sign configurations assigning `SignRel` (`≤` or `≥`) to every neuron of
every hidden layer $L_1, \dots, L_{\Lambda-1}$. -/
abbrev HiddenConfig (L : ℕ) (width : Fin (L + 2) → ℕ) : Type :=
  (i : Fin L) → Fin (width i.castSucc.succ) → SignRel

/-- Intermediate tuple of affine pieces at layer step `m : Fin (L + 1)` determined by hidden sign
configuration `σ : HiddenConfig L width`. -/
noncomputable def configAffine {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width) :
    (m : Fin (L + 1)) → Fin (width m.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) :=
  Fin.induction (projAffine (width 0)) fun i f_prev j ↦
    scaleByChi (σ i j) (compAffineTuple (N.nodeAffine i.castSucc j) f_prev)
/-- Base case `m = 0` of `configAffine`. -/
@[simp, grind =] theorem configAffine_zero {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width) :
    configAffine N σ 0 = projAffine (width 0) := Fin.induction_zero ..
/-- Step `m = i.succ` of `configAffine`. -/
@[simp, grind =] theorem configAffine_succ {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width) (i : Fin L) :
    configAffine N σ i.succ = fun j ↦
      scaleByChi (σ i j)
        (compAffineTuple (N.nodeAffine i.castSucc j) (configAffine N σ i.castSucc)) :=
  Fin.induction_succ ..

/-- Intermediate cube polyhedron at layer step `m : Fin (L + 1)` determined by hidden sign
configuration `σ : HiddenConfig L width`. -/
noncomputable def configPolyhedron {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width) :
    Fin (L + 1) → CubePolyhedron (width 0) :=
  Fin.induction (CubePolyhedron.unitCube (width 0)) fun i Ω_prev ↦
    Ω_prev.extend (hiddenStepConstraints N i.castSucc (σ i) (configAffine N σ i.castSucc))
/-- Base case `m = 0` of `configPolyhedron`. -/
@[simp, grind =] theorem configPolyhedron_zero {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width) :
    configPolyhedron N σ 0 = CubePolyhedron.unitCube (width 0) := Fin.induction_zero ..
/-- Step `m = i.succ` of `configPolyhedron`. -/
@[simp, grind =] theorem configPolyhedron_succ {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width) (i : Fin L) :
    configPolyhedron N σ i.succ =
      (configPolyhedron N σ i.castSucc).extend
        (hiddenStepConstraints N i.castSucc (σ i) (configAffine N σ i.castSucc)) :=
  Fin.induction_succ ..

/-- Regional `(piece, polyhedron)` pair produced for output node `k` by a complete symbol
configuration `σ : HiddenConfig L width × OutputSign`. -/
noncomputable def configPair {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1))))
    (σ : HiddenConfig L width × OutputSign) :
    ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0) :=
  let h := compAffineTuple (N.nodeAffine (Fin.last L) k) (configAffine N σ.1 (Fin.last L))
  (outputPiece σ.2 h, (configPolyhedron N σ.1 (Fin.last L)).extend (outputConstraints σ.2 h))
/-- Definitional unfolding of `configPair`. -/
theorem configPair_def {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1))))
    (σ : HiddenConfig L width × OutputSign) :
    configPair N k σ =
      let h := compAffineTuple (N.nodeAffine (Fin.last L) k) (configAffine N σ.1 (Fin.last L))
      (outputPiece σ.2 h,
        (configPolyhedron N σ.1 (Fin.last L)).extend (outputConstraints σ.2 h)) := rfl

private lemma configAffine_congr {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) {σ₁ σ₂ : HiddenConfig L width} (m : Fin (L + 1))
    (h : ∀ r : Fin L, r.val < m.val → σ₁ r = σ₂ r) :
    configAffine N σ₁ m = configAffine N σ₂ m := by
  induction m using Fin.induction with
  | zero => rfl
  | succ r ih =>
    have hprev := ih fun s hs ↦ h s (by rw [Fin.val_castSucc] at hs; simp; omega)
    rw [configAffine_succ, configAffine_succ, h r (by simp), hprev]

private lemma configPolyhedron_congr {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) {σ₁ σ₂ : HiddenConfig L width} (m : Fin (L + 1))
    (h : ∀ r : Fin L, r.val < m.val → σ₁ r = σ₂ r) :
    configPolyhedron N σ₁ m = configPolyhedron N σ₂ m := by
  induction m using Fin.induction with
  | zero => rfl
  | succ r ih =>
    have hprev : ∀ s : Fin L, s.val < r.castSucc.val → σ₁ s = σ₂ s :=
      fun s hs ↦ h s (by rw [Fin.val_castSucc] at hs; simp; omega)
    rw [configPolyhedron_succ, configPolyhedron_succ, ih hprev,
      configAffine_congr N r.castSucc hprev, h r (by simp)]

private lemma mem_nn2pwlRec_iff_exists_configPair {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    ∀ (d : ℕ) (i : Fin (L + 1)) (σ₀ : HiddenConfig L width)
      (pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)), L - i.val = d →
      (pr ∈ nn2pwlRec N i (configPolyhedron N σ₀ i) (configAffine N σ₀ i) k ↔
        ∃ τ : HiddenConfig L width × OutputSign,
          (∀ r : Fin L, r.val < i.val → τ.1 r = σ₀ r) ∧ configPair N k τ = pr) := by
  intro d; induction d with
  | zero =>
    intro i σ₀ pr hd; have hi_not : ¬ i.val < L := by omega
    rw [mem_nn2pwlRec_of_not_lt N hi_not]
    have hi : i = Fin.last L := Fin.ext (by simp; omega); subst hi
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨(σ₀, s), fun _ _ ↦ rfl, hs⟩, fun ⟨⟨σ, s⟩, hσ, hs⟩ ↦ ?_⟩
    have hσeq : σ = σ₀ := funext fun r ↦ hσ r (by simp); subst hσeq; exact ⟨s, hs⟩
  | succ d ih =>
    intro i σ₀ pr hd; have hi : i.val < L := by omega
    let r₀ : Fin L := ⟨i.val, hi⟩
    rw [mem_nn2pwlRec_of_lt N hi]
    have hstep (bowtie : Fin (width i.succ) → SignRel) :
        let σ₁ : HiddenConfig L width := Function.update σ₀ r₀ bowtie
        pr ∈ nn2pwlRec N ⟨i.val + 1, by omega⟩
          ((configPolyhedron N σ₀ i).extend
            (hiddenStepConstraints N i bowtie (configAffine N σ₀ i)))
          (fun j ↦ scaleByChi (bowtie j)
            (compAffineTuple (N.nodeAffine i j) (configAffine N σ₀ i))) k ↔
        ∃ τ : HiddenConfig L width × OutputSign,
          (∀ r : Fin L, r.val < i.val + 1 → τ.1 r = σ₁ r) ∧ configPair N k τ = pr := by
      intro σ₁
      have hpre : ∀ r : Fin L, r.val < r₀.castSucc.val → σ₁ r = σ₀ r := fun r hr ↦
        Function.update_of_ne (fun (heq : r = r₀) ↦ by
          rw [heq, Fin.val_castSucc] at hr; exact lt_irrefl _ hr) bowtie σ₀
      have hself : σ₁ r₀ = bowtie := Function.update_self r₀ bowtie σ₀
      have hΩ₁ : configPolyhedron N σ₁ r₀.succ = (configPolyhedron N σ₀ i).extend
          (hiddenStepConstraints N i bowtie (configAffine N σ₀ i)) := by
        rw [configPolyhedron_succ, configPolyhedron_congr N r₀.castSucc hpre,
          configAffine_congr N r₀.castSucc hpre, hself]; rfl
      have hf₁ : configAffine N σ₁ r₀.succ = fun j ↦ scaleByChi (bowtie j)
          (compAffineTuple (N.nodeAffine i j) (configAffine N σ₀ i)) := by
        rw [configAffine_succ, configAffine_congr N r₀.castSucc hpre, hself]; rfl
      have hih := ih r₀.succ σ₁ pr (by change L - (i.val + 1) = d; omega)
      rw [hΩ₁] at hih; convert hih using 2
      · change nn2pwlRec N r₀.succ _ _ k = _; rw [hf₁]; rfl
      · rfl
    refine ⟨fun ⟨bowtie, hpr⟩ ↦ ?_, fun ⟨τ, hτ, hpr⟩ ↦ ?_⟩
    · rcases (hstep bowtie).mp hpr with ⟨τ, hτ, rfl⟩
      refine ⟨τ, fun r hr ↦ ?_, rfl⟩
      have h1 := hτ r (by omega)
      have hne : r ≠ r₀ := fun heq ↦ by rw [heq] at hr; exact lt_irrefl _ hr
      rwa [Function.update_of_ne hne] at h1
    · subst hpr
      refine ⟨τ.1 r₀, (hstep (τ.1 r₀)).mpr ⟨τ, fun r hr ↦ ?_, rfl⟩⟩
      by_cases heq : r = r₀
      · subst heq; exact (Function.update_self r₀ (τ.1 r₀) σ₀).symm
      · rw [Function.update_of_ne heq]
        exact hτ r (by have : r.val ≠ i.val := fun hv ↦ heq (Fin.ext hv); omega)

/-- Membership in `nn2pwl N k` is equivalent to arising as `configPair N k σ` for some `σ`. -/
@[simp] theorem mem_nn2pwl_iff {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} :
    pr ∈ nn2pwl N k ↔ ∃ σ : HiddenConfig L width × OutputSign, configPair N k σ = pr := by
  let σ₀ : HiddenConfig L width := fun _ _ ↦ .le
  rw [nn2pwl_def, ← configPolyhedron_zero N σ₀, ← configAffine_zero N σ₀,
    mem_nn2pwlRec_iff_exists_configPair N k (L - 0) 0 σ₀ pr rfl]
  simp

/-- For each output node `k`, `nn2pwl N k` is the exact image of `configPair N k` over all symbol
configurations `HiddenConfig L width × OutputSign`. -/
theorem nn2pwl_eq_image_configPair {L : ℕ} {width : Fin (L + 2) → ℕ}
    [DecidableEq (((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0))]
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    nn2pwl N k = Finset.univ.image (configPair N k) := by
  ext pr; simp

/-- Exact cardinality $\prod_{i=1}^{\Lambda-1} 2^{|L_i|}$ of `HiddenConfig L width`. -/
theorem card_hiddenConfig (L : ℕ) (width : Fin (L + 2) → ℕ) :
    Fintype.card (HiddenConfig L width) = ∏ i : Fin L, 2 ^ width i.castSucc.succ := by
  simp [HiddenConfig, Fintype.card_pi]
/-- Exact total configuration count
$\left(\prod_{i=1}^{\Lambda-1} 2^{|L_i|}\right) \cdot 3 |L_\Lambda|$ across all hidden sign choices,
output sign choices, and output nodes. -/
theorem card_configSpace (L : ℕ) (width : Fin (L + 2) → ℕ) :
    Fintype.card (HiddenConfig L width × OutputSign × Fin (width (Fin.last (L + 1)))) =
      (∏ i : Fin L, 2 ^ width i.castSucc.succ) * (3 * width (Fin.last (L + 1))) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_hiddenConfig, card_outputSign, Fintype.card_fin]
/-- Exponential-sum form $3 |L_\Lambda| \cdot 2^{\sum_{i=1}^{\Lambda-1} |L_i|}$ of the total
configuration count. -/
theorem card_configSpace_eq_pow_sum (L : ℕ) (width : Fin (L + 2) → ℕ) :
    Fintype.card (HiddenConfig L width × OutputSign × Fin (width (Fin.last (L + 1)))) =
      3 * width (Fin.last (L + 1)) * 2 ^ (∑ i : Fin L, width i.castSucc.succ) := by
  rw [card_configSpace, Finset.prod_pow_eq_pow_sum]; ring
/-- Upper bound `(nn2pwl N k).card ≤ 3 * ∏ i : Fin L, 2 ^ width i.castSucc.succ` on the number of
distinct `(piece, region)` pairs produced for each output node `k`. -/
theorem card_nn2pwl_le {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    (nn2pwl N k).card ≤ 3 * ∏ i : Fin L, 2 ^ width i.castSucc.succ := by
  classical
  rw [nn2pwl_eq_image_configPair N k]
  calc (Finset.univ.image (configPair N k)).card
      ≤ (Finset.univ : Finset (HiddenConfig L width × OutputSign)).card := Finset.card_image_le
    _ = Fintype.card (HiddenConfig L width × OutputSign) := Finset.card_univ
    _ = 3 * ∏ i : Fin L, 2 ^ width i.castSucc.succ := by
          rw [Fintype.card_prod, card_hiddenConfig, card_outputSign, mul_comm]

/-! ### Part 4: Regional Covering, Disjoint Interiors, Piece Evaluation, and Correctness -/

private lemma configPolyhedron_subset_of_le {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width)
    {m₁ m₂ : Fin (L + 1)} (hle : m₁ ≤ m₂) :
    (configPolyhedron N σ m₂ : Set (Fin (width 0) → ℝ)) ⊆ configPolyhedron N σ m₁ := by
  induction m₂ using Fin.induction with
  | zero => rw [Fin.le_zero_iff.mp hle]
  | succ i ih =>
    rcases hle.lt_or_eq with hlt | rfl
    · refine Set.Subset.trans (fun x hx ↦ ?_) (ih (Fin.le_castSucc_iff.mpr hlt))
      change x ∈ configPolyhedron N σ i.succ at hx
      rw [configPolyhedron_succ, CubePolyhedron.mem_extend_iff] at hx
      exact hx.1
    · exact Set.Subset.rfl

/-- Along any hidden configuration `σ`, at every point `x ∈ configPolyhedron N σ m`, the
intermediate affine tuple `configAffine N σ m` evaluates to `N.evalUpTo x m.castSucc`. -/
theorem configAffine_eq_evalUpTo {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (σ : HiddenConfig L width) (m : Fin (L + 1))
    {x : Fin (width 0) → ℝ} (hx : x ∈ configPolyhedron N σ m) :
    (fun j ↦ configAffine N σ m j x) = N.evalUpTo x m.castSucc := by
  induction m using Fin.induction with
  | zero => ext j; rw [configAffine_zero]; rfl
  | succ i ih =>
    rw [configPolyhedron_succ, CubePolyhedron.mem_extend_iff] at hx
    rcases hx with ⟨hx_prev, hx_cons⟩
    have hprev := ih hx_prev
    change (fun j ↦ configAffine N σ i.succ j x) = N.evalUpTo x i.castSucc.succ
    rw [ReluTIdNetwork.evalUpTo_succ]
    ext j
    rw [configAffine_succ, ReluTIdNetwork.evalLayer_apply, layerAct_castSucc]
    have hsign := hx_cons _ (mem_hiddenStepConstraints_iff.mpr ⟨j, rfl⟩)
    rw [← relu_eq_scaleByChi_of_nonneg_signConstraint hsign, compAffineTuple_apply, hprev]

/-- Union of all polyhedral regions in `nn2pwl N k` equals the full unit cube
`McNaughton.unitCube (width 0)` for every `ReluTIdNetwork`. -/
theorem nn2pwl_iUnion_eq_unitCube {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    (⋃ pr ∈ nn2pwl N k, (pr.2 : Set (Fin (width 0) → ℝ))) = McNaughton.unitCube (width 0) := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun pr _ ↦ pr.2.subset_unitCube) fun x hx ↦ ?_
  let σ : HiddenConfig L width := fun i j ↦
    if 0 ≤ N.nodeAffine i.castSucc j (N.evalUpTo x i.castSucc.castSucc) then .ge else .le
  have hx_poly : ∀ m : Fin (L + 1), x ∈ configPolyhedron N σ m := fun m ↦ by
    induction m using Fin.induction with
    | zero => simpa using hx
    | succ i ih =>
      rw [configPolyhedron_succ, CubePolyhedron.mem_extend_iff]; refine ⟨ih, fun c hc ↦ ?_⟩
      rcases mem_hiddenStepConstraints_iff.mp hc with ⟨j, rfl⟩
      have heval : compAffineTuple (N.nodeAffine i.castSucc j) (configAffine N σ i.castSucc) x =
          N.nodeAffine i.castSucc j (N.evalUpTo x i.castSucc.castSucc) := by
        rw [compAffineTuple_apply, configAffine_eq_evalUpTo N σ i.castSucc ih]
      dsimp only [σ]; split_ifs with h0
      · rw [signConstraint_ge, heval]; exact h0
      · rw [signConstraint_le, FunLike.coe_neg, Pi.neg_apply, heval]; linarith
  let h := compAffineTuple (N.nodeAffine (Fin.last L) k) (configAffine N σ (Fin.last L))
  rcases exists_outputSign_outputConstraints h x with ⟨s, hs⟩
  exact Set.mem_iUnion₂.mpr ⟨configPair N k (σ, s), (mem_nn2pwl_iff N k).mpr ⟨(σ, s), rfl⟩,
    CubePolyhedron.mem_extend_iff.mpr ⟨hx_poly (Fin.last L), hs⟩⟩

/-- Distinct `(piece, region)` pairs in `nn2pwl N k` have disjoint ambient topological interiors
`interior` in `Fin (width 0) → ℝ`. -/
theorem nn2pwl_pairwise_disjoint_interior {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    (nn2pwl N k : Set (((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0))).Pairwise
      fun pr₁ pr₂ ↦ Disjoint (interior (pr₁.2 : Set (Fin (width 0) → ℝ)))
        (interior (pr₂.2 : Set (Fin (width 0) → ℝ))) := by
  intro pr₁ hpr₁ pr₂ hpr₂ hne
  rcases (mem_nn2pwl_iff N k).mp (Finset.mem_coe.mp hpr₁) with ⟨⟨σ₁, s₁⟩, rfl⟩
  rcases (mem_nn2pwl_iff N k).mp (Finset.mem_coe.mp hpr₂) with ⟨⟨σ₂, s₂⟩, rfl⟩
  rw [Set.disjoint_iff_inter_eq_empty]; by_contra hIntNe
  let U : Set (Fin (width 0) → ℝ) :=
    interior ((configPair N k (σ₁, s₁)).2 : Set (Fin (width 0) → ℝ)) ∩
      interior ((configPair N k (σ₂, s₂)).2 : Set (Fin (width 0) → ℝ))
  have hUopen : IsOpen U := isOpen_interior.inter isOpen_interior
  have hUne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hIntNe
  have hU_sub₁ : ∀ m : Fin (L + 1), ∀ x ∈ U, x ∈ configPolyhedron N σ₁ m := fun m x hx ↦
    configPolyhedron_subset_of_le N σ₁ (Fin.le_last m)
      (CubePolyhedron.mem_extend_iff.mp (interior_subset hx.1)).1
  have hU_sub₂ : ∀ m : Fin (L + 1), ∀ x ∈ U, x ∈ configPolyhedron N σ₂ m := fun m x hx ↦
    configPolyhedron_subset_of_le N σ₂ (Fin.le_last m)
      (CubePolyhedron.mem_extend_iff.mp (interior_subset hx.2)).1
  have hmid : ∀ m : Fin (L + 1), configAffine N σ₁ m = configAffine N σ₂ m ∧
      configPolyhedron N σ₁ m = configPolyhedron N σ₂ m := fun m ↦ by
    induction m using Fin.induction with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      rcases ih with ⟨hf, hΩ⟩
      let g : Fin (width i.castSucc.succ) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) := fun j ↦
        compAffineTuple (N.nodeAffine i.castSucc j) (configAffine N σ₁ i.castSucc)
      have hkey : ∀ j : Fin (width i.castSucc.succ),
          scaleByChi (σ₁ i j) (g j) = scaleByChi (σ₂ i j) (g j) ∧
            signConstraint (σ₁ i j) (g j) = signConstraint (σ₂ i j) (g j) := fun j ↦ by
        by_cases hσ : σ₁ i j = σ₂ i j
        · rw [hσ]; exact ⟨rfl, rfl⟩
        · have hg0 : g j = constAffine0 (width 0) := by
            refine eq_of_eqOn_nonempty_open hUopen hUne fun x hx ↦ ?_
            have hx₁ := hU_sub₁ i.succ x hx; have hx₂ := hU_sub₂ i.succ x hx
            rw [configPolyhedron_succ, CubePolyhedron.mem_extend_iff] at hx₁ hx₂
            have hm₁ := hx₁.2 _ (mem_hiddenStepConstraints_iff.mpr ⟨j, rfl⟩)
            have hm₂ := hx₂.2 _ (mem_hiddenStepConstraints_iff.mpr ⟨j, rfl⟩)
            rw [← hf] at hm₂
            cases h1 : σ₁ i j <;> cases h2 : σ₂ i j <;>
              first
              | exact absurd (h1.trans h2.symm) hσ
              | (rw [h1] at hm₁; rw [h2] at hm₂;
                 simp only [signConstraint_le, signConstraint_ge, FunLike.coe_neg,
                   Pi.neg_apply, constAffine0_apply] at hm₁ hm₂ ⊢; linarith)
          rw [hg0]; cases σ₁ i j <;> cases σ₂ i j <;> constructor <;> ext x <;> simp
      refine ⟨by rw [configAffine_succ, configAffine_succ, ← hf]; ext j x;
                 exact DFunLike.congr_fun (hkey j).1 x, ?_⟩
      rw [configPolyhedron_succ, configPolyhedron_succ, hΩ]; congr 1; ext c
      simp only [mem_hiddenStepConstraints_iff, ← hf]
      exact exists_congr fun j ↦ by rw [(hkey j).2]
  rcases hmid (Fin.last L) with ⟨hfL, hΩL⟩
  let h := compAffineTuple (N.nodeAffine (Fin.last L) k) (configAffine N σ₁ (Fin.last L))
  let ΩL := configPolyhedron N σ₁ (Fin.last L)
  have hcp₂ : configPair N k (σ₂, s₂) = (outputPiece s₂ h, ΩL.extend (outputConstraints s₂ h)) := by
    simp only [configPair_def, ← hfL, ← hΩL, h, ΩL]
  have hs_ne : s₁ ≠ s₂ := fun hs ↦ by subst hs; exact hne (by rw [hcp₂]; rfl)
  have hxU_out₁ : ∀ x ∈ U, ∀ c ∈ outputConstraints s₁ h, 0 ≤ c x := fun x hx ↦
    (CubePolyhedron.mem_extend_iff.mp (interior_subset hx.1)).2
  have hxU_out₂ : ∀ x ∈ U, ∀ c ∈ outputConstraints s₂ h, 0 ≤ c x := fun x hx ↦ by
    have hx2 := interior_subset hx.2; rw [hcp₂] at hx2
    exact (CubePolyhedron.mem_extend_iff.mp hx2).2
  have hfalse_le_ge (hle : ∀ x ∈ U, h x ≤ 0) (hge : ∀ x ∈ U, 1 ≤ h x) : False := by
    rcases hUne with ⟨x₀, hx₀⟩; linarith [hle x₀ hx₀, hge x₀ hx₀]
  have heq_le_between (hle : ∀ x ∈ U, h x ≤ 0) (hbet : ∀ x ∈ U, 0 ≤ h x ∧ h x ≤ 1) :
      (outputPiece .le h, ΩL.extend (outputConstraints .le h)) =
        (outputPiece .between h, ΩL.extend (outputConstraints .between h)) := by
    have hh0 : h = constAffine0 (width 0) := eq_of_eqOn_nonempty_open hUopen hUne fun x hx ↦ by
      simp only [constAffine0_apply]; linarith [hle x hx, (hbet x hx).1]
    rw [hh0]; exact Prod.ext rfl (SetLike.ext fun x ↦ by simp)
  have heq_between_ge (hbet : ∀ x ∈ U, 0 ≤ h x ∧ h x ≤ 1) (hge : ∀ x ∈ U, 1 ≤ h x) :
      (outputPiece .between h, ΩL.extend (outputConstraints .between h)) =
        (outputPiece .ge h, ΩL.extend (outputConstraints .ge h)) := by
    have hh1 : h = constAffine1 (width 0) := eq_of_eqOn_nonempty_open hUopen hUne fun x hx ↦ by
      simp only [constAffine1_apply]; linarith [(hbet x hx).2, hge x hx]
    rw [hh1]; exact Prod.ext rfl (SetLike.ext fun x ↦ by simp)
  cases s₁ <;> cases s₂
  · exact hs_ne rfl
  · exact hne ((configPair_def N k (σ₁, .le)).trans <| (heq_le_between
      (fun x hx ↦ (forall_mem_outputConstraints_le h x).mp (hxU_out₁ x hx))
      (fun x hx ↦ (forall_mem_outputConstraints_between h x).mp (hxU_out₂ x hx))).trans hcp₂.symm)
  · exact hfalse_le_ge (fun x hx ↦ (forall_mem_outputConstraints_le h x).mp (hxU_out₁ x hx))
      (fun x hx ↦ (forall_mem_outputConstraints_ge h x).mp (hxU_out₂ x hx))
  · exact hne ((configPair_def N k (σ₁, .between)).trans <| (heq_le_between
      (fun x hx ↦ (forall_mem_outputConstraints_le h x).mp (hxU_out₂ x hx))
      (fun x hx ↦ (forall_mem_outputConstraints_between h x).mp (hxU_out₁ x hx))).symm.trans
        hcp₂.symm)
  · exact hs_ne rfl
  · exact hne ((configPair_def N k (σ₁, .between)).trans <| (heq_between_ge
      (fun x hx ↦ (forall_mem_outputConstraints_between h x).mp (hxU_out₁ x hx))
      (fun x hx ↦ (forall_mem_outputConstraints_ge h x).mp (hxU_out₂ x hx))).trans hcp₂.symm)
  · exact hfalse_le_ge (fun x hx ↦ (forall_mem_outputConstraints_le h x).mp (hxU_out₂ x hx))
      (fun x hx ↦ (forall_mem_outputConstraints_ge h x).mp (hxU_out₁ x hx))
  · exact hne ((configPair_def N k (σ₁, .ge)).trans <| (heq_between_ge
      (fun x hx ↦ (forall_mem_outputConstraints_between h x).mp (hxU_out₂ x hx))
      (fun x hx ↦ (forall_mem_outputConstraints_ge h x).mp (hxU_out₁ x hx))).symm.trans hcp₂.symm)
  · exact hs_ne rfl

/-- Distinct `(piece, region)` pairs in `nn2pwl N k` have disjoint unit-cube subspace interiors
`cubeInterior` for every `ReluTIdNetwork`. -/
theorem nn2pwl_pairwise_disjoint_cubeInterior {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    (nn2pwl N k : Set (((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0))).Pairwise
      fun pr₁ pr₂ ↦ Disjoint (cubeInterior (pr₁.2 : Set (Fin (width 0) → ℝ)))
        (cubeInterior (pr₂.2 : Set (Fin (width 0) → ℝ))) := fun pr₁ h₁ pr₂ h₂ hne ↦
  (CubePolyhedron.disjoint_cubeInterior_iff_disjoint_interior pr₁.2 pr₂.2).mpr
    (nn2pwl_pairwise_disjoint_interior N k h₁ h₂ hne)

/-- For every pair `pr = (p, Ω) ∈ nn2pwl N k` and every input `x ∈ Ω`, the `k`-th output of `N` at
`x` equals `p x` (unconditional over arbitrary real network parameters). -/
theorem nn2pwl_eval_eq_piece {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} (hpr : pr ∈ nn2pwl N k)
    {x : Fin (width 0) → ℝ} (hx : x ∈ pr.2) :
    N.eval x k = pr.1 x := by
  rcases (mem_nn2pwl_iff N k).mp hpr with ⟨⟨σ, s⟩, rfl⟩
  rcases CubePolyhedron.mem_extend_iff.mp hx with ⟨hx_poly, hx_out⟩
  rw [ReluTIdNetwork.eval_apply, ← configAffine_eq_evalUpTo N σ (Fin.last L) hx_poly,
    ← compAffineTuple_apply]
  exact tid_eq_outputPiece_of_outputConstraints hx_out

/-- Unconditional real regional correctness: for every `ReluTIdNetwork`, `nn2pwl N k` encodes
`x ↦ N.eval x k` in the pre-closed regional format on `McNaughton.unitCube (width 0)`. -/
theorem nn2pwl_isPreClosedRegionalSetFor {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    RegionalSet.IsPreClosedRegionalSetFor (nn2pwl N k) (fun x ↦ N.eval x k) :=
  ⟨fun _ hpr _ hx ↦ nn2pwl_eval_eq_piece N k hpr hx,
    nn2pwl_iUnion_eq_unitCube N k, nn2pwl_pairwise_disjoint_cubeInterior N k⟩

/-- Every output node of an arbitrary real `ReluTIdNetwork` computes a continuous `[0, 1]`-valued
piecewise-affine function on `McNaughton.unitCube (width 0)`. -/
theorem reluTIdNetwork_isPiecewiseAffineOnCube {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    IsPiecewiseAffineOnCube (width 0) (fun x ↦ N.eval x k) := by
  classical
  refine ⟨((continuous_apply k).comp N.continuous_eval).continuousOn,
    fun x _ ↦ N.eval_mem_Icc x k, (nn2pwl N k).image Prod.fst, fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp ((nn2pwl_iUnion_eq_unitCube N k).symm ▸ hx) with ⟨pr, hpr, hxpr⟩
  exact ⟨pr.1, Finset.mem_image_of_mem _ hpr, nn2pwl_eval_eq_piece N k hpr hxpr⟩

/-- When `N` has rational weights and biases (`N.IsRationalNetwork`), every pair in `nn2pwl N k` has
a rational affine piece and a rational cube polyhedron. -/
theorem nn2pwl_isRationalRegionalSet {L : ℕ} {width : Fin (L + 2) → ℕ}
    {N : ReluTIdNetwork L width} (hRat : N.IsRationalNetwork)
    (k : Fin (width (Fin.last (L + 1)))) :
    RegionalSet.IsRationalRegionalSet (nn2pwl N k) := by
  have hAffRat : ∀ (σ : HiddenConfig L width) (m : Fin (L + 1)) (j : Fin (width m.castSucc)),
      IsRationalAffine (configAffine N σ m j) := fun σ m ↦ by
    induction m using Fin.induction with
    | zero => exact fun r ↦ IsRationalAffine.projAffine (width 0) r
    | succ i ih =>
      intro j; rw [configAffine_succ]
      exact ((hRat i.castSucc j).compAffineTuple ih).scaleByChi (σ i j)
  have hPolyRat : ∀ (σ : HiddenConfig L width) (m : Fin (L + 1)),
      IsRationalPolyhedron (configPolyhedron N σ m) := fun σ m ↦ by
    induction m using Fin.induction with
    | zero => exact IsRationalPolyhedron.unitCube (width 0)
    | succ i ih =>
      rw [configPolyhedron_succ]; refine ih.extend fun c hc ↦ ?_
      rcases mem_hiddenStepConstraints_iff.mp hc with ⟨j, rfl⟩
      exact ((hRat i.castSucc j).compAffineTuple (hAffRat σ i.castSucc)).signConstraint (σ i j)
  intro pr hpr
  rcases (mem_nn2pwl_iff N k).mp hpr with ⟨⟨σ, s⟩, rfl⟩
  have hh : IsRationalAffine
      (compAffineTuple (N.nodeAffine (Fin.last L) k) (configAffine N σ (Fin.last L))) :=
    (hRat (Fin.last L) k).compAffineTuple (hAffRat σ (Fin.last L))
  exact ⟨hh.outputPiece s,
    (hPolyRat σ (Fin.last L)).extend fun _ hc ↦ hh.of_mem_outputConstraints hc⟩

/-- Complete correctness of `nn2pwl` for rational-weight ReLU–TId neural networks: for each output
node `k`, `nn2pwl N k` is a rational pre-closed regional set encoding `x ↦ N.eval x k`, which is a
rational McNaughton function on `[0, 1]^{width 0}`. -/
theorem nn2pwl_correct {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (hRat : N.IsRationalNetwork)
    (k : Fin (width (Fin.last (L + 1)))) :
    RegionalSet.IsPreClosedRegionalSetFor (nn2pwl N k) (fun x ↦ N.eval x k) ∧
      RegionalSet.IsRationalRegionalSet (nn2pwl N k) ∧
      IsRationalMcNaughton (width 0) (fun x ↦ N.eval x k) := by
  classical
  have hPre := nn2pwl_isPreClosedRegionalSetFor N k
  have hRatSet := nn2pwl_isRationalRegionalSet hRat k
  refine ⟨hPre, hRatSet, ((continuous_apply k).comp N.continuous_eval).continuousOn,
    fun x _ ↦ N.eval_mem_Icc x k, (nn2pwl N k).image Prod.fst, ?_, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨pr, hpr, rfl⟩; exact (hRatSet pr hpr).1
  · intro x hx
    rcases Set.mem_iUnion₂.mp (hPre.2.1.symm ▸ hx) with ⟨pr, hpr, hxpr⟩
    exact ⟨pr.1, Finset.mem_image_of_mem _ hpr, hPre.1 pr hpr x hxpr⟩

/-- Every rational-weight ReLU–TId neural network is a $\nu$-rational McNaughton neural network
($\nu = \mathrm{width}(\mathrm{Fin.last}(L + 1))$). -/
theorem isRationalMcNaughtonNetwork_of_isRationalNetwork {L : ℕ} {width : Fin (L + 2) → ℕ}
    {N : ReluTIdNetwork L width} (hRat : N.IsRationalNetwork) :
    N.IsRationalMcNaughtonNetwork :=
  fun k ↦ (nn2pwl_correct N hRat k).2.2

end Papers.arxiv_2506_05834
end

public section
open scoped Matrix
namespace Papers.arxiv_2506_05834

/-! ### Part 5: Irrational-Weight Counterexample and Logical Representation Bridges -/

/-- Positive-depth 1-1-1 ReLU–TId neural network with hidden node map $f_1^1(x_0) = (\sqrt{2}/2)x_0$
and output node map $f_1^2(y_0) = y_0$. -/
noncomputable def irrationalReluTIdNetwork : ReluTIdNetwork 1 ![1, 1, 1] where
  params := Fin.cases (Matrix.of ![![Real.sqrt 2 / 2]], ![(0 : ℝ)])
    (Fin.cases (Matrix.of ![![(1 : ℝ)]], ![(0 : ℝ)]) (fun i ↦ Fin.elim0 i))

/-- The output function of `irrationalReluTIdNetwork` is not a rational McNaughton function on
`[0, 1]^1`, witnessing the necessity of `IsRationalNetwork`. -/
theorem not_isRationalMcNaughton_irrationalReluTIdNetwork :
    ¬ IsRationalMcNaughton 1 (fun x ↦ irrationalReluTIdNetwork.eval x 0) := by
  rintro ⟨_, _, P, hPrat, hPcov⟩
  have hx1 : ![(1 : ℝ)] ∈ McNaughton.unitCube 1 := fun i ↦ by
    fin_cases i; exact ⟨zero_le_one, le_rfl⟩
  rcases hPcov ![(1 : ℝ)] hx1 with ⟨p, hpP, hp1⟩
  rcases hPrat p hpP with ⟨γ₀, γ, hpq⟩
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hsqrt_le_one : Real.sqrt 2 / 2 ≤ 1 := by
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have heval1 : irrationalReluTIdNetwork.eval ![(1 : ℝ)] 0 = Real.sqrt 2 / 2 := by
    refine (irrationalReluTIdNetwork.eval_apply ![(1 : ℝ)] 0).trans ?_
    have hlayer0 : irrationalReluTIdNetwork.evalUpTo ![(1 : ℝ)] (Fin.last 1).castSucc =
        ![Real.sqrt 2 / 2] := by
      refine (irrationalReluTIdNetwork.evalUpTo_succ ![(1 : ℝ)] 0).trans ?_
      refine (congrArg (irrationalReluTIdNetwork.evalLayer 0)
        (irrationalReluTIdNetwork.evalUpTo_zero ![(1 : ℝ)])).trans ?_
      ext j; fin_cases j
      refine (irrationalReluTIdNetwork.evalLayer_apply 0 ![(1 : ℝ)] 0).trans ?_
      have hact : layerAct 1 (0 : Fin 2) = relu := layerAct_castSucc (0 : Fin 1)
      have haff : irrationalReluTIdNetwork.nodeAffine 0 0 ![(1 : ℝ)] = Real.sqrt 2 / 2 :=
        (irrationalReluTIdNetwork.nodeAffine_apply 0 0 ![(1 : ℝ)]).trans (by
          change (Matrix.of ![![Real.sqrt 2 / 2]] *ᵥ ![(1 : ℝ)]) 0 +
            (![(0 : ℝ)] : Fin 1 → ℝ) 0 = _; simp [Matrix.mulVec, dotProduct])
      rw [hact, haff, relu_of_nonneg hsqrt_nonneg]; simp
    have hout : irrationalReluTIdNetwork.nodeAffine (Fin.last 1) 0
        (irrationalReluTIdNetwork.evalUpTo ![(1 : ℝ)] (Fin.last 1).castSucc) = Real.sqrt 2 / 2 := by
      rw [hlayer0]
      exact (irrationalReluTIdNetwork.nodeAffine_apply (Fin.last 1) 0 ![Real.sqrt 2 / 2]).trans (by
        change (Matrix.of ![![(1 : ℝ)]] *ᵥ ![Real.sqrt 2 / 2]) 0 +
          (![(0 : ℝ)] : Fin 1 → ℝ) 0 = _; simp [Matrix.mulVec, dotProduct])
    rw [hout, tid_of_mem_Icc ⟨hsqrt_nonneg, hsqrt_le_one⟩]
  have hp_at_1 : p ![(1 : ℝ)] = (γ₀ : ℝ) + (γ 0 : ℝ) := by rw [hpq ![(1 : ℝ)]]; simp
  have hrat : Real.sqrt 2 = ((2 * (γ₀ + γ 0) : ℚ) : ℝ) := by
    push_cast; linarith [hp1, heval1, hp_at_1]
  exact irrational_sqrt_two ⟨2 * (γ₀ + γ 0), hrat.symm⟩

/-- `irrationalReluTIdNetwork` is a genuine ReLU–TId neural network that is not a rational
McNaughton neural network. -/
theorem not_isRationalMcNaughtonNetwork_irrationalReluTIdNetwork :
    ¬ irrationalReluTIdNetwork.IsRationalMcNaughtonNetwork :=
  fun h ↦ not_isRationalMcNaughton_irrationalReluTIdNetwork (h 0)

/-- Every rational McNaughton function on `McNaughton.unitCube n` admits a finite-axiom
representation modulo satisfiability in `\text{\L}_\infty\text{-MODSAT}` over propositional
variables `ℕ`. -/
theorem exists_representsModSat_of_isRationalMcNaughton {n : ℕ} {X : Fin n → ℕ}
    (hX : Function.Injective X) {f : (Fin n → ℝ) → ℝ} (hf : IsRationalMcNaughton n f) :
    ∃ (φ : LukFormula ℕ) (Φ : Finset (LukFormula ℕ)),
      RepresentsModSat X φ (Φ : Set (LukFormula ℕ)) f := by
  classical
  rcases hf with ⟨hf_cont, hf_bdd, Q, hQ_rat, hQ_cov⟩
  have hcoeff : ∀ p : {p // p ∈ Q}, ∃ c : ℚ × (Fin n → ℚ), ∀ x : Fin n → ℝ,
      p.1 x = (c.1 : ℝ) + ∑ r : Fin n, (c.2 r : ℝ) * x r := fun p ↦ by
    rcases hQ_rat p.1 p.2 with ⟨γ₀, γ, hp⟩; exact ⟨(γ₀, γ), hp⟩
  choose coeff hcoeff_eq using hcoeff
  refine exists_representsModSat_of_ratAffine_cover hX hf_cont hf_bdd
    ⟨Q.attach.image coeff, fun x hx ↦ ?_⟩
  rcases hQ_cov x hx with ⟨p, hpQ, hfp⟩
  exact ⟨coeff ⟨p, hpQ⟩, Finset.mem_image_of_mem _ (Finset.mem_attach Q ⟨p, hpQ⟩),
    hfp.trans (hcoeff_eq ⟨p, hpQ⟩ x)⟩

/-- End-to-end logical bridge: for every rational-weight ReLU–TId neural network `N` and every
output node `k`, the output function `x ↦ N.eval x k` admits a finite-axiom representation modulo
satisfiability in `\text{\L}_\infty\text{-MODSAT}`. -/
theorem exists_representsModSat_reluTIdNetwork {L : ℕ} {width : Fin (L + 2) → ℕ}
    {N : ReluTIdNetwork L width} (hRat : N.IsRationalNetwork)
    {X : Fin (width 0) → ℕ} (hX : Function.Injective X)
    (k : Fin (width (Fin.last (L + 1)))) :
    ∃ (φ : LukFormula ℕ) (Φ : Finset (LukFormula ℕ)),
      RepresentsModSat X φ (Φ : Set (LukFormula ℕ)) (fun x ↦ N.eval x k) :=
  exists_representsModSat_of_isRationalMcNaughton hX
    (isRationalMcNaughtonNetwork_of_isRationalNetwork hRat k)

end Papers.arxiv_2506_05834
