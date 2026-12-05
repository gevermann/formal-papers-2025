module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Network Models, Structured Systems, System Digraphs, and Extended Dynamics

This module formalizes the foundational network control models, sparsity patterns, system
digraphs, stem and elementary-cycle covers, X-network and Y-network classes, and higher-order
local extensions from Sections II, III.A, IV.A, and IV.B of Marco Peruzzo, Giacomo Baggio, and
Francesco Ticozzi, *"Obtaining Structural Network Controllability with Higher-Order Local
Dynamics"* (`arXiv:2504.17417`):

1. **Output controllability of linear time-invariant systems**:
   `outputControllabilityMatrix`, `outputControllabilityRank`, and `IsOutputControllable` for
   numerical triples `(A, B, C)` over a commutative ring or field, together with the identity
   output equivalence `isOutputControllable_one_iff_isControllable`.
2. **Structured linear systems and generic controllability**:
   `StructuredSystem` (Boolean sparsity masks for `A` and `B` with fixed or structured output rows
   `C`), `IsRealization`, `IsOutputMatrix`, `IsFullRealization`, `genericControllabilityDim`,
   `IsStructurallyControllable`, and `IsStructurallyOutputControllable`.
3. **Networks of identical first-order systems** (`FirstOrderNetwork`, Eq. (1)–(2)):
   loopless state interconnection pattern (`a = 0` on the diagonal), canonical `StructuredSystem`
   embedding with `C = I`, and invariance remark under scalar shift `A ↦ A + a • 1`.
4. **System digraphs, stems, elementary cycles, and X-network / Y-network classes** (Sections
   III.A and IV.B): `SystemNode`, `systemDigraph`, `subsystemDigraph`, `IsStem`, `IsElemCycle`,
   `StemCycleCover`, `IsInputAccessible`, `maxDisjointCoverSize`, critical intersection predicates
   (conditions 1–4 of Corollary 1), `IsXNetwork`, and `IsYNetwork`.
5. **Extended networks with higher-order and heterogeneous local dynamics** (`ExtendedNetwork`,
   Section II.B, Eq. (3)–(4), and Section IV.A, Eq. (5)):
   per-node subsystem order `order i = subsysDim i + 1 ≥ 1`, flattened state type `ExtState`,
   homogeneity vs. heterogeneity mask `isHetero`, locality-respecting structured system
   `toStructuredSystem`, modified subsystem counts, minimum first-order heterogeneous count
   `minFirstOrderHeteroCount`, and the advantage index `advantageDelta` (`Δ = S - Ŝ`).

## Main declarations

- `Papers.arxiv_2504_17417.outputControllabilityMatrix`,
  `Papers.arxiv_2504_17417.outputControllabilityRank`,
  `Papers.arxiv_2504_17417.IsOutputControllable`,
  `Papers.arxiv_2504_17417.isOutputControllable_one_iff_isControllable`.
- `Papers.arxiv_2504_17417.StructuredSystem`,
  `Papers.arxiv_2504_17417.StructuredSystem.genericControllabilityDim`,
  `Papers.arxiv_2504_17417.StructuredSystem.IsStructurallyControllable`,
  `Papers.arxiv_2504_17417.StructuredSystem.IsStructurallyOutputControllable`.
- `Papers.arxiv_2504_17417.FirstOrderNetwork`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork.toStructuredSystem`,
  `Papers.arxiv_2504_17417.controllabilityRank_add_scalar`.
- `Papers.arxiv_2504_17417.SystemNode`,
  `Papers.arxiv_2504_17417.StructuredSystem.systemDigraph`,
  `Papers.arxiv_2504_17417.IsStem`, `Papers.arxiv_2504_17417.IsElemCycle`,
  `Papers.arxiv_2504_17417.StemCycleCover`,
  `Papers.arxiv_2504_17417.StructuredSystem.IsInputAccessible`,
  `Papers.arxiv_2504_17417.StructuredSystem.maxDisjointCoverSize`.
- `Papers.arxiv_2504_17417.StemCycleCover.HasStemCycleInter`,
  `Papers.arxiv_2504_17417.StemCycleCover.HasCycleCycleInter`,
  `Papers.arxiv_2504_17417.StemCycleCover.HasDiffInputStemInter`,
  `Papers.arxiv_2504_17417.StemCycleCover.HasSameInputStems`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork.IsXNetwork`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork.IsYNetwork`.
- `Papers.arxiv_2504_17417.ExtendedNetwork`,
  `Papers.arxiv_2504_17417.ExtendedNetwork.IsHomogeneous`,
  `Papers.arxiv_2504_17417.ExtendedNetwork.toStructuredSystem`,
  `Papers.arxiv_2504_17417.ExtendedNetwork.subsystemStates`,
  `Papers.arxiv_2504_17417.ExtendedNetwork.subsystemDigraph`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork.minFirstOrderHeteroCount`,
  `Papers.arxiv_2504_17417.advantageDelta`.

## Source correspondence

- Section II.A, Eq. `\label{eq:subsys}` and Eq. `\label{eq:netsys}` (lines 77–99, including
  Footnote 2): `FirstOrderNetwork`, `FirstOrderNetwork.toStructuredSystem`,
  `controllabilityRank_add_scalar`.
- Section II.B, Eq. `\label{eq:subsys-exp}` and Eq. `\label{eq:netsys-exp}` (lines 101–158):
  `outputControllabilityMatrix`, `IsOutputControllable`, `StructuredSystem`,
  `StructuredSystem.IsStructurallyControllable`,
  `StructuredSystem.IsStructurallyOutputControllable`, `ExtendedNetwork`,
  `ExtendedNetwork.IsHomogeneous`, `ExtendedNetwork.toStructuredSystem`.
- Section III.A (`\label{sec:graphlift}`, lines 161–180): `SystemNode`,
  `StructuredSystem.systemDigraph`, `IsStem`, `IsElemCycle`, `StemCycleCover`,
  `StructuredSystem.IsInputAccessible`, `StructuredSystem.maxDisjointCoverSize`.
- Section IV.A, Eq. `\label{eq:Delta}` (lines 243–254):
  `FirstOrderNetwork.minFirstOrderHeteroCount`, `ExtendedNetwork.higherOrderCount`,
  `advantageDelta`.
- Section IV.B, Definition 1 (`\label{sec:charact}`, lines 255–305):
  `StemCycleCover.HasStemCycleInter`, `StemCycleCover.HasCycleCycleInter`,
  `StemCycleCover.HasDiffInputStemInter`, `StemCycleCover.HasSameInputStems`,
  `FirstOrderNetwork.IsXNetwork`, `FirstOrderNetwork.IsYNetwork`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17417

/-! ### 1. Numerical Output Controllability and Scalar-Shift Invariance -/

section OutputControllability

variable {R K V U P : Type*} [Fintype V] [DecidableEq V]

/-- The output controllability matrix `R_o = C R = [C B, C A B, …, C A^(|V| - 1) B]` of a linear
system `(A, B, C)` over a commutative ring `R`. -/
def outputControllabilityMatrix [CommRing R] (A : Matrix V V R) (B : Matrix V U R)
    (C : Matrix P V R) : Matrix P (Fin (Fintype.card V) × U) R :=
  C * Matrix.controllabilityMatrix A B

/-- Definitional unfolding of `outputControllabilityMatrix`. -/
theorem outputControllabilityMatrix_def [CommRing R] (A : Matrix V V R) (B : Matrix V U R)
    (C : Matrix P V R) :
    outputControllabilityMatrix A B C = C * Matrix.controllabilityMatrix A B :=
  rfl

@[simp]
theorem outputControllabilityMatrix_one [CommRing R] (A : Matrix V V R) (B : Matrix V U R) :
    outputControllabilityMatrix A B (1 : Matrix V V R) = Matrix.controllabilityMatrix A B :=
  Matrix.one_mul _

/-- Entrywise evaluation of `outputControllabilityMatrix` on a block-column index `(t, s)`. -/
theorem outputControllabilityMatrix_apply [CommRing R] (A : Matrix V V R) (B : Matrix V U R)
    (C : Matrix P V R) (i : P) (q : Fin (Fintype.card V) × U) :
    outputControllabilityMatrix A B C i q = (C * A ^ (q.1 : ℕ) * B) i q.2 := by
  rw [outputControllabilityMatrix_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.controllabilityMatrix_apply]

/-- The output controllability subspace `Im(C R) = C(Im R)` of `(A, B, C)`. -/
noncomputable def outputControllabilitySubspace [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (C : Matrix P V R) : Submodule R (P → R) :=
  LinearMap.range (outputControllabilityMatrix A B C).mulVecLin

/-- Definitional unfolding of `outputControllabilitySubspace`. -/
theorem outputControllabilitySubspace_def [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (C : Matrix P V R) :
    outputControllabilitySubspace A B C =
      LinearMap.range (outputControllabilityMatrix A B C).mulVecLin :=
  rfl

/-- The output controllability subspace equals the image of `Matrix.controllabilitySubspace A B`
under `C.mulVecLin`. -/
theorem outputControllabilitySubspace_eq_map [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (C : Matrix P V R) :
    outputControllabilitySubspace A B C =
      (Matrix.controllabilitySubspace A B).map C.mulVecLin := by
  rw [outputControllabilitySubspace_def, outputControllabilityMatrix_def, Matrix.mulVecLin_mul,
    LinearMap.range_comp, Matrix.controllabilitySubspace_def]

/-- Rank of the output controllability matrix `C R`. -/
noncomputable def outputControllabilityRank [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (C : Matrix P V R) : ℕ :=
  (outputControllabilityMatrix A B C).rank

/-- Definitional unfolding of `outputControllabilityRank`. -/
theorem outputControllabilityRank_def [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (C : Matrix P V R) :
    outputControllabilityRank A B C = (outputControllabilityMatrix A B C).rank :=
  rfl

/-- Output controllability of a linear time-invariant system `(A, B, C)` over a field `K`: the
output controllability matrix `R_o = C R` has full row-rank `|P|`. -/
def IsOutputControllable [Field K] [Fintype U] [Fintype P]
    (A : Matrix V V K) (B : Matrix V U K) (C : Matrix P V K) : Prop :=
  outputControllabilityRank A B C = Fintype.card P

/-- Definitional unfolding of `IsOutputControllable`. -/
theorem isOutputControllable_def [Field K] [Fintype U] [Fintype P]
    (A : Matrix V V K) (B : Matrix V U K) (C : Matrix P V K) :
    IsOutputControllable A B C = (outputControllabilityRank A B C = Fintype.card P) :=
  rfl

@[simp]
theorem isOutputControllable_iff [Field K] [Fintype U] [Fintype P]
    {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K} :
    IsOutputControllable A B C ↔ (outputControllabilityMatrix A B C).rank = Fintype.card P :=
  Iff.rfl

/-- Output controllability holds if and only if the output controllability subspace is `⊤`. -/
theorem isOutputControllable_iff_subspace_eq_top [Field K] [Fintype U] [Fintype P]
    {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K} :
    IsOutputControllable A B C ↔ outputControllabilitySubspace A B C = ⊤ := by
  rw [isOutputControllable_iff, Matrix.rank, ← outputControllabilitySubspace_def]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_pi]
  · intro h
    rw [h, finrank_top, Module.finrank_pi]

/-- Output controllability is preserved under scalar field extensions `f : K →+* L`. -/
theorem isOutputControllable_map_iff {L : Type*} [Field K] [Field L] [Fintype U] [Fintype P]
    (f : K →+* L) (A : Matrix V V K) (B : Matrix V U K) (C : Matrix P V K) :
    IsOutputControllable (A.map f) (B.map f) (C.map f) ↔ IsOutputControllable A B C := by
  have hmap :
      outputControllabilityMatrix (A.map f) (B.map f) (C.map f) =
        (outputControllabilityMatrix A B C).map f := by
    ext i q
    have hpow : (A.map f) ^ (q.1 : ℕ) = (A ^ (q.1 : ℕ)).map f := by
      simpa only [f.mapMatrix_apply] using (map_pow f.mapMatrix A (q.1 : ℕ)).symm
    simp only [outputControllabilityMatrix_apply, Matrix.map_apply, hpow, Matrix.mul_apply,
      map_sum, map_mul]
  rw [isOutputControllable_iff, isOutputControllable_iff, hmap, Matrix.rank_map]

/-- When `P = V` and `C = 1` (identity output matrix), output controllability is equivalent to
state controllability `Matrix.IsControllable A B`. -/
theorem isOutputControllable_one_iff_isControllable [Field K] [Fintype U]
    {A : Matrix V V K} {B : Matrix V U K} :
    IsOutputControllable A B (1 : Matrix V V K) ↔ Matrix.IsControllable A B := by
  rw [isOutputControllable_iff, outputControllabilityMatrix_one,
    ← Matrix.controllabilityRank_eq_rank, Matrix.controllabilityRank_eq_card_iff_isControllable]

/-- Upper bound `rank(C R) ≤ min (rank C) (rank R)` over a field `K`. -/
theorem outputControllabilityRank_le_min [Field K] [Fintype U]
    (A : Matrix V V K) (B : Matrix V U K) (C : Matrix P V K) :
    outputControllabilityRank A B C ≤ min C.rank (Matrix.controllabilityRank A B) := by
  rw [outputControllabilityRank_def, outputControllabilityMatrix_def,
    Matrix.controllabilityRank_eq_rank]
  exact le_min (Matrix.rank_mul_le_left C _) (Matrix.rank_mul_le_right C _)

private lemma reachableSubmodule_add_scalar_le [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (a : R) :
    Matrix.reachableSubmodule (A + Matrix.scalar V a) B ≤
      Matrix.reachableSubmodule A B := by
  have hmem : ∀ k : ℕ, ∀ v : U → R,
      Matrix.mulVec ((A + Matrix.scalar V a) ^ k * B) v ∈ Matrix.reachableSubmodule A B := by
    intro k
    induction k with
    | zero =>
      intro v
      simpa using Matrix.mulVec_mem_reachableSubmodule A B v
    | succ k ih =>
      intro v
      have hsc : Matrix.mulVec (Matrix.scalar V a)
          (Matrix.mulVec ((A + Matrix.scalar V a) ^ k * B) v) =
          a • Matrix.mulVec ((A + Matrix.scalar V a) ^ k * B) v := by
        ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, hsc]
      exact add_mem (Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨_, ih v, rfl⟩)
        (Submodule.smul_mem _ a (ih v))
  rw [Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact hmem k v

/-- Shifting the diagonal of `A` by `Matrix.scalar V a` (`A + a I`) preserves the Kalman
controllability subspace over any commutative ring `R`. -/
theorem controllabilitySubspace_add_scalar [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (a : R) :
    Matrix.controllabilitySubspace (A + Matrix.scalar V a) B =
      Matrix.controllabilitySubspace A B := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule,
    Matrix.controllabilitySubspace_eq_reachableSubmodule]
  apply le_antisymm (reachableSubmodule_add_scalar_le A B a)
  have hsub : A = (A + Matrix.scalar V a) + Matrix.scalar V (-a) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  conv_lhs => rw [hsub]
  exact reachableSubmodule_add_scalar_le (A + Matrix.scalar V a) B (-a)

/-- `controllabilityRank (A + Matrix.scalar V a) B = controllabilityRank A B` for every scalar `a`
and every parameter choice `(A, B)`. -/
theorem controllabilityRank_add_scalar [CommRing R] [Fintype U]
    (A : Matrix V V R) (B : Matrix V U R) (a : R) :
    Matrix.controllabilityRank (A + Matrix.scalar V a) B =
      Matrix.controllabilityRank A B := by
  rw [Matrix.controllabilityRank_def, Matrix.controllabilityRank_def,
    controllabilitySubspace_add_scalar]

end OutputControllability

/-! ### 2. Structured Linear Systems and System Digraphs -/

/-- Node type `W = V ⊕ U` of the system digraph `G = (W, E)`, where `Sum.inl v` (`v : V`) is a
state vertex and `Sum.inr u` (`u : U`) is an input vertex. -/
abbrev SystemNode (V U : Type*) : Type _ := V ⊕ U

/-- Output specification for a single row `p : P` of a structured linear system: either a fixed
numerical row `fixed row` (e.g. a row of `I_n` or a first-order subsystem row `[0 … 1 … 0]`), or
a structured row `structured mask` whose entries outside `mask` must vanish while entries inside
`mask` are arbitrary real numbers (e.g. a higher-order subsystem output row). -/
inductive OutputRowSpec (V : Type*) : Type _
  | fixed (row : V → ℝ) : OutputRowSpec V
  | structured (mask : V → Bool) : OutputRowSpec V

/-- A structured linear time-invariant system with state index type `V`, input index type `U`,
and output index type `P`:
- `aMask i j = true` means entry `A i j` is a free real parameter (`(x_j, x_i) ∈ E_v`), while
  `aMask i j = false` forces `A i j = 0`;
- `bMask i s = true` means entry `B i s` is a free real parameter (`(u_s, x_i) ∈ E_u`), while
  `bMask i s = false` forces `B i s = 0`;
- `cSpec p` specifies whether output row `p` is fixed or structured. -/
structure StructuredSystem (V U P : Type*) where
  /-- Boolean sparsity pattern of the state matrix `A ∈ ℝ^{V × V}` (`aMask i j` allows `j → i`). -/
  aMask : V → V → Bool
  /-- Boolean sparsity pattern of the input matrix `B ∈ ℝ^{V × U}` (`bMask i s` allows `s → i`). -/
  bMask : V → U → Bool
  /-- Row-by-row specification (fixed vs. structured) of the output matrix `C ∈ ℝ^{P × V}`. -/
  cSpec : P → OutputRowSpec V

namespace StructuredSystem

section Realizations

variable {V U P : Type*}

/-- `(A, B)` is an admissible numerical realization of the state-input sparsity pattern of `sys`
if `A i j = 0` whenever `sys.aMask i j = false` and `B i s = 0` whenever `sys.bMask i s = false`. -/
def IsRealization (sys : StructuredSystem V U P) (A : Matrix V V ℝ) (B : Matrix V U ℝ) : Prop :=
  (∀ i j, sys.aMask i j = false → A i j = 0) ∧ (∀ i s, sys.bMask i s = false → B i s = 0)

/-- Definitional unfolding of `StructuredSystem.IsRealization`. -/
theorem isRealization_def (sys : StructuredSystem V U P) (A : Matrix V V ℝ) (B : Matrix V U ℝ) :
    sys.IsRealization A B =
      ((∀ i j, sys.aMask i j = false → A i j = 0) ∧
        (∀ i s, sys.bMask i s = false → B i s = 0)) :=
  rfl

/-- The zero pair `(0, 0)` is always an admissible realization of `sys`. -/
theorem isRealization_zero (sys : StructuredSystem V U P) :
    sys.IsRealization (0 : Matrix V V ℝ) (0 : Matrix V U ℝ) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `C` is an admissible numerical realization of the output specification `sys.cSpec`. -/
def IsOutputMatrix (sys : StructuredSystem V U P) (C : Matrix P V ℝ) : Prop :=
  ∀ p, match sys.cSpec p with
    | OutputRowSpec.fixed row => ∀ j, C p j = row j
    | OutputRowSpec.structured mask => ∀ j, mask j = false → C p j = 0

/-- Definitional unfolding of `StructuredSystem.IsOutputMatrix`. -/
theorem isOutputMatrix_def (sys : StructuredSystem V U P) (C : Matrix P V ℝ) :
    sys.IsOutputMatrix C =
      (∀ p, match sys.cSpec p with
        | OutputRowSpec.fixed row => ∀ j, C p j = row j
        | OutputRowSpec.structured mask => ∀ j, mask j = false → C p j = 0) :=
  rfl

/-- `(A, B, C)` is an admissible numerical realization of `sys`. -/
def IsFullRealization (sys : StructuredSystem V U P)
    (A : Matrix V V ℝ) (B : Matrix V U ℝ) (C : Matrix P V ℝ) : Prop :=
  sys.IsRealization A B ∧ sys.IsOutputMatrix C

/-- Definitional unfolding of `StructuredSystem.IsFullRealization`. -/
theorem isFullRealization_def (sys : StructuredSystem V U P)
    (A : Matrix V V ℝ) (B : Matrix V U ℝ) (C : Matrix P V ℝ) :
    sys.IsFullRealization A B C = (sys.IsRealization A B ∧ sys.IsOutputMatrix C) :=
  rfl

/-- Canonical output matrix realization taking `0` on structured rows and `row` on fixed rows. -/
def canonicalZeroOutput (sys : StructuredSystem V U P) : Matrix P V ℝ :=
  Matrix.of fun p j ↦
    match sys.cSpec p with
    | OutputRowSpec.fixed row => row j
    | OutputRowSpec.structured _ => 0

theorem isOutputMatrix_canonicalZeroOutput (sys : StructuredSystem V U P) :
    sys.IsOutputMatrix sys.canonicalZeroOutput := by
  intro p
  cases h : sys.cSpec p <;> simp [canonicalZeroOutput, h]

end Realizations

section Controllability

variable {V U P : Type*} [Fintype V] [DecidableEq V] [Fintype U]

/-- The generic dimension `d_c` of the controllable subspace of a structured system `sys`: the
maximum Kalman controllability rank `Matrix.controllabilityRank A B` attained over all admissible
realizations `(A, B)` of `sys`. -/
noncomputable def genericControllabilityDim (sys : StructuredSystem V U P) : ℕ :=
  sSup {r : ℕ | ∃ A B, sys.IsRealization A B ∧ Matrix.controllabilityRank A B = r}

/-- Definitional unfolding of `StructuredSystem.genericControllabilityDim`. -/
theorem genericControllabilityDim_def (sys : StructuredSystem V U P) :
    sys.genericControllabilityDim =
      sSup {r : ℕ | ∃ A B, sys.IsRealization A B ∧ Matrix.controllabilityRank A B = r} :=
  rfl

private lemma bddAbove_controllabilityRanks (sys : StructuredSystem V U P) :
    BddAbove {r : ℕ | ∃ A B, sys.IsRealization A B ∧ Matrix.controllabilityRank A B = r} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro r ⟨A, B, -, rfl⟩
  exact Matrix.controllabilityRank_le A B

private lemma nonempty_controllabilityRanks (sys : StructuredSystem V U P) :
    {r : ℕ | ∃ A B, sys.IsRealization A B ∧ Matrix.controllabilityRank A B = r}.Nonempty :=
  ⟨Matrix.controllabilityRank 0 0, 0, 0, sys.isRealization_zero, rfl⟩

/-- Every admissible realization `(A, B)` has controllability rank at most `d_c`. -/
theorem controllabilityRank_le_genericControllabilityDim {sys : StructuredSystem V U P}
    {A : Matrix V V ℝ} {B : Matrix V U ℝ} (hAB : sys.IsRealization A B) :
    Matrix.controllabilityRank A B ≤ sys.genericControllabilityDim :=
  le_csSup (bddAbove_controllabilityRanks sys) ⟨A, B, hAB, rfl⟩

/-- There exists an admissible realization `(A, B)` whose controllability rank equals `d_c`. -/
theorem exists_realization_controllabilityRank_eq (sys : StructuredSystem V U P) :
    ∃ A B, sys.IsRealization A B ∧
      Matrix.controllabilityRank A B = sys.genericControllabilityDim :=
  Nat.sSup_mem (nonempty_controllabilityRanks sys) (bddAbove_controllabilityRanks sys)

/-- `sys.genericControllabilityDim ≤ |V|` for every structured system `sys`. -/
theorem genericControllabilityDim_le_card (sys : StructuredSystem V U P) :
    sys.genericControllabilityDim ≤ Fintype.card V := by
  obtain ⟨A, B, -, hr⟩ := sys.exists_realization_controllabilityRank_eq
  exact hr ▸ Matrix.controllabilityRank_le A B

/-- Characterization of `sys.genericControllabilityDim = d`: no realization exceeds `d` and at
least one achieves `d`. -/
theorem genericControllabilityDim_eq_iff {sys : StructuredSystem V U P} {d : ℕ} :
    sys.genericControllabilityDim = d ↔
      (∀ A B, sys.IsRealization A B → Matrix.controllabilityRank A B ≤ d) ∧
        ∃ A B, sys.IsRealization A B ∧ d ≤ Matrix.controllabilityRank A B := by
  constructor
  · rintro rfl
    obtain ⟨A, B, hAB, hr⟩ := sys.exists_realization_controllabilityRank_eq
    exact ⟨fun _ _ h' ↦ controllabilityRank_le_genericControllabilityDim h',
      A, B, hAB, hr.symm.le⟩
  · rintro ⟨hub, A, B, hAB, hlb⟩
    apply le_antisymm
    · obtain ⟨A₀, B₀, hAB₀, hr₀⟩ := sys.exists_realization_controllabilityRank_eq
      exact hr₀ ▸ hub A₀ B₀ hAB₀
    · exact hlb.trans (controllabilityRank_le_genericControllabilityDim hAB)

/-- Structural (state) controllability of `sys`: there exists an admissible numerical realization
`(A, B)` such that `R = [B, A B, …, A^(n - 1) B]` has full row-rank `|V|`. -/
def IsStructurallyControllable (sys : StructuredSystem V U P) : Prop :=
  ∃ A B, sys.IsRealization A B ∧ Matrix.IsControllable A B

/-- Definitional unfolding of `StructuredSystem.IsStructurallyControllable`. -/
theorem isStructurallyControllable_def (sys : StructuredSystem V U P) :
    sys.IsStructurallyControllable = ∃ A B, sys.IsRealization A B ∧ Matrix.IsControllable A B :=
  rfl

/-- `sys` is structurally controllable if and only if `sys.genericControllabilityDim = |V|`. -/
theorem isStructurallyControllable_iff_genericControllabilityDim_eq
    (sys : StructuredSystem V U P) :
    sys.IsStructurallyControllable ↔ sys.genericControllabilityDim = Fintype.card V := by
  constructor
  · rintro ⟨A, B, hAB, hctrl⟩
    apply le_antisymm sys.genericControllabilityDim_le_card
    rw [← (Matrix.controllabilityRank_eq_card_iff_isControllable A B).mpr hctrl]
    exact controllabilityRank_le_genericControllabilityDim hAB
  · intro hd
    obtain ⟨A, B, hAB, hr⟩ := sys.exists_realization_controllabilityRank_eq
    exact ⟨A, B, hAB,
      (Matrix.controllabilityRank_eq_card_iff_isControllable A B).mp (hr.trans hd)⟩

/-- Structural output controllability of `sys`: there exists an admissible numerical realization
`(A, B, C)` such that `R_o = C R` has full row-rank `|P|`. -/
def IsStructurallyOutputControllable [Fintype P] (sys : StructuredSystem V U P) : Prop :=
  ∃ A B C, sys.IsFullRealization A B C ∧ IsOutputControllable A B C

/-- Definitional unfolding of `StructuredSystem.IsStructurallyOutputControllable`. -/
theorem isStructurallyOutputControllable_def [Fintype P] (sys : StructuredSystem V U P) :
    sys.IsStructurallyOutputControllable =
      ∃ A B C, sys.IsFullRealization A B C ∧ IsOutputControllable A B C :=
  rfl

end Controllability

/-! ### 3. System Digraph `G(sys)`, Stems, Elementary Cycles, and Covers -/

section DigraphAndCovers

variable {V U P : Type*}

/-- The system digraph `G(sys) = (W, E)` on `W = SystemNode V U = V ⊕ U`:
- state-to-state edge `(Sum.inl x_i, Sum.inl x_j) ∈ E_v` iff `sys.aMask j i = true` (`A_{j, i}`
  allowed nonzero);
- input-to-state edge `(Sum.inr u_s, Sum.inl x_j) ∈ E_u` iff `sys.bMask j s = true` (`B_{j, s}`
  allowed nonzero);
- no edges enter input vertices `(w, Sum.inr u) ∉ E`. -/
def systemDigraph (sys : StructuredSystem V U P) : Digraph (SystemNode V U) where
  Adj w₁ w₂ :=
    match w₁, w₂ with
    | .inl i, .inl j => sys.aMask j i = true
    | .inr s, .inl j => sys.bMask j s = true
    | _, .inr _ => False

@[simp]
theorem systemDigraph_adj_inl_inl (sys : StructuredSystem V U P) (i j : V) :
    sys.systemDigraph.Adj (.inl i) (.inl j) ↔ sys.aMask j i = true :=
  Iff.rfl

@[simp]
theorem systemDigraph_adj_inr_inl (sys : StructuredSystem V U P) (s : U) (j : V) :
    sys.systemDigraph.Adj (.inr s) (.inl j) ↔ sys.bMask j s = true :=
  Iff.rfl

@[simp]
theorem systemDigraph_not_adj_inr (sys : StructuredSystem V U P) (w : SystemNode V U) (s : U) :
    ¬ sys.systemDigraph.Adj w (.inr s) := by
  cases w <;> exact id

end DigraphAndCovers

end StructuredSystem

section StemsAndCycles

variable {V U : Type*}

/-- A *stem* in a digraph `D` on `SystemNode V U`: a directed path `S : List (SystemNode V U)` of
distinct vertices starting at an input vertex `Sum.inr u` (`u : U`) and ending at a state vertex
`Sum.inl v` (`v : V`). -/
def IsStem (D : Digraph (SystemNode V U)) (S : List (SystemNode V U)) : Prop :=
  D.IsDirectedPath S ∧ (∃ u : U, S.head? = some (.inr u)) ∧ (∃ v : V, S.getLast? = some (.inl v))

/-- Definitional unfolding of `IsStem`. -/
theorem isStem_def (D : Digraph (SystemNode V U)) (S : List (SystemNode V U)) :
    IsStem D S =
      (D.IsDirectedPath S ∧ (∃ u : U, S.head? = some (.inr u)) ∧
        (∃ v : V, S.getLast? = some (.inl v))) :=
  rfl

/-- Every stem has length at least `2`. -/
theorem IsStem.two_le_length {D : Digraph (SystemNode V U)} {S : List (SystemNode V U)}
    (hS : IsStem D S) : 2 ≤ S.length := by
  rcases hS with ⟨hpath, ⟨u, hhead⟩, ⟨v, hlast⟩⟩
  cases S with
  | nil => exact absurd rfl hpath.ne_nil
  | cons a tail =>
    cases tail with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hhead.symm.trans hlast) (by simp)
    | cons b rest => simp

private lemma exists_list_map_inl_of_forall_mem {l : List (SystemNode V U)}
    (hall : ∀ w ∈ l, ∃ x : V, w = .inl x) : ∃ xs : List V, l = xs.map .inl := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons w rest ih =>
    obtain ⟨x, hx⟩ := hall w List.mem_cons_self
    obtain ⟨xs, hxs⟩ := ih (fun w' hw' ↦ hall w' (List.mem_cons_of_mem _ hw'))
    exact ⟨x :: xs, by simp [hx, hxs]⟩

private lemma forall_mem_tail_eq_inl_of_isChain {P : Type*} {sys : StructuredSystem V U P}
    (prev : SystemNode V U) (l : List (SystemNode V U))
    (hchain : (prev :: l).IsChain sys.systemDigraph.Adj) :
    ∀ w ∈ l, ∃ x : V, w = .inl x := by
  induction l generalizing prev with
  | nil => intro _ hw; cases hw
  | cons nxt rest ih =>
    rw [List.isChain_cons_cons] at hchain
    intro w hw
    rcases List.mem_cons.mp hw with hwnxt | hw'
    · subst hwnxt
      cases w with
      | inl x => exact ⟨x, rfl⟩
      | inr s => exact (sys.systemDigraph_not_adj_inr prev s hchain.1).elim
    · exact ih nxt hchain.2 w hw'

/-- In `sys.systemDigraph`, every stem `S` has the form `(Sum.inr u) :: (xs.map Sum.inl)` for a
nonempty duplicate-free list `xs : List V` of state nodes. -/
theorem IsStem.eq_inr_cons_map_inl {P : Type*} {sys : StructuredSystem V U P}
    {S : List (SystemNode V U)} (hS : IsStem sys.systemDigraph S) :
    ∃ (u : U) (xs : List V), xs ≠ [] ∧ xs.Nodup ∧ S = (.inr u) :: xs.map .inl := by
  rcases hS with ⟨⟨hne, hnd, hch⟩, ⟨u, hhead⟩, ⟨v, hlast⟩⟩
  cases S with
  | nil => exact absurd rfl hne
  | cons w₀ tail =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have htail_ne : tail ≠ [] := by
      intro ht; subst ht
      simp at hlast
    obtain ⟨xs, hxs⟩ :=
      exists_list_map_inl_of_forall_mem (forall_mem_tail_eq_inl_of_isChain (.inr u) tail hch)
    subst hxs
    have hxs_ne : xs ≠ [] := fun h ↦ htail_ne (by simp [h])
    have hxs_nd : xs.Nodup :=
      (List.nodup_map_iff Sum.inl_injective).mp (List.nodup_cons.mp hnd).2
    exact ⟨u, xs, hxs_ne, hxs_nd, rfl⟩

/-- An *elementary cycle* in `D : Digraph (SystemNode V U)`: a directed cycle
`C : List (SystemNode V U)`. -/
def IsElemCycle (D : Digraph (SystemNode V U)) (C : List (SystemNode V U)) : Prop :=
  D.IsDirectedCycle C

/-- Definitional unfolding of `IsElemCycle`. -/
theorem isElemCycle_def (D : Digraph (SystemNode V U)) (C : List (SystemNode V U)) :
    IsElemCycle D C = D.IsDirectedCycle C :=
  rfl

/-- Every vertex of an elementary cycle in `sys.systemDigraph` is a state vertex `Sum.inl x`. -/
theorem IsElemCycle.eq_map_inl {P : Type*} {sys : StructuredSystem V U P}
    {C : List (SystemNode V U)} (hC : IsElemCycle sys.systemDigraph C) :
    ∃ xs : List V, xs ≠ [] ∧ xs.Nodup ∧ C = xs.map .inl := by
  rcases hC with ⟨hne, hnd, hch, hlast⟩
  have hall_inl : ∀ w ∈ C, ∃ x : V, w = .inl x := by
    cases C with
    | nil => exact absurd rfl hne
    | cons w₀ rest =>
      intro w hw
      rcases List.mem_cons.mp hw with hww₀ | hw'
      · subst hww₀
        cases w with
        | inl x => exact ⟨x, rfl⟩
        | inr s => exact (sys.systemDigraph_not_adj_inr _ s hlast).elim
      · exact forall_mem_tail_eq_inl_of_isChain w₀ rest hch w hw'
  obtain ⟨xs, hxs⟩ := exists_list_map_inl_of_forall_mem hall_inl
  subst hxs
  exact ⟨xs, fun h ↦ hne (by simp [h]), (List.nodup_map_iff Sum.inl_injective).mp hnd, rfl⟩

/-- A collection of stems and elementary cycles in a system digraph, represented as explicit lists
of stem vertex sequences and elementary-cycle vertex sequences. -/
structure StemCycleCover (V U : Type*) where
  /-- List of stem vertex sequences. -/
  stems : List (List (SystemNode V U))
  /-- List of elementary-cycle vertex sequences. -/
  cycles : List (List (SystemNode V U))

namespace StemCycleCover

/-- All paths (`stems ++ cycles`) in the collection. -/
def allPaths (C : StemCycleCover V U) : List (List (SystemNode V U)) :=
  C.stems ++ C.cycles

/-- Validity of `C` in a digraph `D`: every entry of `C.stems` is a stem in `D` and every entry of
`C.cycles` is an elementary cycle in `D`. -/
def IsValidIn (C : StemCycleCover V U) (D : Digraph (SystemNode V U)) : Prop :=
  (∀ S ∈ C.stems, IsStem D S) ∧ (∀ Q ∈ C.cycles, IsElemCycle D Q)

/-- Pairwise vertex-disjointness of all stems and elementary cycles in `C` on `W = V ⊕ U`. -/
def IsVertexDisjoint (C : StemCycleCover V U) : Prop :=
  C.allPaths.Pairwise List.Disjoint

/-- `C` covers (spans) a state-vertex subset `Z : Finset V` if every `v ∈ Z` appears as `Sum.inl v`
in some stem or cycle of `C`. -/
def CoversSet (C : StemCycleCover V U) (Z : Finset V) : Prop :=
  ∀ v ∈ Z, ∃ P ∈ C.allPaths, Sum.inl v ∈ P

/-- `C` covers all state nodes `V` in the system digraph. -/
def CoversAllStates (C : StemCycleCover V U) : Prop :=
  ∀ v : V, ∃ P ∈ C.allPaths, Sum.inl v ∈ P

/-- Stem-cycle intersection: a stem in `C` and a cycle in `C` intersect at some node `w`. -/
def HasStemCycleInter (C : StemCycleCover V U) : Prop :=
  ∃ S ∈ C.stems, ∃ Q ∈ C.cycles, ∃ w : SystemNode V U, w ∈ S ∧ w ∈ Q

/-- Cycle-cycle intersection: two distinct cycles in `C` intersect at some node `w`. -/
def HasCycleCycleInter (C : StemCycleCover V U) : Prop :=
  ∃ (i j : Fin C.cycles.length), i ≠ j ∧ ∃ w : SystemNode V U, w ∈ C.cycles[i] ∧ w ∈ C.cycles[j]

/-- Different-input stem intersection: two stems in `C` originated from distinct input nodes
intersect at some node `w`. -/
def HasDiffInputStemInter (C : StemCycleCover V U) : Prop :=
  ∃ (i j : Fin C.stems.length) (u₁ u₂ : U),
    u₁ ≠ u₂ ∧ C.stems[i].head? = some (.inr u₁) ∧ C.stems[j].head? = some (.inr u₂) ∧
      ∃ w : SystemNode V U, w ∈ C.stems[i] ∧ w ∈ C.stems[j]

/-- Same-input stems: two distinct stems in `C` originate from the same input node `u`. -/
def HasSameInputStems (C : StemCycleCover V U) : Prop :=
  ∃ (i j : Fin C.stems.length) (u : U),
    i ≠ j ∧ C.stems[i].head? = some (.inr u) ∧ C.stems[j].head? = some (.inr u)

/-- Disjunction of the three state-node critical intersection patterns (stem-cycle, cycle-cycle,
or two stems originated from distinct input nodes). -/
def HasStateOnlyCriticalInter (C : StemCycleCover V U) : Prop :=
  C.HasStemCycleInter ∨ C.HasCycleCycleInter ∨ C.HasDiffInputStemInter

end StemCycleCover

end StemsAndCycles

namespace StructuredSystem

section AccessibilityAndCoverSize

variable {V U P : Type*}

/-- Input-accessibility of a structured system `sys`: every state vertex `v : V` is the terminal
vertex of at least one stem in `sys.systemDigraph`. -/
def IsInputAccessible (sys : StructuredSystem V U P) : Prop :=
  ∀ v : V, ∃ S : List (SystemNode V U), IsStem sys.systemDigraph S ∧ S.getLast? = some (.inl v)

/-- Definitional unfolding of `StructuredSystem.IsInputAccessible`. -/
theorem isInputAccessible_def (sys : StructuredSystem V U P) :
    sys.IsInputAccessible =
      (∀ v : V, ∃ S : List (SystemNode V U),
        IsStem sys.systemDigraph S ∧ S.getLast? = some (.inl v)) :=
  rfl

/-- Predicate that `Z : Finset V` can be covered by pairwise vertex-disjoint stems and elementary
cycles in `sys.systemDigraph`. -/
def IsDisjointCoverable (sys : StructuredSystem V U P) (Z : Finset V) : Prop :=
  ∃ C : StemCycleCover V U,
    C.IsValidIn sys.systemDigraph ∧ C.IsVertexDisjoint ∧ C.CoversSet Z

/-- Empty state set `∅` is always covered by the empty stem-cycle cover. -/
theorem isDisjointCoverable_empty (sys : StructuredSystem V U P) :
    sys.IsDisjointCoverable (∅ : Finset V) := by
  refine ⟨⟨[], []⟩, ⟨?_, ?_⟩, List.Pairwise.nil, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; exact (Finset.notMem_empty _ h).elim

/-- Subset monotonicity of `IsDisjointCoverable`. -/
theorem IsDisjointCoverable.subset {sys : StructuredSystem V U P} {Z Z' : Finset V}
    (hZ : sys.IsDisjointCoverable Z) (hsub : Z' ⊆ Z) : sys.IsDisjointCoverable Z' := by
  rcases hZ with ⟨C, hval, hdisj, hcov⟩
  exact ⟨C, hval, hdisj, fun v hv ↦ hcov v (hsub hv)⟩

/-- Maximum cardinality `max |Z|` of a subset `Z ⊆ V` that can be covered by vertex-disjoint stems
and elementary cycles in `sys.systemDigraph`. -/
noncomputable def maxDisjointCoverSize (sys : StructuredSystem V U P) : ℕ :=
  sSup {k : ℕ | ∃ Z : Finset V, sys.IsDisjointCoverable Z ∧ Z.card = k}

/-- Definitional unfolding of `StructuredSystem.maxDisjointCoverSize`. -/
theorem maxDisjointCoverSize_def (sys : StructuredSystem V U P) :
    sys.maxDisjointCoverSize =
      sSup {k : ℕ | ∃ Z : Finset V, sys.IsDisjointCoverable Z ∧ Z.card = k} :=
  rfl

private lemma bddAbove_disjointCoverSizes [Finite V] (sys : StructuredSystem V U P) :
    BddAbove {k : ℕ | ∃ Z : Finset V, sys.IsDisjointCoverable Z ∧ Z.card = k} := by
  let _ := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨Z, -, rfl⟩
  exact Z.card_le_univ

private lemma nonempty_disjointCoverSizes (sys : StructuredSystem V U P) :
    {k : ℕ | ∃ Z : Finset V, sys.IsDisjointCoverable Z ∧ Z.card = k}.Nonempty :=
  ⟨0, ∅, sys.isDisjointCoverable_empty, Finset.card_empty⟩

/-- There exists a maximum-cardinality subset `Z ⊆ V` covered by vertex-disjoint stems and
elementary cycles in `sys.systemDigraph`. -/
theorem exists_disjointCoverable_card_eq [Finite V] (sys : StructuredSystem V U P) :
    ∃ Z : Finset V, sys.IsDisjointCoverable Z ∧ Z.card = sys.maxDisjointCoverSize :=
  Nat.sSup_mem (nonempty_disjointCoverSizes sys) (bddAbove_disjointCoverSizes sys)

/-- Every disjointly coverable subset `Z ⊆ V` has `|Z| ≤ sys.maxDisjointCoverSize`. -/
theorem card_le_maxDisjointCoverSize [Finite V] {sys : StructuredSystem V U P} {Z : Finset V}
    (hZ : sys.IsDisjointCoverable Z) : Z.card ≤ sys.maxDisjointCoverSize :=
  le_csSup (bddAbove_disjointCoverSizes sys) ⟨Z, hZ, rfl⟩

/-- `sys.maxDisjointCoverSize ≤ |V|`. -/
theorem maxDisjointCoverSize_le_card [Fintype V] (sys : StructuredSystem V U P) :
    sys.maxDisjointCoverSize ≤ Fintype.card V := by
  obtain ⟨Z, -, hZ⟩ := sys.exists_disjointCoverable_card_eq
  exact hZ ▸ Z.card_le_univ

end AccessibilityAndCoverSize

end StructuredSystem

/-! ### 4. First-Order Networks, X-Networks, and Y-Networks -/

/-- A structured network of `n = |V|` identical first-order subsystems with trivial internal
dynamics (`a = 0`) and full state measurement `C = I_n`:
- `adj j i = true` represents a directed interconnection edge `(j, i) ∈ E_v` (`i ≠ j`) allowing a
  free off-diagonal weight `a_{i, j} ∈ ℝ`;
- `inputAdj s i = true` represents an input edge `(s, i) ∈ E_u` allowing `b_{i, s} ∈ ℝ`. -/
structure FirstOrderNetwork (V U : Type*) where
  /-- Directed inter-subsystem edge relation `(j, i) ∈ E_v` (active off-diagonally `i ≠ j`). -/
  adj : V → V → Bool
  /-- Directed input-to-subsystem edge relation `(s, i) ∈ E_u`. -/
  inputAdj : U → V → Bool

namespace FirstOrderNetwork

section Basic

variable {V U : Type*}

/-- The structured linear system associated to a first-order network: diagonal entries of `A`
vanish (`a = 0`), off-diagonal entry `A i j` (`i ≠ j`) is free iff `adj j i = true`, `B i s` is
free iff `inputAdj s i = true`, and `C = I_V` is fixed. -/
def toStructuredSystem [DecidableEq V] (net : FirstOrderNetwork V U) :
    StructuredSystem V U V where
  aMask i j := decide (i ≠ j) && net.adj j i
  bMask i s := net.inputAdj s i
  cSpec i := OutputRowSpec.fixed fun j ↦ if i = j then 1 else 0

/-- System digraph of a first-order network. -/
abbrev systemDigraph [DecidableEq V] (net : FirstOrderNetwork V U) :
    Digraph (SystemNode V U) :=
  net.toStructuredSystem.systemDigraph

/-- The state subdigraph of `net` on `V` has no self-loops because `a = 0`. -/
theorem not_systemDigraph_adj_self [DecidableEq V] (net : FirstOrderNetwork V U) (i : V) :
    ¬ net.systemDigraph.Adj (.inl i) (.inl i) := by
  simp [systemDigraph, toStructuredSystem]

/-- For a first-order network with `C = I`, the sole admissible output matrix is `1`. -/
theorem isOutputMatrix_iff_eq_one [DecidableEq V] {net : FirstOrderNetwork V U}
    {C : Matrix V V ℝ} :
    net.toStructuredSystem.IsOutputMatrix C ↔ C = 1 := by
  constructor
  · intro hC
    ext i j
    have hi := hC i j
    simpa [toStructuredSystem, Matrix.one_apply] using hi
  · rintro rfl i j
    simp [Matrix.one_apply]

/-- For a first-order network (where `C = I`), structural output controllability is equivalent to
structural state controllability. -/
theorem isStructurallyOutputControllable_iff_isStructurallyControllable
    [Fintype V] [DecidableEq V] [Fintype U] (net : FirstOrderNetwork V U) :
    net.toStructuredSystem.IsStructurallyOutputControllable ↔
      net.toStructuredSystem.IsStructurallyControllable := by
  constructor
  · rintro ⟨A, B, C, ⟨hAB, hC⟩, hout⟩
    rw [isOutputMatrix_iff_eq_one.mp hC] at hout
    exact ⟨A, B, hAB, isOutputControllable_one_iff_isControllable.mp hout⟩
  · rintro ⟨A, B, hAB, hctrl⟩
    exact ⟨A, B, 1, ⟨hAB, isOutputMatrix_iff_eq_one.mpr rfl⟩,
      isOutputControllable_one_iff_isControllable.mpr hctrl⟩

/-- Input-accessibility of `net`. -/
abbrev IsInputAccessible [DecidableEq V] (net : FirstOrderNetwork V U) : Prop :=
  net.toStructuredSystem.IsInputAccessible

/-- Structural controllability of `net`. -/
abbrev IsStructurallyControllable [Fintype V] [DecidableEq V] [Fintype U]
    (net : FirstOrderNetwork V U) : Prop :=
  net.toStructuredSystem.IsStructurallyControllable

/-- An input-accessible first-order network is an **X-network** if it is not structurally
controllable and there exists a set of stems and elementary cycles covering all state nodes in its
system digraph that exhibits at least one state-only critical intersection (stem-cycle,
cycle-cycle, or distinct-input stems) while no two stems in the cover share an input node. -/
def IsXNetwork [Fintype V] [DecidableEq V] [Fintype U] (net : FirstOrderNetwork V U) : Prop :=
  net.IsInputAccessible ∧ ¬ net.IsStructurallyControllable ∧
    ∃ C : StemCycleCover V U,
      C.stems.Nodup ∧ C.cycles.Nodup ∧
        C.IsValidIn net.systemDigraph ∧ C.CoversAllStates ∧
        C.HasStateOnlyCriticalInter ∧ ¬ C.HasSameInputStems

/-- Definitional unfolding of `FirstOrderNetwork.IsXNetwork`. -/
theorem isXNetwork_def [Fintype V] [DecidableEq V] [Fintype U] (net : FirstOrderNetwork V U) :
    net.IsXNetwork =
      (net.IsInputAccessible ∧ ¬ net.IsStructurallyControllable ∧
        ∃ C : StemCycleCover V U,
          C.stems.Nodup ∧ C.cycles.Nodup ∧
            C.IsValidIn net.systemDigraph ∧ C.CoversAllStates ∧
            C.HasStateOnlyCriticalInter ∧ ¬ C.HasSameInputStems) :=
  rfl

/-- An input-accessible first-order network is a **Y-network** if every set of distinct stems and
elementary cycles covering all state nodes in its system digraph contains two distinct stems
originating from the same input node and never exhibits a stem-cycle, cycle-cycle, or
distinct-input stem intersection. -/
def IsYNetwork [DecidableEq V] (net : FirstOrderNetwork V U) : Prop :=
  net.IsInputAccessible ∧
    ∀ C : StemCycleCover V U,
      C.stems.Nodup → C.cycles.Nodup →
      C.IsValidIn net.systemDigraph → C.CoversAllStates →
        C.HasSameInputStems ∧ ¬ C.HasStateOnlyCriticalInter

/-- Definitional unfolding of `FirstOrderNetwork.IsYNetwork`. -/
theorem isYNetwork_def [DecidableEq V] (net : FirstOrderNetwork V U) :
    net.IsYNetwork =
      (net.IsInputAccessible ∧
        ∀ C : StemCycleCover V U,
          C.stems.Nodup → C.cycles.Nodup →
          C.IsValidIn net.systemDigraph → C.CoversAllStates →
            C.HasSameInputStems ∧ ¬ C.HasStateOnlyCriticalInter) :=
  rfl

end Basic

end FirstOrderNetwork

/-! ### 5. Extended Networks and the Advantage Index `Δ` -/

/-- Flattened state-variable type `Σ i : V, Fin (subsysDim i + 1)` of an extended network where
the `i`-th subsystem has positive order `n̂_i = subsysDim i + 1 ≥ 1`. -/
abbrev ExtState {V : Type*} (subsysDim : V → ℕ) : Type _ :=
  Σ i : V, Fin (subsysDim i + 1)

/-- An extended network modifying the local dynamics of a `FirstOrderNetwork V U`:
- `subsysDim i : ℕ` specifies the local state order `n̂_i = subsysDim i + 1 ≥ 1` of subsystem `i`
  (first-order when `subsysDim i = 0`, higher-order when `subsysDim i ≥ 1`);
- `isHetero i : Bool` specifies whether subsystem `i` has heterogeneous internal dynamics (`true`,
  allowing arbitrary entries in the diagonal block `â_i` as permitted by `intraMask`) or
  homogeneous trivial internal dynamics (`false`, forcing `â_i = 0`);
- `intraMask i r c : Bool` specifies which entries of `â_i` are allowed when `isHetero i = true`;
- `interMask i j r c : Bool` specifies the structured sparsity pattern inside the off-diagonal
  interconnection block `â_{i, j}`, gated by `net.adj j i`;
- `inMask i s r : Bool` specifies the structured sparsity pattern inside the local input column
  `b̂_{i, s}`, gated by `net.inputAdj s i`. -/
structure ExtendedNetwork (V U : Type*) where
  /-- Extra local state dimension `n̂_i - 1` of subsystem `i`, so `n̂_i = subsysDim i + 1 ≥ 1`. -/
  subsysDim : V → ℕ
  /-- `true` if subsystem `i` has heterogeneous internal dynamics, `false` if homogeneous (`0`). -/
  isHetero : V → Bool
  /-- Internal sparsity mask inside `â_i` (active only when `isHetero i = true`). -/
  intraMask : (i : V) → Fin (subsysDim i + 1) → Fin (subsysDim i + 1) → Bool
  /-- Off-diagonal block sparsity mask inside `â_{i, j}` (`i ≠ j`, gated by `net.adj j i`). -/
  interMask : (i j : V) → Fin (subsysDim i + 1) → Fin (subsysDim j + 1) → Bool
  /-- Local input sparsity mask inside `b̂_{i, s}` (gated by `net.inputAdj s i`). -/
  inMask : (i : V) → U → Fin (subsysDim i + 1) → Bool

namespace ExtendedNetwork

section Structure

variable {V U : Type*}

/-- Local order `n̂_i = subsysDim i + 1 ≥ 1` of the `i`-th subsystem in `ext`. -/
def order (ext : ExtendedNetwork V U) (i : V) : ℕ :=
  ext.subsysDim i + 1

@[simp]
theorem order_pos (ext : ExtendedNetwork V U) (i : V) : 0 < ext.order i :=
  Nat.succ_pos _

/-- Subsystem `i` is *higher-order* if `n̂_i > 1` (`subsysDim i ≥ 1`). -/
def isHigherOrder (ext : ExtendedNetwork V U) (i : V) : Bool :=
  decide (1 < ext.order i)

/-- An extended network is *homogeneous* if all subsystems have trivial internal dynamics `â_i = 0`
(`isHetero i = false` for all `i`). -/
def IsHomogeneous (ext : ExtendedNetwork V U) : Prop :=
  ∀ i : V, ext.isHetero i = false

/-- An extended network has *first-order local dynamics* if `n̂_i = 1` (`subsysDim i = 0`) for
every subsystem `i : V`. -/
def IsAllFirstOrder (ext : ExtendedNetwork V U) : Prop :=
  ∀ i : V, ext.subsysDim i = 0

/-- An extended network has *full heterogeneous blocks* when every subsystem marked
`isHetero i = true` allows all entries of its diagonal block `â_i` (including all self-loops). -/
def HasFullHeteroBlocks (ext : ExtendedNetwork V U) : Prop :=
  ∀ i : V, ext.isHetero i = true → ∀ r c, ext.intraMask i r c = true

/-- The structured linear system induced by applying `ext` to an original first-order network
`net`, enforcing all locality and output constraints by construction:
- diagonal block `â_i` (`p.1 = q.1`) is gated by `ext.isHetero p.1 && ext.intraMask p.1 p.2 q.2`;
- off-diagonal block `â_{i, j}` (`p.1 ≠ q.1`) is gated by `net.adj q.1 p.1 && ext.interMask ...`;
- input block `b̂_{i, s}` is gated by `net.inputAdj s p.1 && ext.inMask ...`;
- output block `ĉ_i` (row `i : V` of `Ĉ`) is fixed to `[1]` on subsystem `i` when `n̂_i = 1`, and
  is a generic row supported on subsystem `i`'s state fiber when `n̂_i > 1`. -/
def toStructuredSystem [DecidableEq V] (net : FirstOrderNetwork V U)
    (ext : ExtendedNetwork V U) : StructuredSystem (ExtState ext.subsysDim) U V where
  aMask p q :=
    if h : p.1 = q.1 then
      ext.isHetero p.1 && ext.intraMask p.1 p.2 (h ▸ q.2)
    else
      net.adj q.1 p.1 && ext.interMask p.1 q.1 p.2 q.2
  bMask p s := net.inputAdj s p.1 && ext.inMask p.1 s p.2
  cSpec i :=
    if ext.subsysDim i = 0 then
      OutputRowSpec.fixed fun q ↦ if i = q.1 then 1 else 0
    else
      OutputRowSpec.structured fun q ↦ decide (i = q.1)

/-- System digraph of the extended network `(net, ext)`. -/
abbrev systemDigraph [DecidableEq V] (net : FirstOrderNetwork V U)
    (ext : ExtendedNetwork V U) : Digraph (SystemNode (ExtState ext.subsysDim) U) :=
  (ext.toStructuredSystem net).systemDigraph

/-- State vertex fiber `V_i` associated with the `i`-th subsystem in `ext` (`paper.tex:168`). -/
def subsystemStates (ext : ExtendedNetwork V U) (i : V) : Set (ExtState ext.subsysDim) :=
  {q | q.1 = i}

@[simp]
theorem mem_subsystemStates_iff (ext : ExtendedNetwork V U) (i : V)
    (q : ExtState ext.subsysDim) :
    q ∈ ext.subsystemStates i ↔ q.1 = i :=
  Iff.rfl

/-- Subsystem state vertex sets `V_i` and `V_j` are disjoint for `i ≠ j` (`paper.tex:168`). -/
theorem subsystemStates_disjoint (ext : ExtendedNetwork V U) {i j : V} (hij : i ≠ j) :
    Disjoint (ext.subsystemStates i) (ext.subsystemStates j) :=
  Set.disjoint_left.mpr fun _ hqi hqj ↦ hij (hqi.symm.trans hqj)

/-- Induced subsystem digraph `G_i(Σ̂) = (V_i ∪ U, E_i)` of the `i`-th subsystem (`paper.tex:168`):
intra-subsystem edges within `V_i` together with input edges from `U` into `V_i`. -/
def subsystemDigraph [DecidableEq V] (net : FirstOrderNetwork V U)
    (ext : ExtendedNetwork V U) (i : V) :
    Digraph (SystemNode (ExtState ext.subsysDim) U) where
  Adj w₁ w₂ :=
    (ext.systemDigraph net).Adj w₁ w₂ ∧
      match w₁, w₂ with
      | .inl p, .inl q => p.1 = i ∧ q.1 = i
      | .inr _, .inl q => q.1 = i
      | _, .inr _ => False

/-- Every edge of `ext.subsystemDigraph net i` is an edge of `ext.systemDigraph net`. -/
theorem subsystemDigraph_adj_imp [DecidableEq V] (net : FirstOrderNetwork V U)
    (ext : ExtendedNetwork V U) (i : V)
    {w₁ w₂ : SystemNode (ExtState ext.subsysDim) U}
    (h : (ext.subsystemDigraph net i).Adj w₁ w₂) :
    (ext.systemDigraph net).Adj w₁ w₂ :=
  h.1

/-- Subsystem edge sets `E_i` and `E_j` are disjoint for `i ≠ j` (`paper.tex:168`). -/
theorem subsystemDigraph_adj_disjoint [DecidableEq V] (net : FirstOrderNetwork V U)
    (ext : ExtendedNetwork V U) {i j : V} (hij : i ≠ j)
    (w₁ w₂ : SystemNode (ExtState ext.subsysDim) U) :
    ¬ ((ext.subsystemDigraph net i).Adj w₁ w₂ ∧
        (ext.subsystemDigraph net j).Adj w₁ w₂) := by
  rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
  cases w₁ <;> cases w₂
  · exact hij (hi.2.symm.trans hj.2)
  · exact hi
  · exact hij (hi.symm.trans hj)
  · exact hi

/-- Structural controllability of the extended network `(net, ext)`. -/
abbrev IsStructurallyControllable [Fintype V] [DecidableEq V] [Fintype U]
    (net : FirstOrderNetwork V U) (ext : ExtendedNetwork V U) : Prop :=
  (ext.toStructuredSystem net).IsStructurallyControllable

/-- Structural output controllability of the extended network `(net, ext)`. -/
abbrev IsStructurallyOutputControllable [Fintype V] [DecidableEq V] [Fintype U]
    (net : FirstOrderNetwork V U) (ext : ExtendedNetwork V U) : Prop :=
  (ext.toStructuredSystem net).IsStructurallyOutputControllable

/-- Canonical full row-rank (`rank Ĉ = |V|`) output matrix realization picking coordinate `0` on
each subsystem fiber. -/
def unitFirstCoordOutput [DecidableEq V] (ext : ExtendedNetwork V U) :
    Matrix V (ExtState ext.subsysDim) ℝ :=
  Matrix.of fun i q ↦ if i = q.1 ∧ q.2.1 = 0 then 1 else 0

theorem isOutputMatrix_unitFirstCoordOutput [DecidableEq V] (net : FirstOrderNetwork V U)
    (ext : ExtendedNetwork V U) :
    (ext.toStructuredSystem net).IsOutputMatrix ext.unitFirstCoordOutput := by
  intro i
  simp only [toStructuredSystem]
  split_ifs with h0
  · intro q
    rcases q with ⟨j, ⟨r, hr⟩⟩
    by_cases hij : i = j
    · subst hij
      have hr0 : r = 0 := by omega
      simp [unitFirstCoordOutput, hr0]
    · simp [unitFirstCoordOutput, hij]
  · intro q hq
    have hij : i ≠ q.1 := by simpa using hq
    simp [unitFirstCoordOutput, hij]

theorem mul_transpose_unitFirstCoordOutput [Fintype V] [DecidableEq V]
    (ext : ExtendedNetwork V U) :
    ext.unitFirstCoordOutput * ext.unitFirstCoordOutput.transpose = (1 : Matrix V V ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (⟨i, ⟨0, Nat.succ_pos _⟩⟩ : ExtState ext.subsysDim)]
    · simp [unitFirstCoordOutput]
    · rintro ⟨j, ⟨r, hr⟩⟩ _ hne
      by_cases hij : i = j
      · subst hij
        have hr0 : r ≠ 0 := fun h0 ↦ hne (by subst h0; rfl)
        simp [unitFirstCoordOutput, hr0]
      · simp [unitFirstCoordOutput, hij]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · simp only [Matrix.one_apply, hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hiq : i = q.1
    · have hjq : j ≠ q.1 := fun h ↦ hij (hiq.trans h.symm)
      simp [unitFirstCoordOutput, hjq]
    · simp [unitFirstCoordOutput, hiq]

theorem rank_unitFirstCoordOutput [Fintype V] [DecidableEq V] (ext : ExtendedNetwork V U) :
    ext.unitFirstCoordOutput.rank = Fintype.card V := by
  apply le_antisymm
  · rw [Matrix.rank]
    exact (Submodule.finrank_le _).trans (by simp)
  · have h1 : (1 : Matrix V V ℝ).rank ≤ ext.unitFirstCoordOutput.rank := by
      rw [← ext.mul_transpose_unitFirstCoordOutput]
      exact Matrix.rank_mul_le_left _ _
    simpa [Matrix.rank_one] using h1

/-- If the extended network `(net, ext)` is structurally (state) controllable, then it is
structurally output controllable. -/
theorem isStructurallyOutputControllable_of_isStructurallyControllable
    [Fintype V] [DecidableEq V] [Fintype U] {net : FirstOrderNetwork V U}
    {ext : ExtendedNetwork V U} (hctrl : ext.IsStructurallyControllable net) :
    ext.IsStructurallyOutputControllable net := by
  obtain ⟨A, B, hAB, hAB_ctrl⟩ := hctrl
  refine ⟨A, B, ext.unitFirstCoordOutput,
    ⟨hAB, ext.isOutputMatrix_unitFirstCoordOutput net⟩, ?_⟩
  rw [isOutputControllable_iff, Matrix.rank, ← outputControllabilitySubspace_def,
    outputControllabilitySubspace_eq_map,
    (Matrix.controllabilityRank_eq_card_iff_subspace_eq_top A B).mp
      ((Matrix.controllabilityRank_eq_card_iff_isControllable A B).mpr hAB_ctrl),
    Submodule.map_top]
  exact ext.rank_unitFirstCoordOutput

/-- If the extended network `(net, ext)` is structurally output controllable, then the generic
dimension of its controllable subspace is at least `|V|`. -/
theorem card_le_genericControllabilityDim_of_isStructurallyOutputControllable
    [Fintype V] [DecidableEq V] [Fintype U] {net : FirstOrderNetwork V U}
    {ext : ExtendedNetwork V U} (hout : ext.IsStructurallyOutputControllable net) :
    Fintype.card V ≤ (ext.toStructuredSystem net).genericControllabilityDim := by
  obtain ⟨A, B, C, ⟨hAB, -⟩, hABC⟩ := hout
  calc
    Fintype.card V = outputControllabilityRank A B C := hABC.symm
    _ ≤ min C.rank (Matrix.controllabilityRank A B) := outputControllabilityRank_le_min A B C
    _ ≤ Matrix.controllabilityRank A B := min_le_right _ _
    _ ≤ (ext.toStructuredSystem net).genericControllabilityDim :=
        StructuredSystem.controllabilityRank_le_genericControllabilityDim hAB

/-- Number `Ŝ` of subsystems in `ext` replaced with higher-order dynamics (`n̂_i > 1`). -/
def higherOrderCount [Fintype V] (ext : ExtendedNetwork V U) : ℕ :=
  (Finset.univ.filter fun i : V ↦ 0 < ext.subsysDim i).card

/-- Number of subsystems in `ext` endowed with heterogeneous internal dynamics
(`isHetero i = true`). -/
def heteroCount [Fintype V] (ext : ExtendedNetwork V U) : ℕ :=
  (Finset.univ.filter fun i : V ↦ ext.isHetero i = true).card

/-- Number of subsystems in `ext` replaced with *higher-order heterogeneous* dynamics
(`n̂_i > 1` and `isHetero i = true`). -/
def higherOrderHeteroCount [Fintype V] (ext : ExtendedNetwork V U) : ℕ :=
  (Finset.univ.filter fun i : V ↦ 0 < ext.subsysDim i ∧ ext.isHetero i = true).card

/-- Maximum subsystem order `n̂_M = max_i n̂_i` in `ext`. -/
def maxOrder [Fintype V] (ext : ExtendedNetwork V U) : ℕ :=
  Finset.univ.sup ext.order

theorem order_le_maxOrder [Fintype V] (ext : ExtendedNetwork V U) (i : V) :
    ext.order i ≤ ext.maxOrder :=
  Finset.le_sup (f := ext.order) (Finset.mem_univ i)

theorem maxOrder_pos [Fintype V] [Nonempty V] (ext : ExtendedNetwork V U) :
    0 < ext.maxOrder := by
  inhabit V
  exact (ext.order_pos default).trans_le (ext.order_le_maxOrder default)

end Structure

end ExtendedNetwork

section AdvantageIndex

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]

/-- Predicate that `k` subsystems suffice for a first-order heterogeneous extension of `net` to
achieve structural output controllability. -/
def FirstOrderNetwork.HasFirstOrderHeteroExtensionOfSize (net : FirstOrderNetwork V U)
    (k : ℕ) : Prop :=
  ∃ ext : ExtendedNetwork V U,
    ext.IsAllFirstOrder ∧ ext.heteroCount = k ∧ ext.IsStructurallyOutputControllable net

/-- Minimum number `S` of subsystems where first-order heterogeneous internal dynamics must be
introduced to make `net` structurally output controllable. -/
noncomputable def FirstOrderNetwork.minFirstOrderHeteroCount (net : FirstOrderNetwork V U) : ℕ :=
  sInf {k : ℕ | net.HasFirstOrderHeteroExtensionOfSize k}

/-- Advantage index `Δ = (S : ℤ) - (Ŝ : ℤ)` of employing higher-order local dynamics over
heterogeneous first-order local dynamics, valued in `ℤ` so no truncated subtraction occurs. -/
noncomputable def advantageDelta (net : FirstOrderNetwork V U) (ext : ExtendedNetwork V U) : ℤ :=
  (net.minFirstOrderHeteroCount : ℤ) - (ext.higherOrderCount : ℤ)

/-- Definitional unfolding of `advantageDelta`. -/
theorem advantageDelta_def (net : FirstOrderNetwork V U) (ext : ExtendedNetwork V U) :
    advantageDelta net ext =
      (net.minFirstOrderHeteroCount : ℤ) - (ext.higherOrderCount : ℤ) :=
  rfl

end AdvantageIndex

end Papers.arxiv_2504_17417
