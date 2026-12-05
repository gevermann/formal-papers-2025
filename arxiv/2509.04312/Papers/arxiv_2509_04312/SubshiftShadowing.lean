module

/- Source paper attribution (adapted work):
   Adapted from: Jonathan Meddaugh and Elyssa Stephens,
   "Shadowing with small diameter sets of bounded cardinality",
   arXiv:2509.04312 (v1), https://arxiv.org/abs/2509.04312v1.
   Copyright (c) 2025 Jonathan Meddaugh and Elyssa Stephens. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2509_04312.Preliminaries
public import Papers.arxiv_2509_04312.SoficPresentations
public import Papers.arxiv_2509_04312.SymbolicPreliminaries

/-!
# Neighborhood $2$-Shadowing in Subshifts of Quasi-Finite Type and Mixing Sofic Subshifts

This module formalizes the positive neighborhood $2$-shadowing theorems for two-sided (`Subshift A
ℤ`) and one-sided (`Subshift A ℕ`) subshifts in Jonathan Meddaugh and Elyssa Stephens,
*"Shadowing with small diameter sets of bounded cardinality"* (`arXiv:2509.04312v1`, Section 3):

1. **Subshifts of quasi-finite type and SFT overlap counterexamples**:
   `Subshift.IsQuasiFiniteTypeNumberZ`, `Subshift.IsQuasiFiniteTypeZ`,
   `Subshift.IsQuasiFiniteTypeNumberNat`, and `Subshift.IsQuasiFiniteTypeNat`, together with the
   implications from mixing numbers (`HasMixingNumberZ.isQuasiFiniteTypeZ`,
   `HasMixingNumberNat.isQuasiFiniteTypeNat`) and from subshifts of finite type
   (`IsOfFiniteType.isQuasiFiniteTypeZ`, `IsOfFiniteType.isQuasiFiniteTypeNat`), plus the $2$-step
   binary SFTs `no101SubshiftZ` and `no101SubshiftNat` refuting the transposed suffix-overlap
   variant (`not_exists_suffix_overlap_no101SubshiftZ`,
   `not_exists_suffix_overlap_no101SubshiftNat`).
2. **Neighborhood $2$-shadowing for subshifts of quasi-finite type**: every two-sided subshift of
   quasi-finite type over a discrete alphabet has two-sided (and hence forward) neighborhood
   $2$-shadowing, and every one-sided subshift of quasi-finite type over a discrete alphabet has
   forward neighborhood $2$-shadowing, both in the canonical cylinder metrics and in any
   topology-compatible `MetricSpace` when the alphabet is compact (in particular, finite).
3. **Subshifts with mixing numbers and mixing sofic subshifts**: every subshift with a mixing
   number—and in particular every topologically mixing sofic subshift—has neighborhood
   $2$-shadowing (two-sided on `ℤ`, forward on `ℕ`).

## Main declarations

* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.IsQuasiFiniteTypeNumberZ`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.IsQuasiFiniteTypeZ`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.IsQuasiFiniteTypeNumberNat`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.IsQuasiFiniteTypeNat`: quasi-finite
  type numbers and subshifts of quasi-finite type on `ℤ` and `ℕ`.
* `Subshift.IsMixingNumberZ.isQuasiFiniteTypeNumberZ`,
  `Subshift.HasMixingNumberZ.isQuasiFiniteTypeZ`,
  `Subshift.IsMixingNumberNat.isQuasiFiniteTypeNumberNat`,
  `Subshift.HasMixingNumberNat.isQuasiFiniteTypeNat`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.IsOfFiniteType.isQuasiFiniteTypeZ`,
  `Subshift.IsOfFiniteType.isQuasiFiniteTypeNat`:
  subshifts with mixing numbers and subshifts of finite type are of quasi-finite type.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101PatternZ`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftZ`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.mem_no101SubshiftZ_iff`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftZ_isOfFiniteType`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftZ_nonempty`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftZ_nontrivial`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.not_exists_suffix_overlap_no101SubshiftZ`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101PatternNat`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftNat`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.mem_no101SubshiftNat_iff`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftNat_isOfFiniteType`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftNat_nonempty`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.no101SubshiftNat_nontrivial`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.not_exists_suffix_overlap_no101SubshiftNat`:
  two-sided and forward $2$-step binary SFTs forbidding `101` (`[true, false, true]`), their
  finite-type, nonemptiness, and nontriviality proofs, and counterexamples to the transposed
  suffix-overlap condition.
* `Subshift.IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two`,
  `Subshift.IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric`,
  `Subshift.IsQuasiFiniteTypeZ.hasNeighborhoodNShadowing_two`,
  `Subshift.IsQuasiFiniteTypeZ.hasNeighborhoodNShadowing_two_of_metric`,
  `Subshift.IsQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two`,
  `Subshift.IsQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two_of_metric`:
  neighborhood $2$-shadowing for two-sided and forward subshifts of quasi-finite type.
* `Subshift.HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two`,
  `Subshift.HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric`,
  `Subshift.HasMixingNumberZ.hasNeighborhoodNShadowing_two`,
  `Subshift.IsSofic.hasTwoSidedNeighborhoodNShadowing_two_of_isTopologicallyMixing`,
  `Subshift.HasMixingNumberNat.hasNeighborhoodNShadowing_two`,
  `Subshift.HasMixingNumberNat.hasNeighborhoodNShadowing_two_of_metric`,
  `Subshift.IsSofic.hasNeighborhoodNShadowing_two_of_isTopologicallyMixing`:
  neighborhood $2$-shadowing for subshifts with mixing numbers and mixing sofic subshifts.

## Source correspondence

Corresponds to `ShadowingBySmallSetsOfBoundedCardinality.tex`
(`arXiv:2509.04312v1`), Section 3, inside namespace
`Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`:
* Theorem 3.2 (`\label{twosidedmixing}`, lines 269–296):
  `HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two`,
  `HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric`,
  `HasMixingNumberZ.hasNeighborhoodNShadowing_two`,
  `IsSofic.hasTwoSidedNeighborhoodNShadowing_two_of_isTopologicallyMixing`.
* Theorem 3.3 (`\label{Prop:SoficForwardNSHadow}`, lines 301–303):
  `HasMixingNumberNat.hasNeighborhoodNShadowing_two`,
  `HasMixingNumberNat.hasNeighborhoodNShadowing_two_of_metric`,
  `IsSofic.hasNeighborhoodNShadowing_two_of_isTopologicallyMixing`.
* Section 3, line 331 (SFT word-overlap characterization): `no101PatternZ`, `no101SubshiftZ`,
  `mem_no101SubshiftZ_iff`, `no101SubshiftZ_isOfFiniteType`, `no101SubshiftZ_nonempty`,
  `no101SubshiftZ_nontrivial`, `not_exists_suffix_overlap_no101SubshiftZ`, `no101PatternNat`,
  `no101SubshiftNat`, `mem_no101SubshiftNat_iff`, `no101SubshiftNat_isOfFiniteType`,
  `no101SubshiftNat_nonempty`, `no101SubshiftNat_nontrivial`,
  `not_exists_suffix_overlap_no101SubshiftNat` (counterexamples to the literal transposed
  suffix-overlap condition; intended overlap condition proved in `SymbolicPreliminaries.lean`).
* Definition 3.5 and line 337 observations (lines 333–337):
  `IsQuasiFiniteTypeNumberZ`, `IsQuasiFiniteTypeZ`, `IsQuasiFiniteTypeNumberNat`,
  `IsQuasiFiniteTypeNat`, `IsMixingNumberZ.isQuasiFiniteTypeNumberZ`,
  `HasMixingNumberZ.isQuasiFiniteTypeZ`, `IsMixingNumberNat.isQuasiFiniteTypeNumberNat`,
  `HasMixingNumberNat.isQuasiFiniteTypeNat`, `IsOfFiniteType.isQuasiFiniteTypeZ`,
  `IsOfFiniteType.isQuasiFiniteTypeNat`.
* Theorem 3.7 (`\label{thm:semifinitetype}`, lines 363–399):
  `IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two`,
  `IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric`,
  `IsQuasiFiniteTypeZ.hasNeighborhoodNShadowing_two`,
  `IsQuasiFiniteTypeZ.hasNeighborhoodNShadowing_two_of_metric`,
  `IsQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two`,
  `IsQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two_of_metric`.

## Formalization notes

* In Section 3 (line 331), the recalled word-overlap characterization of subshifts of finite type
  transposes $v$ and $w$, stating $uv, vw \in \mathcal{B}(X)$ with $w \in \mathcal{B}_n(X)$ and
  $n \ge M \implies uvw \in \mathcal{B}(X)$ instead of $uw, wv \in \mathcal{B}(X) \implies uwv \in
  \mathcal{B}(X)$ (contrast Definition 3.5 on lines 333–335, where $w \in \mathcal{B}_n(X)$ is the
  middle word). Placing the length threshold $n \ge M$ on the suffix $w$ rather than the overlap
  word makes the implication false already on the nonempty nontrivial $2$-step binary SFT forbidding
  `101` (`u = 1`, `v = 0`, `w = 10^{M-1}`), as established in
  `not_exists_suffix_overlap_no101SubshiftZ` and `not_exists_suffix_overlap_no101SubshiftNat`; the
  intended characterization is formalized in `Subshift.isOfFiniteType_iff_exists_overlapZ` and
  `Subshift.isOfFiniteType_iff_exists_overlapNat` in `SymbolicPreliminaries.lean`.
* In the proofs of Theorem 3.2 (`\label{twosidedmixing}`, line 285) and Theorem 3.7
  (`\label{thm:semifinitetype}`, line 377), $R_i = (6j - 2)N$ is a typographical index slip for
  $R_j = (6j - 2)N$, and on line 389 the prefix $c_{[L_{j+1}-N, L_j]}$ before
  $c_{(L_{j+1}, L_j-N)}$ is a typographical slip for $c_{[L_{j+1}-N, L_{j+1}]}$ (as written on
  line 380).
* In Theorem 3.7 (`\label{thm:semifinitetype}`, lines 392, 394, and 396), the half-open intervals
  $[N + R_j, R_{j+1})$, $(L_{j+1}, L_j - N]$, $[N + T_j, T_{j+1})$, and $(S_{j+1}, S_j - N]$ should
  be the open intervals $(N + R_j, R_{j+1})$, $(L_{j+1}, L_j - N)$, $(N + T_j, T_{j+1})$, and
  $(S_{j+1}, S_j - N)$ because the inserted bridge words $w_j, u_j \in \mathcal{B}_{N+1}(X)$
  overwrite the boundary coordinates $R_j, \dots, N + R_j$ and $L_j - N, \dots, L_j$ (and similarly
  for $T_j$ and $S_j$), and line 394 uses $N + 1 > M$ just as on line 388 (not $N > M$). Because
  $\mathbb{Z} \setminus \bigcup_{m \in \mathbb{Z}} ((6m - 4)N, (6m + 1)N) =
  \bigcup_{m \in \mathbb{Z}} [(6m + 1)N, (6m + 2)N]$, every open window $(i - N, i + N)$ is still
  contained in either $((6m - 4)N, (6m + 1)N)$ or $((6m - 1)N, (6m + 4)N)$.
-/

@[expose] public section

namespace Papers.arxiv_2509_04312.SymbolicDynamics.FullShift

open _root_.SymbolicDynamics.FullShift

namespace Subshift

/-! ### 1. Subshifts of quasi-finite type -/

section QuasiFiniteTypeDefs

variable {A : Type*} [TopologicalSpace A]

/-- A positive integer `M` is a **subshift of quasi-finite type number** for `X : Subshift A ℤ` if
for all `u, v ∈ X.languageZ`, `n ≥ M`, and `w ∈ X.wordsOfLengthZ n` such that both `u ++ w` and
`w ++ v` belong to `X.languageZ`, there exists `z ∈ X.wordsOfLengthZ n` with
`u ++ z ++ v ∈ X.languageZ`. -/
def IsQuasiFiniteTypeNumberZ (X : Subshift A ℤ) (M : ℕ) : Prop :=
  0 < M ∧ ∀ u ∈ (Subshift.languageZ X), ∀ v ∈ (Subshift.languageZ X), ∀ n ≥ M, ∀ w ∈
      (Subshift.wordsOfLengthZ X) n,
    u ++ w ∈ (Subshift.languageZ X) → w ++ v ∈ (Subshift.languageZ X) →
      ∃ z ∈ (Subshift.wordsOfLengthZ X) n, u ++ z ++ v ∈ (Subshift.languageZ X)

/-- Definitional expansion of `Subshift.IsQuasiFiniteTypeNumberZ`. -/
theorem isQuasiFiniteTypeNumberZ_def (X : Subshift A ℤ) (M : ℕ) :
    (Subshift.IsQuasiFiniteTypeNumberZ X) M =
      (0 < M ∧ ∀ u ∈ (Subshift.languageZ X), ∀ v ∈ (Subshift.languageZ X), ∀ n ≥ M, ∀ w ∈
          (Subshift.wordsOfLengthZ X) n,
        u ++ w ∈ (Subshift.languageZ X) → w ++ v ∈ (Subshift.languageZ X) →
          ∃ z ∈ (Subshift.wordsOfLengthZ X) n, u ++ z ++ v ∈ (Subshift.languageZ X)) := rfl

@[simp, grind =] theorem isQuasiFiniteTypeNumberZ_iff {X : Subshift A ℤ} {M : ℕ} :
    (Subshift.IsQuasiFiniteTypeNumberZ X) M ↔
      0 < M ∧ ∀ u ∈ (Subshift.languageZ X), ∀ v ∈ (Subshift.languageZ X), ∀ n ≥ M, ∀ w ∈
          (Subshift.wordsOfLengthZ X) n,
        u ++ w ∈ (Subshift.languageZ X) → w ++ v ∈ (Subshift.languageZ X) →
          ∃ z ∈ (Subshift.wordsOfLengthZ X) n, u ++ z ++ v ∈ (Subshift.languageZ X) := Iff.rfl

/-- A two-sided subshift `X : Subshift A ℤ` is a **subshift of quasi-finite type** if it admits a
subshift of quasi-finite type number `M`. -/
def IsQuasiFiniteTypeZ (X : Subshift A ℤ) : Prop := ∃ M : ℕ, (Subshift.IsQuasiFiniteTypeNumberZ X) M

/-- Definitional expansion of `Subshift.IsQuasiFiniteTypeZ`. -/
theorem isQuasiFiniteTypeZ_def (X : Subshift A ℤ) :
    (Subshift.IsQuasiFiniteTypeZ X) = ∃ M : ℕ, (Subshift.IsQuasiFiniteTypeNumberZ X) M := rfl

@[simp, grind =] theorem isQuasiFiniteTypeZ_iff {X : Subshift A ℤ} :
    (Subshift.IsQuasiFiniteTypeZ X) ↔ ∃ M : ℕ, (Subshift.IsQuasiFiniteTypeNumberZ X) M := Iff.rfl

/-- A positive integer `M` is a **subshift of quasi-finite type number** for `X : Subshift A ℕ` if
for all `u, v ∈ X.languageNat`, `n ≥ M`, and `w ∈ X.wordsOfLengthNat n` such that both `u ++ w` and
`w ++ v` belong to `X.languageNat`, there exists `z ∈ X.wordsOfLengthNat n` with
`u ++ z ++ v ∈ X.languageNat`. -/
def IsQuasiFiniteTypeNumberNat (X : Subshift A ℕ) (M : ℕ) : Prop :=
  0 < M ∧ ∀ u ∈ (Subshift.languageNat X), ∀ v ∈ (Subshift.languageNat X), ∀ n ≥ M, ∀ w ∈
      (Subshift.wordsOfLengthNat X) n,
    u ++ w ∈ (Subshift.languageNat X) → w ++ v ∈ (Subshift.languageNat X) →
      ∃ z ∈ (Subshift.wordsOfLengthNat X) n, u ++ z ++ v ∈ (Subshift.languageNat X)

/-- Definitional expansion of `Subshift.IsQuasiFiniteTypeNumberNat`. -/
theorem isQuasiFiniteTypeNumberNat_def (X : Subshift A ℕ) (M : ℕ) :
    (Subshift.IsQuasiFiniteTypeNumberNat X) M =
      (0 < M ∧ ∀ u ∈ (Subshift.languageNat X), ∀ v ∈ (Subshift.languageNat X), ∀ n ≥ M, ∀ w ∈
          (Subshift.wordsOfLengthNat X) n,
        u ++ w ∈ (Subshift.languageNat X) → w ++ v ∈ (Subshift.languageNat X) →
          ∃ z ∈ (Subshift.wordsOfLengthNat X) n, u ++ z ++ v ∈ (Subshift.languageNat X)) := rfl

@[simp, grind =] theorem isQuasiFiniteTypeNumberNat_iff {X : Subshift A ℕ} {M : ℕ} :
    (Subshift.IsQuasiFiniteTypeNumberNat X) M ↔
      0 < M ∧ ∀ u ∈ (Subshift.languageNat X), ∀ v ∈ (Subshift.languageNat X), ∀ n ≥ M, ∀ w ∈
          (Subshift.wordsOfLengthNat X) n,
        u ++ w ∈ (Subshift.languageNat X) → w ++ v ∈ (Subshift.languageNat X) →
          ∃ z ∈ (Subshift.wordsOfLengthNat X) n, u ++ z ++ v ∈ (Subshift.languageNat X) := Iff.rfl

/-- A forward subshift `X : Subshift A ℕ` is a **subshift of quasi-finite type** if it admits a
subshift of quasi-finite type number `M`. -/
def IsQuasiFiniteTypeNat (X : Subshift A ℕ) : Prop := ∃ M : ℕ,
    (Subshift.IsQuasiFiniteTypeNumberNat X) M

/-- Definitional expansion of `Subshift.IsQuasiFiniteTypeNat`. -/
theorem isQuasiFiniteTypeNat_def (X : Subshift A ℕ) :
    (Subshift.IsQuasiFiniteTypeNat X) = ∃ M : ℕ, (Subshift.IsQuasiFiniteTypeNumberNat X) M := rfl

@[simp, grind =] theorem isQuasiFiniteTypeNat_iff {X : Subshift A ℕ} :
    (Subshift.IsQuasiFiniteTypeNat X) ↔ ∃ M : ℕ, (Subshift.IsQuasiFiniteTypeNumberNat X) M :=
        Iff.rfl

/-- Every mixing number for `X : Subshift A ℤ` is a subshift of quasi-finite type number for `X`. -/
theorem IsMixingNumberZ.isQuasiFiniteTypeNumberZ {X : Subshift A ℤ} {M : ℕ}
    (hM : (Subshift.IsMixingNumberZ X) M) : (Subshift.IsQuasiFiniteTypeNumberZ X) M :=
  let ⟨hpos, hmix⟩ := isMixingNumberZ_iff.mp hM
  ⟨hpos, fun u hu v hv n hn _ _ _ _ ↦ hmix u hu v hv n hn⟩

/-- Every two-sided subshift with a mixing number is a subshift of quasi-finite type. -/
theorem HasMixingNumberZ.isQuasiFiniteTypeZ {X : Subshift A ℤ} (hX : (Subshift.HasMixingNumberZ
    X)) :
    (Subshift.IsQuasiFiniteTypeZ X) :=
  let ⟨M, hM⟩ := hasMixingNumberZ_iff.mp hX
  ⟨M, hM.isQuasiFiniteTypeNumberZ⟩

/-- Every mixing number for `X : Subshift A ℕ` is a subshift of quasi-finite type number for `X`. -/
theorem IsMixingNumberNat.isQuasiFiniteTypeNumberNat {X : Subshift A ℕ} {M : ℕ}
    (hM : (Subshift.IsMixingNumberNat X) M) : (Subshift.IsQuasiFiniteTypeNumberNat X) M :=
  let ⟨hpos, hmix⟩ := isMixingNumberNat_iff.mp hM
  ⟨hpos, fun u hu v hv n hn _ _ _ _ ↦ hmix u hu v hv n hn⟩

/-- Every forward subshift with a mixing number is a subshift of quasi-finite type. -/
theorem HasMixingNumberNat.isQuasiFiniteTypeNat {X : Subshift A ℕ} (hX :
    (Subshift.HasMixingNumberNat X)) :
    (Subshift.IsQuasiFiniteTypeNat X) :=
  let ⟨M, hM⟩ := hasMixingNumberNat_iff.mp hX
  ⟨M, hM.isQuasiFiniteTypeNumberNat⟩

end QuasiFiniteTypeDefs

section SFTIsQuasiFiniteType

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]

/-- Over a finite inhabited discrete alphabet, every two-sided subshift of finite type is a
subshift of quasi-finite type. -/
theorem IsOfFiniteType.isQuasiFiniteTypeZ {X : Subshift A ℤ} (hX : X.IsOfFiniteType) :
    (Subshift.IsQuasiFiniteTypeZ X) := by
  obtain ⟨M, hM, hover⟩ := (Subshift.isOfFiniteType_iff_exists_overlapZ X).mp hX
  exact ⟨M, hM, fun u hu v hv n hn w hw huw hwv ↦ ⟨w, hw, hover u hu v hv n hn w hw huw hwv⟩⟩

/-- Over a finite inhabited discrete alphabet, every forward subshift of finite type is a subshift
of quasi-finite type. -/
theorem IsOfFiniteType.isQuasiFiniteTypeNat {X : Subshift A ℕ} (hX : X.IsOfFiniteType) :
    (Subshift.IsQuasiFiniteTypeNat X) := by
  obtain ⟨M, hM, hover⟩ := (Subshift.isOfFiniteType_iff_exists_overlapNat X).mp hX
  exact ⟨M, hM, fun u hu v hv n hn w hw huw hwv ↦ ⟨w, hw, hover u hu v hv n hn w hw huw hwv⟩⟩

end SFTIsQuasiFiniteType

end Subshift

section No101SubshiftCounterexample

/-- The forbidden three-letter pattern `101` (`[true, false, true]`) on `{0, 1, 2} ⊆ ℤ`. -/
def no101PatternZ : Pattern Bool ℤ where
  config k := decide (k = 0 ∨ k = 2)
  support := {0, 1, 2}
  condition k hk := decide_eq_false fun h ↦ hk (by rcases h with rfl | rfl <;> simp)

/-- Definitional expansion of `no101PatternZ`. -/
theorem no101PatternZ_def :
    no101PatternZ = ⟨fun k ↦ decide (k = 0 ∨ k = 2), {0, 1, 2}, no101PatternZ.condition⟩ := rfl

@[simp, grind =] theorem no101PatternZ_support :
    no101PatternZ.support = ({0, 1, 2} : Finset ℤ) := rfl

@[simp, grind =] theorem no101PatternZ_config (k : ℤ) :
    no101PatternZ.config k = decide (k = 0 ∨ k = 2) := rfl

/-- The two-sided $2$-step binary subshift of finite type on `ℤ → Bool` forbidding the word `101`
(`[true, false, true]`). -/
def no101SubshiftZ : Subshift Bool ℤ :=
  Subshift.ofForbidden {no101PatternZ}

/-- Definitional expansion of `no101SubshiftZ`. -/
theorem no101SubshiftZ_def :
    no101SubshiftZ = Subshift.ofForbidden {no101PatternZ} := rfl

/-- A configuration `x : ℤ → Bool` belongs to `no101SubshiftZ` if and only if no three consecutive
coordinates equal `true, false, true`. -/
@[simp, grind =] theorem mem_no101SubshiftZ_iff {x : ℤ → Bool} :
    x ∈ no101SubshiftZ ↔ ∀ k : ℤ, ¬ (x k = true ∧ x (k + 1) = false ∧ x (k + 2) = true) := by
  simp only [no101SubshiftZ, Subshift.mem_ofForbidden_iff, Set.mem_singleton_iff, forall_eq,
    Pattern.occursInAt_iff, no101PatternZ_support, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, add_zero, no101PatternZ_config]
  rfl

/-- `no101SubshiftZ` is a two-sided subshift of finite type. -/
theorem no101SubshiftZ_isOfFiniteType : no101SubshiftZ.IsOfFiniteType :=
  ⟨{no101PatternZ}, by simp [no101SubshiftZ_def]⟩

/-- `no101SubshiftZ` is nonempty as a set of configurations. -/
theorem no101SubshiftZ_nonempty : (no101SubshiftZ : Set (ℤ → Bool)).Nonempty :=
  ⟨fun _ ↦ false, mem_no101SubshiftZ_iff.mpr fun _ ⟨h, _⟩ ↦ Bool.noConfusion h⟩

/-- `no101SubshiftZ` contains at least two distinct configurations (`false` and `true`). -/
theorem no101SubshiftZ_nontrivial : Nontrivial no101SubshiftZ :=
  ⟨⟨fun _ ↦ false, mem_no101SubshiftZ_iff.mpr fun _ ⟨h, _⟩ ↦ Bool.noConfusion h⟩,
    ⟨fun _ ↦ true, mem_no101SubshiftZ_iff.mpr fun _ ⟨_, h, _⟩ ↦ Bool.noConfusion h⟩,
    fun h ↦ Bool.noConfusion (congrFun (congrArg Subtype.val h) 0)⟩

/-- For the two-sided $2$-step subshift of finite type `no101SubshiftZ`, there is no positive
threshold `M` such that whenever `u, v ∈ no101SubshiftZ.languageZ`, `n ≥ M`,
`w ∈ no101SubshiftZ.wordsOfLengthZ n`, and both `u ++ v` and `v ++ w` belong to
`no101SubshiftZ.languageZ`, the concatenation `u ++ v ++ w` belongs to
`no101SubshiftZ.languageZ`. -/
theorem not_exists_suffix_overlap_no101SubshiftZ :
    ¬ ∃ M > 0, ∀ u ∈ (Subshift.languageZ no101SubshiftZ), ∀ v ∈ (Subshift.languageZ no101SubshiftZ),
      ∀ n ≥ M, ∀ w ∈ (Subshift.wordsOfLengthZ no101SubshiftZ) n,
        u ++ v ∈ (Subshift.languageZ no101SubshiftZ) → v ++ w ∈ (Subshift.languageZ
            no101SubshiftZ) →
          u ++ v ++ w ∈ (Subshift.languageZ no101SubshiftZ) := by
  rintro ⟨M, hM, hover⟩
  let x : ℤ → Bool := fun k ↦ decide (k = 0)
  have hx : x ∈ no101SubshiftZ := mem_no101SubshiftZ_iff.mpr fun k ⟨hk0, _, hk2⟩ ↦ by
    have h0 : k = 0 := of_decide_eq_true hk0
    have h2 : k + 2 = 0 := of_decide_eq_true hk2
    omega
  let u : List Bool := intSubword x 0 1
  let v : List Bool := intSubword x 1 1
  let w : List Bool := intSubword x 0 M
  have hu_eq : u = [true] := by simp [u, x, intSubword_one]
  have hv_eq : v = [false] := by simp [v, x, intSubword_one]
  have hv_neg : intSubword x (-1) 1 = v := by simp [hv_eq, x, intSubword_one]
  have huv_eq : u ++ v = intSubword x 0 2 := by
    simpa [u, v] using (intSubword_add x 0 1 1).symm
  have hvw_eq : v ++ w = intSubword x (-1) (1 + M) := by
    simpa [hv_neg, w] using (intSubword_add x (-1) 1 M).symm
  have huvw : u ++ v ++ w ∈ (Subshift.languageZ no101SubshiftZ) :=
    hover u (Subshift.intSubword_mem_languageZ hx 0 zero_lt_one)
      v (Subshift.intSubword_mem_languageZ hx 1 zero_lt_one) M le_rfl
      w (Subshift.intSubword_mem_wordsOfLengthZ hx 0 M)
      (huv_eq ▸ Subshift.intSubword_mem_languageZ hx 0 (by omega))
      (hvw_eq ▸ Subshift.intSubword_mem_languageZ hx (-1) (by omega))
  obtain ⟨_, y, hy, hy_eq⟩ := Subshift.mem_languageZ_iff_length_pos_and_mem.mp huvw
  have hget := (intSubword_eq_iff.mp hy_eq).2
  have hw_len : w.length = M := length_intSubword x 0 M
  have hy0 : y 0 = true := by
    simpa [hu_eq, hv_eq] using hget 0 (by simp [hu_eq, hv_eq, hw_len])
  have hy1 : y (0 + 1) = false := by
    simpa [hu_eq, hv_eq] using hget 1 (by simp [hu_eq, hv_eq, hw_len])
  have hy2 : y (0 + 2) = true := by
    have h2 := hget 2 (by simp [hu_eq, hv_eq, hw_len]; omega)
    have hw0 : w[0]'(by omega) = true := by simp [w, x, getElem_intSubword]
    simpa [hu_eq, hv_eq, hw0] using h2
  exact mem_no101SubshiftZ_iff.mp hy 0 ⟨hy0, by simpa using hy1, by simpa using hy2⟩

/-- The forbidden three-letter pattern `101` (`[true, false, true]`) on `{0, 1, 2} ⊆ ℕ`. -/
def no101PatternNat : Pattern Bool ℕ where
  config k := decide (k = 0 ∨ k = 2)
  support := {0, 1, 2}
  condition k hk := decide_eq_false fun h ↦ hk (by rcases h with rfl | rfl <;> simp)

/-- Definitional expansion of `no101PatternNat`. -/
theorem no101PatternNat_def :
    no101PatternNat = ⟨fun k ↦ decide (k = 0 ∨ k = 2), {0, 1, 2}, no101PatternNat.condition⟩ :=
  rfl

@[simp, grind =] theorem no101PatternNat_support :
    no101PatternNat.support = ({0, 1, 2} : Finset ℕ) := rfl

@[simp, grind =] theorem no101PatternNat_config (k : ℕ) :
    no101PatternNat.config k = decide (k = 0 ∨ k = 2) := rfl

/-- The forward $2$-step binary subshift of finite type on `ℕ → Bool` forbidding the word `101`
(`[true, false, true]`). -/
def no101SubshiftNat : Subshift Bool ℕ :=
  Subshift.ofForbidden {no101PatternNat}

/-- Definitional expansion of `no101SubshiftNat`. -/
theorem no101SubshiftNat_def :
    no101SubshiftNat = Subshift.ofForbidden {no101PatternNat} := rfl

/-- A configuration `x : ℕ → Bool` belongs to `no101SubshiftNat` if and only if no three
consecutive coordinates equal `true, false, true`. -/
@[simp, grind =] theorem mem_no101SubshiftNat_iff {x : ℕ → Bool} :
    x ∈ no101SubshiftNat ↔ ∀ k : ℕ, ¬ (x k = true ∧ x (k + 1) = false ∧ x (k + 2) = true) := by
  simp only [no101SubshiftNat, Subshift.mem_ofForbidden_iff, Set.mem_singleton_iff, forall_eq,
    Pattern.occursInAt_iff, no101PatternNat_support, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, add_zero, no101PatternNat_config]
  rfl

/-- `no101SubshiftNat` is a forward subshift of finite type. -/
theorem no101SubshiftNat_isOfFiniteType : no101SubshiftNat.IsOfFiniteType :=
  ⟨{no101PatternNat}, by simp [no101SubshiftNat_def]⟩

/-- `no101SubshiftNat` is nonempty as a set of configurations. -/
theorem no101SubshiftNat_nonempty : (no101SubshiftNat : Set (ℕ → Bool)).Nonempty :=
  ⟨fun _ ↦ false, mem_no101SubshiftNat_iff.mpr fun _ ⟨h, _⟩ ↦ Bool.noConfusion h⟩

/-- `no101SubshiftNat` contains at least two distinct configurations (`false` and `true`). -/
theorem no101SubshiftNat_nontrivial : Nontrivial no101SubshiftNat :=
  ⟨⟨fun _ ↦ false, mem_no101SubshiftNat_iff.mpr fun _ ⟨h, _⟩ ↦ Bool.noConfusion h⟩,
    ⟨fun _ ↦ true, mem_no101SubshiftNat_iff.mpr fun _ ⟨_, h, _⟩ ↦ Bool.noConfusion h⟩,
    fun h ↦ Bool.noConfusion (congrFun (congrArg Subtype.val h) 0)⟩

/-- For the forward $2$-step subshift of finite type `no101SubshiftNat`, there is no positive
threshold `M` such that whenever `u, v ∈ no101SubshiftNat.languageNat`, `n ≥ M`,
`w ∈ no101SubshiftNat.wordsOfLengthNat n`, and both `u ++ v` and `v ++ w` belong to
`no101SubshiftNat.languageNat`, the concatenation `u ++ v ++ w` belongs to
`no101SubshiftNat.languageNat`. -/
theorem not_exists_suffix_overlap_no101SubshiftNat :
    ¬ ∃ M > 0, ∀ u ∈ (Subshift.languageNat no101SubshiftNat), ∀ v ∈ (Subshift.languageNat
        no101SubshiftNat),
      ∀ n ≥ M, ∀ w ∈ (Subshift.wordsOfLengthNat no101SubshiftNat) n,
        u ++ v ∈ (Subshift.languageNat no101SubshiftNat) → v ++ w ∈ (Subshift.languageNat
            no101SubshiftNat) →
          u ++ v ++ w ∈ (Subshift.languageNat no101SubshiftNat) := by
  rintro ⟨M, hM, hover⟩
  let x : ℕ → Bool := fun k ↦ decide (k = 1)
  have hx : x ∈ no101SubshiftNat := mem_no101SubshiftNat_iff.mpr fun k ⟨hk0, _, hk2⟩ ↦ by
    have h0 : k = 1 := of_decide_eq_true hk0
    have h2 : k + 2 = 1 := of_decide_eq_true hk2
    omega
  let u : List Bool := prefixWord (shift 1 x) 1
  let v : List Bool := prefixWord x 1
  let w : List Bool := prefixWord (shift 1 x) M
  have hu_eq : u = [true] := by simp [u, x, prefixWord_succ, shift_apply]
  have hv_eq : v = [false] := by simp [v, x, prefixWord_succ]
  have hv2 : prefixWord (shift 2 x) 1 = v := by simp [hv_eq, x, prefixWord_succ, shift_apply]
  have huv_eq : u ++ v = prefixWord (shift 1 x) 2 := by
    have h := (prefixWord_add (shift 1 x) 1 1).symm
    rwa [← shift_add 1 1 x, show 1 + 1 = 2 from rfl, hv2] at h
  have hvw_eq : v ++ w = prefixWord (shift 0 x) (1 + M) := by
    simpa [v, w, shift_zero] using (prefixWord_add x 1 M).symm
  have huvw : u ++ v ++ w ∈ (Subshift.languageNat no101SubshiftNat) :=
    hover u (Subshift.prefixWord_mem_languageNat hx 1 zero_lt_one)
      v (by simpa [v, shift_zero] using Subshift.prefixWord_mem_languageNat hx 0 zero_lt_one)
      M le_rfl w (Subshift.mem_wordsOfLengthNat_iff_exists_shift.mpr ⟨x, hx, 1, rfl⟩)
      (huv_eq ▸ Subshift.prefixWord_mem_languageNat hx 1 (by omega))
      (hvw_eq ▸ Subshift.prefixWord_mem_languageNat hx 0 (by omega))
  obtain ⟨_, y, hy, hy_eq⟩ := Subshift.mem_languageNat_iff_length_pos_and_mem.mp huvw
  have hget := (prefixWord_eq_iff.mp hy_eq).2
  have hw_len : w.length = M := length_prefixWord (shift 1 x) M
  have hy0 : y 0 = true := by
    simpa [hu_eq, hv_eq] using hget 0 (by simp [hu_eq, hv_eq, hw_len])
  have hy1 : y 1 = false := by
    simpa [hu_eq, hv_eq] using hget 1 (by simp [hu_eq, hv_eq, hw_len])
  have hy2 : y 2 = true := by
    have h2 := hget 2 (by simp [hu_eq, hv_eq, hw_len]; omega)
    have hw0 : w[0]'(by omega) = true := by simp [w, x, getElem_prefixWord, shift_apply]
    simpa [hu_eq, hv_eq, hw0] using h2
  exact mem_no101SubshiftNat_iff.mp hy 0 ⟨hy0, hy1, hy2⟩

end No101SubshiftCounterexample

namespace Subshift

/-! ### 2. Two-sided neighborhood $2$-shadowing for subshifts of quasi-finite type -/

private lemma getElem_append_three_mid {α : Type*} (l m r : List α) {i : ℕ}
    (hlo : l.length ≤ i) (hhi : i < l.length + m.length)
    (hi : i < (l ++ m ++ r).length := by simp; omega) :
    (l ++ m ++ r)[i] = m[i - l.length]'(by omega) := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right hlo]

section TwoSidedQFTTower

variable {A : Type*} [TopologicalSpace A]

private def twoSidedLeft (L₀ : ℤ) (N j : ℕ) : ℤ := L₀ - 6 * ((j * N : ℕ) : ℤ)
private def twoSidedRight (L₀ : ℤ) (N j : ℕ) : ℤ := L₀ + 5 * (N : ℤ) + 6 * ((j * N : ℕ) : ℤ)
private def twoSidedMidLen (N j : ℕ) : ℕ := 12 * (j * N) + (5 * N - 1)

private lemma twoSided_intSubword_mem_wordsOfLengthZ {X : Subshift A ℤ} {N : ℕ} {ξ : ℤ → X}
    (hdiag : ∀ (i j : ℤ), -((4 * N : ℕ) : ℤ) ≤ j → j ≤ ((4 * N : ℕ) : ℤ) →
      (ξ i).1 j = (ξ (i + j)).1 0)
    (t : ℤ) {L : ℕ} (hL : L ≤ 8 * N + 1) :
    intSubword (fun i ↦ (ξ i).1 0) t L ∈ (Subshift.wordsOfLengthZ X) L := by
  have heq : intSubword (fun i ↦ (ξ i).1 0) t L =
      intSubword (ξ (t + ((4 * N : ℕ) : ℤ))).1 (-((4 * N : ℕ) : ℤ)) L :=
    intSubword_eq_iff.mpr ⟨by simp, fun r hr ↦ by
      rw [length_intSubword] at hr; rw [getElem_intSubword _ _ _ _ (by simpa using hr)]
      have h :=
        (hdiag (t + ((4 * N : ℕ) : ℤ)) (-((4 * N : ℕ) : ℤ) + (r : ℤ)) (by omega) (by omega)).symm
      rwa [show t + ((4 * N : ℕ) : ℤ) + (-((4 * N : ℕ) : ℤ) + (r : ℤ)) = t + (r : ℤ) by omega] at h⟩
  exact heq ▸ intSubword_mem_wordsOfLengthZ (ξ _).2 _ L

private def TwoSidedTowerStep {X : Subshift A ℤ} (c : ℤ → A) (L₀ : ℤ) (N j : ℕ)
    (w : List A) : Prop :=
  w.length = twoSidedMidLen N j ∧
    intSubword c (twoSidedLeft L₀ N j - (N : ℤ)) (N + 1) ++ w ++
      intSubword c (twoSidedRight L₀ N j) (N + 1) ∈ (Subshift.languageZ X)

private lemma twoSided_tower_next {X : Subshift A ℤ} {M N : ℕ}
    (hqft : (Subshift.IsQuasiFiniteTypeNumberZ X) M) (hMN : M < N) {c : ℤ → A}
    (hc_word : ∀ t : ℤ, ∀ L ≤ 8 * N + 1, intSubword c t L ∈ (Subshift.wordsOfLengthZ X) L)
    (L₀ : ℤ) (j : ℕ) {w : List A} (hw : TwoSidedTowerStep (X := X) c L₀ N j w) :
    ∃ zL zR : List A, zL.length = N + 1 ∧ zR.length = N + 1 ∧
      TwoSidedTowerStep (X := X) c L₀ N (j + 1)
        ((intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) ++ zL) ++ w ++
          (zR ++ intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1))) := by
  have hM_pos : 0 < M := hqft.1
  have hqft_prop := hqft.2
  have hmul_succ : (j + 1) * N = j * N + N := Nat.succ_mul j N
  let lCap_j := intSubword c (twoSidedLeft L₀ N j - (N : ℤ)) (N + 1)
  let rCap_j := intSubword c (twoSidedRight L₀ N j) (N + 1)
  let lCap_succ := intSubword c (twoSidedLeft L₀ N (j + 1) - (N : ℤ)) (N + 1)
  let rCap_succ := intSubword c (twoSidedRight L₀ N (j + 1)) (N + 1)
  let cLeftSeg := intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1)
  let cRightSeg := intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1)
  -- Step 1: extend right across rCap_j
  let u₁ := lCap_j ++ w
  let v₁ := cRightSeg ++ rCap_succ
  have hu₁_w : u₁ ++ rCap_j ∈ (Subshift.languageZ X) := hw.2
  have hu₁_mem : u₁ ∈ (Subshift.languageZ X) :=
    mem_languageZ_of_append_left hu₁_w (by simp [u₁, lCap_j])
  have hrCap_mem : rCap_j ∈ (Subshift.wordsOfLengthZ X) (N + 1) := hc_word _ (N + 1) (by omega)
  have hw_v₁_eq : rCap_j ++ v₁ = intSubword c (twoSidedRight L₀ N j) (7 * N + 1) := by
    have h1 := intSubword_add c (twoSidedRight L₀ N j) (N + 1) (6 * N)
    have h2 := intSubword_add c (twoSidedRight L₀ N j + ((N + 1 : ℕ) : ℤ)) (5 * N - 1) (N + 1)
    have hlen1 : N + 1 + 6 * N = 7 * N + 1 := by omega
    have hlen2 : 5 * N - 1 + (N + 1) = 6 * N := by omega
    have hpos1 : twoSidedRight L₀ N j + ((N + 1 : ℕ) : ℤ) =
        (N : ℤ) + twoSidedRight L₀ N j + 1 := by omega
    have hpos2 : twoSidedRight L₀ N j + ((N + 1 : ℕ) : ℤ) + ((5 * N - 1 : ℕ) : ℤ) =
        twoSidedRight L₀ N (j + 1) := by
      dsimp only [twoSidedRight]; rw [hmul_succ, Nat.cast_add]; omega
    rw [← hlen1, h1, ← hlen2, h2, hpos2]
    dsimp only [rCap_j, v₁, cRightSeg, rCap_succ]
    rw [hpos1]
  have hw_v₁ : rCap_j ++ v₁ ∈ (Subshift.languageZ X) :=
    hw_v₁_eq ▸ mem_languageZ_iff.mpr ⟨7 * N + 1, by omega, hc_word _ (7 * N + 1) (by omega)⟩
  have hv₁_mem : v₁ ∈ (Subshift.languageZ X) :=
    mem_languageZ_of_append_right hw_v₁ (by simp [v₁, cRightSeg, rCap_succ])
  obtain ⟨zR, hzR_words, hzR_lang⟩ :=
    hqft_prop u₁ hu₁_mem v₁ hv₁_mem (N + 1) (by omega) rCap_j hrCap_mem hu₁_w hw_v₁
  have hzR_len : zR.length = N + 1 := length_of_mem_wordsOfLengthZ hzR_words
  -- Step 2: extend left across lCap_j
  let u₂ := lCap_succ ++ cLeftSeg
  let v₂ := w ++ (zR ++ cRightSeg) ++ rCap_succ
  have hu₂_w_eq : u₂ ++ lCap_j =
      intSubword c (twoSidedLeft L₀ N (j + 1) - (N : ℤ)) (7 * N + 1) := by
    have h1 := intSubword_add c (twoSidedLeft L₀ N (j + 1) - (N : ℤ)) (6 * N) (N + 1)
    have h2 := intSubword_add c (twoSidedLeft L₀ N (j + 1) - (N : ℤ)) (N + 1) (5 * N - 1)
    have hlen1 : 6 * N + (N + 1) = 7 * N + 1 := by omega
    have hlen2 : N + 1 + (5 * N - 1) = 6 * N := by omega
    have hpos1 : twoSidedLeft L₀ N (j + 1) - (N : ℤ) + ((N + 1 : ℕ) : ℤ) =
        twoSidedLeft L₀ N (j + 1) + 1 := by omega
    have hpos2 : twoSidedLeft L₀ N (j + 1) - (N : ℤ) + ((6 * N : ℕ) : ℤ) =
        twoSidedLeft L₀ N j - (N : ℤ) := by
      dsimp only [twoSidedLeft]; rw [hmul_succ, Nat.cast_add]; omega
    rw [← hlen1, h1, hpos2, ← hlen2, h2, hpos1]
  have hu₂_w : u₂ ++ lCap_j ∈ (Subshift.languageZ X) :=
    hu₂_w_eq ▸ mem_languageZ_iff.mpr ⟨7 * N + 1, by omega, hc_word _ (7 * N + 1) (by omega)⟩
  have hu₂_mem : u₂ ∈ (Subshift.languageZ X) :=
    mem_languageZ_of_append_left hu₂_w (by simp [u₂, lCap_succ, cLeftSeg])
  have hlCap_mem : lCap_j ∈ (Subshift.wordsOfLengthZ X) (N + 1) := hc_word _ (N + 1) (by omega)
  have hw_v₂ : lCap_j ++ v₂ ∈ (Subshift.languageZ X) := by
    simpa only [u₁, v₁, v₂, List.append_assoc] using hzR_lang
  have hv₂_mem : v₂ ∈ (Subshift.languageZ X) :=
    mem_languageZ_of_append_right hw_v₂ (by simp [v₂, rCap_succ])
  obtain ⟨zL, hzL_words, hzL_lang⟩ :=
    hqft_prop u₂ hu₂_mem v₂ hv₂_mem (N + 1) (by omega) lCap_j hlCap_mem hu₂_w hw_v₂
  have hzL_len : zL.length = N + 1 := length_of_mem_wordsOfLengthZ hzL_words
  refine ⟨zL, zR, hzL_len, hzR_len, ⟨?_, ?_⟩⟩
  · simp only [List.length_append, length_intSubword, hzL_len, hzR_len,
      hw.1, twoSidedMidLen]
    rw [hmul_succ]
    omega
  · simpa only [u₂, v₂, List.append_assoc] using hzL_lang

private theorem exists_twoSided_tower_point {X : Subshift A ℤ} {M N : ℕ}
    (hqft : (Subshift.IsQuasiFiniteTypeNumberZ X) M) (hMN : M < N) {c : ℤ → A}
    (hc_word : ∀ t : ℤ, ∀ L ≤ 8 * N + 1, intSubword c t L ∈ (Subshift.wordsOfLengthZ X) L) (L₀ :
        ℤ) :
    ∃ (a : X) (tower : ℕ → List A),
      tower 0 = intSubword c (twoSidedLeft L₀ N 0 + 1) (5 * N - 1) ∧
      (∀ j : ℕ, (tower j).length = twoSidedMidLen N j) ∧
      (∀ j : ℕ, intSubword a.1 (twoSidedLeft L₀ N j + 1) (twoSidedMidLen N j) = tower j) ∧
      (∀ j : ℕ, ∃ zL zR : List A, zL.length = N + 1 ∧ zR.length = N + 1 ∧
        tower (j + 1) =
          (intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) ++ zL) ++ tower j ++
            (zR ++ intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1))) := by
  classical
  have hM_pos : 0 < M := hqft.1
  have hbase : TwoSidedTowerStep (X := X) c L₀ N 0
      (intSubword c (twoSidedLeft L₀ N 0 + 1) (5 * N - 1)) := by
    refine ⟨by simp [twoSidedMidLen], ?_⟩
    have h1 := intSubword_add c (L₀ - (N : ℤ)) (6 * N) (N + 1)
    have h2 := intSubword_add c (L₀ - (N : ℤ)) (N + 1) (5 * N - 1)
    have hlen1 : 6 * N + (N + 1) = 7 * N + 1 := by omega
    have hlen2 : N + 1 + (5 * N - 1) = 6 * N := by omega
    have hpos1 : L₀ - (N : ℤ) + ((N + 1 : ℕ) : ℤ) = L₀ + 1 := by omega
    have hpos2 : L₀ - (N : ℤ) + ((6 * N : ℕ) : ℤ) = L₀ + 5 * (N : ℤ) := by omega
    have heq : intSubword c (twoSidedLeft L₀ N 0 - (N : ℤ)) (N + 1) ++
        intSubword c (twoSidedLeft L₀ N 0 + 1) (5 * N - 1) ++
        intSubword c (twoSidedRight L₀ N 0) (N + 1) = intSubword c (L₀ - (N : ℤ)) (7 * N + 1) := by
      rw [← hlen1, h1, hpos2, ← hlen2, h2, hpos1]; dsimp only [twoSidedLeft, twoSidedRight]
      simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, add_zero]
    exact heq ▸ mem_languageZ_iff.mpr ⟨7 * N + 1, by omega, hc_word _ (7 * N + 1) (by omega)⟩
  let tower : ∀ j : ℕ, {w : List A // TwoSidedTowerStep (X := X) c L₀ N j w} :=
    Nat.rec ⟨intSubword c (twoSidedLeft L₀ N 0 + 1) (5 * N - 1), hbase⟩ fun j ih ↦
      let hex := twoSided_tower_next hqft hMN hc_word L₀ j ih.2
      let hexR := Classical.choose_spec hex
      ⟨(intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) ++ Classical.choose hex) ++ ih.1 ++
        (Classical.choose hexR ++ intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1)),
        (Classical.choose_spec hexR).2.2⟩
  have htower_step : ∀ j : ℕ, ∃ zL zR : List A, zL.length = N + 1 ∧ zR.length = N + 1 ∧
      (tower (j + 1)).1 =
        (intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) ++ zL) ++ (tower j).1 ++
          (zR ++ intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1)) := fun j ↦
    let hex := twoSided_tower_next hqft hMN hc_word L₀ j (tower j).2
    let hexR := Classical.choose_spec hex
    ⟨Classical.choose hex, Classical.choose hexR, (Classical.choose_spec hexR).1,
      (Classical.choose_spec hexR).2.1, rfl⟩
  have hin_bounds : ∀ (j : ℕ) {k : ℤ}, twoSidedLeft L₀ N j < k → k < twoSidedRight L₀ N j →
      (k - (twoSidedLeft L₀ N j + 1)).toNat < (tower j).1.length := fun j k hlo hhi ↦ by
    rw [(tower j).2.1]; dsimp only [twoSidedLeft, twoSidedRight, twoSidedMidLen] at *; omega
  have hmono_bounds : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → ∀ {k : ℤ},
      twoSidedLeft L₀ N j₁ < k → k < twoSidedRight L₀ N j₁ →
      twoSidedLeft L₀ N j₂ < k ∧ k < twoSidedRight L₀ N j₂ := fun hj _ hlo hhi ↦ by
    have := Nat.mul_le_mul_right N hj; dsimp only [twoSidedLeft, twoSidedRight] at *; omega
  have hcohere_one : ∀ (j : ℕ) {k : ℤ} (hlo : twoSidedLeft L₀ N j < k)
      (hhi : k < twoSidedRight L₀ N j),
      (tower (j + 1)).1[(k - (twoSidedLeft L₀ N (j + 1) + 1)).toNat]'
        (hin_bounds (j + 1) (hmono_bounds (Nat.le_succ j) hlo hhi).1
          (hmono_bounds (Nat.le_succ j) hlo hhi).2) =
        (tower j).1[(k - (twoSidedLeft L₀ N j + 1)).toNat]'(hin_bounds j hlo hhi) := by
    intro j k hlo hhi
    obtain ⟨zL, zR, hzL, _, hstep_eq⟩ := htower_step j
    have hmul_succ : (j + 1) * N = j * N + N := Nat.succ_mul j N
    have hleft_len :
        (intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) ++ zL).length = 6 * N := by
      simp only [List.length_append, length_intSubword, hzL]; omega
    have hidx_ge : 6 * N ≤ (k - (twoSidedLeft L₀ N (j + 1) + 1)).toNat := by
      dsimp only [twoSidedLeft] at hlo ⊢; rw [hmul_succ, Nat.cast_add]; omega
    have hidx_lt : (k - (twoSidedLeft L₀ N (j + 1) + 1)).toNat < 6 * N + (tower j).1.length := by
      rw [(tower j).2.1]; dsimp only [twoSidedLeft, twoSidedRight, twoSidedMidLen] at *
      rw [hmul_succ, Nat.cast_add]; omega
    have hidx_sub : (k - (twoSidedLeft L₀ N (j + 1) + 1)).toNat - 6 * N =
        (k - (twoSidedLeft L₀ N j + 1)).toNat := by
      dsimp only [twoSidedLeft]; rw [hmul_succ, Nat.cast_add]; omega
    have hget := getElem_append_three_mid
      (intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) ++ zL) (tower j).1
      (zR ++ intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1))
      (i := (k - (twoSidedLeft L₀ N (j + 1) + 1)).toNat)
      (by rw [hleft_len]; exact hidx_ge) (by rw [hleft_len]; exact hidx_lt)
    simpa only [hstep_eq, hleft_len, hidx_sub] using hget
  have hcohere : ∀ {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) {k : ℤ}
      (hlo₁ : twoSidedLeft L₀ N j₁ < k) (hhi₁ : k < twoSidedRight L₀ N j₁),
      (tower j₂).1[(k - (twoSidedLeft L₀ N j₂ + 1)).toNat]'
          (hin_bounds j₂ (hmono_bounds hj hlo₁ hhi₁).1 (hmono_bounds hj hlo₁ hhi₁).2) =
        (tower j₁).1[(k - (twoSidedLeft L₀ N j₁ + 1)).toNat]'(hin_bounds j₁ hlo₁ hhi₁) := by
    intro j₁ j₂ hj; induction hj with
    | refl => intros; rfl
    | @step m hjm ih =>
      intro k hlo₁ hhi₁
      exact (hcohere_one m (hmono_bounds hjm hlo₁ hhi₁).1 (hmono_bounds hjm hlo₁ hhi₁).2).trans
        (ih hlo₁ hhi₁)
  let jOf : ℤ → ℕ := fun k ↦ k.natAbs + L₀.natAbs + 1
  have hjOf_bounds : ∀ k : ℤ, twoSidedLeft L₀ N (jOf k) < k ∧ k < twoSidedRight L₀ N (jOf k) :=
    fun k ↦ by
      have hle : jOf k ≤ jOf k * N := Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [twoSidedLeft, twoSidedRight, jOf] at hle ⊢; omega
  let seq : ℤ → A := fun k ↦ (tower (jOf k)).1[(k - (twoSidedLeft L₀ N (jOf k) + 1)).toNat]'
    (hin_bounds (jOf k) (hjOf_bounds k).1 (hjOf_bounds k).2)
  have hseq_eq_tower : ∀ (j : ℕ) {k : ℤ} (hlo : twoSidedLeft L₀ N j < k)
      (hhi : k < twoSidedRight L₀ N j),
      seq k = (tower j).1[(k - (twoSidedLeft L₀ N j + 1)).toNat]'(hin_bounds j hlo hhi) :=
    fun j k hlo hhi ↦ (hcohere (Nat.le_max_right j (jOf k)) (hjOf_bounds k).1
      (hjOf_bounds k).2).symm.trans (hcohere (Nat.le_max_left j (jOf k)) hlo hhi)
  have hsub_tower : ∀ j : ℕ,
      intSubword seq (twoSidedLeft L₀ N j + 1) (twoSidedMidLen N j) = (tower j).1 := fun j ↦ by
    refine intSubword_eq_iff.mpr ⟨(tower j).2.1, fun i hi ↦ ?_⟩
    have hi' : i < twoSidedMidLen N j := (tower j).2.1 ▸ hi
    have hhi : twoSidedLeft L₀ N j + 1 + (i : ℤ) < twoSidedRight L₀ N j := by
      dsimp only [twoSidedLeft, twoSidedRight, twoSidedMidLen] at hi' ⊢; omega
    rw [hseq_eq_tower j (by omega) hhi]; congr 1; omega
  have hseq_mem : seq ∈ X := (Subshift.mem_of_forall_exists_intSubword_mem X) fun K ↦ by
    let j : ℕ := K + L₀.natAbs + 1
    have hj_mul : j ≤ j * N := Nat.le_mul_of_pos_right j (by omega)
    have hlen_pos : 0 < twoSidedMidLen N j := by dsimp only [twoSidedMidLen]; omega
    have hinfix : (tower j).1 <:+:
        intSubword c (twoSidedLeft L₀ N j - (N : ℤ)) (N + 1) ++ (tower j).1 ++
          intSubword c (twoSidedRight L₀ N j) (N + 1) :=
      ⟨intSubword c (twoSidedLeft L₀ N j - (N : ℤ)) (N + 1),
        intSubword c (twoSidedRight L₀ N j) (N + 1), rfl⟩
    refine ⟨twoSidedLeft L₀ N j + 1, twoSidedMidLen N j,
      by dsimp only [twoSidedLeft, j] at *; omega,
      by dsimp only [twoSidedLeft, twoSidedMidLen, j] at *; omega, ?_⟩
    rw [hsub_tower j]
    exact (mem_wordsOfLengthZ_iff_mem_languageZ hlen_pos).mpr ⟨(tower j).2.1,
      mem_languageZ_of_isInfix hinfix (tower j).2.2 ((tower j).2.1 ▸ hlen_pos)⟩
  exact ⟨⟨seq, hseq_mem⟩, fun j ↦ (tower j).1, rfl, fun j ↦ (tower j).2.1, hsub_tower,
    htower_step⟩

private theorem exists_twoSided_periodic_agree_of_qft {X : Subshift A ℤ} {M N : ℕ}
    (hqft : (Subshift.IsQuasiFiniteTypeNumberZ X) M) (hMN : M < N) {c : ℤ → A}
    (hc_word : ∀ t : ℤ, ∀ L ≤ 8 * N + 1, intSubword c t L ∈ (Subshift.wordsOfLengthZ X) L) (L₀ :
        ℤ) :
    ∃ a : X, ∀ m : ℤ, ∀ k : ℤ,
      L₀ + 6 * m * (N : ℤ) < k → k < L₀ + (6 * m + 5) * (N : ℤ) → a.1 k = c k := by
  have hM_pos : 0 < M := hqft.1
  have h5N_cast : ((5 * N - 1 : ℕ) : ℤ) = 5 * (N : ℤ) - 1 := by omega
  obtain ⟨a, tower, htower0, htower_len, hsub_tower, htower_step⟩ :=
    exists_twoSided_tower_point hqft hMN hc_word L₀
  refine ⟨a, fun m k hmk_lo hmk_hi ↦ ?_⟩
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · let j : ℕ := (-m - 1).toNat
    have hm_eq : m = -((j + 1 : ℕ) : ℤ) := by omega
    have hmul_succ : (j + 1) * N = j * N + N := Nat.succ_mul j N
    have hMN_eq : m * (N : ℤ) = -((j * N : ℕ) : ℤ) - (N : ℤ) := by rw [hm_eq]; push_cast; ring
    obtain ⟨zL, zR, _, _, hstep_eq⟩ := htower_step j
    have hsub := (hsub_tower (j + 1)).trans hstep_eq
    have hlen_split : twoSidedMidLen N (j + 1) =
        (5 * N - 1) + ((N + 1) + twoSidedMidLen N j + ((N + 1) + (5 * N - 1))) := by
      dsimp only [twoSidedMidLen]; rw [hmul_succ]; omega
    rw [hlen_split, intSubword_add] at hsub
    have hleft : intSubword a.1 (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) =
        intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) :=
      (List.append_inj (by simpa only [List.append_assoc] using hsub) (by simp)).1
    exact intSubword_eq_intSubword_iff.mp hleft k
      (by dsimp only [twoSidedLeft]; rw [hmul_succ, Nat.cast_add]; linarith)
      (by dsimp only [twoSidedLeft]; rw [hmul_succ, Nat.cast_add, h5N_cast]; linarith)
  · have ht0 : intSubword a.1 (twoSidedLeft L₀ N 0 + 1) (5 * N - 1) =
        intSubword c (twoSidedLeft L₀ N 0 + 1) (5 * N - 1) := by
      simpa [twoSidedMidLen, htower0] using hsub_tower 0
    exact intSubword_eq_intSubword_iff.mp ht0 k
      (by dsimp only [twoSidedLeft]; omega) (by dsimp only [twoSidedLeft]; omega)
  · let j : ℕ := (m - 1).toNat
    have hm_eq : m = ((j + 1 : ℕ) : ℤ) := by omega
    have hmul_succ : (j + 1) * N = j * N + N := Nat.succ_mul j N
    have hMN_eq : m * (N : ℤ) = ((j * N : ℕ) : ℤ) + (N : ℤ) := by rw [hm_eq]; push_cast; ring
    obtain ⟨zL, zR, hzL, hzR, hstep_eq⟩ := htower_step j
    have hsub := (hsub_tower (j + 1)).trans hstep_eq
    let preLen := (5 * N - 1) + (N + 1) + twoSidedMidLen N j + (N + 1)
    have hlen_split : twoSidedMidLen N (j + 1) = preLen + (5 * N - 1) := by
      dsimp only [twoSidedMidLen, preLen]; rw [hmul_succ]; omega
    have hpos_split : twoSidedLeft L₀ N (j + 1) + 1 + (preLen : ℤ) =
        (N : ℤ) + twoSidedRight L₀ N j + 1 := by
      dsimp only [twoSidedLeft, twoSidedRight, twoSidedMidLen, preLen]
      rw [hmul_succ, Nat.cast_add]; omega
    rw [hlen_split, intSubword_add, hpos_split] at hsub
    have hsub' : intSubword a.1 (twoSidedLeft L₀ N (j + 1) + 1) preLen ++
        intSubword a.1 ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1) =
        (((intSubword c (twoSidedLeft L₀ N (j + 1) + 1) (5 * N - 1) ++ zL) ++ tower j) ++ zR) ++
          intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1) := by
      simpa only [List.append_assoc] using hsub
    have hright : intSubword a.1 ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1) =
        intSubword c ((N : ℤ) + twoSidedRight L₀ N j + 1) (5 * N - 1) :=
      (List.append_inj hsub'
        (by simp only [length_intSubword, List.length_append, hzL, htower_len j, hzR, preLen])).2
    exact intSubword_eq_intSubword_iff.mp hright k
      (by dsimp only [twoSidedRight]; linarith)
      (by dsimp only [twoSidedRight]; rw [h5N_cast]; linarith)

end TwoSidedQFTTower

section TwoSidedQFTShadowing

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

private lemma twoSided_pseudoOrbit_diag {X : Subshift A ℤ} {δ : ℝ} {N : ℕ}
    (hδ_agree : ∀ x y : X,
      @Dist.dist X (Subshift.symmetricMetricSpace X).toDist x y < δ →
        ∀ k : ℤ, -((4 * N : ℕ) : ℤ) ≤ k → k ≤ ((4 * N : ℕ) : ℤ) → x.1 k = y.1 k)
    {ξ : ℤ → X}
    (hξ : @Dynamics.IsTwoSidedPseudoOrbit X (Subshift.symmetricMetricSpace X).toPseudoMetricSpace
      (Subshift.shiftHomeomorph X) δ ξ) :
    ∀ (i j : ℤ), -((4 * N : ℕ) : ℤ) ≤ j → j ≤ ((4 * N : ℕ) : ℤ) →
      (ξ i).1 j = (ξ (i + j)).1 0 := by
  let _ : MetricSpace X := (Subshift.symmetricMetricSpace X)
  have hstep : ∀ (n k : ℤ), -((4 * N : ℕ) : ℤ) ≤ k → k ≤ ((4 * N : ℕ) : ℤ) →
      (ξ n).1 (1 + k) = (ξ (n + 1)).1 k := fun n k hlo hhi ↦
    hδ_agree ((Subshift.shiftHomeomorph X) (ξ n)) (ξ (n + 1))
      ((Dynamics.isTwoSidedPseudoOrbit_iff.mp hξ).2 n) k hlo hhi
  have hpos : ∀ (m : ℕ), m ≤ 4 * N → ∀ i : ℤ, (ξ i).1 (m : ℤ) = (ξ (i + (m : ℤ))).1 0 := by
    intro m hm; induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [show ((m + 1 : ℕ) : ℤ) = (1 : ℤ) + (m : ℤ) by omega,
        hstep i (m : ℤ) (by omega) (by omega), ih (by omega) (i + 1)]
      exact congrArg (fun z : ℤ ↦ (ξ z).1 0) (by omega)
  have hneg : ∀ (m : ℕ), m ≤ 4 * N → ∀ i : ℤ, (ξ i).1 (-(m : ℤ)) = (ξ (i - (m : ℤ))).1 0 := by
    intro m hm; induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      have h1 := hstep (i - 1) (-((m + 1 : ℕ) : ℤ)) (by omega) (by omega)
      rw [show (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega, show i - 1 + 1 = i by omega] at h1
      rw [← h1, ih (by omega) (i - 1)]
      exact congrArg (fun z : ℤ ↦ (ξ z).1 0) (by omega)
  intro i j hlo hhi
  rcases le_or_gt 0 j with hj | hj
  · have h := hpos j.toNat (by omega) i
    rwa [show ((j.toNat : ℕ) : ℤ) = j by omega] at h
  · have h := hneg (-j).toNat (by omega) i
    rwa [show -(((-j).toNat : ℕ) : ℤ) = j by omega,
      show i - (((-j).toNat : ℕ) : ℤ) = i + j by omega] at h

/-- Over a discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` of quasi-finite type
has two-sided neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect to
`X.symmetricMetricSpace`. -/
theorem IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two {X : Subshift A ℤ}
    (hX : (Subshift.IsQuasiFiniteTypeZ X)) :
    @Dynamics.HasTwoSidedNeighborhoodNShadowing X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace 2 (Subshift.shiftHomeomorph X) := by
  let _ : MetricSpace X := (Subshift.symmetricMetricSpace X)
  rcases hX with ⟨M, hqft⟩
  have hM_pos : 0 < M := hqft.1
  refine Dynamics.hasTwoSidedNeighborhoodNShadowing_two_of_exists_pair fun ε hε ↦ ?_
  obtain ⟨N, hMN, hN_dist⟩ := (Subshift.exists_gt_symmetricDist_lt_of_agree X) hε M
  obtain ⟨δ, hδ_pos, hδ_agree⟩ := (Subshift.exists_delta_agree_of_symmetricDist_lt X) (4 * N)
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  let c : ℤ → A := fun i ↦ (ξ i).1 0
  have hdiag := twoSided_pseudoOrbit_diag hδ_agree hξ
  have hc_word : ∀ t : ℤ, ∀ L ≤ 8 * N + 1, intSubword c t L ∈ (Subshift.wordsOfLengthZ X) L :=
    fun t _ hL ↦ twoSided_intSubword_mem_wordsOfLengthZ hdiag t hL
  obtain ⟨a, ha_agree⟩ := exists_twoSided_periodic_agree_of_qft hqft hMN hc_word (-(N : ℤ))
  obtain ⟨b, hb_agree⟩ := exists_twoSided_periodic_agree_of_qft hqft hMN hc_word (-4 * (N : ℤ))
  refine ⟨a, b, ?_, fun i ↦ ?_⟩
  · refine hN_dist a b fun k hk_lo hk_hi ↦ ?_
    have ha0 := ha_agree 0 k (by omega) (by omega)
    have hb0 := hb_agree 0 k (by omega) (by omega)
    exact ha0.trans hb0.symm
  · have h6N_pos : (0 : ℤ) < 6 * (N : ℤ) := by omega
    let m : ℤ := i / (6 * (N : ℤ))
    let r : ℤ := i % (6 * (N : ℤ))
    have hi_div : 6 * (N : ℤ) * m + r = i := Int.mul_ediv_add_emod i (6 * (N : ℤ))
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg i (by omega)
    have hr_lt : r < 6 * (N : ℤ) := Int.emod_lt_of_pos i h6N_pos
    let Q : ℤ := m * (N : ℤ)
    have hi_Q : i = 6 * Q + r := by dsimp only [Q]; linear_combination -hi_div
    rcases le_or_gt r (3 * (N : ℤ)) with hr_le | hr_gt
    · left
      refine hN_dist (((Subshift.shiftHomeomorph X) ^ i) a) (ξ i) fun k hk_lo hk_hi ↦ ?_
      rw [coe_shiftHomeomorph_zpow, shift_apply]
      have ha_ik := ha_agree m (i + k)
        (by rw [show -(N : ℤ) + 6 * m * (N : ℤ) = -(N : ℤ) + 6 * Q by dsimp only [Q]; ring]; omega)
        (by rw [show -(N : ℤ) + (6 * m + 5) * (N : ℤ) = 6 * Q + 4 * (N : ℤ) by
              dsimp only [Q]; ring]; omega)
      have hξ_ik := hdiag i k (by omega) (by omega)
      exact ha_ik.trans hξ_ik.symm
    · right
      refine hN_dist (((Subshift.shiftHomeomorph X) ^ i) b) (ξ i) fun k hk_lo hk_hi ↦ ?_
      rw [coe_shiftHomeomorph_zpow, shift_apply]
      have hm1_Q : (m + 1) * (N : ℤ) = Q + (N : ℤ) := by dsimp only [Q]; ring
      have hb_ik := hb_agree (m + 1) (i + k)
        (by rw [show -4 * (N : ℤ) + 6 * (m + 1) * (N : ℤ) = -4 * (N : ℤ) + 6 * ((m + 1) * (N : ℤ))
              by ring, hm1_Q]; omega)
        (by rw [show -4 * (N : ℤ) + (6 * (m + 1) + 5) * (N : ℤ) =
              6 * ((m + 1) * (N : ℤ)) + (N : ℤ) by ring, hm1_Q]; omega)
      have hξ_ik := hdiag i k (by omega) (by omega)
      exact hb_ik.trans hξ_ik.symm

/-- Over a discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` of quasi-finite type
has forward neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect to
`X.symmetricMetricSpace`. -/
theorem IsQuasiFiniteTypeZ.hasNeighborhoodNShadowing_two {X : Subshift A ℤ}
    (hX : (Subshift.IsQuasiFiniteTypeZ X)) :
    @Dynamics.HasNeighborhoodNShadowing X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace 2 ⇑(Subshift.shiftHomeomorph X) := by
  let _ : MetricSpace X := (Subshift.symmetricMetricSpace X)
  exact hX.hasTwoSidedNeighborhoodNShadowing_two.hasNeighborhoodNShadowing

end TwoSidedQFTShadowing

section TwoSidedQFTShadowingMetric

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]

/-- Over a compact discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` of
quasi-finite type has two-sided neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect
to any `MetricSpace` inducing the subspace topology on `X`. -/
theorem IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric {X : Subshift A ℤ}
    (hX : (Subshift.IsQuasiFiniteTypeZ X)) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    @Dynamics.HasTwoSidedNeighborhoodNShadowing X
      (m.replaceTopology hm.symm).toPseudoMetricSpace 2 (Subshift.shiftHomeomorph X) :=
  (Dynamics.hasTwoSidedNeighborhoodNShadowing_congr_metric
    (Subshift.symmetricMetricSpace X) m (Subshift.symmetricMetricSpace_toTopologicalSpace X) hm).mp
    hX.hasTwoSidedNeighborhoodNShadowing_two

/-- Over a compact discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` of
quasi-finite type has forward neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect to
any `MetricSpace` inducing the subspace topology on `X`. -/
theorem IsQuasiFiniteTypeZ.hasNeighborhoodNShadowing_two_of_metric {X : Subshift A ℤ}
    (hX : (Subshift.IsQuasiFiniteTypeZ X)) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    @Dynamics.HasNeighborhoodNShadowing X m.toPseudoMetricSpace 2 ⇑(Subshift.shiftHomeomorph X) :=
  (Dynamics.hasNeighborhoodNShadowing_congr_metric
    (Subshift.symmetricMetricSpace X) m (Subshift.symmetricMetricSpace_toTopologicalSpace X) hm).mp
    hX.hasNeighborhoodNShadowing_two

end TwoSidedQFTShadowingMetric

/-! ### 3. Forward neighborhood $2$-shadowing for one-sided subshifts of quasi-finite type -/

section OneSidedQFTTower

variable {A : Type*} [TopologicalSpace A]

private def oneSidedRight (R₀ N j : ℕ) : ℕ := R₀ + 6 * (j * N)

private lemma oneSided_prefixWord_mem_wordsOfLengthNat {X : Subshift A ℕ} {N : ℕ} {x : ℕ → X}
    (hdiag : ∀ (i j : ℕ), j ≤ 7 * N → (x i).1 j = (x (i + j)).1 0)
    (t : ℕ) {L : ℕ} (hL : L ≤ 7 * N + 1) :
    prefixWord (shift t (fun i ↦ (x i).1 0)) L ∈ (Subshift.wordsOfLengthNat X) L := by
  have heq : prefixWord (shift t (fun i ↦ (x i).1 0)) L = prefixWord (x t).1 L :=
    prefixWord_eq_iff.mpr ⟨by simp, fun k hk ↦ by
      rw [length_prefixWord] at hk
      rw [shift_apply, getElem_prefixWord _ _ _ (by simpa using hk)]
      exact (hdiag t k (by omega)).symm⟩
  exact heq ▸ ⟨(x t).1, (x t).2, rfl⟩

private def OneSidedTowerStep {X : Subshift A ℕ} (c : ℕ → A) (R₀ N j : ℕ)
    (w : List A) : Prop :=
  w.length = oneSidedRight R₀ N j ∧
    w ++ prefixWord (shift (oneSidedRight R₀ N j) c) (N + 1) ∈ (Subshift.languageNat X)

private lemma oneSided_tower_next {X : Subshift A ℕ} {M N R₀ : ℕ}
    (hqft : (Subshift.IsQuasiFiniteTypeNumberNat X) M) (hMN : M < N) (hR₀_pos : 0 < R₀) {c : ℕ → A}
    (hc_word : ∀ t : ℕ, ∀ L ≤ 7 * N + 1, prefixWord (shift t c) L ∈ (Subshift.wordsOfLengthNat X) L)
    (j : ℕ) {w : List A} (hw : OneSidedTowerStep (X := X) c R₀ N j w) :
    ∃ z : List A,
      z.length = N + 1 ∧
      OneSidedTowerStep (X := X) c R₀ N (j + 1)
        (w ++ (z ++ prefixWord (shift (oneSidedRight R₀ N j + N + 1) c) (5 * N - 1))) := by
  have hM_pos : 0 < M := hqft.1
  have hmul_succ : (j + 1) * N = j * N + N := Nat.succ_mul j N
  let cap_j := prefixWord (shift (oneSidedRight R₀ N j) c) (N + 1)
  let mid_j := prefixWord (shift (oneSidedRight R₀ N j + N + 1) c) (5 * N - 1)
  let cap_succ := prefixWord (shift (oneSidedRight R₀ N (j + 1)) c) (N + 1)
  let v := mid_j ++ cap_succ
  have hw_pos : 0 < w.length := by rw [hw.1, oneSidedRight]; omega
  have hu_mem : w ∈ (Subshift.languageNat X) := mem_languageNat_of_append_left hw.2 hw_pos
  have hcap_words : cap_j ∈ (Subshift.wordsOfLengthNat X) (N + 1) := hc_word _ (N + 1) (by omega)
  have hcap_v_eq : cap_j ++ v = prefixWord (shift (oneSidedRight R₀ N j) c) (7 * N + 1) := by
    have h1 := prefixWord_add (shift (oneSidedRight R₀ N j) c) (N + 1) (6 * N)
    rw [← shift_add (oneSidedRight R₀ N j) (N + 1) c] at h1
    have h2 := prefixWord_add (shift (oneSidedRight R₀ N j + (N + 1)) c) (5 * N - 1) (N + 1)
    rw [← shift_add (oneSidedRight R₀ N j + (N + 1)) (5 * N - 1) c] at h2
    have hlen1 : N + 1 + 6 * N = 7 * N + 1 := by omega
    have hlen2 : 5 * N - 1 + (N + 1) = 6 * N := by omega
    have hpos1 : oneSidedRight R₀ N j + (N + 1) = oneSidedRight R₀ N j + N + 1 := by omega
    have hpos2 : oneSidedRight R₀ N j + (N + 1) + (5 * N - 1) = oneSidedRight R₀ N (j + 1) := by
      dsimp only [oneSidedRight]; rw [hmul_succ]; omega
    rw [← hlen1, h1, ← hlen2, h2, hpos2]
    dsimp only [cap_j, v, mid_j, cap_succ]
    rw [hpos1]
  have hcap_v : cap_j ++ v ∈ (Subshift.languageNat X) :=
    hcap_v_eq ▸ mem_languageNat_iff.mpr ⟨7 * N + 1, by omega, hc_word _ (7 * N + 1) (by omega)⟩
  have hv_mem : v ∈ (Subshift.languageNat X) :=
    mem_languageNat_of_append_right hcap_v (by simp [v, mid_j, cap_succ])
  obtain ⟨z, hz_words, hz_lang⟩ :=
    hqft.2 w hu_mem v hv_mem (N + 1) (by omega) cap_j hcap_words hw.2 hcap_v
  have hz_len : z.length = N + 1 := length_of_mem_wordsOfLengthNat hz_words
  refine ⟨z, hz_len, ⟨?_, ?_⟩⟩
  · simp only [List.length_append, hw.1, hz_len, length_prefixWord, oneSidedRight]
    rw [hmul_succ]; omega
  · simpa only [v, List.append_assoc] using hz_lang

private theorem exists_oneSided_periodic_agree_of_qft {X : Subshift A ℕ} {M N R₀ : ℕ}
    (hqft : (Subshift.IsQuasiFiniteTypeNumberNat X) M) (hMN : M < N) (hR₀_pos : 0 < R₀)
    (hR₀_le : R₀ ≤ 4 * N) {c : ℕ → A}
    (hc_word : ∀ t : ℕ, ∀ L ≤ 7 * N + 1, prefixWord (shift t c) L ∈ (Subshift.wordsOfLengthNat X)
        L) :
    ∃ a : X, (∀ k < R₀, a.1 k = c k) ∧
      ∀ j k : ℕ, R₀ + (6 * j + 1) * N < k → k < R₀ + (6 * j + 6) * N → a.1 k = c k := by
  classical
  have hM_pos : 0 < M := hqft.1
  have hbase : OneSidedTowerStep (X := X) c R₀ N 0 (prefixWord c R₀) := by
    refine ⟨by simp [oneSidedRight], ?_⟩
    have heq : prefixWord c R₀ ++ prefixWord (shift (oneSidedRight R₀ N 0) c) (N + 1) =
        prefixWord (shift 0 c) (R₀ + (N + 1)) := by
      rw [shift_zero, show oneSidedRight R₀ N 0 = R₀ by simp [oneSidedRight],
        ← prefixWord_add c R₀ (N + 1)]
    rw [heq]
    exact mem_languageNat_iff.mpr ⟨R₀ + (N + 1), by omega, hc_word 0 (R₀ + (N + 1)) (by omega)⟩
  let tower : ∀ j : ℕ, {w : List A // OneSidedTowerStep (X := X) c R₀ N j w} :=
    Nat.rec ⟨prefixWord c R₀, hbase⟩ fun j ih ↦
      let hex := oneSided_tower_next hqft hMN hR₀_pos hc_word j ih.2
      ⟨ih.1 ++ (Classical.choose hex ++
        prefixWord (shift (oneSidedRight R₀ N j + N + 1) c) (5 * N - 1)),
        (Classical.choose_spec hex).2⟩
  have htower_step : ∀ j : ℕ, ∃ z : List A, z.length = N + 1 ∧
      (tower (j + 1)).1 =
        (tower j).1 ++ (z ++ prefixWord (shift (oneSidedRight R₀ N j + N + 1) c) (5 * N - 1)) :=
    fun j ↦
      let hex := oneSided_tower_next hqft hMN hR₀_pos hc_word j (tower j).2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩
  have hin_bounds : ∀ (j : ℕ) {k : ℕ}, k < oneSidedRight R₀ N j → k < (tower j).1.length :=
    fun j _ hk ↦ (tower j).2.1 ▸ hk
  have hmono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → oneSidedRight R₀ N j₁ ≤ oneSidedRight R₀ N j₂ :=
    fun hj ↦ by have := Nat.mul_le_mul_right N hj; dsimp only [oneSidedRight]; omega
  have hcohere_one : ∀ (j : ℕ) {k : ℕ} (hk : k < oneSidedRight R₀ N j),
      (tower (j + 1)).1[k]'(hin_bounds (j + 1) (hk.trans_le (hmono (Nat.le_succ j)))) =
        (tower j).1[k]'(hin_bounds j hk) := fun j k hk ↦ by
    obtain ⟨z, _, hstep_eq⟩ := htower_step j
    simp only [hstep_eq]; exact List.getElem_append_left (hin_bounds j hk)
  have hcohere : ∀ {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) {k : ℕ} (hk : k < oneSidedRight R₀ N j₁),
      (tower j₂).1[k]'(hin_bounds j₂ (hk.trans_le (hmono hj))) =
        (tower j₁).1[k]'(hin_bounds j₁ hk) := by
    intro j₁ j₂ hj; induction hj with
    | refl => intros; rfl
    | @step m hjm ih => intro k hk; exact (hcohere_one m (hk.trans_le (hmono hjm))).trans (ih hk)
  have hk_lt_j : ∀ k : ℕ, k < oneSidedRight R₀ N (k + 1) := fun k ↦ by
    have hle : k + 1 ≤ (k + 1) * N := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [oneSidedRight]; omega
  let seq : ℕ → A := fun k ↦ (tower (k + 1)).1[k]'(hin_bounds (k + 1) (hk_lt_j k))
  have hseq_eq_tower : ∀ (j : ℕ) {k : ℕ} (hk : k < oneSidedRight R₀ N j),
      seq k = (tower j).1[k]'(hin_bounds j hk) := fun j k hk ↦
    (hcohere (Nat.le_max_right j (k + 1)) (hk_lt_j k)).symm.trans
      (hcohere (Nat.le_max_left j (k + 1)) hk)
  have hpre_tower : ∀ j : ℕ, prefixWord seq (oneSidedRight R₀ N j) = (tower j).1 := fun j ↦
    prefixWord_eq_iff.mpr ⟨(tower j).2.1, fun _ hk ↦ hseq_eq_tower j ((tower j).2.1 ▸ hk)⟩
  have hseq_mem : seq ∈ X := mem_of_isClosed_of_forall_prefixWord_mem X.isClosed fun K ↦ by
    have hKL : K ≤ oneSidedRight R₀ N (K + 1) := (hk_lt_j K).le
    have hpref : prefixWord seq K <+: prefixWord seq (oneSidedRight R₀ N (K + 1)) := by
      rw [show oneSidedRight R₀ N (K + 1) = K + (oneSidedRight R₀ N (K + 1) - K) by omega,
        prefixWord_add]; exact List.prefix_append _ _
    have hmem_lang : (tower (K + 1)).1 ∈ (Subshift.languageNat X) :=
      mem_languageNat_of_append_left (tower (K + 1)).2.2
        (by rw [(tower (K + 1)).2.1]; exact Nat.zero_lt_of_lt (hk_lt_j K))
    exact mem_prefixLanguage_of_isPrefix (hpre_tower (K + 1) ▸ hpref)
      (mem_languageNat_iff_prefixLanguage.mp hmem_lang).2
  refine ⟨⟨seq, hseq_mem⟩, fun k hk ↦ ?_, fun j k hk_lo hk_hi ↦ ?_⟩
  · rw [Subtype.coe_mk, hseq_eq_tower 0 (by simpa [oneSidedRight] using hk)]
    exact getElem_prefixWord c R₀ k (by simpa using hk)
  · have hmul_succ : (j + 1) * N = j * N + N := Nat.succ_mul j N
    have hlo_rj : oneSidedRight R₀ N j + N < k := by
      dsimp only [oneSidedRight]; linear_combination hk_lo
    have hk_j1 : k < oneSidedRight R₀ N (j + 1) := by
      dsimp only [oneSidedRight]; rw [hmul_succ]
      have h6 : (6 * j + 6) * N = 6 * (j * N + N) := by ring
      omega
    rw [Subtype.coe_mk, hseq_eq_tower (j + 1) hk_j1]
    obtain ⟨z, hz_len, hstep_eq⟩ := htower_step j
    have hk_ge_left : (tower j).1.length ≤ k := by rw [(tower j).2.1]; omega
    have hk_ge_z : z.length ≤ k - (tower j).1.length := by rw [hz_len, (tower j).2.1]; omega
    simp only [hstep_eq]; rw [List.getElem_append_right hk_ge_left,
      List.getElem_append_right hk_ge_z, getElem_prefixWord, shift_apply, hz_len,
      (tower j).2.1]
    exact congrArg c (by omega)

end OneSidedQFTTower

section OneSidedQFTShadowing

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

private lemma oneSided_pseudoOrbit_diag {X : Subshift A ℕ} {δ : ℝ} {N : ℕ}
    (hδ_agree : ∀ u v : X,
      @Dist.dist X (Subshift.oneSidedMetricSpace X).toDist u v < δ →
        ∀ k ≤ 7 * N, u.1 k = v.1 k)
    {x : ℕ → X}
    (hx : @Dynamics.IsDeltaPseudoOrbit X (Subshift.oneSidedMetricSpace X).toPseudoMetricSpace
      (X.restrictShift 1) δ x) :
    ∀ (i j : ℕ), j ≤ 7 * N → (x i).1 j = (x (i + j)).1 0 := by
  let _ : MetricSpace X := (Subshift.oneSidedMetricSpace X)
  intro i j hj
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    have hstep := hδ_agree (X.restrictShift 1 (x i)) (x (i + 1))
      (Dynamics.isDeltaPseudoOrbit_iff.mp hx i) j (by omega)
    have h1 : (X.restrictShift 1 (x i)).1 j = (x i).1 (j + 1) := by
      rw [_root_.SymbolicDynamics.FullShift.Subshift.coe_restrictShift, shift_apply, Nat.add_comm]
    rw [← h1, hstep, ih (i + 1) (by omega), show i + 1 + j = i + (j + 1) by omega]

/-- Over a discrete alphabet `A`, every forward subshift `X : Subshift A ℕ` of quasi-finite type
has neighborhood $2$-shadowing under `X.restrictShift 1` with respect to `X.oneSidedMetricSpace`. -/
theorem IsQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two {X : Subshift A ℕ}
    (hX : (Subshift.IsQuasiFiniteTypeNat X)) :
    @Dynamics.HasNeighborhoodNShadowing X
      (Subshift.oneSidedMetricSpace X).toPseudoMetricSpace 2 (X.restrictShift 1) := by
  let _ : MetricSpace X := (Subshift.oneSidedMetricSpace X)
  rcases hX with ⟨M, hqft⟩
  have hM_pos : 0 < M := hqft.1
  refine Dynamics.hasNeighborhoodNShadowing_two_of_exists_pair fun ε hε ↦ ?_
  obtain ⟨N, hMN, hN_dist⟩ := (Subshift.exists_gt_oneSidedDist_lt_of_agree X) hε M
  obtain ⟨δ, hδ_pos, hδ_agree⟩ := (Subshift.exists_delta_agree_of_oneSidedDist_lt X) (7 * N)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  let c : ℕ → A := fun i ↦ (x i).1 0
  have hdiag := oneSided_pseudoOrbit_diag hδ_agree hx
  have hc_word : ∀ t : ℕ, ∀ L ≤ 7 * N + 1, prefixWord (shift t c) L ∈ (Subshift.wordsOfLengthNat
      X) L :=
    fun t _ hL ↦ oneSided_prefixWord_mem_wordsOfLengthNat hdiag t hL
  obtain ⟨a, ha_init, ha_per⟩ :=
    exists_oneSided_periodic_agree_of_qft hqft hMN (R₀ := 4 * N) (by omega) le_rfl hc_word
  obtain ⟨b, hb_init, hb_per⟩ :=
    exists_oneSided_periodic_agree_of_qft hqft hMN (R₀ := N) (by omega) (by omega) hc_word
  refine ⟨a, b, ?_, fun i ↦ ?_⟩
  · exact hN_dist a b fun k hk ↦ (ha_init k (by omega)).trans (hb_init k hk).symm
  · let m : ℕ := i / (6 * N)
    let r : ℕ := i % (6 * N)
    have hi_div : 6 * N * m + r = i := Nat.div_add_mod i (6 * N)
    have hr_lt : r < 6 * N := Nat.mod_lt i (by omega)
    let P : ℕ := m * N
    have hi_P : i = 6 * P + r := by dsimp only [P]; linear_combination -hi_div
    rcases le_or_gt r (3 * N) with hr_le | hr_gt
    · left
      refine hN_dist ((X.restrictShift 1)^[i] a) (x i) fun k hk ↦ ?_
      rw [coe_restrictShift_one_iterate_nat, shift_apply]
      have hx_ik := hdiag i k (by omega)
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have hP0 : P = 0 := by simp [P, hm0]
        exact (ha_init (i + k) (by omega)).trans hx_ik.symm
      · let j : ℕ := m - 1
        have hm_eq : m = j + 1 := (Nat.succ_pred_eq_of_pos hm_pos).symm
        have hP_j : P = j * N + N := by dsimp only [P]; rw [hm_eq, Nat.succ_mul]
        have ha_ik := ha_per j (i + k)
          (by rw [show 4 * N + (6 * j + 1) * N = 6 * (j * N) + 5 * N by ring]; omega)
          (by rw [show 4 * N + (6 * j + 6) * N = 6 * (j * N) + 10 * N by ring]; omega)
        exact ha_ik.trans hx_ik.symm
    · right
      refine hN_dist ((X.restrictShift 1)^[i] b) (x i) fun k hk ↦ ?_
      rw [coe_restrictShift_one_iterate_nat, shift_apply]
      have hx_ik := hdiag i k (by omega)
      have hb_ik := hb_per m (i + k)
        (by rw [show N + (6 * m + 1) * N = 6 * P + 2 * N by dsimp only [P]; ring]; omega)
        (by rw [show N + (6 * m + 6) * N = 6 * P + 7 * N by dsimp only [P]; ring]; omega)
      exact hb_ik.trans hx_ik.symm

end OneSidedQFTShadowing

section OneSidedQFTShadowingMetric

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]

/-- Over a compact discrete alphabet `A`, every forward subshift `X : Subshift A ℕ` of quasi-finite
type has neighborhood $2$-shadowing under `X.restrictShift 1` with respect to any `MetricSpace`
inducing the subspace topology on `X`. -/
theorem IsQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two_of_metric {X : Subshift A ℕ}
    (hX : (Subshift.IsQuasiFiniteTypeNat X)) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    @Dynamics.HasNeighborhoodNShadowing X m.toPseudoMetricSpace 2 (X.restrictShift 1) :=
  (Dynamics.hasNeighborhoodNShadowing_congr_metric
    (Subshift.oneSidedMetricSpace X) m (Subshift.oneSidedMetricSpace_toTopologicalSpace X) hm).mp
    hX.hasNeighborhoodNShadowing_two

end OneSidedQFTShadowingMetric

/-! ### 4. Subshifts with mixing numbers and mixing sofic subshifts -/

section MixingSubshiftShadowing

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- Over a discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` with a mixing number
has two-sided neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect to
`X.symmetricMetricSpace`. -/
theorem HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two {X : Subshift A ℤ}
    (hX : (Subshift.HasMixingNumberZ X)) :
    @Dynamics.HasTwoSidedNeighborhoodNShadowing X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace 2 (Subshift.shiftHomeomorph X) :=
  hX.isQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two

/-- Over a discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` with a mixing number
has forward neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect to
`X.symmetricMetricSpace`. -/
theorem HasMixingNumberZ.hasNeighborhoodNShadowing_two {X : Subshift A ℤ}
    (hX : (Subshift.HasMixingNumberZ X)) :
    @Dynamics.HasNeighborhoodNShadowing X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace 2 ⇑(Subshift.shiftHomeomorph X) := by
  let _ : MetricSpace X := (Subshift.symmetricMetricSpace X)
  exact hX.hasTwoSidedNeighborhoodNShadowing_two.hasNeighborhoodNShadowing

/-- Over a discrete alphabet `A`, every topologically mixing two-sided sofic subshift
`X : Subshift A ℤ` has two-sided neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect
to `X.symmetricMetricSpace`. -/
theorem IsSofic.hasTwoSidedNeighborhoodNShadowing_two_of_isTopologicallyMixing {X : Subshift A ℤ}
    (hX : X.IsSofic) (hmix : Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph X)) :
    @Dynamics.HasTwoSidedNeighborhoodNShadowing X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace 2 (Subshift.shiftHomeomorph X) :=
  ((Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberZ hX).mp
      hmix).hasTwoSidedNeighborhoodNShadowing_two

/-- Over a discrete alphabet `A`, every forward subshift `X : Subshift A ℕ` with a mixing number
has neighborhood $2$-shadowing under `X.restrictShift 1` with respect to
`X.oneSidedMetricSpace`. -/
theorem HasMixingNumberNat.hasNeighborhoodNShadowing_two {X : Subshift A ℕ}
    (hX : (Subshift.HasMixingNumberNat X)) :
    @Dynamics.HasNeighborhoodNShadowing X
      (Subshift.oneSidedMetricSpace X).toPseudoMetricSpace 2 (X.restrictShift 1) :=
  hX.isQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two

/-- Over a discrete alphabet `A`, every topologically mixing forward sofic subshift
`X : Subshift A ℕ` has neighborhood $2$-shadowing under `X.restrictShift 1` with respect to
`X.oneSidedMetricSpace`. -/
theorem IsSofic.hasNeighborhoodNShadowing_two_of_isTopologicallyMixing {X : Subshift A ℕ}
    (hX : X.IsSofic) (hmix : Dynamics.IsTopologicallyMixing (X.restrictShift 1)) :
    @Dynamics.HasNeighborhoodNShadowing X
      (Subshift.oneSidedMetricSpace X).toPseudoMetricSpace 2 (X.restrictShift 1) :=
  ((Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberNat hX).mp
      hmix).hasNeighborhoodNShadowing_two

end MixingSubshiftShadowing

section MixingSubshiftShadowingMetric

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [CompactSpace A]

/-- Over a compact discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` with a mixing
number has two-sided neighborhood $2$-shadowing under `X.shiftHomeomorph` with respect to any
`MetricSpace` inducing the subspace topology on `X`. -/
theorem HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric {X : Subshift A ℤ}
    (hX : (Subshift.HasMixingNumberZ X)) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    @Dynamics.HasTwoSidedNeighborhoodNShadowing X
      (m.replaceTopology hm.symm).toPseudoMetricSpace 2 (Subshift.shiftHomeomorph X) :=
  hX.isQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric m hm

/-- Over a compact discrete alphabet `A`, every forward subshift `X : Subshift A ℕ` with a mixing
number has neighborhood $2$-shadowing under `X.restrictShift 1` with respect to any `MetricSpace`
inducing the subspace topology on `X`. -/
theorem HasMixingNumberNat.hasNeighborhoodNShadowing_two_of_metric {X : Subshift A ℕ}
    (hX : (Subshift.HasMixingNumberNat X)) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    @Dynamics.HasNeighborhoodNShadowing X m.toPseudoMetricSpace 2 (X.restrictShift 1) :=
  hX.isQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two_of_metric m hm

end MixingSubshiftShadowingMetric

end Subshift

end Papers.arxiv_2509_04312.SymbolicDynamics.FullShift
