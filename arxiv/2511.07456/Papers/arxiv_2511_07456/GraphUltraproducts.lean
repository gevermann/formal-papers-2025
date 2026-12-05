module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.ModelTheory.Ultraproducts
public import PaperLib.Order.Filter.BoundedUltralimit
public import Papers.arxiv_2511_07456.Games
public import Papers.arxiv_2511_07456.MatrixNorms

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_07456.CycleGame
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Nonprincipal Ultrafilters, Ultralimits, and Discrete Graph Ultraproducts

This module formalizes Section 4.1 (`\section{The really, really, really, big picture}`,
`\subsection{Ultraproducts}`) of Ilijas Farah, *Games in the matrix: Director's cut*
(`arXiv:2511.07456v1`).

## Main declarations

- `Papers.arxiv_2511_07456.IsNonprincipalNatUltrafilter`,
  `Papers.arxiv_2511_07456.isNonprincipalNatUltrafilter_sets_iff`,
  `Papers.arxiv_2511_07456.exists_ultrafilter_of_isNonprincipalNatUltrafilter`: the axioms
  `(U1)`–`(U4)` defining a nonprincipal ultrafilter on `ℕ` and their equivalence with
  `Ultrafilter.IsFree`.
- `Papers.arxiv_2511_07456.existsUnique_tendsto_ultrafilter_of_isCompact`,
  `Papers.arxiv_2511_07456.tendsto_limUnder_ultrafilter_of_isCompact`,
  `Papers.arxiv_2511_07456.existsUnique_tendsto_ultrafilter_of_compactSpace`,
  `Papers.arxiv_2511_07456.tendsto_limUnder_ultrafilter_of_compactSpace`,
  `Papers.arxiv_2511_07456.existsUnique_tendsto_complex_of_bounded`,
  `Papers.arxiv_2511_07456.existsUnique_opNorm_hsNorm_ultralimit`: existence and uniqueness of
  ultralimits along an ultrafilter `U` on `ℕ` in compact Hausdorff spaces, for bounded sequences in
  `ℂ`, and for operator-norm-bounded sequences in `Matrix (Fin m) (Fin m) ℂ` (simultaneously in
  normalized Hilbert–Schmidt norm and operator norm).
- `Papers.arxiv_2511_07456.productSetoid_rel_iff`,
  `Papers.arxiv_2511_07456.graphUltraproduct`,
  `Papers.arxiv_2511_07456.graphUltraproduct_adj_iff`,
  `Papers.arxiv_2511_07456.graphUltraproduct_structure_eq`,
  `Papers.arxiv_2511_07456.graphUltraproduct_sentence_realize`: discrete graph ultraproducts
  `∏_U G_n` via `FirstOrder.Language.Ultraproduct` and Łoś's theorem for graph sentences.
- `Papers.arxiv_2511_07456.cycleGraph_ultraproduct_sentence_iff`,
  `Papers.arxiv_2511_07456.cycleGraph_ultraproduct_elementarilyEquivalent`,
  `Papers.arxiv_2511_07456.ultraproduct_sentence_iff_of_eventually_hasExtensionProperty`,
  `Papers.arxiv_2511_07456.zero_one_law_ultrafilter_limUnder`,
  `Papers.arxiv_2511_07456.exists_subseq_graphUltraproduct_sentence_iff`: the three Section 4.1
  corollaries on ultrafilter-independence of the first-order theory of `∏_U C_{m+3}`, the
  Erdős–Rényi random-graph zero–one law along free ultrafilters, and subsequence ultraproducts
  with ultrafilter-independent first-order theory.

## Source correspondence

- Source: `games-in-the-matrix.tex` (`arXiv:2511.07456v1`),
  Section 4 (`\section{The really, really, really, big picture}`), lines 446–468:
  - lines 446–454: `(U1)`–`(U4)` (`IsNonprincipalNatUltrafilter`).
  - line 455: ultralimits in `ℂ`, `M_m(ℂ)`, and compact Hausdorff spaces.
  - lines 460–467: graph ultraproducts `∏_U G_n`, Łoś's theorem, and the three corollaries for
    cycles, random graphs, and convergent subsequences.
-/

public section

namespace Papers.arxiv_2511_07456

open Filter FirstOrder FirstOrder.Language MeasureTheory ProbabilityTheory SimpleGraph
open scoped FirstOrder Topology

/-! ### 1. Nonprincipal Ultrafilters on `ℕ` (`(U1)`–`(U4)`) -/

section NatUltrafilters

/-- A family `𝒮 : Set (Set ℕ)` satisfies `(U1)`–`(U4)` of Section 4 (`arXiv:2511.07456v1`,
lines 447–452): closure under binary intersections, upward closure under supersets, the
ultrafilter dichotomy (`A ∈ 𝒮` xor `Aᶜ ∈ 𝒮`), and containing no finite set. -/
def IsNonprincipalNatUltrafilter (𝒮 : Set (Set ℕ)) : Prop :=
  (∀ A B : Set ℕ, A ∈ 𝒮 → B ∈ 𝒮 → A ∩ B ∈ 𝒮) ∧
  (∀ A C : Set ℕ, A ∈ 𝒮 → A ⊆ C → C ∈ 𝒮) ∧
  (∀ A : Set ℕ, (A ∈ 𝒮 ∧ Aᶜ ∉ 𝒮) ∨ (A ∉ 𝒮 ∧ Aᶜ ∈ 𝒮)) ∧
  (∀ F : Set ℕ, F.Finite → F ∉ 𝒮)

/-- Definitional unfolding of `IsNonprincipalNatUltrafilter`. -/
theorem isNonprincipalNatUltrafilter_def (𝒮 : Set (Set ℕ)) :
    IsNonprincipalNatUltrafilter 𝒮 =
      ((∀ A B : Set ℕ, A ∈ 𝒮 → B ∈ 𝒮 → A ∩ B ∈ 𝒮) ∧
       (∀ A C : Set ℕ, A ∈ 𝒮 → A ⊆ C → C ∈ 𝒮) ∧
       (∀ A : Set ℕ, (A ∈ 𝒮 ∧ Aᶜ ∉ 𝒮) ∨ (A ∉ 𝒮 ∧ Aᶜ ∈ 𝒮)) ∧
       (∀ F : Set ℕ, F.Finite → F ∉ 𝒮)) := by rfl

/-- Logical equivalence unfolding `IsNonprincipalNatUltrafilter`. -/
theorem isNonprincipalNatUltrafilter_iff (𝒮 : Set (Set ℕ)) :
    IsNonprincipalNatUltrafilter 𝒮 ↔
      (∀ A B : Set ℕ, A ∈ 𝒮 → B ∈ 𝒮 → A ∩ B ∈ 𝒮) ∧
      (∀ A C : Set ℕ, A ∈ 𝒮 → A ⊆ C → C ∈ 𝒮) ∧
      (∀ A : Set ℕ, (A ∈ 𝒮 ∧ Aᶜ ∉ 𝒮) ∨ (A ∉ 𝒮 ∧ Aᶜ ∈ 𝒮)) ∧
      (∀ F : Set ℕ, F.Finite → F ∉ 𝒮) := by rfl

/-- An ultrafilter `U` on `ℕ` has member family satisfying `(U1)`–`(U4)` iff `U.IsFree`. -/
theorem isNonprincipalNatUltrafilter_sets_iff (U : Ultrafilter ℕ) :
    IsNonprincipalNatUltrafilter (U : Filter ℕ).sets ↔ U.IsFree := by
  rw [isNonprincipalNatUltrafilter_iff, Ultrafilter.isFree_iff_notMem_of_finite]
  refine ⟨fun ⟨_, _, _, hfin⟩ ↦ hfin, fun hfree ↦ ?_⟩
  refine ⟨fun _ _ ↦ Filter.inter_mem, fun _ _ ↦ Filter.mem_of_superset, fun A ↦ ?_, hfree⟩
  by_cases hA : A ∈ (U : Filter ℕ)
  · exact Or.inl ⟨hA, fun hAc ↦ U.compl_notMem_iff.mpr hA hAc⟩
  · exact Or.inr ⟨hA, U.compl_mem_iff_notMem.mpr hA⟩

/-- A family `𝒮 : Set (Set ℕ)` satisfies `(U1)`–`(U4)` iff it is the member family of a free
ultrafilter `U : Ultrafilter ℕ`. -/
theorem exists_ultrafilter_of_isNonprincipalNatUltrafilter (𝒮 : Set (Set ℕ)) :
    IsNonprincipalNatUltrafilter 𝒮 ↔
      ∃ U : Ultrafilter ℕ, U.IsFree ∧ (U : Filter ℕ).sets = 𝒮 := by
  constructor
  · rintro ⟨hinter, hmono, hultra, hfin⟩
    rw [Ultrafilter.exists_isFree_sets_eq_iff]
    exact ⟨hfin ∅ Set.finite_empty, hinter, hmono,
      fun A ↦ (hultra A).imp And.left And.right, hfin⟩
  · rintro ⟨U, hU, rfl⟩
    exact (isNonprincipalNatUltrafilter_sets_iff U).mpr hU

/-- Nonprincipal ultrafilters on `ℕ` exist (e.g. `Filter.hyperfilter ℕ`). -/
theorem exists_free_nat_ultrafilter : ∃ U : Ultrafilter ℕ, U.IsFree :=
  ⟨Filter.hyperfilter ℕ, Ultrafilter.isFree_hyperfilter ℕ⟩

end NatUltrafilters

/-! ### 2. Ultralimits in Compact Hausdorff Spaces, `ℂ`, and `Matrix (Fin m) (Fin m) ℂ` -/

section Ultralimits

/-- Every sequence in a compact subset `K` of a Hausdorff space converges along an ultrafilter `U`
on `ℕ` to a unique limit. -/
theorem existsUnique_tendsto_ultrafilter_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (U : Ultrafilter ℕ) {x : ℕ → X} (hx : ∀ n : ℕ, x n ∈ K) :
    ∃! l : X, Tendsto x (U : Filter ℕ) (nhds l) := by
  have hmem : K ∈ U.map x := Filter.mem_map.mpr (Eventually.of_forall hx)
  obtain ⟨l, _, hl⟩ := hK.ultrafilter_le_nhds' (U.map x) hmem
  exact ⟨l, hl, fun l' hl' ↦ tendsto_nhds_unique hl' hl⟩

/-- Every sequence in a compact subset `K` of a nonempty Hausdorff space converges along `U` to
`(U : Filter ℕ).limUnder x`. -/
theorem tendsto_limUnder_ultrafilter_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] {K : Set X} (hK : IsCompact K) (U : Ultrafilter ℕ) {x : ℕ → X}
    (hx : ∀ n : ℕ, x n ∈ K) :
    Tendsto x (U : Filter ℕ) (nhds ((U : Filter ℕ).limUnder x)) := by
  obtain ⟨l, hl, _⟩ := existsUnique_tendsto_ultrafilter_of_isCompact hK U hx
  rwa [hl.limUnder_eq]

/-- Every sequence in a compact Hausdorff space converges along an ultrafilter `U` on `ℕ` to a
unique limit. -/
theorem existsUnique_tendsto_ultrafilter_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (U : Ultrafilter ℕ) (x : ℕ → X) :
    ∃! l : X, Tendsto x (U : Filter ℕ) (nhds l) :=
  existsUnique_tendsto_ultrafilter_of_isCompact isCompact_univ U fun _ ↦ Set.mem_univ _

/-- Every sequence in a nonempty compact Hausdorff space converges along `U` to
`(U : Filter ℕ).limUnder x`. -/
theorem tendsto_limUnder_ultrafilter_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (U : Ultrafilter ℕ) (x : ℕ → X) :
    Tendsto x (U : Filter ℕ) (nhds ((U : Filter ℕ).limUnder x)) :=
  tendsto_limUnder_ultrafilter_of_isCompact isCompact_univ U fun _ ↦ Set.mem_univ _

/-- Every bounded complex sequence `(x n)` has a unique ultralimit `l : ℂ` along `U` such that
`{n : ℕ | ‖l - x n‖ < ε} ∈ U` for every `ε > 0` (`arXiv:2511.07456v1`, line 455). -/
theorem existsUnique_tendsto_complex_of_bounded (U : Ultrafilter ℕ) {x : ℕ → ℂ}
    (hx : Bornology.IsBounded (Set.range x)) :
    ∃! l : ℂ, ∀ ε : ℝ, 0 < ε → {n : ℕ | ‖l - x n‖ < ε} ∈ (U : Filter ℕ) := by
  obtain ⟨l, hl, huniq⟩ := hx.existsUnique_tendsto_ultrafilter U
  refine ⟨l, fun ε hε ↦ ?_, fun l' hl' ↦ huniq l' (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)⟩
  · filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with n hn
    rw [norm_sub_rev, ← Complex.dist_eq]
    exact hn
  · filter_upwards [hl' ε hε] with n hn
    rw [Complex.dist_eq, norm_sub_rev]
    exact hn

/-- Every bounded complex sequence `(x n)` converges along `U` to `(U : Filter ℕ).limUnder x`. -/
theorem tendsto_limUnder_complex_of_bounded (U : Ultrafilter ℕ) {x : ℕ → ℂ}
    (hx : Bornology.IsBounded (Set.range x)) :
    Tendsto x (U : Filter ℕ) (nhds ((U : Filter ℕ).limUnder x)) :=
  hx.tendsto_limUnder_ultrafilter U

private lemma opNorm_le_sum_norm_entries {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm B ≤ ∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hdecomp : B = ∑ i : Fin m, ∑ j : Fin m, B i j • Matrix.single i j (1 : ℂ) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro c _ hcq
        simp [hcq]
      · intro hq
        exact False.elim (hq (Finset.mem_univ q))
    · intro r _ hrp
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [hrp]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  calc opNorm B
      = ‖∑ i : Fin m, ∑ j : Fin m, B i j • Matrix.single i j (1 : ℂ)‖ := by
        rw [opNorm_def, ← hdecomp]
    _ ≤ ∑ i : Fin m, ‖∑ j : Fin m, B i j • Matrix.single i j (1 : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖B i j • Matrix.single i j (1 : ℂ)‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ * opNorm (Matrix.single i j (1 : ℂ)) := by
        simp only [norm_smul, opNorm_def]
    _ = ∑ i : Fin m, ∑ j : Fin m, ‖B i j‖ := by
        simp only [singleEntry_opNorm, norm_one, mul_one]

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) (U : Filter ℕ)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) U (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) U (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have hadd : Tendsto (fun n ↦ f a n + ∑ i ∈ s, f i n) U (nhds (0 + 0)) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [add_zero] at hadd
    simpa only [Finset.sum_insert ha] using hadd

/-- Every `‖·‖_OP`-bounded sequence `(a n)` in `Matrix (Fin m) (Fin m) ℂ` has a unique ultralimit
`l` along `U` simultaneously in `‖·‖_HS` and `‖·‖_OP` (`arXiv:2511.07456v1`, line 455). -/
theorem existsUnique_opNorm_hsNorm_ultralimit {m : ℕ} (U : Ultrafilter ℕ)
    {a : ℕ → Matrix (Fin m) (Fin m) ℂ} (ha : ∃ C : ℝ, ∀ n : ℕ, opNorm (a n) ≤ C) :
    ∃! l : Matrix (Fin m) (Fin m) ℂ,
      Tendsto (fun n ↦ hsNorm (a n - l)) (U : Filter ℕ) (nhds 0) ∧
      Tendsto (fun n ↦ opNorm (a n - l)) (U : Filter ℕ) (nhds 0) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨C, hC⟩ := ha
  let l : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j ↦ (U : Filter ℕ).limUnder fun n ↦ a n i j
  have hentry_bdd : ∀ i j : Fin m, Bornology.IsBounded (Set.range fun n ↦ a n i j) := fun i j ↦
    Bornology.isBounded_range_of_forall_norm_le_of_ge (M := C) (N := 0) fun n _ ↦
      (Matrix.norm_apply_le_l2_opNorm (a n) i j).trans (hC n)
  have hentry_tendsto : ∀ i j : Fin m,
      Tendsto (fun n ↦ ‖a n i j - l i j‖) (U : Filter ℕ) (nhds 0) := fun i j ↦
    tendsto_iff_norm_sub_tendsto_zero.mp ((hentry_bdd i j).tendsto_limUnder_ultrafilter U)
  have hop_tendsto : Tendsto (fun n ↦ opNorm (a n - l)) (U : Filter ℕ) (nhds 0) := by
    have hsum_tendsto :
        Tendsto (fun n ↦ ∑ i : Fin m, ∑ j : Fin m, ‖a n i j - l i j‖)
          (U : Filter ℕ) (nhds 0) :=
      tendsto_sum_finset_zero Finset.univ (U : Filter ℕ) fun i _ ↦
        tendsto_sum_finset_zero Finset.univ (U : Filter ℕ) fun j _ ↦ hentry_tendsto i j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun n ↦ by rw [opNorm_def]; exact norm_nonneg (a n - l)) (fun n ↦ ?_)
    simpa only [Matrix.sub_apply] using opNorm_le_sum_norm_entries (a n - l)
  have hhs_tendsto : Tendsto (fun n ↦ hsNorm (a n - l)) (U : Filter ℕ) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hop_tendsto
      (fun n ↦ by
        open scoped Matrix.Norms.Frobenius in
        rw [hsNorm_def]
        exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (fun n ↦ hsNorm_le_opNorm (a n - l))
  refine ⟨l, ⟨hhs_tendsto, hop_tendsto⟩, fun l' ⟨_, hop'⟩ ↦ ?_⟩
  have hconst : Tendsto (fun _ : ℕ ↦ opNorm (l - l')) (U : Filter ℕ) (nhds 0) := by
    have hadd : Tendsto (fun n ↦ opNorm (a n - l) + opNorm (a n - l'))
        (U : Filter ℕ) (nhds (0 + 0)) := hop_tendsto.add hop'
    rw [add_zero] at hadd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      (fun _ ↦ by rw [opNorm_def]; exact norm_nonneg (l - l')) (fun n ↦ ?_)
    rw [opNorm_def, opNorm_def, opNorm_def]
    calc ‖l - l'‖
        ≤ ‖l - a n‖ + ‖a n - l'‖ := norm_sub_le_norm_sub_add_norm_sub l (a n) l'
      _ = ‖a n - l‖ + ‖a n - l'‖ := by rw [norm_sub_rev]
  have heq0 : opNorm (l - l') = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  rw [opNorm_def, norm_eq_zero, sub_eq_zero] at heq0
  exact heq0.symm

end Ultralimits

/-! ### 3. Discrete Graph Ultraproducts and Łoś's Theorem -/

section GraphUltraproducts

/-- Equivalence on `∏ n, V n` modulo an ultrafilter `U` on `ℕ`:
`(a n) ~_U (b n) ↔ {n : ℕ | a n = b n} ∈ U` (`arXiv:2511.07456v1`, line 462). -/
theorem productSetoid_rel_iff {V : ℕ → Type*} (U : Ultrafilter ℕ) (a b : ∀ n : ℕ, V n) :
    ((U : Filter ℕ).productSetoid V).r a b ↔ {n : ℕ | a n = b n} ∈ (U : Filter ℕ) :=
  Iff.rfl

/-- The discrete graph ultraproduct `∏_U G_n` on `(U : Filter ℕ).Product V`, where two equivalence
classes `Quotient.mk _ a` and `Quotient.mk _ b` are adjacent iff
`{n : ℕ | (G n).Adj (a n) (b n)} ∈ U` (`arXiv:2511.07456v1`, lines 460–466). -/
def graphUltraproduct {V : ℕ → Type*} (U : Ultrafilter ℕ)
    (G : ∀ n : ℕ, SimpleGraph (V n)) : SimpleGraph ((U : Filter ℕ).Product V) where
  Adj := Quotient.lift₂
    (fun a b : ∀ n, V n ↦ {n : ℕ | (G n).Adj (a n) (b n)} ∈ (U : Filter ℕ))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ propext ⟨fun h ↦ Filter.mem_of_superset
        (Filter.inter_mem h (Filter.inter_mem ha hb)) fun n ⟨h1, h2, h3⟩ ↦ by
          change a₁ n = a₂ n at h2
          change b₁ n = b₂ n at h3
          rw [Set.mem_ofPred_eq, ← h2, ← h3]
          exact h1,
      fun h ↦ Filter.mem_of_superset
        (Filter.inter_mem h (Filter.inter_mem ha hb)) fun n ⟨h1, h2, h3⟩ ↦ by
          change a₁ n = a₂ n at h2
          change b₁ n = b₂ n at h3
          rw [Set.mem_ofPred_eq, h2, h3]
          exact h1⟩)
  symm := ⟨Quotient.ind₂ fun a b h ↦
    Filter.mem_of_superset h fun n hn ↦ by
      rw [Set.mem_ofPred_eq, SimpleGraph.adj_comm]
      exact hn⟩
  loopless := ⟨Quotient.ind fun a h ↦
    U.neBot.ne (Filter.empty_mem_iff_bot.mp
      (Filter.mem_of_superset h fun n hn ↦ (G n).loopless.irrefl (a n) hn))⟩

/-- Adjacency characterization on quotient representatives in `graphUltraproduct U G`. -/
@[simp] theorem graphUltraproduct_adj_iff {V : ℕ → Type*}
    (U : Ultrafilter ℕ) (G : ∀ n : ℕ, SimpleGraph (V n)) (a b : ∀ n : ℕ, V n) :
    (graphUltraproduct U G).Adj
        (Quotient.mk ((U : Filter ℕ).productSetoid V) a)
        (Quotient.mk ((U : Filter ℕ).productSetoid V) b) ↔
      {n : ℕ | (G n).Adj (a n) (b n)} ∈ (U : Filter ℕ) :=
  Iff.rfl

/-- The first-order `Language.graph` structure induced by `graphUltraproduct U G` coincides
with `FirstOrder.Language.Ultraproduct.structure`. -/
theorem graphUltraproduct_structure_eq {V : ℕ → Type*}
    (U : Ultrafilter ℕ) (G : ∀ n : ℕ, SimpleGraph (V n)) :
    (graphUltraproduct U G).structure =
      @FirstOrder.Language.Ultraproduct.structure ℕ V U Language.graph
        (fun n ↦ (G n).structure) := by
  let := fun n ↦ (G n).structure
  ext
  case funMap n f xs => exact isEmptyElim f
  case RelMap n r xs =>
    match n, r with
    | 2, .adj =>
      obtain ⟨a, ha⟩ := Quotient.exists_rep (xs 0)
      obtain ⟨b, hb⟩ := Quotient.exists_rep (xs 1)
      have hvec : xs = ![⟦a⟧, ⟦b⟧] := by
        funext i
        fin_cases i
        · exact ha.symm
        · exact hb.symm
      rw [hvec]
      rfl

/-- **Łoś's Theorem for Graph Ultraproducts** (`arXiv:2511.07456v1`, lines 466–467): a first-order
graph sentence `φ` holds in `∏_U G_n` iff `{n : ℕ | G_n ⊨ φ} ∈ U`. -/
theorem graphUltraproduct_sentence_realize {V : ℕ → Type*} [∀ n, Nonempty (V n)]
    (U : Ultrafilter ℕ) (G : ∀ n : ℕ, SimpleGraph (V n)) (φ : Language.graph.Sentence) :
    @Sentence.Realize Language.graph ((U : Filter ℕ).Product V)
        (graphUltraproduct U G).structure φ ↔
      {n : ℕ | @Sentence.Realize Language.graph (V n) (G n).structure φ} ∈ (U : Filter ℕ) := by
  rw [graphUltraproduct_structure_eq]
  exact @FirstOrder.Language.Ultraproduct.sentence_realize ℕ V U Language.graph
    (fun n ↦ (G n).structure) _ φ

end GraphUltraproducts

/-! ### 4. Section 4.1 Corollaries: Cycles, Random Graphs, and Convergent Subsequences -/

section Section4Corollaries

/-- **Section 4.1 Corollary (i)** (`arXiv:2511.07456v1`, line 467): the first-order theory of
`∏_U C_{m + 3}` does not depend on the choice of nonprincipal ultrafilter `U` on `ℕ`. -/
theorem cycleGraph_ultraproduct_sentence_iff {U V : Ultrafilter ℕ}
    (hU : U.IsFree) (hV : V.IsFree) (φ : Language.graph.Sentence) :
    @Sentence.Realize Language.graph ((U : Filter ℕ).Product fun m ↦ Fin (m + 3))
        (graphUltraproduct U fun m ↦ SimpleGraph.cycleGraph (m + 3)).structure φ ↔
      @Sentence.Realize Language.graph ((V : Filter ℕ).Product fun m ↦ Fin (m + 3))
        (graphUltraproduct V fun m ↦ SimpleGraph.cycleGraph (m + 3)).structure φ := by
  rw [graphUltraproduct_sentence_realize, graphUltraproduct_sentence_realize]
  let n := φ.quantifierRank
  let M := 2 ^ (n + 1)
  have hagree : ∀ m : ℕ, M < m →
      (@Sentence.Realize Language.graph (Fin (m + 3)) (cycleGraph (m + 3)).structure φ ↔
        @Sentence.Realize Language.graph (Fin (M + 4)) (cycleGraph (M + 4)).structure φ) := by
    intro m hm
    have hMpos : 0 < M := Nat.two_pow_pos _
    have hwin : DuplicatorWins (cycleGraph (m + 3)) (cycleGraph (M + 4)) n :=
      duplicatorWins_cycleGraph (by omega) (by omega) (lt_min (by omega) (by omega))
    exact (duplicatorWins_iff_forall_sentence _ _ n).mp hwin φ le_rfl
  have hU_ev : {m : ℕ | M < m} ∈ (U : Filter ℕ) := hU.le_atTop (Filter.eventually_gt_atTop M)
  have hV_ev : {m : ℕ | M < m} ∈ (V : Filter ℕ) := hV.le_atTop (Filter.eventually_gt_atTop M)
  constructor
  · intro hmem
    have hbase : @Sentence.Realize Language.graph (Fin (M + 4))
        (cycleGraph (M + 4)).structure φ := by
      obtain ⟨m, hm1, hm2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem hU_ev)
      exact (hagree m hm2).mp hm1
    exact Filter.mem_of_superset hV_ev fun m hm ↦ (hagree m hm).mpr hbase
  · intro hmem
    have hbase : @Sentence.Realize Language.graph (Fin (M + 4))
        (cycleGraph (M + 4)).structure φ := by
      obtain ⟨m, hm1, hm2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem hV_ev)
      exact (hagree m hm2).mp hm1
    exact Filter.mem_of_superset hU_ev fun m hm ↦ (hagree m hm).mpr hbase

/-- Elementarily equivalent formulation of Section 4.1 Corollary (i) for `∏_U C_{m + 3}`. -/
theorem cycleGraph_ultraproduct_elementarilyEquivalent {U V : Ultrafilter ℕ}
    (hU : U.IsFree) (hV : V.IsFree) :
    @ElementarilyEquivalent Language.graph
        ((U : Filter ℕ).Product fun m ↦ Fin (m + 3))
        ((V : Filter ℕ).Product fun m ↦ Fin (m + 3))
        (graphUltraproduct U fun m ↦ SimpleGraph.cycleGraph (m + 3)).structure
        (graphUltraproduct V fun m ↦ SimpleGraph.cycleGraph (m + 3)).structure := by
  let := (graphUltraproduct U fun m ↦ SimpleGraph.cycleGraph (m + 3)).structure
  let := (graphUltraproduct V fun m ↦ SimpleGraph.cycleGraph (m + 3)).structure
  exact elementarilyEquivalent_iff.mpr (cycleGraph_ultraproduct_sentence_iff hU hV)

/-- **Section 4.1 Corollary (ii), structural form** (`arXiv:2511.07456v1`, line 467): any
sequence of graphs `(G m)` eventually satisfying `HasExtensionProperty (G m) n` for every `n`
(as holds asymptotically almost surely in `G(m, 1/2)`) has ultraproduct `∏_U G m` whose
first-order theory is independent of the choice of nonprincipal ultrafilter `U` on `ℕ`. -/
theorem ultraproduct_sentence_iff_of_eventually_hasExtensionProperty
    (G : ∀ m : ℕ, SimpleGraph (Fin (m + 1)))
    (hext : ∀ n : ℕ, ∀ᶠ m in atTop, HasExtensionProperty (G m) n)
    {U V : Ultrafilter ℕ} (hU : U.IsFree) (hV : V.IsFree) (φ : Language.graph.Sentence) :
    @Sentence.Realize Language.graph ((U : Filter ℕ).Product fun m ↦ Fin (m + 1))
        (graphUltraproduct U G).structure φ ↔
      @Sentence.Realize Language.graph ((V : Filter ℕ).Product fun m ↦ Fin (m + 1))
        (graphUltraproduct V G).structure φ := by
  rw [graphUltraproduct_sentence_realize, graphUltraproduct_sentence_realize]
  let n := φ.quantifierRank
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hext n)
  have hagree : ∀ m : ℕ, N ≤ m →
      (@Sentence.Realize Language.graph (Fin (m + 1)) (G m).structure φ ↔
        @Sentence.Realize Language.graph (Fin (N + 1)) (G N).structure φ) := fun m hm ↦
    (duplicatorWins_iff_forall_sentence _ _ n).mp
      (duplicatorWins_of_hasExtensionProperty (hN m hm) (hN N le_rfl)) φ le_rfl
  have hU_ev : {m : ℕ | N ≤ m} ∈ (U : Filter ℕ) := hU.le_atTop (Filter.eventually_ge_atTop N)
  have hV_ev : {m : ℕ | N ≤ m} ∈ (V : Filter ℕ) := hV.le_atTop (Filter.eventually_ge_atTop N)
  constructor
  · intro hmem
    have hbase : @Sentence.Realize Language.graph (Fin (N + 1)) (G N).structure φ := by
      obtain ⟨m, hm1, hm2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem hU_ev)
      exact (hagree m hm2).mp hm1
    exact Filter.mem_of_superset hV_ev fun m hm ↦ (hagree m hm).mpr hbase
  · intro hmem
    have hbase : @Sentence.Realize Language.graph (Fin (N + 1)) (G N).structure φ := by
      obtain ⟨m, hm1, hm2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem hV_ev)
      exact (hagree m hm2).mp hm1
    exact Filter.mem_of_superset hU_ev fun m hm ↦ (hagree m hm).mpr hbase

/-- **Section 4.1 Corollary (ii), zero–one law along free ultrafilters**: for every first-order
graph sentence `φ`, the `U`-ultralimit of the Erdős–Rényi probability
`ℙ_{G(m, 1/2)}(G ⊨ φ)` is either `0` for every nonprincipal ultrafilter `U` on `ℕ`, or `1` for
every nonprincipal ultrafilter `U` on `ℕ`. -/
theorem zero_one_law_ultrafilter_limUnder (φ : Language.graph.Sentence) :
    (∀ U : Ultrafilter ℕ, U.IsFree →
      (U : Filter ℕ).limUnder (fun m : ℕ ↦
        (erdosRenyiMeasure (Fin m) ⟨1 / 2, by norm_num⟩).real
          {G : SimpleGraph (Fin m) |
            @Sentence.Realize Language.graph (Fin m) G.structure φ}) = 0) ∨
    (∀ U : Ultrafilter ℕ, U.IsFree →
      (U : Filter ℕ).limUnder (fun m : ℕ ↦
        (erdosRenyiMeasure (Fin m) ⟨1 / 2, by norm_num⟩).real
          {G : SimpleGraph (Fin m) |
            @Sentence.Realize Language.graph (Fin m) G.structure φ}) = 1) :=
  (zero_one_law_sentence φ).imp
    (fun h0 _ hU ↦ hU.limUnder_eq_of_tendsto_atTop h0)
    (fun h1 _ hU ↦ hU.limUnder_eq_of_tendsto_atTop h1)

/-- **Section 4.1 Corollary (iii)** (`arXiv:2511.07456v1`, line 467): every sequence of graphs
`(G m)` admits a strictly increasing subsequence `(G (m i))` whose ultraproduct
`∏_U G (m i)` has first-order theory independent of the choice of nonprincipal ultrafilter `U`
on `ℕ`. -/
theorem exists_subseq_graphUltraproduct_sentence_iff {V : ℕ → Type*} [∀ n, Nonempty (V n)]
    (G : ∀ m : ℕ, SimpleGraph (V m)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ {U V' : Ultrafilter ℕ}, U.IsFree → V'.IsFree → ∀ φ : Language.graph.Sentence,
        @Sentence.Realize Language.graph ((U : Filter ℕ).Product fun i : ℕ ↦ V (m i))
            (graphUltraproduct U fun i ↦ G (m i)).structure φ ↔
          @Sentence.Realize Language.graph ((V' : Filter ℕ).Product fun i : ℕ ↦ V (m i))
            (graphUltraproduct V' fun i ↦ G (m i)).structure φ := by
  obtain ⟨m, hm_mono, hconv⟩ := exists_subseq_duplicatorWins G
  refine ⟨m, hm_mono, fun {U V'} hU hV φ ↦ ?_⟩
  rw [graphUltraproduct_sentence_realize, graphUltraproduct_sentence_realize]
  let n := φ.quantifierRank
  obtain ⟨K, hK⟩ := hconv n
  have hagree : ∀ i : ℕ, K < i →
      (@Sentence.Realize Language.graph (V (m i)) (G (m i)).structure φ ↔
        @Sentence.Realize Language.graph (V (m (K + 1))) (G (m (K + 1))).structure φ) := by
    intro i hi
    have hmi : K < m i := lt_of_lt_of_le hi (hm_mono.id_le i)
    have hmK : K < m (K + 1) := lt_of_lt_of_le (Nat.lt_succ_self K) (hm_mono.id_le (K + 1))
    exact (duplicatorWins_iff_forall_sentence _ _ n).mp
      (hK i (K + 1) (lt_min hmi hmK)) φ le_rfl
  have hU_ev : {i : ℕ | K < i} ∈ (U : Filter ℕ) := hU.le_atTop (Filter.eventually_gt_atTop K)
  have hV_ev : {i : ℕ | K < i} ∈ (V' : Filter ℕ) := hV.le_atTop (Filter.eventually_gt_atTop K)
  constructor
  · intro hmem
    have hbase : @Sentence.Realize Language.graph (V (m (K + 1))) (G (m (K + 1))).structure φ := by
      obtain ⟨i, hi1, hi2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem hU_ev)
      exact (hagree i hi2).mp hi1
    exact Filter.mem_of_superset hV_ev fun i hi ↦ (hagree i hi).mpr hbase
  · intro hmem
    have hbase : @Sentence.Realize Language.graph (V (m (K + 1))) (G (m (K + 1))).structure φ := by
      obtain ⟨i, hi1, hi2⟩ := Filter.Eventually.exists (Filter.inter_mem hmem hV_ev)
      exact (hagree i hi2).mp hi1
    exact Filter.mem_of_superset hU_ev fun i hi ↦ (hagree i hi).mpr hbase

end Section4Corollaries

end Papers.arxiv_2511_07456
