module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.KSubmodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separable Coordinate Sums and Constrained Orthant Monotonization

This module formalizes separable coordinate sums of submodular and supermodular set functions on
$k$-subpartitions, together with constrained affine, positive-part, and per-element $\beta$-shifted
orthant monotonization transformations turning orthant-submodular functions on `KSubpartition k E`
into monotone $k$-submodular functions below a reference bound $\mathbf{V}$, all proved under
standard Lean axioms.

## Main declarations

- `antitone_sum_of_antitone`, `monotone_sum_of_monotone`, `isOrthantSubmodular_sum`,
  `isOrthantSupermodular_sum`, `isPairwiseAntitone_sum_of_antitone`,
  `isPairwiseMonotone_sum_of_monotone`, `isKSupermodular_sum_of_antitone`,
  `isKSubmodular_sum_of_monotone`: monotonicity, antitonicity, orthant sub/supermodularity, and
  $k$-sub/supermodularity of separable coordinate sums $\mathbf{S} \mapsto \sum_{i=1}^k F_i(S_i)$.
- `orthantMonotonize`, `orthantMonotonize_def`, `orthantMonotonize_bot`,
  `orthantMonotonize_sub_eq`, `orthantMonotonize_inf_eq_of_le`, `monotone_orthantMonotonize_inf`,
  `isKSubmodular_orthantMonotonize_inf`, `monotoneOn_orthantMonotonize`,
  `orthantMonotonize_inf_add_sqcup_le`: constrained affine orthant monotonization relative to
  $\mathbf{V}$ and shift $\beta \in \mathbb{R}$.
- `posPartOrthantWeight`, `posPartOrthantWeight_nonneg`, `le_posPartOrthantWeight`,
  `posPartOrthantMonotonize`, `posPartOrthantMonotonize_bot`,
  `posPartOrthantMonotonize_sub_sum_eq`, `posPartOrthantMonotonize_inf_eq_of_le`,
  `monotone_posPartOrthantMonotonize_inf`, `isKSubmodular_posPartOrthantMonotonize_inf`,
  `monotoneOn_posPartOrthantMonotonize`, `posPartOrthantMonotonize_inf_add_sqcup_le`: homogeneous
  positive-part orthant monotonization with nonnegative coordinate weights.
- `shiftedOrthantWeight`, `shiftedOrthantWeight_nonneg_of_le`, `shiftedOrthantWeight_nonneg`,
  `le_shiftedOrthantWeight_of_nonpos`, `shiftedOrthantMonotonize`, `shiftedOrthantMonotonize_bot`,
  `shiftedOrthantMonotonize_sub_sum_eq`, `shiftedOrthantMonotonize_zero`,
  `shiftedOrthantMonotonize_inf_eq_of_le`, `monotone_shiftedOrthantMonotonize_inf`,
  `isKSubmodular_shiftedOrthantMonotonize_inf`, `monotoneOn_shiftedOrthantMonotonize`,
  `shiftedOrthantMonotonize_inf_add_sqcup_le`: homogeneous per-element $\beta$-shifted orthant
  monotonization.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{lem:sum_nonincr_supmod}`: `antitone_sum_of_antitone`, `isOrthantSupermodular_sum`,
  `isPairwiseAntitone_sum_of_antitone`, `isKSupermodular_sum_of_antitone`.
- `\label{lem:sum_nondecr_submod}`: `monotone_sum_of_monotone`, `isOrthantSubmodular_sum`,
  `isPairwiseMonotone_sum_of_monotone`, `isKSubmodular_sum_of_monotone`.
- `\label{thm:monotonize-k}`: `orthantMonotonize`, `orthantMonotonize_def`,
  `orthantMonotonize_bot`, `orthantMonotonize_sub_eq`, `orthantMonotonize_inf_eq_of_le`,
  `monotone_orthantMonotonize_inf`, `isKSubmodular_orthantMonotonize_inf`,
  `monotoneOn_orthantMonotonize`, `orthantMonotonize_inf_add_sqcup_le`, `posPartOrthantWeight`,
  `posPartOrthantWeight_nonneg`, `posPartOrthantMonotonize`, `posPartOrthantMonotonize_bot`,
  `posPartOrthantMonotonize_sub_sum_eq`, `posPartOrthantMonotonize_inf_eq_of_le`,
  `monotone_posPartOrthantMonotonize_inf`, `isKSubmodular_posPartOrthantMonotonize_inf`,
  `monotoneOn_posPartOrthantMonotonize`, `posPartOrthantMonotonize_inf_add_sqcup_le`,
  `shiftedOrthantWeight`, `shiftedOrthantWeight_nonneg_of_le`, `shiftedOrthantWeight_nonneg`,
  `shiftedOrthantMonotonize`, `shiftedOrthantMonotonize_bot`,
  `shiftedOrthantMonotonize_sub_sum_eq`, `shiftedOrthantMonotonize_inf_eq_of_le`,
  `monotone_shiftedOrthantMonotonize_inf`, `isKSubmodular_shiftedOrthantMonotonize_inf`,
  `monotoneOn_shiftedOrthantMonotonize`, `shiftedOrthantMonotonize_inf_add_sqcup_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23340

open Optimization Finset
open scoped BigOperators

/-! ### 1. Separable Coordinate Sums of Submodular and Supermodular Set Functions -/

section SeparableOrder
variable {k : ℕ} {E : Type*}

/-- If every coordinate set function $F_i : \mathrm{Finset}\,E \to \mathbb{R}$ is antitone, then
the separable coordinate sum $\mathbf{S} \mapsto \sum_{i=1}^k F_i(S_i)$ is antitone on
`KSubpartition k E`. -/
theorem antitone_sum_of_antitone {F : Fin k → Finset E → ℝ} (hanti : ∀ i, Antitone (F i)) :
    Antitone (fun S : KSubpartition k E ↦ ∑ i : Fin k, F i (S.parts i)) :=
  fun _ _ hST ↦ Finset.sum_le_sum fun i _ ↦ hanti i (hST i)

/-- If every coordinate set function $G_i : \mathrm{Finset}\,E \to \mathbb{R}$ is monotone, then
the separable coordinate sum $\mathbf{S} \mapsto \sum_{i=1}^k G_i(S_i)$ is monotone on
`KSubpartition k E`. -/
theorem monotone_sum_of_monotone {G : Fin k → Finset E → ℝ} (hmono : ∀ i, Monotone (G i)) :
    Monotone (fun S : KSubpartition k E ↦ ∑ i : Fin k, G i (S.parts i)) :=
  fun _ _ hST ↦ Finset.sum_le_sum fun i _ ↦ hmono i (hST i)

end SeparableOrder

section SeparableKSubmodular
variable {k : ℕ} {E : Type*} [DecidableEq E]

private lemma kMarginalGain_coord_sum_of_notMem_supp (F : Fin k → Finset E → ℝ) (i : Fin k)
    {e : E} {S : KSubpartition k E} (he : e ∉ S.supp) :
    kMarginalGain (fun T : KSubpartition k E ↦ ∑ l : Fin k, F l (T.parts l)) i e S =
      marginalReturn (F i) e (S.parts i) := by
  rw [kMarginalGain_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [S.assign_parts_self, marginalReturn_def]
  · intro l _ hli; rw [S.assign_parts_of_notMem_supp i he l]; simp [hli]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A separable coordinate sum $\mathbf{S} \mapsto \sum_{i=1}^k F_i(S_i)$ of submodular set
functions $F_i : \mathrm{Finset}\,E \to \mathbb{R}$ is orthant submodular on
`KSubpartition k E`. -/
theorem isOrthantSubmodular_sum {F : Fin k → Finset E → ℝ}
    (hF : ∀ i, TauCeti.IsSubmodular (F i)) :
    IsOrthantSubmodular (fun S : KSubpartition k E ↦ ∑ i : Fin k, F i (S.parts i)) := by
  intro S T hST i e heT
  rw [kMarginalGain_coord_sum_of_notMem_supp F i heT,
    kMarginalGain_coord_sum_of_notMem_supp F i (fun h ↦ heT (KSubpartition.supp_mono hST h))]
  exact (hF i).marginalReturn_le_of_subset (hST i) fun h ↦ heT (T.subset_supp i h)

/-- A separable coordinate sum $\mathbf{S} \mapsto \sum_{i=1}^k F_i(S_i)$ of supermodular set
functions $F_i : \mathrm{Finset}\,E \to \mathbb{R}$ (represented via submodularity of $-F_i$) is
orthant supermodular on `KSubpartition k E`. -/
theorem isOrthantSupermodular_sum {F : Fin k → Finset E → ℝ}
    (hF : ∀ i, TauCeti.IsSubmodular (fun A ↦ -F i A)) :
    IsOrthantSupermodular (fun S : KSubpartition k E ↦ ∑ i : Fin k, F i (S.parts i)) := by
  intro S T hST i e heT
  rw [kMarginalGain_coord_sum_of_notMem_supp F i (fun h ↦ heT (KSubpartition.supp_mono hST h)),
    kMarginalGain_coord_sum_of_notMem_supp F i heT]
  have h := (hF i).marginalReturn_le_of_subset (hST i) fun h ↦ heT (T.subset_supp i h)
  simp only [marginalReturn_neg] at h; linarith

/-- A separable coordinate sum $\mathbf{S} \mapsto \sum_{i=1}^k F_i(S_i)$ of antitone set functions
is pairwise antitone on `KSubpartition k E`. -/
theorem isPairwiseAntitone_sum_of_antitone {F : Fin k → Finset E → ℝ}
    (hanti : ∀ i, Antitone (F i)) :
    IsPairwiseAntitone (fun S : KSubpartition k E ↦ ∑ i : Fin k, F i (S.parts i)) := by
  intro S i j _ e heS
  rw [kMarginalGain_coord_sum_of_notMem_supp F i heS,
    kMarginalGain_coord_sum_of_notMem_supp F j heS, marginalReturn_def, marginalReturn_def]
  linarith [hanti i (Finset.subset_insert e (S.parts i)),
    hanti j (Finset.subset_insert e (S.parts j))]

/-- A separable coordinate sum $\mathbf{S} \mapsto \sum_{i=1}^k G_i(S_i)$ of monotone set functions
is pairwise monotone on `KSubpartition k E`. -/
theorem isPairwiseMonotone_sum_of_monotone {G : Fin k → Finset E → ℝ}
    (hmono : ∀ i, Monotone (G i)) :
    IsPairwiseMonotone (fun S : KSubpartition k E ↦ ∑ i : Fin k, G i (S.parts i)) :=
  (monotone_sum_of_monotone hmono).isPairwiseMonotone

/-- If every coordinate function $F_i : \mathrm{Finset}\,E \to \mathbb{R}$ is antitone and
supermodular, then $\mathbf{S} \mapsto \sum_{i=1}^k F_i(S_i)$ is $k$-supermodular on
`KSubpartition k E`. -/
theorem isKSupermodular_sum_of_antitone {F : Fin k → Finset E → ℝ}
    (hanti : ∀ i, Antitone (F i)) (hsup : ∀ i, TauCeti.IsSubmodular (fun A ↦ -F i A)) :
    IsKSupermodular (fun S : KSubpartition k E ↦ ∑ i : Fin k, F i (S.parts i)) :=
  isKSupermodular_iff_isOrthantSupermodular_and_isPairwiseAntitone.mpr
    ⟨isOrthantSupermodular_sum hsup, isPairwiseAntitone_sum_of_antitone hanti⟩

/-- If every coordinate function $G_i : \mathrm{Finset}\,E \to \mathbb{R}$ is monotone and
submodular, then $\mathbf{S} \mapsto \sum_{i=1}^k G_i(S_i)$ is $k$-submodular on
`KSubpartition k E`. -/
theorem isKSubmodular_sum_of_monotone {G : Fin k → Finset E → ℝ}
    (hmono : ∀ i, Monotone (G i)) (hsub : ∀ i, TauCeti.IsSubmodular (G i)) :
    IsKSubmodular (fun S : KSubpartition k E ↦ ∑ i : Fin k, G i (S.parts i)) := by
  have hks := isKSupermodular_sum_of_antitone (F := fun i A ↦ -G i A)
    (fun i _ _ hAB ↦ neg_le_neg (hmono i hAB)) (fun i ↦ by simpa using hsub i)
  rw [isKSupermodular_def] at hks
  convert hks using 1; ext S; simp [Finset.sum_neg_distrib]

end SeparableKSubmodular

/-! ### 2. Constrained Affine, Positive-Part, and Shifted Orthant Monotonization -/

section OrthantMonotonize
variable {k : ℕ} {E : Type*} [DecidableEq E]

private lemma assign_inf_of_notMem_supp {S V : KSubpartition k E} {i : Fin k} {e : E}
    (heS : e ∉ S.supp) :
    S.assign i e ⊓ V = if e ∈ V.parts i then (S ⊓ V).assign i e else S ⊓ V := by
  have heSV : e ∉ (S ⊓ V).supp := fun h ↦ heS (KSubpartition.supp_mono inf_le_left h)
  apply KSubpartition.ext; funext j; split_ifs with heV
  · rw [KSubpartition.inf_parts, S.assign_parts_of_notMem_supp i heS j,
      (S ⊓ V).assign_parts_of_notMem_supp i heSV j, KSubpartition.inf_parts]
    split_ifs with hji <;> [rw [hji, Finset.insert_inter_of_mem heV]; rfl]
  · rw [KSubpartition.inf_parts, S.assign_parts_of_notMem_supp i heS j, KSubpartition.inf_parts]
    split_ifs with hji <;> [rw [hji, Finset.insert_inter_of_notMem heV]; rfl]

private lemma monotone_and_isKSubmodular_clamped_orthant {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (V : KSubpartition k E) (β : ℝ) (w : Fin k → E → ℝ)
    (hw : ∀ i, ∀ e ∈ V.parts i, f (V.eraseAt i e) - f V ≤ w i e) :
    let g : KSubpartition k E → ℝ :=
      fun S ↦ f S - β + ∑ i : Fin k, ∑ e ∈ S.parts i, w i e
    Monotone (fun S ↦ g (S ⊓ V)) ∧ IsKSubmodular (fun S ↦ g (S ⊓ V)) := by
  intro g; let gClamp : KSubpartition k E → ℝ := fun S ↦ g (S ⊓ V)
  have hgain : ∀ (S : KSubpartition k E) (i : Fin k) {e : E}, e ∉ S.supp →
      kMarginalGain gClamp i e S =
        if e ∈ V.parts i then kMarginalGain f i e (S ⊓ V) + w i e else 0 := by
    intro S i e heS; rw [kMarginalGain_def]
    change g (S.assign i e ⊓ V) - g (S ⊓ V) = _; rw [assign_inf_of_notMem_supp heS]
    split_ifs with heV
    · have heSV : e ∉ (S ⊓ V).supp := fun h ↦ heS (KSubpartition.supp_mono inf_le_left h)
      have hmod := kMarginalGain_coordSum_of_notMem_supp w i heSV
      rw [kMarginalGain_def] at hmod; dsimp only [g]; rw [kMarginalGain_def]; linarith
    · exact sub_self _
  have hmono : Monotone gClamp := by
    rw [monotone_iff_kMarginalGain_nonneg]; intro S i e heS; rw [hgain S i heS]
    split_ifs with heV
    · have hSV_le : S ⊓ V ≤ V.eraseAt i e := fun j ↦ by
        by_cases hji : j = i
        · rw [hji, KSubpartition.inf_parts, KSubpartition.eraseAt_parts_self]
          exact Finset.subset_erase.mpr
            ⟨Finset.inter_subset_right, fun h ↦ heS (S.subset_supp i (Finset.mem_inter.mp h).1)⟩
        · rw [KSubpartition.inf_parts, V.eraseAt_parts_ne e hji]; exact Finset.inter_subset_right
      have hort_V := hf hSV_le i (V.notMem_supp_eraseAt_of_mem heV)
      rw [kMarginalGain_def, V.assign_eraseAt_of_mem heV] at hort_V; linarith [hw i e heV]
    · exact le_rfl
  have hort_clamp : IsOrthantSubmodular gClamp := by
    intro S T hST i e heT
    rw [hgain T i heT, hgain S i (fun h ↦ heT (KSubpartition.supp_mono hST h))]
    split_ifs with heV
    · linarith [hf (inf_le_inf_right V hST) i
        (fun h ↦ heT (KSubpartition.supp_mono inf_le_left h))]
    · exact le_rfl
  exact ⟨hmono, isKSubmodular_of_isOrthantSubmodular_of_isPairwiseMonotone
    hort_clamp hmono.isPairwiseMonotone⟩

/-- Constrained affine orthant monotonization
$g(\mathbf{S}) = f(\mathbf{S}) - \beta + \sum_{i=1}^k \sum_{e \in S_i}
(f(\mathbf{V}_{-e,i}) - f(\mathbf{V}))$ relative to an upper bound
`V : KSubpartition k E` and scalar shift `β : ℝ`. -/
def orthantMonotonize (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (β : ℝ)
    (S : KSubpartition k E) : ℝ :=
  f S - β + ∑ i : Fin k, ∑ e ∈ S.parts i, (f (V.eraseAt i e) - f V)

/-- Definitional formula for `orthantMonotonize`. -/
theorem orthantMonotonize_def (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (β : ℝ)
    (S : KSubpartition k E) :
    orthantMonotonize f V β S =
      f S - β + ∑ i : Fin k, ∑ e ∈ S.parts i, (f (V.eraseAt i e) - f V) := rfl

/-- Value of `orthantMonotonize` on the empty $k$-subpartition `⊥`. -/
@[simp, grind =] theorem orthantMonotonize_bot (f : KSubpartition k E → ℝ)
    (V : KSubpartition k E) (β : ℝ) :
    orthantMonotonize f V β ⊥ = f ⊥ - β := by simp [orthantMonotonize]

/-- Subtracting the affine penalty $-\beta + \sum_{i=1}^k \sum_{e \in S_i} (f(\mathbf{V}_{-e,i}) -
f(\mathbf{V}))$ from `orthantMonotonize f V β S` recovers `f S`. -/
theorem orthantMonotonize_sub_eq (f : KSubpartition k E → ℝ)
    (V : KSubpartition k E) (β : ℝ) (S : KSubpartition k E) :
    orthantMonotonize f V β S -
      (-β + ∑ i : Fin k, ∑ e ∈ S.parts i, (f (V.eraseAt i e) - f V)) = f S := by
  rw [orthantMonotonize_def]; ring

/-- Clamping `orthantMonotonize f V β` to `S ⊓ V` agrees with `orthantMonotonize` whenever
`S ≤ V`. -/
theorem orthantMonotonize_inf_eq_of_le (f : KSubpartition k E → ℝ) (β : ℝ)
    {V S : KSubpartition k E} (hSV : S ≤ V) :
    orthantMonotonize f V β (S ⊓ V) = orthantMonotonize f V β S := by rw [inf_of_le_left hSV]

/-- If `f` is orthant submodular, then clamping `orthantMonotonize f V β` via `S ↦ S ⊓ V` yields a
globally monotone function on `KSubpartition k E`. -/
theorem monotone_orthantMonotonize_inf {f : KSubpartition k E → ℝ} (hf : IsOrthantSubmodular f)
    (V : KSubpartition k E) (β : ℝ) :
    Monotone (fun S ↦ orthantMonotonize f V β (S ⊓ V)) :=
  (monotone_and_isKSubmodular_clamped_orthant hf V β
    (fun i e ↦ f (V.eraseAt i e) - f V) (fun _ _ _ ↦ le_rfl)).1

/-- If `f` is orthant submodular, then clamping `orthantMonotonize f V β` via `S ↦ S ⊓ V` yields a
globally $k$-submodular function on `KSubpartition k E`. -/
theorem isKSubmodular_orthantMonotonize_inf {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (V : KSubpartition k E) (β : ℝ) :
    IsKSubmodular (fun S ↦ orthantMonotonize f V β (S ⊓ V)) :=
  (monotone_and_isKSubmodular_clamped_orthant hf V β
    (fun i e ↦ f (V.eraseAt i e) - f V) (fun _ _ _ ↦ le_rfl)).2

/-- If `f` is orthant submodular, then `orthantMonotonize f V β` is monotonically non-decreasing on
the principal down-set `{S | S ≤ V}`. -/
theorem monotoneOn_orthantMonotonize {f : KSubpartition k E → ℝ} (hf : IsOrthantSubmodular f)
    (β : ℝ) {S T V : KSubpartition k E} (hST : S ≤ T) (hTV : T ≤ V) :
    orthantMonotonize f V β S ≤ orthantMonotonize f V β T := by
  rw [← orthantMonotonize_inf_eq_of_le f β (hST.trans hTV),
    ← orthantMonotonize_inf_eq_of_le f β hTV]
  exact monotone_orthantMonotonize_inf hf V β hST

/-- Constrained $k$-submodularity of `orthantMonotonize f V β` for any `S, T ≤ V` when `f` is
orthant submodular. -/
theorem orthantMonotonize_inf_add_sqcup_le {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (β : ℝ) {S T V : KSubpartition k E} (hSV : S ≤ V) (hTV : T ≤ V) :
    orthantMonotonize f V β (S ⊓ T) + orthantMonotonize f V β (S.sqcup T) ≤
      orthantMonotonize f V β S + orthantMonotonize f V β T := by
  have h := (isKSubmodular_orthantMonotonize_inf hf V β).apply S T
  rwa [inf_of_le_left (inf_le_left.trans hSV),
    inf_of_le_left (KSubpartition.sqcup_le_of_le hSV hTV),
    inf_of_le_left hSV, inf_of_le_left hTV] at h

/-- Nonnegative modular coordinate weight $\max(0, f(\mathbf{V}_{-e,j}) - f(\mathbf{V}))$ for
homogeneous positive-part orthant monotonization. -/
def posPartOrthantWeight (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (j : Fin k)
    (e : E) : ℝ :=
  max 0 (f (V.eraseAt j e) - f V)

/-- Definitional formula for `posPartOrthantWeight`. -/
theorem posPartOrthantWeight_def (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (j : Fin k)
    (e : E) :
    posPartOrthantWeight f V j e = max 0 (f (V.eraseAt j e) - f V) := rfl

/-- `posPartOrthantWeight` is nonnegative everywhere. -/
theorem posPartOrthantWeight_nonneg (f : KSubpartition k E → ℝ) (V : KSubpartition k E)
    (j : Fin k) (e : E) :
    0 ≤ posPartOrthantWeight f V j e := le_max_left _ _

/-- `posPartOrthantWeight f V j e` dominates the boundary decrement `f (V.eraseAt j e) - f V`. -/
theorem le_posPartOrthantWeight (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (j : Fin k)
    (e : E) :
    f (V.eraseAt j e) - f V ≤ posPartOrthantWeight f V j e := le_max_right _ _

/-- Homogeneous positive-part orthant monotonization
$f(\mathbf{S}) + \sum_{j=1}^k \sum_{e \in S_j} \max(0, f(\mathbf{V}_{-e,j}) - f(\mathbf{V}))$. -/
def posPartOrthantMonotonize (f : KSubpartition k E → ℝ) (V S : KSubpartition k E) : ℝ :=
  f S + ∑ j : Fin k, ∑ e ∈ S.parts j, posPartOrthantWeight f V j e

/-- Definitional formula for `posPartOrthantMonotonize`. -/
theorem posPartOrthantMonotonize_def (f : KSubpartition k E → ℝ) (V S : KSubpartition k E) :
    posPartOrthantMonotonize f V S =
      f S + ∑ j : Fin k, ∑ e ∈ S.parts j, posPartOrthantWeight f V j e := rfl

/-- Value of `posPartOrthantMonotonize` on `⊥`. -/
@[simp, grind =] theorem posPartOrthantMonotonize_bot (f : KSubpartition k E → ℝ)
    (V : KSubpartition k E) :
    posPartOrthantMonotonize f V ⊥ = f ⊥ := by simp [posPartOrthantMonotonize]

/-- Subtracting the positive-part modular coordinate sum from `posPartOrthantMonotonize f V S`
recovers `f S`. -/
@[simp, grind =] theorem posPartOrthantMonotonize_sub_sum_eq (f : KSubpartition k E → ℝ)
    (V S : KSubpartition k E) :
    posPartOrthantMonotonize f V S -
      ∑ j : Fin k, ∑ e ∈ S.parts j, posPartOrthantWeight f V j e = f S :=
  add_sub_cancel_right _ _

/-- Clamping `posPartOrthantMonotonize f V` to `S ⊓ V` agrees whenever `S ≤ V`. -/
theorem posPartOrthantMonotonize_inf_eq_of_le (f : KSubpartition k E → ℝ)
    {V S : KSubpartition k E} (hSV : S ≤ V) :
    posPartOrthantMonotonize f V (S ⊓ V) = posPartOrthantMonotonize f V S := by
  rw [inf_of_le_left hSV]

/-- If `f` is orthant submodular, then `S ↦ posPartOrthantMonotonize f V (S ⊓ V)` is globally
monotone on `KSubpartition k E`. -/
theorem monotone_posPartOrthantMonotonize_inf {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (V : KSubpartition k E) :
    Monotone (fun S ↦ posPartOrthantMonotonize f V (S ⊓ V)) := by
  simpa only [sub_zero, posPartOrthantMonotonize_def] using
    (monotone_and_isKSubmodular_clamped_orthant hf V 0 (posPartOrthantWeight f V)
      (fun j e _ ↦ le_posPartOrthantWeight f V j e)).1

/-- If `f` is orthant submodular, then `S ↦ posPartOrthantMonotonize f V (S ⊓ V)` is globally
$k$-submodular on `KSubpartition k E`. -/
theorem isKSubmodular_posPartOrthantMonotonize_inf {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (V : KSubpartition k E) :
    IsKSubmodular (fun S ↦ posPartOrthantMonotonize f V (S ⊓ V)) := by
  simpa only [sub_zero, posPartOrthantMonotonize_def] using
    (monotone_and_isKSubmodular_clamped_orthant hf V 0 (posPartOrthantWeight f V)
      (fun j e _ ↦ le_posPartOrthantWeight f V j e)).2

/-- If `f` is orthant submodular, then `posPartOrthantMonotonize f V` is monotonically
non-decreasing on `{S | S ≤ V}`. -/
theorem monotoneOn_posPartOrthantMonotonize {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) {S T V : KSubpartition k E} (hST : S ≤ T) (hTV : T ≤ V) :
    posPartOrthantMonotonize f V S ≤ posPartOrthantMonotonize f V T := by
  rw [← posPartOrthantMonotonize_inf_eq_of_le f (hST.trans hTV),
    ← posPartOrthantMonotonize_inf_eq_of_le f hTV]
  exact monotone_posPartOrthantMonotonize_inf hf V hST

/-- Constrained $k$-submodular inequality for `posPartOrthantMonotonize f V` on `S, T ≤ V`. -/
theorem posPartOrthantMonotonize_inf_add_sqcup_le {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) {S T V : KSubpartition k E} (hSV : S ≤ V) (hTV : T ≤ V) :
    posPartOrthantMonotonize f V (S ⊓ T) + posPartOrthantMonotonize f V (S.sqcup T) ≤
      posPartOrthantMonotonize f V S + posPartOrthantMonotonize f V T := by
  have h := (isKSubmodular_posPartOrthantMonotonize_inf hf V).apply S T
  rwa [inf_of_le_left (inf_le_left.trans hSV),
    inf_of_le_left (KSubpartition.sqcup_le_of_le hSV hTV),
    inf_of_le_left hSV, inf_of_le_left hTV] at h

/-- Per-element $\beta$-shifted modular coordinate weight
$-\beta + (f(\mathbf{V}_{-e,j}) - f(\mathbf{V}))$. -/
def shiftedOrthantWeight (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (β : ℝ) (j : Fin k)
    (e : E) : ℝ :=
  -β + (f (V.eraseAt j e) - f V)

/-- Definitional formula for `shiftedOrthantWeight`. -/
theorem shiftedOrthantWeight_def (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (β : ℝ)
    (j : Fin k) (e : E) :
    shiftedOrthantWeight f V β j e = -β + (f (V.eraseAt j e) - f V) := rfl

/-- Pointwise nonnegativity `0 ≤ shiftedOrthantWeight f V β j e` whenever
`β ≤ f (V.eraseAt j e) - f V`. -/
theorem shiftedOrthantWeight_nonneg_of_le {f : KSubpartition k E → ℝ} {V : KSubpartition k E}
    {β : ℝ} {j : Fin k} {e : E} (hβ : β ≤ f (V.eraseAt j e) - f V) :
    0 ≤ shiftedOrthantWeight f V β j e := by
  rw [shiftedOrthantWeight_def]; linarith

/-- Whenever `∀ j, ∀ e ∈ V.parts j, β ≤ f (V.eraseAt j e) - f V`, every `e ∈ V.parts j` has
nonnegative `shiftedOrthantWeight f V β j e`. -/
theorem shiftedOrthantWeight_nonneg {f : KSubpartition k E → ℝ} {V : KSubpartition k E} {β : ℝ}
    (hβ : ∀ j, ∀ e ∈ V.parts j, β ≤ f (V.eraseAt j e) - f V) {j : Fin k} {e : E}
    (he : e ∈ V.parts j) :
    0 ≤ shiftedOrthantWeight f V β j e :=
  shiftedOrthantWeight_nonneg_of_le (hβ j e he)

/-- Whenever `β ≤ 0`, `shiftedOrthantWeight f V β j e` dominates `f (V.eraseAt j e) - f V`. -/
theorem le_shiftedOrthantWeight_of_nonpos (f : KSubpartition k E → ℝ) (V : KSubpartition k E)
    {β : ℝ} (hβ0 : β ≤ 0) (j : Fin k) (e : E) :
    f (V.eraseAt j e) - f V ≤ shiftedOrthantWeight f V β j e := by
  rw [shiftedOrthantWeight_def]; linarith

/-- Homogeneous per-element $\beta$-shifted orthant monotonization
$f(\mathbf{S}) + \sum_{j=1}^k \sum_{e \in S_j} (-\beta + f(\mathbf{V}_{-e,j}) - f(\mathbf{V}))$. -/
def shiftedOrthantMonotonize (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (β : ℝ)
    (S : KSubpartition k E) : ℝ :=
  f S + ∑ j : Fin k, ∑ e ∈ S.parts j, shiftedOrthantWeight f V β j e

/-- Definitional formula for `shiftedOrthantMonotonize`. -/
theorem shiftedOrthantMonotonize_def (f : KSubpartition k E → ℝ) (V : KSubpartition k E) (β : ℝ)
    (S : KSubpartition k E) :
    shiftedOrthantMonotonize f V β S =
      f S + ∑ j : Fin k, ∑ e ∈ S.parts j, shiftedOrthantWeight f V β j e := rfl

/-- Value of `shiftedOrthantMonotonize` on `⊥`. -/
@[simp, grind =] theorem shiftedOrthantMonotonize_bot (f : KSubpartition k E → ℝ)
    (V : KSubpartition k E) (β : ℝ) :
    shiftedOrthantMonotonize f V β ⊥ = f ⊥ := by simp [shiftedOrthantMonotonize]

/-- Subtracting the $\beta$-shifted modular coordinate sum from `shiftedOrthantMonotonize f V β S`
recovers `f S`. -/
@[simp, grind =] theorem shiftedOrthantMonotonize_sub_sum_eq (f : KSubpartition k E → ℝ)
    (V : KSubpartition k E) (β : ℝ) (S : KSubpartition k E) :
    shiftedOrthantMonotonize f V β S -
      ∑ j : Fin k, ∑ e ∈ S.parts j, shiftedOrthantWeight f V β j e = f S :=
  add_sub_cancel_right _ _

/-- At `β = 0`, `shiftedOrthantMonotonize` coincides with `orthantMonotonize`. -/
theorem shiftedOrthantMonotonize_zero (f : KSubpartition k E → ℝ) (V S : KSubpartition k E) :
    shiftedOrthantMonotonize f V 0 S = orthantMonotonize f V 0 S := by
  simp [shiftedOrthantMonotonize_def, shiftedOrthantWeight_def, orthantMonotonize_def]

/-- Clamping `shiftedOrthantMonotonize f V β` to `S ⊓ V` agrees whenever `S ≤ V`. -/
theorem shiftedOrthantMonotonize_inf_eq_of_le (f : KSubpartition k E → ℝ) (β : ℝ)
    {V S : KSubpartition k E} (hSV : S ≤ V) :
    shiftedOrthantMonotonize f V β (S ⊓ V) = shiftedOrthantMonotonize f V β S := by
  rw [inf_of_le_left hSV]

/-- If `f` is orthant submodular and `β ≤ 0`, then `S ↦ shiftedOrthantMonotonize f V β (S ⊓ V)` is
globally monotone on `KSubpartition k E`. -/
theorem monotone_shiftedOrthantMonotonize_inf {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (V : KSubpartition k E) {β : ℝ} (hβ0 : β ≤ 0) :
    Monotone (fun S ↦ shiftedOrthantMonotonize f V β (S ⊓ V)) := by
  simpa only [sub_zero, shiftedOrthantMonotonize_def] using
    (monotone_and_isKSubmodular_clamped_orthant hf V 0 (shiftedOrthantWeight f V β)
      (fun j e _ ↦ le_shiftedOrthantWeight_of_nonpos f V hβ0 j e)).1

/-- If `f` is orthant submodular and `β ≤ 0`, then `S ↦ shiftedOrthantMonotonize f V β (S ⊓ V)` is
globally $k$-submodular on `KSubpartition k E`. -/
theorem isKSubmodular_shiftedOrthantMonotonize_inf {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (V : KSubpartition k E) {β : ℝ} (hβ0 : β ≤ 0) :
    IsKSubmodular (fun S ↦ shiftedOrthantMonotonize f V β (S ⊓ V)) := by
  simpa only [sub_zero, shiftedOrthantMonotonize_def] using
    (monotone_and_isKSubmodular_clamped_orthant hf V 0 (shiftedOrthantWeight f V β)
      (fun j e _ ↦ le_shiftedOrthantWeight_of_nonpos f V hβ0 j e)).2

/-- If `f` is orthant submodular and `β ≤ 0`, then `shiftedOrthantMonotonize f V β` is
monotonically non-decreasing on `{S | S ≤ V}`. -/
theorem monotoneOn_shiftedOrthantMonotonize {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) {β : ℝ} (hβ0 : β ≤ 0) {S T V : KSubpartition k E}
    (hST : S ≤ T) (hTV : T ≤ V) :
    shiftedOrthantMonotonize f V β S ≤ shiftedOrthantMonotonize f V β T := by
  rw [← shiftedOrthantMonotonize_inf_eq_of_le f β (hST.trans hTV),
    ← shiftedOrthantMonotonize_inf_eq_of_le f β hTV]
  exact monotone_shiftedOrthantMonotonize_inf hf V hβ0 hST

/-- Constrained $k$-submodular inequality for `shiftedOrthantMonotonize f V β` on `S, T ≤ V` when
`f` is orthant submodular and `β ≤ 0`. -/
theorem shiftedOrthantMonotonize_inf_add_sqcup_le {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) {β : ℝ} (hβ0 : β ≤ 0) {S T V : KSubpartition k E}
    (hSV : S ≤ V) (hTV : T ≤ V) :
    shiftedOrthantMonotonize f V β (S ⊓ T) + shiftedOrthantMonotonize f V β (S.sqcup T) ≤
      shiftedOrthantMonotonize f V β S + shiftedOrthantMonotonize f V β T := by
  have h := (isKSubmodular_shiftedOrthantMonotonize_inf hf V hβ0).apply S T
  rwa [inf_of_le_left (inf_le_left.trans hSV),
    inf_of_le_left (KSubpartition.sqcup_le_of_le hSV hTV),
    inf_of_le_left hSV, inf_of_le_left hTV] at h

end OrthantMonotonize

end Papers.arxiv_2503_23340
