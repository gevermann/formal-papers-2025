module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.MaxCutSurplus
public import PaperLib.LinearAlgebra.Matrix.GrothendieckInequality
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import Mathlib.GroupTheory.Perm.Basic

/-!
# Definitions, Preliminaries, and Open Conjectures for `arXiv:2506.23989`

This module formalizes all matrix, bipartite-graph, discrepancy, communication-complexity, and
factorization-norm definitions from Sections 1–3 of Balla, Hambardzumyan, and Tomon,
*"Factorization norms and an inverse theorem for MaxCut"* (`arXiv:2506.23989`), together with:

* **Theorem 3.1 (`thm_turan`)**: Turán's theorem (in complementary clique form, plus Caro–Wei).
* **Lemma 3.2 (`lemma_cauchy`)**: Cauchy's eigenvalue interlacing inequality for principal
  submatrices of real symmetric matrices (from `TauCeti.Analysis.Matrix.Eigenvalues.Interlacing`).
* **Section 3.4 properties**: all listed properties of the factorization norm `γ₂`
  (`PaperLib.Matrix.gamma2`), including trace-norm duality, Kronecker multiplicativity, Hadamard
  submultiplicativity, Schur's PSD diagonal formula, blocky characterization of Boolean matrices
  with `γ₂(M) = 1`, and the `√rank(M)` bound.
* **Section 2 definitions & conjectures**: approximate factorization norm `approxGamma2`,
  combinatorial and hereditary discrepancy (`combDiscrepancy`, `hereditaryDiscrepancy`), the
  modular and integer Chattopadhyay–Hatami–Hosseini–Lovett/Sherif point-line matrices
  `chhsModMatrix` (`P_p`) and `chhsIntMatrix` (`P`), Conjecture 2.1
  (`RandomizedMonoRectangleConjecture`, formulated on
  `Cslib.Communication.PublicCoin.ecomplexityFun`), Conjecture 2.5
  (`BlockyDecompositionConjecture`, formulated on `PaperLib.Matrix.IsBlocky`), and the explicit
  unpublished-preprint hypothesis `HMSTDenseC4Hypothesis` for Lemma 6.3 (`[HMST0]`, Hunter,
  Milojević, Sudakov, and Tomon, manuscript in preparation).
-/

public section

open scoped BigOperators NNReal
open PaperLib PaperLib.Matrix PaperLib.SimpleGraph

namespace Papers.arxiv_2506_23989

variable {m n m' n' V : Type*}

/-! ### Boolean matrices, density, rectangular discrepancy, and monochromatic rectangles -/

/-- A real matrix `M` is Boolean (`M ∈ {0, 1}^{m × n}`) if every entry is `0` or `1`. -/
@[expose] def IsBooleanMatrix (M : Matrix m n ℝ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- Submatrices of Boolean matrices are Boolean. -/
theorem IsBooleanMatrix.submatrix {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    (f : m' → m) (g : n' → n) :
    IsBooleanMatrix (M.submatrix f g) :=
  fun i j ↦ hM (f i) (g j)

/-- Boolean entries lie in `[0, 1]`. -/
theorem IsBooleanMatrix.nonneg {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) (i : m) (j : n) :
    0 ≤ M i j := by
  rcases hM i j with h | h <;> simp [h]

/-- Boolean entries are at most `1`. -/
theorem IsBooleanMatrix.le_one {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) (i : m) (j : n) :
    M i j ≤ 1 := by
  rcases hM i j with h | h <;> simp [h]

/-- Squaring preserves Boolean entries (`M i j ^ 2 = M i j`). -/
theorem IsBooleanMatrix.sq_eq {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) (i : m) (j : n) :
    M i j ^ 2 = M i j := by
  rcases hM i j with h | h <;> simp [h]

/-- The all-ones matrix `J ∈ ℝ^{m × n}`. -/
def onesMatrix (m n : Type*) : Matrix m n ℝ :=
  Matrix.of fun _ _ ↦ 1

@[simp]
theorem onesMatrix_apply (i : m) (j : n) : onesMatrix m n i j = 1 := by rfl

/-- The entry sum `|M| = ∑_{i, j} M_{i, j}` (total number of `1`-entries when `M` is Boolean). -/
@[expose] def oneCount [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, M i j

/-- Explicit double-sum expansion of `oneCount M`. -/
theorem oneCount_eq_sum [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    oneCount M = ∑ i : m, ∑ j : n, M i j := rfl

/-- For a Boolean matrix `M`, `oneCount M` equals the cardinality of `{(i, j) | M i j = 1}`. -/
theorem IsBooleanMatrix.oneCount_eq_card [Fintype m] [Fintype n] {M : Matrix m n ℝ}
    (hM : IsBooleanMatrix M) :
    oneCount M = (((Finset.univ ×ˢ Finset.univ : Finset (m × n)).filter
      fun p ↦ M p.1 p.2 = 1).card : ℝ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rcases hM i j with h | h <;> simp [h]

/-- Nonnegativity of `oneCount M` for Boolean `M`. -/
theorem IsBooleanMatrix.oneCount_nonneg [Fintype m] [Fintype n] {M : Matrix m n ℝ}
    (hM : IsBooleanMatrix M) :
    0 ≤ oneCount M :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM.nonneg i j

/-- A Boolean matrix has `oneCount M = 0` iff `M = 0`. -/
theorem IsBooleanMatrix.oneCount_eq_zero_iff [Fintype m] [Fintype n] {M : Matrix m n ℝ}
    (hM : IsBooleanMatrix M) :
    oneCount M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, oneCount]⟩
  have h1 := Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM.nonneg i j) |>.mp h
  ext i j
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hM.nonneg i j')).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)

/-- The relative density `p(M) = |M| / (m n)` of ones in `M`. -/
@[expose] noncomputable def matrixDensity [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  oneCount M / ((Fintype.card m : ℝ) * Fintype.card n)

/-- Quotient formula for `matrixDensity M`. -/
theorem matrixDensity_eq_div [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixDensity M = oneCount M / ((Fintype.card m : ℝ) * Fintype.card n) := rfl

/-- Identity `oneCount M = matrixDensity M * (|m| * |n|)` on nonempty index types. -/
theorem matrixDensity_mul_card [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (M : Matrix m n ℝ) :
    matrixDensity M * ((Fintype.card m : ℝ) * Fintype.card n) = oneCount M := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_mul_cancel₀ _ (mul_ne_zero hm hn)

/-- For a Boolean matrix `M`, `0 ≤ matrixDensity M ≤ 1`. -/
theorem IsBooleanMatrix.matrixDensity_mem_Icc [Fintype m] [Fintype n] {M : Matrix m n ℝ}
    (hM : IsBooleanMatrix M) :
    0 ≤ matrixDensity M ∧ matrixDensity M ≤ 1 := by
  refine ⟨div_nonneg hM.oneCount_nonneg (by positivity), ?_⟩
  by_cases h0 : (Fintype.card m : ℝ) * Fintype.card n = 0
  · simp [matrixDensity, h0]
  have hpos : 0 < (Fintype.card m : ℝ) * Fintype.card n :=
    lt_of_le_of_ne (by positivity) (Ne.symm h0)
  rw [matrixDensity, div_le_one hpos]
  calc oneCount M ≤ ∑ _i : m, ∑ _j : n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hM.le_one i j
    _ = (Fintype.card m : ℝ) * Fintype.card n := by simp

/-- The sum `|M[A × B]| = ∑_{i ∈ A} ∑_{j ∈ B} M_{i, j}` on a rectangle `A × B`. -/
@[expose] def rectSum (M : Matrix m n ℝ) (A : Finset m) (B : Finset n) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, M i j

/-- Explicit double-sum expansion of `rectSum M A B`. -/
theorem rectSum_eq_sum (M : Matrix m n ℝ) (A : Finset m) (B : Finset n) :
    rectSum M A B = ∑ i ∈ A, ∑ j ∈ B, M i j := rfl

/-- For a submatrix indexed by `S : Finset m` and `T : Finset n`, `oneCount` equals `rectSum`. -/
theorem oneCount_submatrix (M : Matrix m n ℝ) (S : Finset m) (T : Finset n) :
    oneCount (M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)) = rectSum M S T :=
  (Finset.sum_coe_sort S fun i ↦ ∑ j : T, M i j.1).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort T (fun j ↦ M i j))

/-- The rectangular discrepancy `disc(M) = max_{A ⊆ m, B ⊆ n} ||M[A × B]| - p(M) |A| |B||`
(Section 4 of `arXiv:2506.23989`), defined as the cut norm of `M - p(M) J`. -/
@[expose] noncomputable def rectDiscrepancy [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  cutNorm (M - matrixDensity M • onesMatrix m n)

/-- Nonnegativity of `rectDiscrepancy M`. -/
theorem rectDiscrepancy_nonneg [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ rectDiscrepancy M :=
  cutNorm_nonneg _

/-- Every rectangle `A × B` satisfies
`|rectSum M A B - matrixDensity M * A.card * B.card| ≤ rectDiscrepancy M`. -/
theorem abs_rectSum_sub_le_rectDiscrepancy [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (A : Finset m) (B : Finset n) :
    |rectSum M A B - matrixDensity M * (A.card : ℝ) * (B.card : ℝ)| ≤ rectDiscrepancy M := by
  have h := abs_sum_rect_le_cutNorm (M - matrixDensity M • onesMatrix m n) A B
  have heq : (∑ i ∈ A, ∑ j ∈ B, (M - matrixDensity M • onesMatrix m n) i j) =
      rectSum M A B - matrixDensity M * (A.card : ℝ) * (B.card : ℝ) := by
    simp [rectSum, Finset.sum_sub_distrib, mul_left_comm, mul_comm]
  rwa [heq] at h

/-- Some combinatorial rectangle `A × B` attains `rectDiscrepancy M`. -/
theorem exists_rect_eq_rectDiscrepancy [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ∃ (A : Finset m) (B : Finset n),
      |rectSum M A B - matrixDensity M * (A.card : ℝ) * (B.card : ℝ)| = rectDiscrepancy M := by
  obtain ⟨A, B, hAB⟩ := exists_rect_eq_cutNorm (M - matrixDensity M • onesMatrix m n)
  refine ⟨A, B, ?_⟩
  have heq : (∑ i ∈ A, ∑ j ∈ B, (M - matrixDensity M • onesMatrix m n) i j) =
      rectSum M A B - matrixDensity M * (A.card : ℝ) * (B.card : ℝ) := by
    simp [rectSum, Finset.sum_sub_distrib, mul_left_comm, mul_comm]
  rwa [← heq]

/-- A matrix `M` is constant with value `c` on the rectangle `A × B` (`M[A × B] = c J`). -/
@[expose] def IsConstantRect (M : Matrix m n ℝ) (A : Finset m) (B : Finset n) (c : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, M i j = c

/-- A rectangle `A × B` is monochromatic (constant) in `M` if all entries in `A × B` are equal. -/
@[expose] def IsMonochromaticRect (M : Matrix m n ℝ) (A : Finset m) (B : Finset n) : Prop :=
  ∃ c : ℝ, IsConstantRect M A B c

/-- A Boolean rectangle is all-zero or all-one whenever it is monochromatic. -/
theorem IsBooleanMatrix.isConstantRect_zero_or_one {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {A : Finset m} {B : Finset n} (hmono : IsMonochromaticRect M A B) :
    IsConstantRect M A B 0 ∨ IsConstantRect M A B 1 := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hA
      obtain ⟨j₀, hj₀⟩ := hB
      obtain ⟨c, hc⟩ := hmono
      have hc0 := (hc i₀ hi₀ j₀ hj₀).symm
      rcases hM i₀ j₀ with h0 | h1
      · exact Or.inl fun i hi j hj ↦ (hc i hi j hj).trans (hc0.trans h0)
      · exact Or.inr fun i hi j hj ↦ (hc i hi j hj).trans (hc0.trans h1)
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      exact Or.inl fun _ _ j hj ↦ (Finset.notMem_empty j (hB ▸ hj)).elim
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    exact Or.inl fun i hi _ _ ↦ (Finset.notMem_empty i (hA ▸ hi)).elim

/-! ### Section 3.1: Turán's theorem (Theorem 3.1) and Caro–Wei -/

/-- **Caro–Wei clique bound**: every finite simple graph `G` contains a clique `S` of cardinality
at least `∑ v : V, 1 / (Gᶜ.degree v + 1)`. -/
theorem caro_wei_clique [Fintype V] (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] :
    ∃ S : Finset V, G.IsClique (S : Set V) ∧
      (∑ v : V, (1 : ℝ) / ((Gᶜ.degree v : ℝ) + 1)) ≤ (S.card : ℝ) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let S : Equiv.Perm V → Finset V := fun π ↦
    Finset.univ.filter fun v ↦ ∀ u : V, (e (π u)).1 < (e (π v)).1 → ¬ Gᶜ.Adj u v
  have hcliq : ∀ π : Equiv.Perm V, G.IsClique (S π : Set V) := fun π u hu v hv huv ↦ by
    have hne : (e (π u)).1 ≠ (e (π v)).1 := fun h ↦ huv (π.injective (e.injective (Fin.ext h)))
    have hnot : ¬ Gᶜ.Adj u v := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Finset.mem_filter.mp hv).2 u hlt
      · exact fun hadj ↦ (Finset.mem_filter.mp hu).2 v hgt hadj.symm
    simpa [SimpleGraph.compl_adj, huv] using hnot
  have hcount : ∀ v : V,
      ((Finset.univ.filter fun π : Equiv.Perm V ↦ v ∈ S π).card : ℝ) *
        ((Gᶜ.degree v : ℝ) + 1) = (Fintype.card (Equiv.Perm V) : ℝ) := fun v ↦ by
    let T : Finset V := insert v (Gᶜ.neighborFinset v)
    have hvT : v ∈ T := Finset.mem_insert_self v _
    have hTcard : T.card = Gᶜ.degree v + 1 := by
      rw [Finset.card_insert_of_notMem (Gᶜ.notMem_neighborFinset_self v),
        SimpleGraph.card_neighborFinset_eq_degree]
    let P : V → Finset (Equiv.Perm V) := fun w ↦
      Finset.univ.filter fun π ↦ ∀ u ∈ T, u ≠ w → (e (π w)).1 < (e (π u)).1
    have hPv : P v = Finset.univ.filter fun π ↦ v ∈ S π := by
      ext π
      simp only [P, S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset]
      refine ⟨fun h u hlt hadj ↦ lt_asymm hlt (h u (Or.inr hadj.symm) hadj.ne),
        fun h u hu huv ↦ lt_of_le_of_ne
          (not_lt.mp fun hlt ↦ h u hlt (hu.resolve_left huv).symm)
          (fun heq ↦ huv.symm (π.injective (e.injective (Fin.ext heq))))⟩
    have hPcard : ∀ w ∈ T, (P w).card = (P v).card := fun w hw ↦ by
      refine Finset.card_bij (fun π _ ↦ π.trans (Equiv.swap (π v) (π w))) ?_ ?_ ?_
      · intro π hπ
        have hπ' := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu huv ↦ ?_⟩
        simp only [Equiv.trans_apply]
        by_cases huw : u = w
        · subst huw; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hπ' v hvT huv.symm
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ huv (π.injective h)) (fun h ↦ huw (π.injective h))]
          exact hπ' u hu huw
      · intro π₁ _ π₂ _ h12
        have hpw : π₁ w = π₂ w := by simpa using congrArg (· v) h12
        have hpv : π₁ v = π₂ v := by simpa using congrArg (· w) h12
        ext x; simpa [hpv, hpw] using congrArg (· x) h12
      · intro σ hσ
        let π := σ.trans (Equiv.swap (σ v) (σ w))
        have hback : π.trans (Equiv.swap (π v) (π w)) = σ := by
          ext x; simp only [π, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [Equiv.swap_comm, Equiv.swap_apply_self]
        refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu huw ↦ ?_⟩, hback⟩
        have hσ' := (Finset.mem_filter.mp hσ).2
        simp only [π, Equiv.trans_apply]
        by_cases huv : u = v
        · subst huv; rw [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hσ' w hw huw.symm
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ huv (σ.injective h)) (fun h ↦ huw (σ.injective h))]
          exact hσ' u hu huv
    have hdisj : (T : Set V).PairwiseDisjoint P := fun w₁ _ w₂ _ hne ↦
      Finset.disjoint_left.mpr fun π h1 h2 ↦
        lt_asymm ((Finset.mem_filter.mp h1).2 w₂ ‹_› hne.symm)
          ((Finset.mem_filter.mp h2).2 w₁ ‹_› hne)
    have hunion : T.biUnion P = Finset.univ := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨w, hwT, hwmin⟩ := T.exists_min_image (fun x ↦ (e (π x)).1) ⟨v, hvT⟩
      exact ⟨w, hwT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu huw ↦
        lt_of_le_of_ne (hwmin u hu) fun heq ↦ huw.symm (π.injective (e.injective (Fin.ext heq)))⟩⟩
    have hnat : (P v).card * T.card = Fintype.card (Equiv.Perm V) := by
      calc (P v).card * T.card = ∑ w ∈ T, (P w).card := by
            rw [Finset.sum_congr rfl fun w hw ↦ hPcard w hw, Finset.sum_const, smul_eq_mul,
              mul_comm]
        _ = Fintype.card (Equiv.Perm V) := by
            rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
    rw [← hPv, ← show (T.card : ℝ) = (Gᶜ.degree v : ℝ) + 1 by exact_mod_cast hTcard]
    exact_mod_cast hnat
  have hsum : (∑ π : Equiv.Perm V, ((S π).card : ℝ)) =
      (Fintype.card (Equiv.Perm V) : ℝ) * ∑ v : V, (1 : ℝ) / ((Gᶜ.degree v : ℝ) + 1) := by
    have hswap : (∑ π : Equiv.Perm V, ((S π).card : ℝ)) =
        ∑ v : V, ((Finset.univ.filter fun π : Equiv.Perm V ↦ v ∈ S π).card : ℝ) := by
      calc ∑ π : Equiv.Perm V, ((S π).card : ℝ)
          = ∑ π : Equiv.Perm V, ∑ v : V, if v ∈ S π then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun π _ ↦ by
              rw [← Finset.sum_filter]; simp
        _ = ∑ v : V, ∑ π : Equiv.Perm V, if v ∈ S π then (1 : ℝ) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun v _ ↦ by simp
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hpos : (0 : ℝ) < (Gᶜ.degree v : ℝ) + 1 := by positivity
    rw [← hcount v]; field_simp [hpos.ne']
  obtain ⟨π, _, hπ⟩ := Finset.exists_max_image Finset.univ (fun π ↦ ((S π).card : ℝ))
    Finset.univ_nonempty
  refine ⟨S π, hcliq π, ?_⟩
  have hle : (Fintype.card (Equiv.Perm V) : ℝ) *
      (∑ v : V, (1 : ℝ) / ((Gᶜ.degree v : ℝ) + 1)) ≤
      (Fintype.card (Equiv.Perm V) : ℝ) * ((S π).card : ℝ) := by
    rw [← hsum]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun σ ↦ ((S σ).card : ℝ)) ((S π).card : ℝ)
      fun σ hσ ↦ hπ σ hσ
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr Fintype.card_pos)

/-- **Theorem 3.1 (`thm:turan`, Turán's theorem)**: let `G` be a finite simple graph on `n`
vertices whose complement `Gᶜ` has average degree at most `d` (i.e. `2 * |E(Gᶜ)| ≤ d * n` with
`0 ≤ d`). Then `G` contains a clique of size at least `n / (d + 1)`. -/
theorem thm_turan [Fintype V] (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] {d : ℝ} (hd : 0 ≤ d)
    (havg : 2 * (Gᶜ.edgeFinset.card : ℝ) ≤ d * (Fintype.card V : ℝ)) :
    ∃ S : Finset V, G.IsClique (S : Set V) ∧
      (Fintype.card V : ℝ) / (d + 1) ≤ (S.card : ℝ) := by
  obtain ⟨S, hcliq, hS⟩ := caro_wei_clique G
  refine ⟨S, hcliq, ?_⟩
  by_cases hn : Fintype.card V = 0
  · simp [hn]
  have hnp : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset V)
    (fun v ↦ √((Gᶜ.degree v : ℝ) + 1)) (fun v ↦ 1 / √((Gᶜ.degree v : ℝ) + 1))
  have hlhs : (∑ v : V, √((Gᶜ.degree v : ℝ) + 1) * (1 / √((Gᶜ.degree v : ℝ) + 1))) =
      Fintype.card V := by
    rw [show (∑ v : V, √((Gᶜ.degree v : ℝ) + 1) * (1 / √((Gᶜ.degree v : ℝ) + 1))) =
      ∑ _v : V, (1 : ℝ) from Finset.sum_congr rfl fun v _ ↦
        mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne']
    simp
  rw [hlhs] at hcs
  have hsq : (Fintype.card V : ℝ) ^ 2 ≤
      (∑ v : V, ((Gᶜ.degree v : ℝ) + 1)) * (∑ v : V, (1 : ℝ) / ((Gᶜ.degree v : ℝ) + 1)) := by
    have h1 := pow_le_pow_left₀ hnp.le hcs 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1.trans_eq (congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (by positivity))
      (Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]))
  have hhand : (∑ v : V, ((Gᶜ.degree v : ℝ) + 1)) ≤ (d + 1) * (Fintype.card V : ℝ) := by
    have hdeg : (∑ v : V, (Gᶜ.degree v : ℝ)) = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
      exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_add_distrib, hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hd1 : 0 < d + 1 := by linarith
  rw [div_le_iff₀ hd1]
  have hmul := hsq.trans (mul_le_mul hhand hS
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hd1.le hnp.le))
  nlinarith

/-! ### Section 3.2: Cauchy eigenvalue interlacing (Lemma 3.2) -/

/-- **Lemma 3.2 (`lemma:cauchy`, Cauchy's interlacing theorem)**: for any real symmetric matrix
`A ∈ ℝ^{n × n}` and principal submatrix `B = A.submatrix f f` of size `m`, the sorted eigenvalues
`λ_1 ≥ ⋯ ≥ λ_n` of `A` and `μ_1 ≥ ⋯ ≥ μ_m` of `B` satisfy
`λ_{n - m + i} ≤ μ_i ≤ λ_i` for every `i : Fin m`. -/
theorem lemma_cauchy [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : m ↪ n) (i : Fin (Fintype.card m)) :
    hA.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      (i.addNat (Fintype.card n - Fintype.card m))) ≤ (hA.submatrix f).eigenvalues₀ i ∧
    (hA.submatrix f).eigenvalues₀ i ≤
      hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) :=
  ⟨hA.eigenvalues₀_le_eigenvalues₀_submatrix f i, hA.eigenvalues₀_submatrix_le f i⟩

/-! ### Bipartite incidence graph, average degree, `C₄`-freeness, and degeneracy -/

/-- The bipartite incidence graph `G_M` on `m ⊕ n` of a matrix `M`, with an edge between `inl i`
and `inr j` iff `M i j = 1`. -/
def biAdjGraph (M : Matrix m n ℝ) : SimpleGraph (m ⊕ n) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => M i j = 1
    | Sum.inr j, Sum.inl i => M i j = 1
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> simp⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Decidability of adjacency in `biAdjGraph M`. -/
noncomputable local instance instDecidableRelBiAdj (M : Matrix m n ℝ) :
    DecidableRel (biAdjGraph M).Adj :=
  Classical.decRel _

/-- A matrix `M` is `C₄`-free if it contains no `2 × 2` all-ones submatrix (equivalently, its
bipartite incidence graph `biAdjGraph M` contains no `4`-cycle). -/
@[expose] def IsFourCycleFree (M : Matrix m n ℝ) : Prop :=
  ∀ (i₁ i₂ : m) (j₁ j₂ : n),
    M i₁ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₁ = 1 → M i₂ j₂ = 1 → i₁ = i₂ ∨ j₁ = j₂

/-- Submatrices along injective row and column maps preserve `IsFourCycleFree`. -/
theorem IsFourCycleFree.submatrix {M : Matrix m n ℝ} (hM : IsFourCycleFree M)
    {f : m' → m} {g : n' → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsFourCycleFree (M.submatrix f g) := fun i₁ i₂ j₁ j₂ h11 h12 h21 h22 ↦
  (hM (f i₁) (f i₂) (g j₁) (g j₂) h11 h12 h21 h22).imp (fun h ↦ hf h) (fun h ↦ hg h)

/-- Transposing a matrix preserves `IsFourCycleFree`. -/
theorem IsFourCycleFree.transpose {M : Matrix m n ℝ} (hM : IsFourCycleFree M) :
    IsFourCycleFree (Matrix.transpose M) := fun j₁ j₂ i₁ i₂ h11 h12 h21 h22 ↦
  (hM i₁ i₂ j₁ j₂ h11 h21 h12 h22).symm

/-- Number of edges of `biAdjGraph M` equals `oneCount M` when `M` is Boolean. -/
theorem IsBooleanMatrix.card_edgeFinset_biAdjGraph [Fintype m] [Fintype n] {M : Matrix m n ℝ}
    (hM : IsBooleanMatrix M) :
    ((biAdjGraph M).edgeFinset.card : ℝ) = oneCount M := by
  classical
  rw [hM.oneCount_eq_card]
  congr 1
  symm
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun ⟨i, j⟩ hp ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; rfl
      · cases h1)
    (fun e he ↦ Sym2.inductionOn e (fun x y hxy ↦ by
      have hadj : (biAdjGraph M).Adj x y := SimpleGraph.mem_edgeFinset.mp hxy
      cases x with
      | inl i => cases y with
        | inl _ => cases hadj
        | inr j => exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      | inr j => cases y with
        | inl i => exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Sym2.eq_swap⟩
        | inr _ => cases hadj) he)

/-- The bipartite average degree `2 |M| / (|m| + |n|)` of a Boolean matrix `M`, equal to the
average degree `2 |E(G_M)| / |V(G_M)|` of `biAdjGraph M`. -/
@[expose] noncomputable def matrixAvgDegree [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  2 * oneCount M / ((Fintype.card m : ℝ) + Fintype.card n)

/-- Quotient formula for `matrixAvgDegree M`. -/
theorem matrixAvgDegree_eq_div [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixAvgDegree M = 2 * oneCount M / ((Fintype.card m : ℝ) + Fintype.card n) := rfl

/-- The degeneracy of a Boolean matrix `M`, defined as the graph degeneracy
`(biAdjGraph M).degeneracy` of its bipartite incidence graph (Section 1 & Section 6). -/
noncomputable def matrixDegeneracy (M : Matrix m n ℝ) : ℕ :=
  (biAdjGraph M).degeneracy

/-- Every submatrix of a Boolean matrix `M` has bipartite average degree at most
`2 * matrixDegeneracy M`. -/
theorem IsBooleanMatrix.matrixAvgDegree_submatrix_le [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) (A : Finset m) (B : Finset n) :
    matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤
      2 * (matrixDegeneracy M : ℝ) := by
  classical
  by_cases hAB : A.card + B.card = 0
  · have hA0 : Fintype.card A = 0 := by rw [Fintype.card_coe]; omega
    have hB0 : Fintype.card B = 0 := by rw [Fintype.card_coe]; omega
    simp [matrixAvgDegree, hA0, hB0]
  have hpos : (0 : ℝ) < (Fintype.card A : ℝ) + Fintype.card B := by
    simp only [Fintype.card_coe]; exact_mod_cast Nat.pos_of_ne_zero hAB
  rw [matrixAvgDegree, div_le_iff₀ hpos]
  let hhom : biAdjGraph (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) →g biAdjGraph M :=
    { toFun := Sum.map Subtype.val Subtype.val
      map_rel' := by rintro (i | j) (i' | j') h <;> exact h }
  have hinj : Function.Injective hhom :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  have hdeg : (biAdjGraph (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1))).IsSubgraphDegenerate
      (matrixDegeneracy M) :=
    ((biAdjGraph M).isSubgraphDegenerate_degeneracy_of_finite).of_hom_injective hhom hinj
  have hedges : (biAdjGraph (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1))).edgeFinset.card ≤
      matrixDegeneracy M * Fintype.card (A ⊕ B) :=
    hdeg.isDegenerate.card_edgeFinset_le
  have hedges_r : oneCount (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤
      (matrixDegeneracy M : ℝ) * ((Fintype.card A : ℝ) + Fintype.card B) := by
    rw [← (hM.submatrix _ _).card_edgeFinset_biAdjGraph]
    have hc : (Fintype.card (A ⊕ B) : ℝ) = (Fintype.card A : ℝ) + Fintype.card B := by
      simp [Fintype.card_sum]
    rw [← hc]; exact_mod_cast hedges
  linarith

/-- If a Boolean matrix `M` has `matrixDegeneracy M = d ≥ 1`, then `M` has a nonempty submatrix
`M[A × B]` with minimum degree at least `d` in `biAdjGraph`, and hence bipartite average degree at
least `d`. -/
theorem IsBooleanMatrix.exists_submatrix_matrixAvgDegree_ge [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) (hd : 1 ≤ matrixDegeneracy M) :
    ∃ (A : Finset m) (B : Finset n), (A.Nonempty ∧ B.Nonempty) ∧
      (matrixDegeneracy M : ℝ) ≤
        matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  set d := matrixDegeneracy M
  have hnot : ¬ (biAdjGraph M).IsSubgraphDegenerate (d - 1) := fun h ↦ by
    have hle : d ≤ d - 1 := h.degeneracy_le; omega
  rw [SimpleGraph.isSubgraphDegenerate_iff] at hnot
  push Not at hnot
  obtain ⟨S, hSfin, hSne, hmin⟩ := hnot
  let Sf : Finset (m ⊕ n) := hSfin.toFinset
  let A : Finset m := Finset.univ.filter fun i ↦ Sum.inl i ∈ Sf
  let B : Finset n := Finset.univ.filter fun j ↦ Sum.inr j ∈ Sf
  have hdegA : ∀ i ∈ A, d ≤ (B.filter fun j ↦ M i j = 1).card := fun i hi ↦ by
    have hiS : Sum.inl i ∈ S := hSfin.mem_toFinset.mp (Finset.mem_filter.mp hi).2
    have hgt : d - 1 < {y ∈ S | (biAdjGraph M).Adj (Sum.inl i) y}.ncard := hmin (Sum.inl i) hiS
    have heq : {y ∈ S | (biAdjGraph M).Adj (Sum.inl i) y} =
        ((B.filter fun j ↦ M i j = 1).image Sum.inr : Finset (m ⊕ n)) := by
      ext y; cases y with
      | inl _ => simp [biAdjGraph]
      | inr j => simp [B, Sf, biAdjGraph]
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Sum.inr_injective] at hgt
    omega
  have hdegB : ∀ j ∈ B, d ≤ (A.filter fun i ↦ M i j = 1).card := fun j hj ↦ by
    have hjS : Sum.inr j ∈ S := hSfin.mem_toFinset.mp (Finset.mem_filter.mp hj).2
    have hgt : d - 1 < {y ∈ S | (biAdjGraph M).Adj (Sum.inr j) y}.ncard := hmin (Sum.inr j) hjS
    have heq : {y ∈ S | (biAdjGraph M).Adj (Sum.inr j) y} =
        ((A.filter fun i ↦ M i j = 1).image Sum.inl : Finset (m ⊕ n)) := by
      ext y; cases y with
      | inl i => simp [A, Sf, biAdjGraph]
      | inr _ => simp [biAdjGraph]
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Sum.inl_injective] at hgt
    omega
  have hAne_Bne : A.Nonempty ∧ B.Nonempty := by
    obtain ⟨z, hz⟩ := hSne
    cases z with
    | inl i =>
      have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSfin.mem_toFinset.mpr hz⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_of_lt (by omega : 0 < d))
        (hdegA i hiA))
      exact ⟨⟨i, hiA⟩, ⟨j, (Finset.mem_filter.mp hj).1⟩⟩
    | inr j =>
      have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hSfin.mem_toFinset.mpr hz⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_of_lt (by omega : 0 < d))
        (hdegB j hjB))
      exact ⟨⟨i, (Finset.mem_filter.mp hi).1⟩, ⟨j, hjB⟩⟩
  refine ⟨A, B, hAne_Bne, ?_⟩
  have hsumA : (d : ℝ) * (A.card : ℝ) ≤ rectSum M A B := by
    have h1 : ∀ i ∈ A, (d : ℝ) ≤ ∑ j ∈ B, M i j := fun i hi ↦ by
      have heq : (∑ j ∈ B, M i j) = ((B.filter fun j ↦ M i j = 1).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rcases hM i j with h | h <;> simp [h]
      rw [heq]; exact_mod_cast hdegA i hi
    simpa [rectSum, mul_comm] using Finset.card_nsmul_le_sum A (fun i ↦ ∑ j ∈ B, M i j) d h1
  have hsumB : (d : ℝ) * (B.card : ℝ) ≤ rectSum M A B := by
    have h1 : ∀ j ∈ B, (d : ℝ) ≤ ∑ i ∈ A, M i j := fun j hj ↦ by
      have heq : (∑ i ∈ A, M i j) = ((A.filter fun i ↦ M i j = 1).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rcases hM i j with h | h <;> simp [h]
      rw [heq]; exact_mod_cast hdegB j hj
    have h2 : (B.card : ℝ) * (d : ℝ) ≤ ∑ j ∈ B, ∑ i ∈ A, M i j := by
      simpa using Finset.card_nsmul_le_sum B (fun j ↦ ∑ i ∈ A, M i j) d h1
    rw [Finset.sum_comm] at h2
    simpa [rectSum, mul_comm] using h2
  have hpos : (0 : ℝ) < (Fintype.card A : ℝ) + Fintype.card B := by
    simp only [Fintype.card_coe]
    have : 0 < A.card := hAne_Bne.1.card_pos
    positivity
  rw [matrixAvgDegree, oneCount_submatrix, le_div_iff₀ hpos]
  simp only [Fintype.card_coe]
  linarith

/-- A graph `G` is `d`-degenerate iff its degeneracy is at most `d`, and yields a `d`-degeneracy
linear ordering enabling the orientation decomposition of `M = M₁ + M₂` in Theorem 1.5. -/
theorem IsBooleanMatrix.exists_boolean_split_row_col_le [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) {d : ℕ} (hd : matrixDegeneracy M ≤ d) :
    ∃ (M₁ M₂ : Matrix m n ℝ),
      IsBooleanMatrix M₁ ∧ IsBooleanMatrix M₂ ∧ M = M₁ + M₂ ∧
      (∀ i : m, ∑ j : n, M₁ i j ≤ (d : ℝ)) ∧
      (∀ j : n, ∑ i : m, M₂ i j ≤ (d : ℝ)) := by
  classical
  have hdeg : (biAdjGraph M).IsDegenerate d :=
    ((biAdjGraph M).isSubgraphDegenerate_degeneracy_of_finite.isDegenerate).mono hd
  obtain ⟨r, hord⟩ := hdeg
  let M₁ : Matrix m n ℝ := Matrix.of fun i j ↦
    if M i j = 1 ∧ r.symm (Sum.inr j) < r.symm (Sum.inl i) then 1 else 0
  let M₂ : Matrix m n ℝ := Matrix.of fun i j ↦
    if M i j = 1 ∧ r.symm (Sum.inl i) < r.symm (Sum.inr j) then 1 else 0
  refine ⟨M₁, M₂,
    fun i j ↦ by simp only [M₁, Matrix.of_apply]; split_ifs <;> simp,
    fun i j ↦ by simp only [M₂, Matrix.of_apply]; split_ifs <;> simp,
    ?_, ?_, ?_⟩
  · ext i j
    simp only [M₁, M₂, Matrix.add_apply, Matrix.of_apply]
    rcases hM i j with h0 | h1
    · simp [h0]
    · have hne : r.symm (Sum.inl i) ≠ r.symm (Sum.inr j) :=
        fun h ↦ Sum.inl_ne_inr (r.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [h1, hlt, lt_asymm hlt]
      · simp [h1, hgt, lt_asymm hgt]
  · intro i
    have hcard := hord (r.symm (Sum.inl i))
    have hle : (Finset.univ.filter fun j : n ↦
        M i j = 1 ∧ r.symm (Sum.inr j) < r.symm (Sum.inl i)).card ≤ d := by
      refine le_trans ?_ hcard
      let S := (Finset.univ.filter fun j : n ↦
        M i j = 1 ∧ r.symm (Sum.inr j) < r.symm (Sum.inl i)).image (fun j ↦ r.symm (Sum.inr j))
      have hSc : (Finset.univ.filter fun j : n ↦
          M i j = 1 ∧ r.symm (Sum.inr j) < r.symm (Sum.inl i)).card = S.card :=
        (Finset.card_image_of_injective _ (r.symm.injective.comp Sum.inr_injective)).symm
      rw [hSc, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun k hk ↦ ?_) (Set.toFinite _)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨h1, hlt⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨hlt, by simpa [biAdjGraph] using h1⟩
    have hsum : (∑ j : n, M₁ i j) =
        ((Finset.univ.filter fun j : n ↦
          M i j = 1 ∧ r.symm (Sum.inr j) < r.symm (Sum.inl i)).card : ℝ) := by
      simp [M₁, Finset.sum_boole]
    rw [hsum]; exact_mod_cast hle
  · intro j
    have hcard := hord (r.symm (Sum.inr j))
    have hle : (Finset.univ.filter fun i : m ↦
        M i j = 1 ∧ r.symm (Sum.inl i) < r.symm (Sum.inr j)).card ≤ d := by
      refine le_trans ?_ hcard
      let S := (Finset.univ.filter fun i : m ↦
        M i j = 1 ∧ r.symm (Sum.inl i) < r.symm (Sum.inr j)).image (fun i ↦ r.symm (Sum.inl i))
      have hSc : (Finset.univ.filter fun i : m ↦
          M i j = 1 ∧ r.symm (Sum.inl i) < r.symm (Sum.inr j)).card = S.card :=
        (Finset.card_image_of_injective _ (r.symm.injective.comp Sum.inl_injective)).symm
      rw [hSc, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun k hk ↦ ?_) (Set.toFinite _)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨h1, hlt⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨hlt, by simpa [biAdjGraph] using h1⟩
    have hsum : (∑ i : m, M₂ i j) =
        ((Finset.univ.filter fun i : m ↦
          M i j = 1 ∧ r.symm (Sum.inl i) < r.symm (Sum.inr j)).card : ℝ) := by
      simp [M₂, Finset.sum_boole]
    rw [hsum]; exact_mod_cast hle

/-- Corollary: every Boolean matrix `M` satisfies `gamma2 M ≤ 2 * √(matrixDegeneracy M)`. -/
theorem IsBooleanMatrix.gamma2_le_two_mul_sqrt_degeneracy [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) :
    gamma2 M ≤ 2 * √(matrixDegeneracy M : ℝ) := by
  obtain ⟨M₁, M₂, h1, h2, hsum, hrow, hcol⟩ := hM.exists_boolean_split_row_col_le le_rfl
  have hγ1 : gamma2 M₁ ≤ √(matrixDegeneracy M : ℝ) :=
    (gamma2_le_rowL2Norm M₁).trans ((rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun i ↦
      Real.sqrt_le_sqrt (by simpa [h1.sq_eq] using hrow i))
  have hγ2 : gamma2 M₂ ≤ √(matrixDegeneracy M : ℝ) :=
    (gamma2_le_colL2Norm M₂).trans ((colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦
      Real.sqrt_le_sqrt (by simpa [h2.sq_eq] using hcol j))
  have hadd : gamma2 M ≤ gamma2 M₁ + gamma2 M₂ := hsum ▸ gamma2_add_le M₁ M₂
  linarith

/-! ### Section 2 definitions: approximate `γ₂`, discrepancy, CHHS matrices, conjectures -/

/-- The `ε`-approximate factorization norm `\tilde{γ}_2^ε(M)` (Section 2), defined as the infimum
of `gamma2 M'` over all matrices `M'` satisfying `|M i j - M' i j| ≤ ε` entrywise. -/
noncomputable def approxGamma2 [Fintype m] [Fintype n] (ε : ℝ) (M : Matrix m n ℝ) : ℝ :=
  sInf {t : ℝ | ∃ M' : Matrix m n ℝ, (∀ i j, |M i j - M' i j| ≤ ε) ∧ t = gamma2 M'}

/-- The combinatorial discrepancy `disc(A) = min_{x ∈ {±1}^n} ‖A x‖_∞` of a real matrix `A`
(Section 2). -/
noncomputable def combDiscrepancy [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  sInf ((fun s : n → Bool ↦
    (((Finset.univ.sup fun i : m ↦
      (⟨|∑ j : n, A i j * (if s j then (1 : ℝ) else -1)|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)) ''
    Set.univ)

/-- The hereditary discrepancy `herdisc(A) = max_{I ⊆ m, J ⊆ n} disc(A[I × J])` (Section 2). -/
noncomputable def hereditaryDiscrepancy [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := by
  classical
  exact ((Finset.univ.sup (fun p : Finset m × Finset n ↦
    (⟨max 0 (combDiscrepancy (A.submatrix (fun i : p.1 ↦ i.1) (fun j : p.2 ↦ j.1))),
      le_max_left _ _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- The modular Cheung–Hatami–Hosseini–Shirley point-line incidence matrix
`P_p = P_p(q, p) ∈ {0, 1}^{(q p) × (q p)}` (Section 2, Theorem 2.2), with rows and columns indexed
by `[q] × {0, …, p - 1}` (`x.1 + 1, y.1 + 1 ∈ {1, …, q}` and `x', y' ∈ ℤ_p`), and entry `1` iff
`(x + 1) * (y + 1) + x' ≡ y' (mod p)`. -/
def chhsModMatrix (q p : ℕ) : Matrix (Fin q × ZMod p) (Fin q × ZMod p) ℝ :=
  Matrix.of fun r c ↦
    if ((r.1.1 + 1 : ℕ) : ZMod p) * ((c.1.1 + 1 : ℕ) : ZMod p) + r.2 = c.2 then 1 else 0

/-- Entry formula for `chhsModMatrix q p`. -/
theorem chhsModMatrix_apply (q p : ℕ) (r c : Fin q × ZMod p) :
    chhsModMatrix q p r c =
      if ((r.1.1 + 1 : ℕ) : ZMod p) * ((c.1.1 + 1 : ℕ) : ZMod p) + r.2 = c.2 then 1 else 0 := by
  rfl

/-- `chhsModMatrix q p` is a Boolean matrix. -/
theorem isBooleanMatrix_chhsModMatrix (q p : ℕ) : IsBooleanMatrix (chhsModMatrix q p) :=
  fun r c ↦ by rw [chhsModMatrix_apply]; split_ifs <;> simp

/-- The integer Cheung–Hatami–Hosseini–Shirley point-line incidence matrix
`P = P(q, p) ∈ {0, 1}^{(q p) × (q p)}` (Section 2, Theorem 2.2), with rows and columns indexed by
`[q] × {0, …, p - 1}` (`x.1 + 1, y.1 + 1 ∈ {1, …, q}` and `x', y' ∈ {0, …, p - 1}`), and entry `1`
iff `(x + 1) * (y + 1) + x' = y'` in `ℕ` (without reduction modulo `p`). -/
def chhsIntMatrix (q p : ℕ) : Matrix (Fin q × Fin p) (Fin q × Fin p) ℝ :=
  Matrix.of fun r c ↦ if (r.1.1 + 1) * (c.1.1 + 1) + r.2.1 = c.2.1 then 1 else 0

/-- Entry formula for `chhsIntMatrix q p`. -/
theorem chhsIntMatrix_apply (q p : ℕ) (r c : Fin q × Fin p) :
    chhsIntMatrix q p r c =
      if (r.1.1 + 1) * (c.1.1 + 1) + r.2.1 = c.2.1 then 1 else 0 := by
  rfl

/-- `chhsIntMatrix q p` is a Boolean matrix. -/
theorem isBooleanMatrix_chhsIntMatrix (q p : ℕ) : IsBooleanMatrix (chhsIntMatrix q p) :=
  fun r c ↦ by rw [chhsIntMatrix_apply]; split_ifs <;> simp

/-- **Conjecture 2.1 (`conj:randomized`, Chattopadhyay–Lovett–Vinyals /
Hambardzumyan–Hatami–Hatami)**:
every Boolean matrix with public-coin randomized `1/3`-error communication complexity bounded by a
constant `r` (formalized via `Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3) f`) contains a
linear-sized all-zeros or all-ones submatrix. -/
def RandomizedMonoRectangleConjecture : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3 : ℝ) f ≤ (r : ℕ∞) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (b : Bool),
        c * (m : ℝ) ≤ (A.card : ℝ) ∧
        c * (n : ℝ) ≤ (B.card : ℝ) ∧
        ∀ i ∈ A, ∀ j ∈ B, f i j = b

/-- **Conjecture 2.5 (`conj:blocky`, Hambardzumyan–Hatami–Hatami 2023)**: for every `γ ≥ 0`, there
exists `c_γ : ℕ` depending only on `γ` such that every `m × n` Boolean matrix `M` with
`gamma2 M ≤ γ` is a `±1`-linear combination of at most `c_γ` blocky matrices. -/
def BlockyDecompositionConjecture : Prop :=
  ∀ γ : ℝ, ∃ cγ : ℕ,
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      IsBooleanMatrix M →
      gamma2 M ≤ γ →
      ∃ (L : ℕ) (_ : L ≤ cγ) (ε : Fin L → ℤ) (B : Fin L → Matrix (Fin m) (Fin n) ℝ),
        (∀ l, ε l = 1 ∨ ε l = -1) ∧
        (∀ l, IsBlocky (B l)) ∧
        M = ∑ l : Fin L, (ε l : ℝ) • B l

/-- **Explicit unpublished-preprint hypothesis (`lemma:dense_C4`, `[HMST0]`)**: Z. Hunter,
A. Milojević, B. Sudakov, and I. Tomon, *"K_{s,t}-free graphs with no large C₄-free subgraphs"* /
`arXiv:2411.19150` (cited as unpublished preprint `[HMST0]` in `maxnorm.bbl`). Asserts that for
every `k > 0`, there exists `c = c(k) > 0` such that every finite bipartite graph `G = biAdjGraph M`
of average degree `d ≥ 2` containing no four-cycle-free induced subgraph of average degree at least
`k` contains a subgraph on at most `d` vertices with at least `c * d ^ 2` edges (for `d < 2`, no
simple graph on at most `d` vertices can have a positive number of edges; see
`not_hmst_dense_c4_avg_degree_one`). Passed explicitly as a `Prop` hypothesis to `lemma_dense_C4`,
`thm_zarankiewicz` (Theorem 1.6), and `thm_smallest_eigenval` (Theorem 2.3). -/
@[expose] def HMSTDenseC4Hypothesis : Prop :=
  ∀ k : ℝ, 0 < k →
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (d : ℝ),
        IsBooleanMatrix M →
        2 ≤ d →
        d ≤ matrixAvgDegree M →
        (∀ (A : Finset m) (B : Finset n),
          IsFourCycleFree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) →
          matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) < k) →
        ∃ (A : Finset m) (B : Finset n),
          (A.card + B.card : ℝ) ≤ d ∧
          c * d ^ 2 ≤ rectSum M A B

end Papers.arxiv_2506_23989
