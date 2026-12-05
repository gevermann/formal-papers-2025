module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# PMISR Independent Sets and Diagonal Dominance Cleanup (DDC)

Formalization of the two-pass algebraic coarse/fine (CF) splitting algorithm PMISR DDC
(Parallel Modified Independent Set for Reduction multigrids and Diagonal Dominance Cleanup)
for linear systems `A *ᵥ x = b` over `ℝ`:

1. **Strong connection graph $S + S^T$ and PMISR**: rowwise off-diagonal maxima
   `rowMaxOffDiag`, strong connection relation `strongAdj`, binary strong-connection matrix
   `strongConnMatrix`, symmetrized strong-connection graph `symStrongGraph`, and PMISR
   independent sets `IsPMISRIndependent`. Proves strict off-diagonal bounds on `A_ff`,
   exact diagonality and invertibility of `A_ff` at strong threshold `0`, maximal independent
   set extension, and a Luby-style priority iteration `lubyIterate` that produces an
   independent set at every step and terminates in a maximal independent set under injective
   priorities.
2. **Diagonal Dominance Cleanup (DDC)**: fine-block off-diagonal sums `fineOffDiagSum`,
   dominance margins `fineRowDomMargin`, guarded ratios `fineDiagDomRatio`, bounded normalized
   ratios `fineNormalizedDiagDom`, exact equivalence with `Matrix.IsStrictlyRowDiagDominant`
   on the fine submatrix `fineSubmatrix A F`, monotonicity when converting F-points to
   C-points, idempotence and `IsUnit` guarantees for threshold cleanup `ddcCleanupPass`, and
   least-dominant selection `ddcFractionPass` / `ddcCleanupStep`.
3. **Non-vacuity and separation witnesses on `Fin 4`**: an explicit asymmetric `4 × 4`
   matrix where `{0, 1, 2}` is a maximal PMISR independent set at threshold `1 / 2` whose
   fine block fails row diagonal dominance, while one DDC pass drops `0` to `C` and yields a
   strictly row diagonally dominant, invertible fine submatrix; plus a threshold-`0` upwind
   tridiagonal witness yielding diagonal `A_ff`.

## Main declarations

- `rowMaxOffDiag`, `strongAdj`, `strongConnMatrix`, `symStrongGraph`, `IsPMISRIndependent`,
  `fineSubmatrix`.
- `norm_lt_or_eq_zero_of_isPMISRIndependent`, `isDiag_fineSubmatrix_of_isPMISRIndependent_zero`,
  `exists_maximal_isPMISRIndependent`, `lubyStep`, `lubyIterate`,
  `lubyIterate_isIndepSet`, `lubyIterate_maximal_isIndepSet`.
- `fineOffDiagSum`, `fineRowDomMargin`, `fineDiagDomRatio`, `fineNormalizedDiagDom`,
  `isStrictlyRowDiagDominant_fineSubmatrix_iff`, `ddcCleanupPass`,
  `isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass`,
  `isUnit_fineSubmatrix_ddcCleanupPass`, `ddcFractionPass`, `ddcCleanupStep`,
  `ddcCleanupStep_iterate_isUnit`.
- `witness_pmisr_not_diagDom_ddc_isUnit`, `witness_threshold_zero_isDiag`.

## Source correspondence

- `paper.tex`, Section `sec:reduction` (threshold `0`
  special case) and Section `sec:cf_splitting` (PMISR independent set in $S + S^T$, Luby
  iterations, and DDC passes under standard Lean axioms).
-/

@[expose] public section

namespace Papers.arxiv_2508_17517

open scoped Matrix NNReal

/-! ### 1. Strong connections and the symmetrized graph $S + S^T$ -/

section StrongGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum `‖A i j‖` over off-diagonal indices `j ≠ i` in row `i` (returning `0` when
`Finset.univ.erase i = ∅`). -/
noncomputable def rowMaxOffDiag (A : Matrix V V ℝ) (i : V) : ℝ :=
  (((Finset.univ.erase i).sup fun j ↦ ‖A i j‖₊ : ℝ≥0) : ℝ)

/-- Definitional formula for `rowMaxOffDiag`. -/
theorem rowMaxOffDiag_def (A : Matrix V V ℝ) (i : V) :
    rowMaxOffDiag A i = (((Finset.univ.erase i).sup fun j ↦ ‖A i j‖₊ : ℝ≥0) : ℝ) := rfl

/-- `rowMaxOffDiag A i` is always nonnegative. -/
theorem rowMaxOffDiag_nonneg (A : Matrix V V ℝ) (i : V) : 0 ≤ rowMaxOffDiag A i :=
  NNReal.coe_nonneg _

/-- Every off-diagonal entry norm `‖A i j‖` (`i ≠ j`) is bounded above by `rowMaxOffDiag A i`. -/
theorem norm_le_rowMaxOffDiag (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    ‖A i j‖ ≤ rowMaxOffDiag A i := by
  rw [rowMaxOffDiag_def]
  exact_mod_cast Finset.le_sup (f := fun k ↦ ‖A i k‖₊)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

/-- For `0 ≤ r`, `rowMaxOffDiag A i ≤ r` iff every off-diagonal entry norm in row `i` is `≤ r`. -/
theorem rowMaxOffDiag_le_iff (A : Matrix V V ℝ) (i : V) {r : ℝ} (hr : 0 ≤ r) :
    rowMaxOffDiag A i ≤ r ↔ ∀ j, i ≠ j → ‖A i j‖ ≤ r := by
  let r0 : ℝ≥0 := ⟨r, hr⟩
  have hcoe : (r0 : ℝ) = r := rfl
  rw [rowMaxOffDiag_def, ← hcoe, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h j hij ↦ ?_, fun h j hj ↦ ?_⟩
  · exact h j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  · exact h j (Finset.mem_erase.mp hj).1.symm

/-- `rowMaxOffDiag A i = 0` iff every off-diagonal entry in row `i` is `0`. -/
theorem rowMaxOffDiag_eq_zero_iff (A : Matrix V V ℝ) (i : V) :
    rowMaxOffDiag A i = 0 ↔ ∀ j, i ≠ j → A i j = 0 := by
  rw [le_antisymm_iff, and_iff_left (rowMaxOffDiag_nonneg A i),
    rowMaxOffDiag_le_iff A i le_rfl]
  simp only [norm_le_zero_iff]

/-- The row off-diagonal maximum is bounded by the row off-diagonal `ℓ₁` sum. -/
theorem rowMaxOffDiag_le_offDiagRowSum (A : Matrix V V ℝ) (i : V) :
    rowMaxOffDiag A i ≤ A.offDiagRowSum i := by
  refine (rowMaxOffDiag_le_iff A i (A.offDiagRowSum_nonneg i)).mpr fun j hij ↦ ?_
  rw [Matrix.offDiagRowSum_def]
  exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (A i k))
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

/-- Directed strong-connection relation `S_{ij}` at threshold `θ`: `i ≠ j`, `0 < ‖A i j‖`, and
`θ * rowMaxOffDiag A i ≤ ‖A i j‖`. Requiring `0 < ‖A i j‖` ensures zero entries are never
marked strong (even at `θ = 0` or on all-zero rows). -/
def strongAdj (A : Matrix V V ℝ) (θ : ℝ) (i j : V) : Prop :=
  i ≠ j ∧ 0 < ‖A i j‖ ∧ θ * rowMaxOffDiag A i ≤ ‖A i j‖

/-- Definitional formula for `strongAdj`. -/
theorem strongAdj_def (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    strongAdj A θ i j ↔ i ≠ j ∧ 0 < ‖A i j‖ ∧ θ * rowMaxOffDiag A i ≤ ‖A i j‖ := Iff.rfl

/-- Simplification characterization of `strongAdj`. -/
@[simp, grind =] theorem strongAdj_iff {A : Matrix V V ℝ} {θ : ℝ} {i j : V} :
    strongAdj A θ i j ↔ i ≠ j ∧ 0 < ‖A i j‖ ∧ θ * rowMaxOffDiag A i ≤ ‖A i j‖ := Iff.rfl

/-- At threshold `θ = 0`, `strongAdj A 0` coincides with off-diagonal nonzero adjacency
`A.OffDiagAdj`. -/
theorem strongAdj_zero_iff (A : Matrix V V ℝ) (i j : V) :
    strongAdj A 0 i j ↔ A.OffDiagAdj i j := by
  simp [strongAdj_def, Matrix.offDiagAdj_iff]

/-- `strongAdj` is irreflexive. -/
theorem strongAdj_irrefl (A : Matrix V V ℝ) (θ : ℝ) (i : V) : ¬ strongAdj A θ i i :=
  fun h ↦ h.1 rfl

/-- `strongAdj A θ` is antitone in the threshold `θ`. -/
theorem strongAdj_anti (A : Matrix V V ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {i j : V}
    (h : strongAdj A θ₂ i j) : strongAdj A θ₁ i j :=
  ⟨h.1, h.2.1, (mul_le_mul_of_nonneg_right hθ (rowMaxOffDiag_nonneg A i)).trans h.2.2⟩

/-- Binary adjacency matrix `S` of strong connections of `A` at threshold `θ`. -/
noncomputable def strongConnMatrix (A : Matrix V V ℝ) (θ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ by classical exact if strongAdj A θ i j then 1 else 0

/-- Definitional formula for `strongConnMatrix`. -/
theorem strongConnMatrix_def (A : Matrix V V ℝ) (θ : ℝ) :
    strongConnMatrix A θ =
      Matrix.of fun i j ↦ by classical exact if strongAdj A θ i j then 1 else 0 := rfl

/-- Entrywise characterization of `strongConnMatrix`. -/
@[simp] theorem strongConnMatrix_apply (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    strongConnMatrix A θ i j = by classical exact if strongAdj A θ i j then 1 else 0 := rfl

/-- Diagonal entries of `strongConnMatrix A θ` vanish. -/
theorem strongConnMatrix_diag (A : Matrix V V ℝ) (θ : ℝ) (i : V) :
    strongConnMatrix A θ i i = 0 := by
  classical
  simp [strongConnMatrix_apply]

/-- Symmetrized strong-connection graph corresponding to `S + Sᵀ`. -/
def symStrongGraph (A : Matrix V V ℝ) (θ : ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel (strongAdj A θ)

/-- Definitional formula for `symStrongGraph`. -/
theorem symStrongGraph_def (A : Matrix V V ℝ) (θ : ℝ) :
    symStrongGraph A θ = SimpleGraph.fromRel (strongAdj A θ) := rfl

/-- Adjacency in `symStrongGraph A θ` holds iff `i ≠ j` and either `i` strongly depends on `j`
or `j` strongly depends on `i`. -/
@[simp, grind =] theorem symStrongGraph_adj (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    (symStrongGraph A θ).Adj i j ↔ i ≠ j ∧ (strongAdj A θ i j ∨ strongAdj A θ j i) :=
  Iff.rfl

/-- Adjacency in `symStrongGraph A θ` coincides with nonzero off-diagonal entries of the
symmetrized strong-connection matrix `S + Sᵀ`. -/
theorem symStrongGraph_adj_iff_add_transpose_ne_zero (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    (symStrongGraph A θ).Adj i j ↔
      (strongConnMatrix A θ + (strongConnMatrix A θ)ᵀ) i j ≠ 0 := by
  classical
  rw [symStrongGraph_adj, Matrix.add_apply, Matrix.transpose_apply, strongConnMatrix_apply,
    strongConnMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ne_eq, not_false_eq_true, true_and]
    split_ifs
    · exact iff_of_true (Or.inl ‹_›) (by norm_num)
    · exact iff_of_true (Or.inl ‹_›) (by norm_num)
    · exact iff_of_true (Or.inr ‹_›) (by norm_num)
    · refine iff_of_false ?_ (by norm_num)
      rintro (h | h) <;> contradiction

/-- At threshold `0`, adjacency in `symStrongGraph A 0` coincides with `A.OffDiagAdj i j ∨
A.OffDiagAdj j i`. -/
theorem symStrongGraph_zero_adj (A : Matrix V V ℝ) (i j : V) :
    (symStrongGraph A 0).Adj i j ↔ A.OffDiagAdj i j ∨ A.OffDiagAdj j i := by
  rw [symStrongGraph_adj]
  simp only [strongAdj_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), h⟩⟩

/-- `symStrongGraph A θ` is antitone in the threshold `θ`. -/
theorem symStrongGraph_anti (A : Matrix V V ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    symStrongGraph A θ₂ ≤ symStrongGraph A θ₁ := fun _ _ h ↦
  ⟨h.1, h.2.imp (strongAdj_anti A hθ) (strongAdj_anti A hθ)⟩

end StrongGraph

/-! ### 2. PMISR independent sets, $A_{\mathrm{ff}}$ bounds, and Luby iteration -/

section FineSubmatrix

/-- The principal fine-point submatrix `A_ff` indexed by `↥F`. -/
def fineSubmatrix {V : Type*} (A : Matrix V V ℝ) (F : Finset V) : Matrix F F ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional formula for `fineSubmatrix`. -/
theorem fineSubmatrix_def {V : Type*} (A : Matrix V V ℝ) (F : Finset V) :
    fineSubmatrix A F = A.submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `fineSubmatrix`. -/
@[simp, grind =] theorem fineSubmatrix_apply {V : Type*} (A : Matrix V V ℝ) (F : Finset V)
    (i j : F) : fineSubmatrix A F i j = A i.1 j.1 := rfl

end FineSubmatrix

section MaximalIndep

/-- Every finite graph admits a maximal independent set extending a given independent finset
`F₀`. -/
theorem exists_maximal_isIndepSet_extending {V : Type*} [Finite V] (G : SimpleGraph V)
    {F₀ : Finset V} (hF₀ : G.IsIndepSet (F₀ : Set V)) :
    ∃ F : Finset V, F₀ ⊆ F ∧ Maximal G.IsIndepSet (F : Set V) := by
  classical
  have := Fintype.ofFinite V
  let cands : Finset (Finset V) :=
    Finset.univ.filter fun S ↦ F₀ ⊆ S ∧ G.IsIndepSet (S : Set V)
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image cands Finset.card
    ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hF₀⟩⟩
  obtain ⟨hsub, hF_ind⟩ := (Finset.mem_filter.mp hF_mem).2
  refine ⟨F, hsub, hF_ind, fun T hT hFT x hx ↦ ?_⟩
  by_contra hxF
  have hins : insert x F ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.trans (Finset.subset_insert x F), ?_⟩
    refine hT.mono ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset hx hFT
  have hcard := hF_max (insert x F) hins
  rw [Finset.card_insert_of_notMem hxF] at hcard
  omega

end MaximalIndep

section PMISR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `F : Finset V` of F-points is PMISR-independent at threshold `θ` when it forms an
independent set in `symStrongGraph A θ` (corresponding to `S + Sᵀ`). -/
def IsPMISRIndependent (A : Matrix V V ℝ) (θ : ℝ) (F : Finset V) : Prop :=
  (symStrongGraph A θ).IsIndepSet (F : Set V)

/-- Definitional formula for `IsPMISRIndependent`. -/
theorem isPMISRIndependent_def (A : Matrix V V ℝ) (θ : ℝ) (F : Finset V) :
    IsPMISRIndependent A θ F ↔ (symStrongGraph A θ).IsIndepSet (F : Set V) := Iff.rfl

/-- Elementwise characterization of `IsPMISRIndependent`. -/
@[simp, grind =] theorem isPMISRIndependent_iff (A : Matrix V V ℝ) (θ : ℝ) (F : Finset V) :
    IsPMISRIndependent A θ F ↔ ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬ strongAdj A θ i j := by
  rw [isPMISRIndependent_def, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h i hi j hj hij hs ↦ h hi hj hij ⟨hij, Or.inl hs⟩, fun h i hi j hj hij hadj ↦ ?_⟩
  rcases hadj.2 with h1 | h2
  · exact h i hi j hj hij h1
  · exact h j hj i hi hij.symm h2

/-- Any subset of a PMISR-independent set is PMISR-independent. -/
theorem IsPMISRIndependent.subset {A : Matrix V V ℝ} {θ : ℝ} {F F' : Finset V}
    (hsub : F' ⊆ F) (hF : IsPMISRIndependent A θ F) : IsPMISRIndependent A θ F' :=
  fun _ hi _ hj ↦ hF (hsub hi) (hsub hj)

/-- Increasing the strong threshold preserves PMISR independence. -/
theorem IsPMISRIndependent.mono_threshold {A : Matrix V V ℝ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    {F : Finset V} (hF : IsPMISRIndependent A θ₁ F) : IsPMISRIndependent A θ₂ F :=
  fun _ hi _ hj hij hadj ↦ hF hi hj hij (symStrongGraph_anti A hθ hadj)

/-- Off-diagonal entries in a PMISR-independent block `A_ff` either vanish or lie strictly below
`θ * rowMaxOffDiag A i`. -/
theorem norm_lt_or_eq_zero_of_isPMISRIndependent {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) {i j : V} (hi : i ∈ F) (hj : j ∈ F) (hij : i ≠ j) :
    A i j = 0 ∨ ‖A i j‖ < θ * rowMaxOffDiag A i := by
  have hns : ¬ strongAdj A θ i j := (isPMISRIndependent_iff A θ F).mp hF i hi j hj hij
  rw [strongAdj_iff] at hns
  push Not at hns
  rcases eq_or_ne (A i j) 0 with h0 | hne
  · exact Or.inl h0
  · exact Or.inr (hns hij (norm_pos_iff.mpr hne))

/-- Every nonzero off-diagonal entry of `A_ff` in a PMISR-independent set is strictly bounded by
`θ * rowMaxOffDiag A i`. -/
theorem norm_lt_of_isPMISRIndependent {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) {i j : V} (hi : i ∈ F) (hj : j ∈ F) (hij : i ≠ j)
    (hne : A i j ≠ 0) : ‖A i j‖ < θ * rowMaxOffDiag A i :=
  (norm_lt_or_eq_zero_of_isPMISRIndependent hF hi hj hij).resolve_left hne

/-- When `0 < θ` and `0 < rowMaxOffDiag A i`, every off-diagonal entry `A i j` (`i, j ∈ F`)
satisfies `‖A i j‖ < θ * rowMaxOffDiag A i`. -/
theorem norm_lt_of_isPMISRIndependent_of_pos {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) (hθ : 0 < θ) {i j : V} (hi : i ∈ F) (hj : j ∈ F)
    (hij : i ≠ j) (hmax : 0 < rowMaxOffDiag A i) : ‖A i j‖ < θ * rowMaxOffDiag A i := by
  rcases norm_lt_or_eq_zero_of_isPMISRIndependent hF hi hj hij with h0 | hlt
  · rw [h0, norm_zero]; exact mul_pos hθ hmax
  · exact hlt

/-- For `0 ≤ θ`, every off-diagonal entry in a PMISR-independent block `A_ff` satisfies
`‖A i j‖ ≤ θ * rowMaxOffDiag A i`. -/
theorem norm_le_of_isPMISRIndependent {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) (hθ : 0 ≤ θ) {i j : V} (hi : i ∈ F) (hj : j ∈ F)
    (hij : i ≠ j) : ‖A i j‖ ≤ θ * rowMaxOffDiag A i := by
  rcases norm_lt_or_eq_zero_of_isPMISRIndependent hF hi hj hij with h0 | hlt
  · rw [h0, norm_zero]; exact mul_nonneg hθ (rowMaxOffDiag_nonneg A i)
  · exact hlt.le

/-- **Threshold-0 specialization**: when the strong threshold is `0`, any PMISR independent set
`F` produces a diagonal submatrix `A_ff`. -/
theorem isDiag_fineSubmatrix_of_isPMISRIndependent_zero {A : Matrix V V ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A 0 F) : (fineSubmatrix A F).IsDiag := by
  intro i j hij
  have hij_val : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
  rcases norm_lt_or_eq_zero_of_isPMISRIndependent hF i.2 j.2 hij_val with h0 | hlt
  · exact h0
  · rw [zero_mul] at hlt; exact absurd hlt (norm_nonneg _).not_gt

/-- When the strong threshold is `0` and diagonal entries on `F` are nonzero, `A_ff` is strictly
row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_of_isPMISRIndependent_zero {A : Matrix V V ℝ}
    {F : Finset V} (hF : IsPMISRIndependent A 0 F) (hdiag : ∀ i ∈ F, A i i ≠ 0) :
    (fineSubmatrix A F).IsStrictlyRowDiagDominant := by
  have hD : (fineSubmatrix A F).IsDiag := isDiag_fineSubmatrix_of_isPMISRIndependent_zero hF
  intro i
  have hsum : (fineSubmatrix A F).offDiagRowSum i = 0 := by
    rw [Matrix.offDiagRowSum_def]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [hD (Finset.mem_erase.mp hj).1.symm, norm_zero]
  rw [hsum, fineSubmatrix_apply]
  exact norm_pos_iff.mpr (hdiag i.1 i.2)

/-- When the strong threshold is `0` and diagonal entries on `F` are nonzero, `A_ff` is
invertible (`IsUnit`). -/
theorem isUnit_fineSubmatrix_of_isPMISRIndependent_zero {A : Matrix V V ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A 0 F) (hdiag : ∀ i ∈ F, A i i ≠ 0) :
    IsUnit (fineSubmatrix A F) :=
  (isStrictlyRowDiagDominant_fineSubmatrix_of_isPMISRIndependent_zero hF hdiag).isUnit

/-- Every matrix `A` and strong threshold `θ` admits a maximal PMISR independent set. -/
theorem exists_maximal_isPMISRIndependent (A : Matrix V V ℝ) (θ : ℝ) :
    ∃ F : Finset V, Maximal (symStrongGraph A θ).IsIndepSet (F : Set V) := by
  obtain ⟨F, -, hmax⟩ := exists_maximal_isIndepSet_extending (symStrongGraph A θ) (F₀ := ∅)
    (by simp [SimpleGraph.IsIndepSet])
  exact ⟨F, hmax⟩

section Luby

variable {α : Type*} [LinearOrder α]

/-- One Luby-style local-maximum selection on active vertices `U` under priority `w`: a vertex
`v ∈ U` is selected if it strictly dominates every active neighbor `u ∈ U`. -/
def lubyWinners (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) : Finset V :=
  U.filter fun v ↦ ∀ u ∈ U, G.Adj v u → w u < w v

/-- Definitional formula for `lubyWinners`. -/
theorem lubyWinners_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyWinners G w U = U.filter fun v ↦ ∀ u ∈ U, G.Adj v u → w u < w v := rfl

/-- Membership characterization for `lubyWinners`. -/
@[simp, grind =] theorem mem_lubyWinners_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → α) (U : Finset V) (v : V) :
    v ∈ lubyWinners G w U ↔ v ∈ U ∧ ∀ u ∈ U, G.Adj v u → w u < w v :=
  Finset.mem_filter

/-- Selected Luby winners belong to the active set `U`. -/
theorem lubyWinners_subset (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyWinners G w U ⊆ U := Finset.filter_subset _ U

/-- The Luby local-maximum winners in `U` always form an independent set in `G`. -/
theorem isIndepSet_lubyWinners (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    G.IsIndepSet (lubyWinners G w U : Set V) := by
  intro v hv u hu _ hadj
  obtain ⟨hvU, hvmax⟩ := (mem_lubyWinners_iff G w U v).mp (Finset.mem_coe.mp hv)
  obtain ⟨huU, humax⟩ := (mem_lubyWinners_iff G w U u).mp (Finset.mem_coe.mp hu)
  exact lt_asymm (hvmax u huU hadj) (humax v hvU hadj.symm)

/-- When `w` is injective on a nonempty active set `U`, at least one vertex enters `lubyWinners`. -/
theorem exists_mem_lubyWinners_of_injOn (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    {U : Finset V} (hU : U.Nonempty) (hw : Set.InjOn w U) :
    (lubyWinners G w U).Nonempty := by
  obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_max_image U w hU
  refine ⟨v₀, (mem_lubyWinners_iff G w U v₀).mpr ⟨hv₀, fun u hu hadj ↦ ?_⟩⟩
  refine lt_of_le_of_ne (hv₀_max u hu) fun heq ↦ hadj.ne (hw hu hv₀ heq).symm

/-- Remaining active vertices after removing `lubyWinners G w U` and their neighbors from `U`. -/
def lubyNextActive (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) : Finset V :=
  U.filter fun u ↦ u ∉ lubyWinners G w U ∧ ∀ v ∈ lubyWinners G w U, ¬ G.Adj v u

/-- Definitional formula for `lubyNextActive`. -/
theorem lubyNextActive_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyNextActive G w U =
      U.filter fun u ↦ u ∉ lubyWinners G w U ∧ ∀ v ∈ lubyWinners G w U, ¬ G.Adj v u := rfl

/-- Membership characterization for `lubyNextActive`. -/
@[simp, grind =] theorem mem_lubyNextActive_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → α) (U : Finset V) (u : V) :
    u ∈ lubyNextActive G w U ↔
      u ∈ U ∧ u ∉ lubyWinners G w U ∧ ∀ v ∈ lubyWinners G w U, ¬ G.Adj v u :=
  Finset.mem_filter

/-- The remaining active set `lubyNextActive` is a subset of `U`. -/
theorem lubyNextActive_subset (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyNextActive G w U ⊆ U := Finset.filter_subset _ U

/-- One parallel Luby-type PMIS/PMISR step advancing `(F, U)` to `(F ∪ W, U')`. -/
def lubyStep (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (p : Finset V × Finset V) :
    Finset V × Finset V :=
  (p.1 ∪ lubyWinners G w p.2, lubyNextActive G w p.2)

/-- `n`-step Luby iteration starting from `(∅, Finset.univ)` (allowing fixed `n_loops^max` or
full termination). -/
def lubyIterate (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) :
    ℕ → Finset V × Finset V
  | 0 => (∅, Finset.univ)
  | n + 1 => lubyStep G w (lubyIterate G w n)

private lemma lubyIterate_invariant (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) :
    ∀ n : ℕ,
      let p := lubyIterate G w n
      G.IsIndepSet (p.1 : Set V) ∧
        Disjoint p.1 p.2 ∧
        (∀ f ∈ p.1, ∀ u ∈ p.2, ¬ G.Adj f u) ∧
        (∀ v : V, v ∉ p.1 → v ∉ p.2 → ∃ f ∈ p.1, G.Adj f v) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [lubyIterate, SimpleGraph.IsIndepSet], Finset.disjoint_empty_left _, ?_, ?_⟩
    · intro f hf; exact (Finset.notMem_empty f hf).elim
    · intro v _ hvU; exact (hvU (Finset.mem_univ v)).elim
  | succ n ih =>
    obtain ⟨hInd, hDisj, hNoEdge, hDom⟩ := ih
    set F := (lubyIterate G w n).1
    set U := (lubyIterate G w n).2
    set W := lubyWinners G w U
    set U' := lubyNextActive G w U
    change G.IsIndepSet ((F ∪ W : Finset V) : Set V) ∧ Disjoint (F ∪ W) U' ∧
      (∀ f ∈ F ∪ W, ∀ u ∈ U', ¬ G.Adj f u) ∧
      (∀ v : V, v ∉ F ∪ W → v ∉ U' → ∃ f ∈ F ∪ W, G.Adj f v)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab hadj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haF | haW <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hbF | hbW
      · exact hInd haF hbF hab hadj
      · exact hNoEdge a haF b (lubyWinners_subset G w U hbW) hadj
      · exact hNoEdge b hbF a (lubyWinners_subset G w U haW) hadj.symm
      · exact isIndepSet_lubyWinners G w U haW hbW hab hadj
    · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact hDisj.mono_right (lubyNextActive_subset G w U)
      · exact Finset.disjoint_left.mpr fun x hxW hxU' ↦
          ((mem_lubyNextActive_iff G w U x).mp hxU').2.1 hxW
    · intro f hf u hu hadj
      have hu_mem := (mem_lubyNextActive_iff G w U u).mp hu
      rcases Finset.mem_union.mp hf with hfF | hfW
      · exact hNoEdge f hfF u hu_mem.1 hadj
      · exact hu_mem.2.2 f hfW hadj
    · intro v hvFW hvU'
      have hvF : v ∉ F := fun h ↦ hvFW (Finset.mem_union_left W h)
      have hvW : v ∉ W := fun h ↦ hvFW (Finset.mem_union_right F h)
      by_cases hvU : v ∈ U
      · have hnot : ¬ (v ∉ W ∧ ∀ f ∈ W, ¬ G.Adj f v) :=
          fun hcond ↦ hvU' ((mem_lubyNextActive_iff G w U v).mpr ⟨hvU, hcond⟩)
        push Not at hnot
        obtain ⟨f, hfW, hadj⟩ := hnot hvW
        exact ⟨f, Finset.mem_union_right F hfW, hadj⟩
      · obtain ⟨f, hfF, hadj⟩ := hDom v hvF hvU
        exact ⟨f, Finset.mem_union_left W hfF, hadj⟩

/-- Every step of `lubyIterate G w n` produces a valid independent set in `G`. -/
theorem lubyIterate_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (n : ℕ) :
    G.IsIndepSet ((lubyIterate G w n).1 : Set V) :=
  (lubyIterate_invariant G w n).1

/-- The selected set `(lubyIterate G w n).1` grows monotonically with `n`. -/
theorem lubyIterate_fst_mono (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) :
    Monotone fun n ↦ (lubyIterate G w n).1 :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

/-- When `w` is injective and active vertices remain, one Luby step strictly reduces
`U.card`. -/
theorem lubyIterate_card_snd_lt (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    (hw : Function.Injective w) {n : ℕ} (hU : (lubyIterate G w n).2.Nonempty) :
    (lubyIterate G w (n + 1)).2.card < (lubyIterate G w n).2.card := by
  obtain ⟨v₀, hv₀⟩ := exists_mem_lubyWinners_of_injOn G hU hw.injOn
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨lubyNextActive_subset G w _, fun heq ↦ ?_⟩)
  have hv₀_mem : v₀ ∈ (lubyIterate G w (n + 1)).2 :=
    heq ▸ lubyWinners_subset G w _ hv₀
  exact ((mem_lubyNextActive_iff G w _ v₀).mp hv₀_mem).2.1 hv₀

/-- Under injective priorities `w`, all vertices are resolved after `Fintype.card V` steps. -/
theorem lubyIterate_snd_empty_of_le (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    (hw : Function.Injective w) {n : ℕ} (hn : Fintype.card V ≤ n) :
    (lubyIterate G w n).2 = ∅ := by
  have hle : ∀ k : ℕ, (lubyIterate G w k).2.card ≤ Fintype.card V - k := by
    intro k
    induction k with
    | zero => simp [lubyIterate]
    | succ k ih =>
      by_cases hE : (lubyIterate G w k).2 = ∅
      · simp [lubyIterate, lubyStep, lubyNextActive, hE]
      · have hlt := lubyIterate_card_snd_lt G hw (Finset.nonempty_iff_ne_empty.mpr hE)
        omega
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp ((hle n).trans (Nat.sub_eq_zero_of_le hn).le))

/-- Under injective priorities `w`, `lubyIterate G w n` produces a maximal independent set once
`Fintype.card V ≤ n`. -/
theorem lubyIterate_maximal_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    (hw : Function.Injective w) {n : ℕ} (hn : Fintype.card V ≤ n) :
    Maximal G.IsIndepSet ((lubyIterate G w n).1 : Set V) := by
  obtain ⟨hInd, -, -, hDom⟩ := lubyIterate_invariant G w n
  have hE : (lubyIterate G w n).2 = ∅ := lubyIterate_snd_empty_of_le G hw hn
  refine ⟨hInd, fun T hT hFT x hx ↦ ?_⟩
  by_contra hxF
  obtain ⟨f, hfF, hadj⟩ := hDom x hxF (by rw [hE]; exact Finset.notMem_empty x)
  exact hT (hFT hfF) hx hadj.ne hadj

/-- Every `n`-step Luby iteration on `symStrongGraph A θ` gives a PMISR-independent set. -/
theorem isPMISRIndependent_lubyIterate (A : Matrix V V ℝ) (θ : ℝ)
    [DecidableRel (symStrongGraph A θ).Adj] (w : V → α) (n : ℕ) :
    IsPMISRIndependent A θ (lubyIterate (symStrongGraph A θ) w n).1 :=
  lubyIterate_isIndepSet (symStrongGraph A θ) w n

/-- With injective priorities `w` and `Fintype.card V ≤ n`, `lubyIterate` on `symStrongGraph A θ`
terminates in a maximal PMISR independent set. -/
theorem maximal_isPMISRIndependent_lubyIterate (A : Matrix V V ℝ) (θ : ℝ)
    [DecidableRel (symStrongGraph A θ).Adj] {w : V → α} (hw : Function.Injective w)
    {n : ℕ} (hn : Fintype.card V ≤ n) :
    Maximal (symStrongGraph A θ).IsIndepSet
      ((lubyIterate (symStrongGraph A θ) w n).1 : Set V) :=
  lubyIterate_maximal_isIndepSet (symStrongGraph A θ) hw hn

end Luby

end PMISR

/-! ### 3. Diagonal Dominance Cleanup (DDC) and invertibility guarantees -/

section DDC

variable {V : Type*} [DecidableEq V]

/-- Off-diagonal `ℓ₁` norm sum within the fine block `F` for row `i`:
`∑ j ∈ F.erase i, ‖A i j‖`. -/
noncomputable def fineOffDiagSum (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ∑ j ∈ F.erase i, ‖A i j‖

/-- Definitional formula for `fineOffDiagSum`. -/
theorem fineOffDiagSum_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineOffDiagSum A F i = ∑ j ∈ F.erase i, ‖A i j‖ := rfl

/-- `fineOffDiagSum A F i` is always nonnegative. -/
theorem fineOffDiagSum_nonneg (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    0 ≤ fineOffDiagSum A F i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- On the empty set, `fineOffDiagSum A ∅ i = 0`. -/
@[simp, grind =] theorem fineOffDiagSum_empty (A : Matrix V V ℝ) (i : V) :
    fineOffDiagSum A ∅ i = 0 := by
  simp [fineOffDiagSum_def]

/-- Converting F-points to C-points (`F' ⊆ F`) cannot increase `fineOffDiagSum`. -/
theorem fineOffDiagSum_mono (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F) (i : V) :
    fineOffDiagSum A F' i ≤ fineOffDiagSum A F i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hsub)
    fun _ _ _ ↦ norm_nonneg _

/-- `fineOffDiagSum A F i` is bounded above by the full-matrix `A.offDiagRowSum i`. -/
theorem fineOffDiagSum_le_offDiagRowSum [Fintype V] (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineOffDiagSum A F i ≤ A.offDiagRowSum i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i (Finset.subset_univ F))
    fun _ _ _ ↦ norm_nonneg _

/-- Diagonal-dominance margin of row `i` restricted to the fine block `F`:
`‖A i i‖ - fineOffDiagSum A F i`. -/
noncomputable def fineRowDomMargin (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ‖A i i‖ - fineOffDiagSum A F i

/-- Definitional formula for `fineRowDomMargin`. -/
theorem fineRowDomMargin_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineRowDomMargin A F i = ‖A i i‖ - fineOffDiagSum A F i := rfl

/-- Converting F-points to C-points (`F' ⊆ F`) can only increase `fineRowDomMargin`. -/
theorem fineRowDomMargin_mono (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F) (i : V) :
    fineRowDomMargin A F i ≤ fineRowDomMargin A F' i := by
  rw [fineRowDomMargin_def, fineRowDomMargin_def]
  exact sub_le_sub_left (fineOffDiagSum_mono A hsub i) _

/-- Exact identification between `fineOffDiagSum A F i` and `(fineSubmatrix A F).offDiagRowSum`. -/
theorem fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix (A : Matrix V V ℝ) (F : Finset V)
    {i : V} (hi : i ∈ F) :
    fineOffDiagSum A F i = (fineSubmatrix A F).offDiagRowSum ⟨i, hi⟩ := by
  rw [fineOffDiagSum_def, Matrix.offDiagRowSum_def]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.mem_of_mem_erase hj⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj
    exact Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_erase.mp hj).1 (congr_arg Subtype.val heq), Finset.mem_univ _⟩
  · intro a _ b _ h; exact congr_arg Subtype.val h
  · intro x hx
    exact ⟨x.1, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩, rfl⟩

/-- Exact identification between `fineRowDomMargin A F i` and `(fineSubmatrix A F).rowDomMargin`. -/
theorem fineRowDomMargin_eq_rowDomMargin_fineSubmatrix (A : Matrix V V ℝ) (F : Finset V)
    {i : V} (hi : i ∈ F) :
    fineRowDomMargin A F i = (fineSubmatrix A F).rowDomMargin ⟨i, hi⟩ := by
  rw [fineRowDomMargin_def, Matrix.rowDomMargin_def,
    fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F hi, fineSubmatrix_apply]

/-- Weak row diagonal dominance of `A_ff` in terms of `fineOffDiagSum`. -/
theorem isRowDiagDominant_fineSubmatrix_iff (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsRowDiagDominant ↔ ∀ i ∈ F, fineOffDiagSum A F i ≤ ‖A i i‖ := by
  rw [Matrix.isRowDiagDominant_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · simpa [fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F hi] using h ⟨i, hi⟩
  · rw [← fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F i.2, fineSubmatrix_apply]
    exact h i.1 i.2

/-- Weak row diagonal dominance of `A_ff` in terms of `fineRowDomMargin`. -/
theorem isRowDiagDominant_fineSubmatrix_iff_margin (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsRowDiagDominant ↔ ∀ i ∈ F, 0 ≤ fineRowDomMargin A F i := by
  simp only [isRowDiagDominant_fineSubmatrix_iff, fineRowDomMargin_def, sub_nonneg]

/-- Strict row diagonal dominance of `A_ff` in terms of `fineOffDiagSum`. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_iff (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsStrictlyRowDiagDominant ↔ ∀ i ∈ F, fineOffDiagSum A F i < ‖A i i‖ := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · simpa [fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F hi] using h ⟨i, hi⟩
  · rw [← fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F i.2, fineSubmatrix_apply]
    exact h i.1 i.2

/-- Strict row diagonal dominance of `A_ff` in terms of `fineRowDomMargin`. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_iff_margin (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsStrictlyRowDiagDominant ↔ ∀ i ∈ F, 0 < fineRowDomMargin A F i := by
  simp only [isStrictlyRowDiagDominant_fineSubmatrix_iff, fineRowDomMargin_def, sub_pos]

/-- Strict row diagonal dominance of `A_ff` is inherited by every principal sub-block `F' ⊆ F`. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_mono {A : Matrix V V ℝ} {F' F : Finset V}
    (hsub : F' ⊆ F) (hF : (fineSubmatrix A F).IsStrictlyRowDiagDominant) :
    (fineSubmatrix A F').IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_fineSubmatrix_iff] at hF ⊢
  intro i hi
  exact (fineOffDiagSum_mono A hsub i).trans_lt (hF i (hsub hi))

/-- Raw diagonal dominance ratio `‖A i i‖ / fineOffDiagSum A F i` of row `i` in `A_ff`
(meaningful when `0 < fineOffDiagSum A F i`). -/
noncomputable def fineDiagDomRatio (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ‖A i i‖ / fineOffDiagSum A F i

/-- Definitional formula for `fineDiagDomRatio`. -/
theorem fineDiagDomRatio_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineDiagDomRatio A F i = ‖A i i‖ / fineOffDiagSum A F i := rfl

/-- `fineDiagDomRatio A F i` is nonnegative. -/
theorem fineDiagDomRatio_nonneg (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    0 ≤ fineDiagDomRatio A F i :=
  div_nonneg (norm_nonneg _) (fineOffDiagSum_nonneg A F i)

/-- When `0 < fineOffDiagSum A F i`, `τ < fineDiagDomRatio A F i` iff
`τ * fineOffDiagSum A F i < ‖A i i‖`. -/
theorem lt_fineDiagDomRatio_iff_of_pos {A : Matrix V V ℝ} {F : Finset V} {i : V}
    (hpos : 0 < fineOffDiagSum A F i) (τ : ℝ) :
    τ < fineDiagDomRatio A F i ↔ τ * fineOffDiagSum A F i < ‖A i i‖ := by
  rw [fineDiagDomRatio_def, lt_div_iff₀ hpos]

/-- When `0 < fineOffDiagSum A F i`, `fineDiagDomRatio A F i ≤ τ` iff
`‖A i i‖ ≤ τ * fineOffDiagSum A F i`. -/
theorem fineDiagDomRatio_le_iff_of_pos {A : Matrix V V ℝ} {F : Finset V} {i : V}
    (hpos : 0 < fineOffDiagSum A F i) (τ : ℝ) :
    fineDiagDomRatio A F i ≤ τ ↔ ‖A i i‖ ≤ τ * fineOffDiagSum A F i := by
  rw [fineDiagDomRatio_def, div_le_iff₀ hpos]

/-- When `F' ⊆ F` and `0 < fineOffDiagSum A F' i`, `fineDiagDomRatio` cannot decrease. -/
theorem fineDiagDomRatio_mono_of_pos (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F)
    {i : V} (hpos : 0 < fineOffDiagSum A F' i) :
    fineDiagDomRatio A F i ≤ fineDiagDomRatio A F' i :=
  div_le_div_of_nonneg_left (norm_nonneg _) hpos (fineOffDiagSum_mono A hsub i)

/-- Bounded normalized diagonal dominance ratio `‖A i i‖ / (‖A i i‖ + fineOffDiagSum A F i)` in
`[0, 1]`: equals `1` on nonzero purely diagonal rows (`fineOffDiagSum = 0, A i i ≠ 0`), equals
`0` when `A i i = 0`, and strictly orders rows with `0 < fineOffDiagSum` by `fineDiagDomRatio`. -/
noncomputable def fineNormalizedDiagDom (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ‖A i i‖ / (‖A i i‖ + fineOffDiagSum A F i)

/-- Definitional formula for `fineNormalizedDiagDom`. -/
theorem fineNormalizedDiagDom_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineNormalizedDiagDom A F i = ‖A i i‖ / (‖A i i‖ + fineOffDiagSum A F i) := rfl

/-- `fineNormalizedDiagDom A F i` is nonnegative. -/
theorem fineNormalizedDiagDom_nonneg (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    0 ≤ fineNormalizedDiagDom A F i :=
  div_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (fineOffDiagSum_nonneg A F i))

/-- `fineNormalizedDiagDom A F i` is at most `1`. -/
theorem fineNormalizedDiagDom_le_one (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineNormalizedDiagDom A F i ≤ 1 := by
  rw [fineNormalizedDiagDom_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (fineOffDiagSum_nonneg A F i))
    (add_nonneg (norm_nonneg _) (fineOffDiagSum_nonneg A F i))

/-- `fineNormalizedDiagDom A F i = 1` iff `A i i ≠ 0` and `fineOffDiagSum A F i = 0`. -/
theorem fineNormalizedDiagDom_eq_one_iff (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineNormalizedDiagDom A F i = 1 ↔ A i i ≠ 0 ∧ fineOffDiagSum A F i = 0 := by
  rw [fineNormalizedDiagDom_def]
  have hs := fineOffDiagSum_nonneg A F i
  have ha := norm_nonneg (A i i)
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hai : A i i = 0 := norm_eq_zero.mp ha0.symm
    simp [hai]
  · have hden : 0 < ‖A i i‖ + fineOffDiagSum A F i := by linarith
    rw [div_eq_one_iff_eq hden.ne']
    simp only [left_eq_add, norm_ne_zero_iff.mp ha_pos.ne', ne_eq, not_false_eq_true, true_and]

/-- For `0 ≤ τ`, `τ / (1 + τ) < fineNormalizedDiagDom A F i` iff
`τ * fineOffDiagSum A F i < ‖A i i‖`. -/
theorem fineNormalizedDiagDom_gt_iff_mul_lt (A : Matrix V V ℝ) (F : Finset V) (i : V)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    τ / (1 + τ) < fineNormalizedDiagDom A F i ↔ τ * fineOffDiagSum A F i < ‖A i i‖ := by
  rw [fineNormalizedDiagDom_def]
  have hs := fineOffDiagSum_nonneg A F i
  have ha := norm_nonneg (A i i)
  have h1τ : 0 < 1 + τ := by linarith
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · rw [← ha0, zero_div]
    refine ⟨fun h ↦ False.elim (not_lt_of_ge (div_nonneg hτ h1τ.le) h), fun h ↦ ?_⟩
    exact False.elim (not_lt_of_ge (mul_nonneg hτ hs) h)
  · have hden : 0 < ‖A i i‖ + fineOffDiagSum A F i := by linarith
    rw [div_lt_div_iff₀ h1τ hden]
    constructor <;> intro h <;> nlinarith

/-- Unconditional strict dominance characterization:
`1 / 2 < fineNormalizedDiagDom A F i ↔ 0 < fineRowDomMargin A F i`. -/
theorem half_lt_fineNormalizedDiagDom_iff (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    1 / 2 < fineNormalizedDiagDom A F i ↔ 0 < fineRowDomMargin A F i := by
  have h := fineNormalizedDiagDom_gt_iff_mul_lt A F i zero_le_one
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, one_mul] at h
  simpa [fineRowDomMargin_def, sub_pos] using h

/-- Monotonicity of `fineNormalizedDiagDom` when converting F-points to C-points (`F' ⊆ F`). -/
theorem fineNormalizedDiagDom_mono (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F) (i : V) :
    fineNormalizedDiagDom A F i ≤ fineNormalizedDiagDom A F' i := by
  rw [fineNormalizedDiagDom_def, fineNormalizedDiagDom_def]
  rcases eq_or_lt_of_le (norm_nonneg (A i i)) with ha0 | ha_pos
  · simp [← ha0]
  · have hden : 0 < ‖A i i‖ + fineOffDiagSum A F' i :=
      add_pos_of_pos_of_nonneg ha_pos (fineOffDiagSum_nonneg A F' i)
    exact div_le_div_of_nonneg_left ha_pos.le hden
      (add_le_add_right (fineOffDiagSum_mono A hsub i) _)

/-- Relation to `fineDiagDomRatio` when `0 < fineOffDiagSum A F i`. -/
theorem fineNormalizedDiagDom_eq_ratio_div {A : Matrix V V ℝ} {F : Finset V} {i : V}
    (hpos : 0 < fineOffDiagSum A F i) :
    fineNormalizedDiagDom A F i =
      fineDiagDomRatio A F i / (fineDiagDomRatio A F i + 1) := by
  rw [fineNormalizedDiagDom_def, fineDiagDomRatio_def]
  have hs := hpos.ne'
  have hsum : ‖A i i‖ + fineOffDiagSum A F i ≠ 0 :=
    (add_pos_of_nonneg_of_pos (norm_nonneg _) hpos).ne'
  field_simp [hs, hsum]

/-- Threshold DDC cleanup pass: retains F-points `i ∈ F` satisfying
`τ * fineOffDiagSum A F i < ‖A i i‖` (for `τ = 1`, rows strictly diagonally dominant in `A_ff`). -/
noncomputable def ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) : Finset V :=
  by classical exact F.filter fun i ↦ τ * fineOffDiagSum A F i < ‖A i i‖

/-- Definitional formula for `ddcCleanupPass`. -/
theorem ddcCleanupPass_def (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) :
    ddcCleanupPass A F τ =
      by classical exact F.filter fun i ↦ τ * fineOffDiagSum A F i < ‖A i i‖ := rfl

/-- Membership characterization for `ddcCleanupPass`. -/
@[simp, grind =] theorem mem_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) (i : V) :
    i ∈ ddcCleanupPass A F τ ↔ i ∈ F ∧ τ * fineOffDiagSum A F i < ‖A i i‖ := by
  classical
  simp [ddcCleanupPass_def]

/-- A DDC pass produces a subset of `F` (only converting F-points to C-points). -/
theorem ddcCleanupPass_subset (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) :
    ddcCleanupPass A F τ ⊆ F := fun _ hi ↦ ((mem_ddcCleanupPass A F τ _).mp hi).1

/-- For `0 ≤ τ`, `ddcCleanupPass` is idempotent: once every retained row passes threshold `τ`,
dropping entries shrinks `fineOffDiagSum` so a second pass removes nothing further. -/
theorem ddcCleanupPass_idem (A : Matrix V V ℝ) (F : Finset V) {τ : ℝ} (hτ : 0 ≤ τ) :
    ddcCleanupPass A (ddcCleanupPass A F τ) τ = ddcCleanupPass A F τ := by
  ext i
  rw [mem_ddcCleanupPass]
  refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, ?_⟩⟩
  have hle : fineOffDiagSum A (ddcCleanupPass A F τ) i ≤ fineOffDiagSum A F i :=
    fineOffDiagSum_mono A (ddcCleanupPass_subset A F τ) i
  have hF := ((mem_ddcCleanupPass A F τ i).mp hi).2
  exact (mul_le_mul_of_nonneg_left hle hτ).trans_lt hF

/-- For `1 ≤ τ`, the fine submatrix after one `ddcCleanupPass` is strictly row diagonally
dominant. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    (fineSubmatrix A (ddcCleanupPass A F τ)).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_fineSubmatrix_iff]
  intro i hi
  have hF := (mem_ddcCleanupPass A F τ i).mp hi
  calc
    fineOffDiagSum A (ddcCleanupPass A F τ) i ≤ fineOffDiagSum A F i :=
      fineOffDiagSum_mono A (ddcCleanupPass_subset A F τ) i
    _ = 1 * fineOffDiagSum A F i := (one_mul _).symm
    _ ≤ τ * fineOffDiagSum A F i := mul_le_mul_of_nonneg_right hτ (fineOffDiagSum_nonneg A F i)
    _ < ‖A i i‖ := hF.2

/-- **DDC invertibility guarantee**: for `1 ≤ τ`, the fine submatrix after one `ddcCleanupPass` is
a unit (`IsUnit`) in `Matrix (ddcCleanupPass A F τ) (ddcCleanupPass A F τ) ℝ`. -/
theorem isUnit_fineSubmatrix_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    IsUnit (fineSubmatrix A (ddcCleanupPass A F τ)) :=
  (isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass A F hτ).isUnit

/-- Determinant nonvanishing of `A_ff` after one `ddcCleanupPass` with `1 ≤ τ`. -/
theorem det_ne_zero_fineSubmatrix_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    (fineSubmatrix A (ddcCleanupPass A F τ)).det ≠ 0 :=
  (isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass A F hτ).det_ne_zero

/-- Row dominance margins can only improve after `ddcCleanupPass`. -/
theorem rowDomMargin_le_ddcCleanupPass_margin (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ)
    (i : V) :
    fineRowDomMargin A F i ≤ fineRowDomMargin A (ddcCleanupPass A F τ) i :=
  fineRowDomMargin_mono A (ddcCleanupPass_subset A F τ) i

/-- Lexicographic order on `↥F` comparing normalized diagonal dominance scores first and breaking
ties by a fixed enumeration `idx : F ≃ Fin (Fintype.card F)`. -/
def domOrderRel {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F))
    (u v : F) : Prop :=
  score u.1 < score v.1 ∨ (score u.1 = score v.1 ∧ idx u ≤ idx v)

/-- Transitivity of the lexicographic diagonal-dominance tie-break order `domOrderRel`. -/
instance domOrderRel_isTrans {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F)) :
    IsTrans F (domOrderRel score idx) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, i1⟩ <;> rcases hbc with h2 | ⟨e2, i2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, i1.trans i2⟩

/-- Antisymmetry of `domOrderRel` via tie-breaking injection `idx`. -/
instance domOrderRel_antisymm {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F)) :
    Std.Antisymm (domOrderRel score idx) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨e1, i1⟩ <;> rcases hba with h2 | ⟨_, i2⟩
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (by linarith)
    · exact False.elim (by linarith)
    · exact idx.injective (le_antisymm i1 i2)

/-- Totality of the lexicographic diagonal-dominance tie-break order `domOrderRel`. -/
instance domOrderRel_total {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F)) :
    Std.Total (domOrderRel score idx) where
  total a b := by
    rcases lt_trichotomy (score a.1) (score b.1) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (idx a) (idx b) with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- The `k` least diagonally dominant vertices of `F` (ordered by `fineNormalizedDiagDom`,
with tie-breaking via `Fintype.equivFin F`). -/
noncomputable def ddcDropLowest (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) : Finset V :=
  by
    classical
    let r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
    exact (((F.attach.sort r).take k).map Subtype.val).toFinset

/-- Definitional formula for `ddcDropLowest`. -/
theorem ddcDropLowest_def (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcDropLowest A F k = by
      classical
      let r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
      exact (((F.attach.sort r).take k).map Subtype.val).toFinset := rfl

/-- Every vertex selected by `ddcDropLowest` lies in `F`. -/
theorem ddcDropLowest_subset (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcDropLowest A F k ⊆ F := by
  classical
  intro v hv
  rw [ddcDropLowest_def] at hv
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact u.2

/-- Exact cardinality of `ddcDropLowest A F k` is `min k F.card`. -/
theorem card_ddcDropLowest (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    (ddcDropLowest A F k).card = min k F.card := by
  classical
  rw [ddcDropLowest_def]
  set r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
  have hnd : (((F.attach.sort r).take k).map Subtype.val).Nodup :=
    List.Nodup.map Subtype.val_injective (F.attach.sort_nodup r).take
  rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_take,
    Finset.length_sort, Finset.card_attach]

/-- Fixed-count DDC pass removing the `k` least diagonally dominant vertices from `F`. -/
noncomputable def ddcFractionPass (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) : Finset V :=
  F \ ddcDropLowest A F k

/-- Definitional formula for `ddcFractionPass`. -/
theorem ddcFractionPass_def (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcFractionPass A F k = F \ ddcDropLowest A F k := rfl

/-- `ddcFractionPass` converts only F-points to C-points. -/
theorem ddcFractionPass_subset (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcFractionPass A F k ⊆ F := Finset.sdiff_subset

/-- Exact cardinality after one fixed-count DDC pass: `F.card - min k F.card`. -/
theorem card_ddcFractionPass (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    (ddcFractionPass A F k).card = F.card - min k F.card := by
  rw [ddcFractionPass_def, Finset.card_sdiff_of_subset (ddcDropLowest_subset A F k),
    card_ddcDropLowest]

/-- Every dropped vertex in `ddcDropLowest A F k` has normalized diagonal dominance at most that
of every retained vertex in `ddcFractionPass A F k`. -/
theorem fineNormalizedDiagDom_le_of_mem_ddcDropLowest (A : Matrix V V ℝ) (F : Finset V) (k : ℕ)
    {u v : V} (hu : u ∈ ddcDropLowest A F k) (hv : v ∈ ddcFractionPass A F k) :
    fineNormalizedDiagDom A F u ≤ fineNormalizedDiagDom A F v := by
  classical
  set r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
  set l := F.attach.sort r
  have hu_map : u ∈ (l.take k).map Subtype.val := by
    rw [ddcDropLowest_def] at hu
    exact List.mem_toFinset.mp hu
  obtain ⟨u', hu'_take, rfl⟩ := List.mem_map.mp hu_map
  have hv_mem : v ∈ F := (Finset.mem_sdiff.mp hv).1
  have hv_not_drop : v ∉ ddcDropLowest A F k := (Finset.mem_sdiff.mp hv).2
  let v' : F := ⟨v, hv_mem⟩
  have hv'_not_take : v' ∉ l.take k := by
    intro h
    apply hv_not_drop
    rw [ddcDropLowest_def]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v', h, rfl⟩)
  have hv'_l : v' ∈ l := (Finset.mem_sort r).mpr (Finset.mem_attach F v')
  have hv'_drop : v' ∈ l.drop k := by
    rcases List.mem_append.mp ((List.take_append_drop k l).symm ▸ hv'_l) with h1 | h2
    · exact absurd h1 hv'_not_take
    · exact h2
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hu'_take
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hv'_drop
  have hi_k : i < k := by
    have hlt := List.length_take_le k l
    omega
  have hi_l : i < l.length := by
    have hlt := List.length_take_le' k l
    omega
  have hkj_l : k + j < l.length := by
    rw [List.length_drop] at hj_len
    omega
  have hij : i < k + j := by omega
  have hrel : r l[i] l[k + j] := (F.attach.pairwise_sort r).rel_get_of_lt hij
  have hget_take : (l.take k)[i] = l[i] := List.getElem_take
  have hget_drop : (l.drop k)[j] = l[k + j] := List.getElem_drop
  rw [← hi_eq, hget_take]
  change fineNormalizedDiagDom A F l[i].1 ≤ fineNormalizedDiagDom A F v'.1
  rw [← hj_eq, hget_drop]
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Converting least-dominant F-points via `ddcFractionPass` improves all remaining margins. -/
theorem fineRowDomMargin_le_ddcFractionPass (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) (i : V) :
    fineRowDomMargin A F i ≤ fineRowDomMargin A (ddcFractionPass A F k) i :=
  fineRowDomMargin_mono A (ddcFractionPass_subset A F k) i

/-- Fixed-percentage DDC pass dropping `⌊q * F.card⌋₊` least diagonally dominant F-points. -/
noncomputable def ddcPercentagePass (A : Matrix V V ℝ) (F : Finset V) (q : ℝ) : Finset V :=
  ddcFractionPass A F (Nat.floor (q * F.card))

/-- Definitional formula for `ddcPercentagePass`. -/
theorem ddcPercentagePass_def (A : Matrix V V ℝ) (F : Finset V) (q : ℝ) :
    ddcPercentagePass A F q = ddcFractionPass A F (Nat.floor (q * F.card)) := rfl

/-- `ddcPercentagePass` converts only F-points to C-points. -/
theorem ddcPercentagePass_subset (A : Matrix V V ℝ) (F : Finset V) (q : ℝ) :
    ddcPercentagePass A F q ⊆ F := ddcFractionPass_subset A F _

/-- One conditional DDC cleanup step: stops once `A_ff` is strictly row diagonally dominant, and
otherwise drops the `k` least diagonally dominant F-points. -/
noncomputable def ddcCleanupStep (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) : Finset V :=
  by classical
    exact if (fineSubmatrix A F).IsStrictlyRowDiagDominant then F else ddcFractionPass A F k

private lemma ddcCleanupStep_eq_self {A : Matrix V V ℝ} {k : ℕ} {F : Finset V}
    (h : (fineSubmatrix A F).IsStrictlyRowDiagDominant) :
    ddcCleanupStep A k F = F := by
  classical
  dsimp only [ddcCleanupStep]
  split_ifs
  rfl

private lemma ddcCleanupStep_eq_ddcFractionPass {A : Matrix V V ℝ} {k : ℕ} {F : Finset V}
    (h : ¬ (fineSubmatrix A F).IsStrictlyRowDiagDominant) :
    ddcCleanupStep A k F = ddcFractionPass A F k := by
  classical
  dsimp only [ddcCleanupStep]
  split_ifs
  rfl

/-- `ddcCleanupStep` produces a subset of `F`. -/
theorem ddcCleanupStep_subset (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) :
    ddcCleanupStep A k F ⊆ F := by
  classical
  dsimp only [ddcCleanupStep]
  split_ifs
  · exact Finset.Subset.rfl
  · exact ddcFractionPass_subset A F k

/-- Iterated conditional DDC passes `(ddcCleanupStep A k)^[m] F` stay inside `F`. -/
theorem ddcCleanupStep_iterate_subset (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) (m : ℕ) :
    (ddcCleanupStep A k)^[m] F ⊆ F := by
  induction m with
  | zero => exact Finset.Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ddcCleanupStep_subset A k _).trans ih

/-- Iterated conditional DDC passes are antitone in the step count `m`. -/
theorem ddcCleanupStep_iterate_antitone (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) :
    Antitone fun m ↦ (ddcCleanupStep A k)^[m] F :=
  antitone_nat_of_succ_le fun _ ↦ by
    rw [Function.iterate_succ_apply']
    exact ddcCleanupStep_subset A k _

/-- With `1 ≤ k`, iterating `ddcCleanupStep A k` at least `F.card` times produces a strictly
row diagonally dominant fine submatrix. -/
theorem ddcCleanupStep_iterate_isStrictlyRowDiagDominant (A : Matrix V V ℝ) {k : ℕ} (hk : 1 ≤ k)
    (F : Finset V) {m : ℕ} (hm : F.card ≤ m) :
    (fineSubmatrix A ((ddcCleanupStep A k)^[m] F)).IsStrictlyRowDiagDominant := by
  have hbound : ∀ t : ℕ,
      (fineSubmatrix A ((ddcCleanupStep A k)^[t] F)).IsStrictlyRowDiagDominant ∨
        ((ddcCleanupStep A k)^[t] F).card ≤ F.card - t := by
    intro t
    induction t with
    | zero => exact Or.inr (by simp)
    | succ t ih =>
      rcases ih with hdom | hcard
      · refine Or.inl ?_
        rw [Function.iterate_succ_apply']
        exact (ddcCleanupStep_eq_self hdom).symm ▸ hdom
      · by_cases hdom : (fineSubmatrix A ((ddcCleanupStep A k)^[t] F)).IsStrictlyRowDiagDominant
        · refine Or.inl ?_
          rw [Function.iterate_succ_apply']
          exact (ddcCleanupStep_eq_self hdom).symm ▸ hdom
        · refine Or.inr ?_
          rw [Function.iterate_succ_apply', ddcCleanupStep_eq_ddcFractionPass hdom,
            card_ddcFractionPass]
          have hne : ((ddcCleanupStep A k)^[t] F).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro he
            apply hdom
            intro i
            exact False.elim (by simpa [he] using i.2)
          have hpos := hne.card_pos
          omega
  rcases hbound m with hdom | hcard
  · exact hdom
  · have hzero : ((ddcCleanupStep A k)^[m] F) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard.trans (Nat.sub_eq_zero_of_le hm).le))
    intro i
    exact False.elim (by simpa [hzero] using i.2)

/-- With `1 ≤ k`, iterating `ddcCleanupStep A k` at least `F.card` times yields an invertible
(`IsUnit`) fine submatrix. -/
theorem ddcCleanupStep_iterate_isUnit (A : Matrix V V ℝ) {k : ℕ} (hk : 1 ≤ k) (F : Finset V)
    {m : ℕ} (hm : F.card ≤ m) :
    IsUnit (fineSubmatrix A ((ddcCleanupStep A k)^[m] F)) :=
  (ddcCleanupStep_iterate_isStrictlyRowDiagDominant A hk F hm).isUnit

end DDC

/-! ### 4. Non-vacuity and separation witnesses on `Fin 4` -/

section Witnesses

/-- Explicit `4 × 4` asymmetric matrix separating PMISR independence from DDC diagonal dominance:
`F = {0, 1, 2}` is a maximal independent set in `symStrongGraph` at threshold `1 / 2`, fails
row diagonal dominance at row `0`, and becomes strictly row diagonally dominant and invertible
after one DDC pass drops `0` to `C`. -/
def witnessMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -1, -1, -4], ![-1, 3, -1, -4], ![-1, 0, 3, -4], ![0, 0, 0, 5]]

/-- Explicit F-point set `{0, 1, 2} ⊆ Fin 4` for the PMISR/DDC separation witness. -/
def witnessF : Finset (Fin 4) := {0, 1, 2}

private lemma witnessMatrix_rowMax (i : Fin 4) :
    rowMaxOffDiag witnessMatrix i = if i = 3 then 0 else 4 := by
  have hle : ∀ k : Fin 4, k ≠ 3 → rowMaxOffDiag witnessMatrix k = 4 := by
    intro k hk
    refine le_antisymm ((rowMaxOffDiag_le_iff witnessMatrix k (by norm_num)).mpr fun j hij ↦ ?_) ?_
    · fin_cases k <;> fin_cases j <;> simp_all [witnessMatrix]
    · have h3 := norm_le_rowMaxOffDiag witnessMatrix hk
      fin_cases k <;> simp_all [witnessMatrix]
  fin_cases i
  · exact hle 0 (by decide)
  · exact hle 1 (by decide)
  · exact hle 2 (by decide)
  · exact (rowMaxOffDiag_eq_zero_iff witnessMatrix 3).mpr fun j hj ↦ by
      fin_cases j <;> simp_all [witnessMatrix]

private lemma witness_strongAdj_iff (i j : Fin 4) :
    strongAdj witnessMatrix (1 / 2) i j ↔ (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3 := by
  rw [strongAdj_iff, witnessMatrix_rowMax i]
  fin_cases i <;> fin_cases j <;> simp [witnessMatrix] <;> norm_num

/-- **PMISR vs. DDC separation witness on `Fin 4`**:
- `witnessMatrix` is asymmetric;
- `witnessF = {0, 1, 2}` is a maximal PMISR independent set at threshold `1 / 2` (and is reached
  in one step of `lubyIterate` with priorities `![3, 2, 1, 0]`);
- `fineSubmatrix witnessMatrix witnessF` is not row diagonally dominant (failing at row `0`);
- both `ddcCleanupPass witnessMatrix witnessF 1` and `ddcFractionPass witnessMatrix witnessF 1`
  equal `{1, 2}`, whose fine submatrix is strictly row diagonally dominant and `IsUnit`. -/
theorem witness_pmisr_not_diagDom_ddc_isUnit :
    let : DecidableRel (symStrongGraph witnessMatrix (1 / 2)).Adj := Classical.decRel _
    witnessMatrix 1 2 ≠ witnessMatrix 2 1 ∧
      IsPMISRIndependent witnessMatrix (1 / 2) witnessF ∧
      Maximal (symStrongGraph witnessMatrix (1 / 2)).IsIndepSet (witnessF : Set (Fin 4)) ∧
      (lubyIterate (symStrongGraph witnessMatrix (1 / 2)) (![(3 : ℕ), 2, 1, 0]) 1).1 =
        witnessF ∧
      ¬ (fineSubmatrix witnessMatrix witnessF).IsRowDiagDominant ∧
      ¬ (fineSubmatrix witnessMatrix witnessF).IsStrictlyRowDiagDominant ∧
      ddcCleanupPass witnessMatrix witnessF 1 = {1, 2} ∧
      ddcFractionPass witnessMatrix witnessF 1 = {1, 2} ∧
      Matrix.IsStrictlyRowDiagDominant
        (fineSubmatrix witnessMatrix (ddcCleanupPass witnessMatrix witnessF 1)) ∧
      IsUnit (fineSubmatrix witnessMatrix (ddcCleanupPass witnessMatrix witnessF 1)) := by
  let : DecidableRel (symStrongGraph witnessMatrix (1 / 2)).Adj := Classical.decRel _
  have hasym : witnessMatrix 1 2 ≠ witnessMatrix 2 1 := by simp [witnessMatrix]
  have hpmisr : IsPMISRIndependent witnessMatrix (1 / 2) witnessF := by
    rw [isPMISRIndependent_iff]
    intro i hi j hj hij hs
    rw [witness_strongAdj_iff] at hs
    rcases hs with ⟨_, rfl⟩
    simp [witnessF] at hj
  have hmax :
      Maximal (symStrongGraph witnessMatrix (1 / 2)).IsIndepSet (witnessF : Set (Fin 4)) := by
    refine ⟨hpmisr, fun T hT hFT x hx ↦ ?_⟩
    by_contra hxF
    have hx3 : x = 3 := by
      fin_cases x <;> simp_all [witnessF]
    subst hx3
    have h0T : (0 : Fin 4) ∈ T := hFT (by simp [witnessF])
    have hadj : (symStrongGraph witnessMatrix (1 / 2)).Adj 0 3 := by
      rw [symStrongGraph_adj]
      exact ⟨by decide, Or.inl ((witness_strongAdj_iff 0 3).mpr ⟨Or.inl rfl, rfl⟩)⟩
    exact hT h0T hx (by decide) hadj
  have hluby :
      (lubyIterate (symStrongGraph witnessMatrix (1 / 2)) (![(3 : ℕ), 2, 1, 0]) 1).1 =
        witnessF := by
    ext i
    simp only [lubyIterate, lubyStep, Finset.empty_union, mem_lubyWinners_iff, Finset.mem_univ,
      true_and, symStrongGraph_adj, witness_strongAdj_iff]
    fin_cases i
    · refine iff_of_true (fun u _ hadj ↦ ?_) (by decide)
      fin_cases u <;> simp_all
    · refine iff_of_true (fun u _ hadj ↦ ?_) (by decide)
      fin_cases u <;> simp_all
    · refine iff_of_true (fun u _ hadj ↦ ?_) (by decide)
      fin_cases u <;> simp_all
    · simp only [witnessF, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ False.elim ?_, fun h ↦ by cases h <;> simp_all⟩
      have h0 := h 0 trivial
      simp at h0
  have hoff : ∀ i : Fin 4,
      fineOffDiagSum witnessMatrix witnessF i =
        if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else 0 := by
    intro i
    fin_cases i <;> dsimp
    · rw [fineOffDiagSum_def, show witnessF.erase 0 = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp [witnessMatrix]; norm_num
    · rw [fineOffDiagSum_def, show witnessF.erase 1 = {0, 2} by decide, Finset.sum_pair (by decide)]
      simp [witnessMatrix]; norm_num
    · rw [fineOffDiagSum_def, show witnessF.erase 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [witnessMatrix]
    · rw [fineOffDiagSum_def, show witnessF.erase 3 = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp [witnessMatrix]
  have hnot_weak : ¬ (fineSubmatrix witnessMatrix witnessF).IsRowDiagDominant := by
    rw [isRowDiagDominant_fineSubmatrix_iff]
    intro hdom
    have h0 := hdom 0 (by simp [witnessF])
    rw [hoff 0] at h0
    simp [witnessMatrix] at h0
  have hnot_strict : ¬ (fineSubmatrix witnessMatrix witnessF).IsStrictlyRowDiagDominant :=
    fun h ↦ hnot_weak h.isRowDiagDominant
  have hddc : ddcCleanupPass witnessMatrix witnessF 1 = {1, 2} := by
    ext i
    rw [mem_ddcCleanupPass, hoff i]
    fin_cases i
    · simp [witnessF, witnessMatrix]
    · simp [witnessF, witnessMatrix]; norm_num
    · simp [witnessF, witnessMatrix]
    · simp [witnessF, witnessMatrix]
  have hfrac : ddcFractionPass witnessMatrix witnessF 1 = {1, 2} := by
    have hdrop1 : (ddcDropLowest witnessMatrix witnessF 1).card = 1 := by
      rw [card_ddcDropLowest]; decide
    have h0_drop : (0 : Fin 4) ∈ ddcDropLowest witnessMatrix witnessF 1 := by
      by_contra h0
      have h0_frac : (0 : Fin 4) ∈ ddcFractionPass witnessMatrix witnessF 1 :=
        Finset.mem_sdiff.mpr ⟨by simp [witnessF], h0⟩
      obtain ⟨u, hu⟩ :=
        Finset.card_pos.mp (by omega : 0 < (ddcDropLowest witnessMatrix witnessF 1).card)
      have hle :=
        fineNormalizedDiagDom_le_of_mem_ddcDropLowest witnessMatrix witnessF 1 hu h0_frac
      rw [fineNormalizedDiagDom_def, fineNormalizedDiagDom_def, hoff u, hoff 0] at hle
      have huF : u ∈ witnessF := ddcDropLowest_subset witnessMatrix witnessF 1 hu
      have hu_ne : u ≠ 0 := fun h ↦ h0 (h ▸ hu)
      fin_cases u <;> simp_all [witnessF, witnessMatrix] <;> norm_num at hle
    have hdrop_eq : ddcDropLowest witnessMatrix witnessF 1 = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h0_drop, fun x hx ↦ by
        by_contra hne
        have hcard : ({0, x} : Finset (Fin 4)).card ≤ 1 := by
          rw [← hdrop1]
          exact Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨h0_drop, Finset.singleton_subset_iff.mpr hx⟩)
        rw [Finset.card_pair (Ne.symm hne)] at hcard
        omega⟩
    rw [ddcFractionPass_def, hdrop_eq]
    decide
  have hstrict_after :
      Matrix.IsStrictlyRowDiagDominant
        (fineSubmatrix witnessMatrix (ddcCleanupPass witnessMatrix witnessF 1)) :=
    isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass witnessMatrix witnessF le_rfl
  exact ⟨hasym, hpmisr, hmax, hluby, hnot_weak, hnot_strict, hddc, hfrac,
    hstrict_after, hstrict_after.isUnit⟩

/-- **Threshold-0 upwind tridiagonal witness on `Fin 4`**: at strong threshold `0`, the red-black
set `{0, 2}` is PMISR-independent, giving a diagonal and invertible `2 × 2` block `A_ff`. -/
theorem witness_threshold_zero_isDiag :
    let T : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![2, 0, 0, 0], ![-1, 2, 0, 0], ![0, -1, 2, 0], ![0, 0, -1, 2]]
    let F : Finset (Fin 4) := {0, 2}
    IsPMISRIndependent T 0 F ∧
      (fineSubmatrix T F).IsDiag ∧
      IsUnit (fineSubmatrix T F) := by
  intro T F
  have hpmisr : IsPMISRIndependent T 0 F := by
    rw [isPMISRIndependent_iff]
    intro i hi j hj hij hs
    rw [strongAdj_zero_iff, Matrix.offDiagAdj_iff] at hs
    fin_cases i <;> fin_cases j <;> simp_all [F, T]
  exact ⟨hpmisr, isDiag_fineSubmatrix_of_isPMISRIndependent_zero hpmisr,
    isUnit_fineSubmatrix_of_isPMISRIndependent_zero hpmisr fun i hi ↦ by
      fin_cases i <;> simp_all [F, T]⟩

end Witnesses

end Papers.arxiv_2508_17517
