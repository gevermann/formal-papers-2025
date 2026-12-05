module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, "Finding the Smallest
   Possible Exact Aggregation of a Markov Chain", arXiv:2507.11157v1,
   https://arxiv.org/abs/2507.11157v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi

/-!
# Gram–Schmidt Procedures, Floating-Point Error Propagation, Row Arnoldi, and Complexity

Formalization of Sections 2.3, 4.1.2 (lines 1071–1153), and 4.1.4 (Table 4.1)
of Patrick Sonnentag, *"Finding the Smallest Possible Exact Aggregation of a Markov Chain"*
(`arXiv:2507.11157v1`), bridged directly to `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov`:

- **Classical and Modified Gram–Schmidt (`alg:classical-gs`, `alg:modified-gs`, §2.3)**:
  loop definitions (`cgsInnerLoop`, `cgsAlgSeq`, `mgsState`, `mgsAlgSeq`), closed-form CGS
  identity (`prop:closed-form-cgs`), partial MGS identity `eq:partial-gs`, exact equivalence
  `cgsAlgSeq = mgsAlgSeq` (`prop:cgs-equiv-mgs`), and orthonormal-basis span properties
  (`prop:CGS-orthonorm-basis`, `cor:MGS-orthonorm-basis`).
- **Floating-point orthogonality loss and reorthogonalization (§4.1.2)**: exact CGS
  non-orthogonality formula `eq:cgserr`, MGS error isolation for `i > 0` versus propagation at
  index `0`, and CGS2/MGS2 exact-arithmetic preservation.
- **Row Krylov subspaces and row Arnoldi iteration (`def:krylov-subspace`, `alg:arnoldi-iteration`,
  §2.3)**: `rowKrylovSubspace`, `rowArnoldiVec`, `rowArnoldiQ`, `rowArnoldiH`, `rowArnoldiSubdiag`,
  `arnoldiSize`, orthonormal Krylov span (`prop:arnoldi-output-orthonorm-krylov`,
  `cor:arnoldi-iter-line11-span`), invariant stabilization (`prop:arnoldi-iter-l9-invariant`),
  guaranteed early termination for `m ≥ |S|` (`prop:arnoldi-k-n1-terminate-9`), and the row
  Arnoldi relation `H_j Q_j + E = Q_j M` (`lem:arnoldi-relation`,
  `cor:arnoldi-iteration-zero-case`).
- **Table 4.1 complexity arithmetic (§4.1.4)**: exact floating-point operation
  and allocation sums and `O(n^2 j + j^2 n)` / sparse `O(j^2 n)` / QR-assisted
  `O(n^2 j + j^2 n + j^4)` bounds.

## Main declarations

- `cgsInnerLoop`, `cgsAlgSeq`, `prop_closed_form_cgs`, `prop_cgs_orthonorm_basis`, `mgsState`,
  `mgsAlgSeq`, `mgsState_eq_sub_sum`, `prop_cgs_equiv_mgs`, `cor_mgs_orthonorm_basis`.
- `cgs_inner_error_eq`, `cgs_error_propagates_step_two`, `mgsFloatRes`, `mgs_error_isolated`,
  `mgs_error_isolated_witness`, `mgs_error_zero_index_step`, `cgs2Res`, `mgs2Res`,
  `cgs2Res_eq_cgs_of_orthonormal`, `mgs2Res_eq_mgs_of_orthonormal`.
- `rowKrylovSubspace`, `rowArnoldiVec`, `rowArnoldiVecL2`, `rowArnoldiQ`, `rowArnoldiH`,
  `rowArnoldiSubdiag`, `rowArnoldiErr`, `arnoldiSize`, `prop_arnoldi_output_orthonorm_krylov`,
  `cor_arnoldi_iter_line11_span`, `prop_arnoldi_iter_l9_invariant`, `prop_arnoldi_k_n1_terminate_9`,
  `lem_arnoldi_relation`, `cor_arnoldi_iteration_zero_case`, `cor_arnoldi_iteration_ge_card`.
- `arnoldiFlops`, `arnoldiAllocs`, `arnoldiSparseFlops`, `arnoldiQRFlops`, `arnoldiQRSparseFlops`,
  `arnoldiFlops_le`, `arnoldiAllocs_le`, `arnoldiSparseFlops_le`, `arnoldiQRFlops_le`,
  `arnoldiQRSparseFlops_le`.

## Source correspondence

- `main.tex` (`arXiv:2507.11157v1`), §§2.3, 4.1.2, and 4.1.4:
  `alg:classical-gs`, `prop:closed-form-cgs`, `prop:CGS-orthonorm-basis`, `alg:modified-gs`,
  `prop:cgs-equiv-mgs`, `cor:MGS-orthonorm-basis`, `def:krylov-subspace`, `alg:arnoldi-iteration`,
  `prop:arnoldi-output-orthonorm-krylov`, `cor:arnoldi-iter-line11-span`,
  `prop:arnoldi-iter-l9-invariant`, `prop:arnoldi-k-n1-terminate-9`, `lem:arnoldi-relation`,
  `cor:arnoldi-iteration-zero-case`, `subsec:floating-point-errors` (`eq:cgserr`), and
  `subsec:runtime-and-memory-complexity` (`tab:complexity-arnoldi`).
-/

@[expose] public section

namespace Papers.arxiv_2507_11157

open Matrix
open scoped BigOperators

/-! ### 1. Classical and Modified Gram–Schmidt Procedures (§2.3) -/

section GramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner subtraction loop of Classical Gram–Schmidt (`alg:classical-gs`, lines 3–6). -/
noncomputable def cgsInnerLoop (q : ℕ → E) (v_k : E) : ℕ → E
  | 0 => v_k
  | j + 1 => cgsInnerLoop q v_k j - inner ℝ (q j) v_k • q j

@[simp]
theorem cgsInnerLoop_zero (q : ℕ → E) (v_k : E) : cgsInnerLoop q v_k 0 = v_k := rfl

@[simp]
theorem cgsInnerLoop_succ (q : ℕ → E) (v_k : E) (j : ℕ) :
    cgsInnerLoop q v_k (j + 1) = cgsInnerLoop q v_k j - inner ℝ (q j) v_k • q j := rfl

theorem cgsInnerLoop_eq_sub_sum (q : ℕ → E) (v_k : E) (m : ℕ) :
    cgsInnerLoop q v_k m = v_k - ∑ j ∈ Finset.range m, inner ℝ (q j) v_k • q j := by
  induction m with
  | zero => simp
  | succ m ih => rw [cgsInnerLoop_succ, ih, Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- Classical Gram–Schmidt (`alg:classical-gs`) normalized output sequence `q_0, q_1, ...`. -/
noncomputable def cgsAlgSeq (v : ℕ → E) : ℕ → E
  | k =>
    let res := v k - ∑ j : Fin k, inner ℝ (cgsAlgSeq v j) (v k) • cgsAlgSeq v j
    ‖res‖⁻¹ • res

/-- `prop:closed-form-cgs`: closed-form and loop expression of Classical Gram–Schmidt. -/
theorem prop_closed_form_cgs (v : ℕ → E) (k : ℕ) :
    cgsAlgSeq v k =
      let res := v k - ∑ j ∈ Finset.range k, inner ℝ (cgsAlgSeq v j) (v k) • cgsAlgSeq v j
      ‖res‖⁻¹ • res := by
  conv_lhs => rw [cgsAlgSeq]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ inner ℝ (cgsAlgSeq v j) (v k) • cgsAlgSeq v j) k]

/-- Loop expression for Classical Gram–Schmidt (`alg:classical-gs`) via `cgsInnerLoop`. -/
theorem cgsAlgSeq_eq_innerLoop (v : ℕ → E) (k : ℕ) :
    cgsAlgSeq v k =
      let res := cgsInnerLoop (cgsAlgSeq v) (v k) k
      ‖res‖⁻¹ • res := by
  rw [prop_closed_form_cgs, cgsInnerLoop_eq_sub_sum]

/-- `prop:CGS-orthonorm-basis`: for linearly independent inputs `v₀, ..., v_{n-1}`, Classical
Gram–Schmidt produces orthonormal vectors `q₀, ..., q_{m-1}` spanning the same prefix subspace
for every `m ≤ n`. -/
theorem prop_cgs_orthonorm_basis {n : ℕ} {v : ℕ → E}
    (hli : LinearIndependent ℝ (fun r : Fin n ↦ v r)) :
    ∀ m ≤ n, Orthonormal ℝ (fun r : Fin m ↦ cgsAlgSeq v r) ∧
      Submodule.span ℝ (Set.range (fun r : Fin m ↦ cgsAlgSeq v r)) =
        Submodule.span ℝ (Set.range (fun r : Fin m ↦ v r)) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩, ?_⟩
    simp [Set.range_eq_empty]
  | succ m ih =>
    obtain ⟨horth_m, hspan_m⟩ := ih (Nat.le_of_succ_le hm)
    set w : E := v m - ∑ j ∈ Finset.range m, inner ℝ (cgsAlgSeq v j) (v m) • cgsAlgSeq v j
    have hsum_mem : (∑ j ∈ Finset.range m, inner ℝ (cgsAlgSeq v j) (v m) • cgsAlgSeq v j) ∈
        Submodule.span ℝ (Set.range (fun r : Fin m ↦ cgsAlgSeq v r)) := by
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩
    have hnot_mem : v m ∉ Submodule.span ℝ (Set.range (fun r : Fin m ↦ v r)) := by
      have hli_sub : LinearIndependent ℝ (fun r : Fin (m + 1) ↦ v r) :=
        hli.comp (Fin.castLE hm) (Fin.castLE_injective hm)
      have hnot := hli_sub.notMem_span_image (s := Set.Iio (Fin.last m)) (x := Fin.last m)
        (by simp)
      have hset : Set.range (fun r : Fin m ↦ v r) =
          (fun r : Fin (m + 1) ↦ v r) '' Set.Iio (Fin.last m) := by
        ext x
        simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
        constructor
        · rintro ⟨r, rfl⟩
          exact ⟨r.castSucc, Fin.castSucc_lt_last r, rfl⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨⟨s.1, hs⟩, rfl⟩
      rw [hset]
      simpa using hnot
    have hw_ne : w ≠ 0 := by
      intro h0
      have hv_eq : v m = ∑ j ∈ Finset.range m, inner ℝ (cgsAlgSeq v j) (v m) • cgsAlgSeq v j :=
        sub_eq_zero.mp h0
      have hmem : v m ∈ Submodule.span ℝ (Set.range (fun r : Fin m ↦ v r)) := by
        rw [← hspan_m, hv_eq]
        exact hsum_mem
      exact hnot_mem hmem
    have hqm : cgsAlgSeq v m = ‖w‖⁻¹ • w := prop_closed_form_cgs v m
    have horth_w : ∀ l < m, inner ℝ (cgsAlgSeq v l) w = 0 := by
      intro l hl
      dsimp only [w]
      rw [inner_sub_right, inner_sum]
      have hkron : ∑ j ∈ Finset.range m,
          inner ℝ (cgsAlgSeq v l) (inner ℝ (cgsAlgSeq v j) (v m) • cgsAlgSeq v j) =
          inner ℝ (cgsAlgSeq v l) (v m) := by
        rw [Finset.sum_eq_single l]
        · rw [inner_smul_right]
          have h1 : inner ℝ (cgsAlgSeq v l) (cgsAlgSeq v l) = 1 := by
            have := (orthonormal_iff_ite.mp horth_m) ⟨l, hl⟩ ⟨l, hl⟩
            simpa using this
          rw [h1, mul_one]
        · intro j hj hjl
          rw [inner_smul_right]
          have h0 : inner ℝ (cgsAlgSeq v l) (cgsAlgSeq v j) = 0 := by
            have hne : (⟨l, hl⟩ : Fin m) ≠ ⟨j, Finset.mem_range.mp hj⟩ := by
              intro heq; exact hjl (congrArg Fin.val heq).symm
            rw [(orthonormal_iff_ite.mp horth_m) ⟨l, hl⟩ ⟨j, Finset.mem_range.mp hj⟩,
              ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          rw [h0, mul_zero]
        · intro hl_nmem; exact absurd (Finset.mem_range.mpr hl) hl_nmem
      rw [hkron, sub_self]
    have horth_succ : Orthonormal ℝ (fun r : Fin (m + 1) ↦ cgsAlgSeq v r) := by
      refine ⟨fun r ↦ ?_, fun {a b} hab ↦ ?_⟩
      · cases r using Fin.lastCases with
        | cast r' => exact horth_m.1 r'
        | last =>
          dsimp only
          rw [Fin.val_last, hqm]
          exact norm_smul_inv_norm hw_ne
      · cases a using Fin.lastCases with
        | cast a' =>
          cases b using Fin.lastCases with
          | cast b' => exact horth_m.2 (fun h ↦ hab (congrArg Fin.castSucc h))
          | last =>
            dsimp only
            rw [Fin.val_castSucc, Fin.val_last, hqm, inner_smul_right, horth_w a' a'.2, mul_zero]
        | last =>
          cases b using Fin.lastCases with
          | cast b' =>
            dsimp only
            rw [Fin.val_last, Fin.val_castSucc, hqm, inner_smul_left, real_inner_comm]
            rw [horth_w b' b'.2, mul_zero]
          | last => exact absurd rfl hab
    refine ⟨horth_succ, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      cases r using Fin.lastCases with
      | cast r' =>
        have hmem : cgsAlgSeq v r' ∈ Submodule.span ℝ (Set.range (fun s : Fin m ↦ cgsAlgSeq v s)) :=
          Submodule.subset_span ⟨r', rfl⟩
        rw [hspan_m] at hmem
        refine Submodule.span_mono ?_ hmem
        rw [Set.range_subset_iff]
        intro s
        exact ⟨s.castSucc, rfl⟩
      | last =>
        dsimp only
        rw [Fin.val_last, hqm]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨Fin.last m, rfl⟩) ?_)
        rw [hspan_m] at hsum_mem
        refine Submodule.span_mono ?_ hsum_mem
        rw [Set.range_subset_iff]
        intro s
        exact ⟨s.castSucc, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      cases r using Fin.lastCases with
      | cast r' =>
        have hmem : v r' ∈ Submodule.span ℝ (Set.range (fun s : Fin m ↦ v s)) :=
          Submodule.subset_span ⟨r', rfl⟩
        rw [← hspan_m] at hmem
        refine Submodule.span_mono ?_ hmem
        rw [Set.range_subset_iff]
        intro s
        exact ⟨s.castSucc, rfl⟩
      | last =>
        have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
        have hv_eq : v m = ‖w‖ • cgsAlgSeq v m +
            ∑ j ∈ Finset.range m, inner ℝ (cgsAlgSeq v j) (v m) • cgsAlgSeq v j := by
          rw [hqm, smul_inv_smul₀ hw_norm_ne]
          dsimp only [w]
          abel
        dsimp only
        rw [Fin.val_last, hv_eq]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, rfl⟩)) ?_
        refine Submodule.span_mono ?_ hsum_mem
        rw [Set.range_subset_iff]
        intro s
        exact ⟨s.castSucc, rfl⟩

/-- Intermediate Modified Gram–Schmidt vectors `v_j^{(k)}` after `k` orthogonalization passes
(`alg:modified-gs`). -/
noncomputable def mgsState (v : ℕ → E) : ℕ → ℕ → E
  | 0, j => v j
  | k + 1, j =>
    let qk := ‖mgsState v k k‖⁻¹ • mgsState v k k
    mgsState v k j - inner ℝ qk (mgsState v k j) • qk

/-- Normalized vector `q_k = v_k^{(k)} / ‖v_k^{(k)}‖` produced by Modified Gram–Schmidt
(`alg:modified-gs`). -/
noncomputable def mgsAlgSeq (v : ℕ → E) (k : ℕ) : E :=
  ‖mgsState v k k‖⁻¹ • mgsState v k k

@[simp]
theorem mgsState_zero (v : ℕ → E) (j : ℕ) : mgsState v 0 j = v j := rfl

@[simp]
theorem mgsState_succ (v : ℕ → E) (k j : ℕ) :
    mgsState v (k + 1) j =
      mgsState v k j - inner ℝ (mgsAlgSeq v k) (mgsState v k j) • mgsAlgSeq v k := rfl

theorem mgsAlgSeq_def (v : ℕ → E) (k : ℕ) :
    mgsAlgSeq v k = ‖mgsState v k k‖⁻¹ • mgsState v k k := rfl

/-- Exact bridge between `mgsState` and `PaperLib`'s `InnerProductSpace.mgsFinalRes`. -/
theorem mgsState_eq_mgsFinalRes (v : ℕ → E) (k j : ℕ) :
    mgsState v k j = InnerProductSpace.mgsFinalRes ℝ (fun s : Fin k ↦ mgsAlgSeq v s) (v j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mgsState_succ, ih, InnerProductSpace.mgsFinalRes_succ, InnerProductSpace.mgsCoeff_last]
    rfl

/-- Eq. `(eq:partial-gs)` from `prop:cgs-equiv-mgs`: when the first `k` MGS vectors are pairwise
orthogonal, `v_j^{(k)} = v_j - ∑_{l < k} ⟨q_l, v_j⟩ q_l`. -/
theorem mgsState_eq_sub_sum {v : ℕ → E} {k : ℕ}
    (horth : Pairwise fun a b : Fin k ↦ inner ℝ (mgsAlgSeq v a) (mgsAlgSeq v b) = 0) (j : ℕ) :
    mgsState v k j = v j - ∑ l ∈ Finset.range k, inner ℝ (mgsAlgSeq v l) (v j) • mgsAlgSeq v l := by
  rw [mgsState_eq_mgsFinalRes, InnerProductSpace.mgsFinalRes_eq_sub_sum]
  congr 1
  simp_rw [InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth (v j)]
  exact Fin.sum_univ_eq_sum_range (fun l ↦ inner ℝ (mgsAlgSeq v l) (v j) • mgsAlgSeq v l) k

/-- `prop:cgs-equiv-mgs`: Classical Gram–Schmidt (`alg:classical-gs`) and Modified Gram–Schmidt
(`alg:modified-gs`) return identical normalized vectors for linearly independent inputs. -/
theorem prop_cgs_equiv_mgs {n : ℕ} {v : ℕ → E}
    (hli : LinearIndependent ℝ (fun r : Fin n ↦ v r)) :
    ∀ k < n, mgsAlgSeq v k = cgsAlgSeq v k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have horth_cgs : Orthonormal ℝ (fun r : Fin k ↦ cgsAlgSeq v r) :=
      (prop_cgs_orthonorm_basis hli k hk.le).1
    have horth_mgs : Pairwise fun a b : Fin k ↦
        inner ℝ (mgsAlgSeq v a) (mgsAlgSeq v b) = 0 := fun {a b} hab ↦ by
      dsimp only
      rw [ih a.1 a.2 (a.2.trans hk), ih b.1 b.2 (b.2.trans hk)]
      exact horth_cgs.2 hab
    rw [mgsAlgSeq_def, mgsState_eq_sub_sum horth_mgs k, prop_closed_form_cgs]
    have hsum_eq :
        ∑ l ∈ Finset.range k, inner ℝ (mgsAlgSeq v l) (v k) • mgsAlgSeq v l =
          ∑ l ∈ Finset.range k, inner ℝ (cgsAlgSeq v l) (v k) • cgsAlgSeq v l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.mp hl
      rw [ih l hl' (hl'.trans hk)]
    rw [hsum_eq]

/-- `cor:MGS-orthonorm-basis`: Modified Gram–Schmidt returns an orthonormal basis for each
prefix span `span {v₀, ..., v_{m-1}}`. -/
theorem cor_mgs_orthonorm_basis {n : ℕ} {v : ℕ → E}
    (hli : LinearIndependent ℝ (fun r : Fin n ↦ v r)) :
    ∀ m ≤ n, Orthonormal ℝ (fun r : Fin m ↦ mgsAlgSeq v r) ∧
      Submodule.span ℝ (Set.range (fun r : Fin m ↦ mgsAlgSeq v r)) =
        Submodule.span ℝ (Set.range (fun r : Fin m ↦ v r)) := by
  intro m hm
  have heq : (fun r : Fin m ↦ mgsAlgSeq v r) = fun r : Fin m ↦ cgsAlgSeq v r := by
    ext r
    exact prop_cgs_equiv_mgs hli r (r.2.trans_le hm)
  rw [heq]
  exact prop_cgs_orthonorm_basis hli m hm

end GramSchmidt

/-! ### 2. Floating-Point Orthogonality Propagation & Reorthogonalization (§4.1.2) -/

section FloatingPointAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation `(eq:cgserr)` from §4.1.2: under CGS updates (`‖q i‖ = 1`), any inner product
`⟨q_i, q_j⟩` (`i < j`) retains all prior orthogonality errors `⟨q_i, q_l⟩` (`l < j, l ≠ i`). -/
theorem cgs_inner_error_eq {v q : ℕ → E} {i j : ℕ} (hij : i < j)
    (hi_norm : ‖q i‖ = 1)
    (hqj : let res := v j - ∑ l ∈ Finset.range j, inner ℝ (q l) (v j) • q l
      q j = ‖res‖⁻¹ • res) :
    let res := v j - ∑ l ∈ Finset.range j, inner ℝ (q l) (v j) • q l
    inner ℝ (q i) (q j) =
      (-∑ l ∈ (Finset.range j).erase i, inner ℝ (q l) (v j) * inner ℝ (q i) (q l)) / ‖res‖ := by
  dsimp only at hqj ⊢
  set res := v j - ∑ l ∈ Finset.range j, inner ℝ (q l) (v j) • q l
  rw [hqj, inner_smul_right, inner_sub_right, inner_sum]
  have hi_mem : i ∈ Finset.range j := Finset.mem_range.mpr hij
  have hi_self : inner ℝ (q i) (q i) = 1 := by
    rw [real_inner_self_eq_norm_sq, hi_norm, one_pow]
  have hsplit : ∑ l ∈ Finset.range j, inner ℝ (q i) (inner ℝ (q l) (v j) • q l) =
      inner ℝ (q i) (v j) +
        ∑ l ∈ (Finset.range j).erase i, inner ℝ (q l) (v j) * inner ℝ (q i) (q l) := by
    rw [← Finset.add_sum_erase (Finset.range j) _ hi_mem, inner_smul_right, hi_self, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ inner_smul_right _ _ _
  rw [hsplit, show inner ℝ (q i) (v j) - (inner ℝ (q i) (v j) +
      ∑ l ∈ (Finset.range j).erase i, inner ℝ (q l) (v j) * inner ℝ (q i) (q l)) =
      -∑ l ∈ (Finset.range j).erase i, inner ℝ (q l) (v j) * inner ℝ (q i) (q l) by ring,
    inv_mul_eq_div]

/-- At step `j = 2` in CGS, an initial non-orthogonality `⟨q_0, q_1⟩ = ε ≠ 0` propagates
directly into `⟨q_0, q_2⟩` whenever `⟨q_1, v_2⟩ ≠ 0` and the residual is nonzero. -/
theorem cgs_error_propagates_step_two {v q : ℕ → E}
    (h0_norm : ‖q 0‖ = 1)
    (hq2 : let res := v 2 - ∑ l ∈ Finset.range 2, inner ℝ (q l) (v 2) • q l
      q 2 = ‖res‖⁻¹ • res)
    (hres_ne : (v 2 - ∑ l ∈ Finset.range 2, inner ℝ (q l) (v 2) • q l) ≠ 0)
    (h01 : inner ℝ (q 0) (q 1) ≠ 0) (h12 : inner ℝ (q 1) (v 2) ≠ 0) :
    inner ℝ (q 0) (q 2) ≠ 0 := by
  have herr := cgs_inner_error_eq (by decide : 0 < 2) h0_norm hq2
  have herase : (Finset.range 2).erase 0 = {1} := by decide
  rw [herase, Finset.sum_singleton] at herr
  rw [herr]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h12 h01)) (norm_ne_zero_iff.mpr hres_ne)

/-- Sequential MGS sweep against an arbitrary (possibly perturbed) sequence `q : ℕ → E`. -/
def mgsFloatRes (q : ℕ → E) (v_j : E) : ℕ → E
  | 0 => v_j
  | k + 1 => mgsFloatRes q v_j k - inner ℝ (q k) (mgsFloatRes q v_j k) • q k

@[simp]
theorem mgsFloatRes_zero (q : ℕ → E) (v_j : E) : mgsFloatRes q v_j 0 = v_j := rfl

@[simp]
theorem mgsFloatRes_succ (q : ℕ → E) (v_j : E) (k : ℕ) :
    mgsFloatRes q v_j (k + 1) =
      mgsFloatRes q v_j k - inner ℝ (q k) (mgsFloatRes q v_j k) • q k := rfl

/-- §4.1.2 MGS error isolation: even when `⟨q_0, q_1⟩ ≠ 0`, exact arithmetic in steps
`2 ≤ j < n` keeps `⟨q_i, q_j⟩ = 0` for all `0 < i < j < n`. -/
theorem mgs_error_isolated {n : ℕ} {v q : ℕ → E}
    (hnorm : ∀ k < n, ‖q k‖ = 1)
    (hstep : ∀ j, 2 ≤ j → j < n → ∃ c : ℝ, q j = c • mgsFloatRes q (v j) j) :
    ∀ j < n, ∀ i, 0 < i → i < j → inner ℝ (q i) (q j) = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hi_pos hij
    have horth_res : ∀ k, i < k → k ≤ j → inner ℝ (q i) (mgsFloatRes q (v j) k) = 0 := by
      intro k hik hkj
      induction k with
      | zero => omega
      | succ k ihk =>
        rw [mgsFloatRes_succ, inner_sub_right, inner_smul_right]
        by_cases hki : k = i
        · subst hki
          have hi1 : inner ℝ (q k) (q k) = 1 := by
            rw [real_inner_self_eq_norm_sq, hnorm k (hij.trans hj), one_pow]
          rw [hi1, mul_one, sub_self]
        · have hik' : i < k := by omega
          have hk_lt_j : k < j := by omega
          have hprev := ihk hik' hk_lt_j.le
          have hqik : inner ℝ (q i) (q k) = 0 := ih k hk_lt_j (hk_lt_j.trans hj) i hi_pos hik'
          rw [hprev, hqik, mul_zero, sub_zero]
    obtain ⟨c, hqc⟩ := hstep j (by omega) hj
    rw [hqc, inner_smul_right, horth_res j hij le_rfl, mul_zero]

/-- Concrete `EuclideanSpace ℝ (Fin 3)` witness showing `mgs_error_isolated` is jointly
inhabited when an initial orthogonality error `⟨q_0, q_1⟩ ≠ 0` is present (`⟨q_1, q_2⟩ = 0`
while `⟨q_0, q_2⟩ ≠ 0`). -/
theorem mgs_error_isolated_witness :
    let q : ℕ → EuclideanSpace ℝ (Fin 3)
      | 0 => WithLp.toLp 2 ![1, 0, 0]
      | 1 => WithLp.toLp 2 ![3 / 5, 4 / 5, 0]
      | _ => WithLp.toLp 2 ![-12 / 25, 9 / 25, 4 / 5]
    let v : ℕ → EuclideanSpace ℝ (Fin 3)
      | 2 => WithLp.toLp 2 ![1, 5 / 4, 1]
      | _ => 0
    (∀ k < 3, ‖q k‖ = 1) ∧
      (∀ j, 2 ≤ j → j < 3 → ∃ c : ℝ, q j = c • mgsFloatRes q (v j) j) ∧
      inner ℝ (q 0) (q 1) ≠ 0 ∧
      inner ℝ (q 1) (q 2) = 0 ∧
      inner ℝ (q 0) (q 2) ≠ 0 := by
  dsimp only
  let q : ℕ → EuclideanSpace ℝ (Fin 3)
    | 0 => WithLp.toLp 2 ![1, 0, 0]
    | 1 => WithLp.toLp 2 ![3 / 5, 4 / 5, 0]
    | _ => WithLp.toLp 2 ![-12 / 25, 9 / 25, 4 / 5]
  let v : ℕ → EuclideanSpace ℝ (Fin 3)
    | 2 => WithLp.toLp 2 ![1, 5 / 4, 1]
    | _ => 0
  have hnorm : ∀ k < 3, ‖q k‖ = 1 := by
    intro k hk
    have hsq : ‖q k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [q]
    nlinarith [norm_nonneg (q k)]
  have hstep : ∀ j, 2 ≤ j → j < 3 → ∃ c : ℝ, q j = c • mgsFloatRes q (v j) j := by
    intro j hj2 hj3
    obtain rfl : j = 2 := by omega
    refine ⟨4 / 5, ?_⟩
    have hin0 : inner ℝ (q 0) (v 2) = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      norm_num [q, v]
    have hmgs1 : mgsFloatRes q (v 2) 1 = WithLp.toLp 2 ![0, 5 / 4, 1] := by
      rw [mgsFloatRes_succ, mgsFloatRes_zero, hin0, one_smul]
      ext i
      fin_cases i <;> norm_num [q, v]
    have hin1 : inner ℝ (q 1) (mgsFloatRes q (v 2) 1) = 1 := by
      rw [hmgs1, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num [q]
    rw [mgsFloatRes_succ, hin1, one_smul, hmgs1]
    ext i
    fin_cases i <;> norm_num [q]
  have h01 : inner ℝ (q 0) (q 1) ≠ 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [q]
  have h12 : inner ℝ (q 1) (q 2) = 0 :=
    mgs_error_isolated hnorm hstep 2 (by omega) 1 (by omega) (by omega)
  have h02 : inner ℝ (q 0) (q 2) ≠ 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [q]
  exact ⟨hnorm, hstep, h01, h12, h02⟩

/-- §4.1.2 MGS error persistence at index `0`: `⟨q_0, q_{j+1}⟩` depends directly on `⟨q_0, q_k⟩`
for `1 ≤ k ≤ j`, matching the inductive formula on lines 1125–1133. -/
theorem mgs_error_zero_index_step (q : ℕ → E) (w : E) (k : ℕ) :
    inner ℝ (q 0) (mgsFloatRes q w (k + 1)) =
      inner ℝ (q 0) (mgsFloatRes q w k) -
        inner ℝ (q k) (mgsFloatRes q w k) * inner ℝ (q 0) (q k) := by
  rw [mgsFloatRes_succ, inner_sub_right, inner_smul_right]

/-- Two-pass CGS2 residual (`§4.1.2`, line 1144). -/
noncomputable def cgs2Res (q : ℕ → E) (v_k : E) (k : ℕ) : E :=
  let r₁ := cgsInnerLoop q v_k k
  cgsInnerLoop q r₁ k

/-- Two-pass MGS2 residual (`§4.1.2`, line 1145). -/
noncomputable def mgs2Res (q : ℕ → E) (v_j : E) (k : ℕ) : E :=
  mgsFloatRes q (mgsFloatRes q v_j k) k

/-- In exact arithmetic, two-pass CGS2 agrees with one-pass CGS when `q₀, ..., q_{k-1}` are
orthonormal (`subsec:floating-point-errors`). -/
theorem cgs2Res_eq_cgs_of_orthonormal {q : ℕ → E} {k : ℕ}
    (hq : Orthonormal ℝ (fun r : Fin k ↦ q r)) (v_k : E) :
    cgs2Res q v_k k = cgsInnerLoop q v_k k := by
  rw [cgs2Res, cgsInnerLoop_eq_sub_sum]
  set r₁ := cgsInnerLoop q v_k k
  have horth : ∀ j ∈ Finset.range k, inner ℝ (q j) r₁ = 0 := by
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    dsimp only [r₁]
    rw [cgsInnerLoop_eq_sub_sum, inner_sub_right, inner_sum]
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_right]
      have h1 : inner ℝ (q j) (q j) = 1 := by
        simpa using (orthonormal_iff_ite.mp hq) ⟨j, hj'⟩ ⟨j, hj'⟩
      rw [h1, mul_one, sub_self]
    · intro l hl hlj
      have hne : (⟨j, hj'⟩ : Fin k) ≠ ⟨l, Finset.mem_range.mp hl⟩ := fun h ↦
        hlj (congrArg Fin.val h).symm
      rw [inner_smul_right, (orthonormal_iff_ite.mp hq) ⟨j, hj'⟩ ⟨l, Finset.mem_range.mp hl⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · intro hmem; exact absurd hj hmem
  have hzero : ∑ j ∈ Finset.range k, inner ℝ (q j) r₁ • q j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [horth j hj, zero_smul]
  rw [hzero, sub_zero]

/-- In exact arithmetic, two-pass MGS2 agrees with one-pass MGS when `q₀, ..., q_{k-1}` are
orthonormal (`subsec:floating-point-errors`). -/
theorem mgs2Res_eq_mgs_of_orthonormal {q : ℕ → E} {k : ℕ}
    (hq : Orthonormal ℝ (fun r : Fin k ↦ q r)) (v_j : E) :
    mgs2Res q v_j k = mgsFloatRes q v_j k := by
  rw [mgs2Res]
  set r₁ := mgsFloatRes q v_j k
  have heq_mgs : ∀ (m : ℕ) (hm : m ≤ k), mgsFloatRes q v_j m =
      InnerProductSpace.mgsRes ℝ (fun s : Fin k ↦ q s) v_j ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mgsFloatRes_succ, ih (Nat.le_of_succ_le hm)]
      have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) =
          (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ : Fin k).succ := rfl
      rw [hsucc, InnerProductSpace.mgsRes_succ, InnerProductSpace.mgsCoeff_def]
      rfl
  have horth1 : ∀ s : Fin k, inner ℝ (q s) r₁ = 0 := by
    intro s
    have hr1 : r₁ = InnerProductSpace.mgsFinalRes ℝ (fun t : Fin k ↦ q t) v_j := by
      simpa [r₁, InnerProductSpace.mgsFinalRes_def, Fin.last] using heq_mgs k le_rfl
    rw [hr1]
    exact InnerProductSpace.inner_mgsFinalRes_eq_zero hq v_j s
  have hfix : ∀ m ≤ k, mgsFloatRes q r₁ m = r₁ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [mgsFloatRes_succ, ih (Nat.le_of_succ_le hm), horth1 ⟨m, hm⟩, zero_smul, sub_zero]
  exact hfix k le_rfl

end FloatingPointAnalysis

/-! ### 3. Row Krylov Subspaces and Row Arnoldi Iteration (`alg:arnoldi-iteration`, §2.3) -/

section RowKrylov

variable {S F : Type*} [Fintype S] [CommSemiring F]

/-- Row Krylov subspace `K^m(x, M) = span {x^T, x^T M, ..., x^T M^{m-1}}`
(`def:krylov-subspace`). -/
def rowKrylovSubspace (x : S → F) (M : Matrix S S F) (m : ℕ) : Submodule F (S → F) :=
  Module.End.krylovSubspace Mᵀ.mulVecLin x m

theorem rowKrylovSubspace_def (x : S → F) (M : Matrix S S F) (m : ℕ) :
    rowKrylovSubspace x M m = Module.End.krylovSubspace Mᵀ.mulVecLin x m := rfl

@[simp]
theorem rowKrylovSubspace_zero (x : S → F) (M : Matrix S S F) :
    rowKrylovSubspace x M 0 = ⊥ :=
  Module.End.krylovSubspace_zero Mᵀ.mulVecLin x

/-- Monotonicity of row Krylov subspaces in the dimension bound `m`. -/
theorem rowKrylovSubspace_mono (x : S → F) (M : Matrix S S F) {k m : ℕ} (hkm : k ≤ m) :
    rowKrylovSubspace x M k ≤ rowKrylovSubspace x M m :=
  Module.End.krylovSubspace_mono Mᵀ.mulVecLin x hkm

/-- Relating matrix-transpose vector iteration `(Mᵀ)^k x` to row-vector iteration `x ᵥ* M^k`. -/
theorem pow_mulVec_transpose_eq_vecMul [DecidableEq S] (x : S → F) (M : Matrix S S F) (k : ℕ) :
    (Mᵀ.mulVecLin ^ k) x = x ᵥ* M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (Mᵀ.mulVecLin ^ (k + 1)) x = Mᵀ.mulVecLin ((Mᵀ.mulVecLin ^ k) x) := by
      rw [pow_succ']
      rfl
    rw [hpow, ih, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, pow_succ, Matrix.vecMul_vecMul]

/-- Explicit span characterization of `rowKrylovSubspace` (`def:krylov-subspace`). -/
theorem rowKrylovSubspace_eq_span [DecidableEq S] (x : S → F) (M : Matrix S S F) (m : ℕ) :
    rowKrylovSubspace x M m = Submodule.span F ((fun k : ℕ ↦ x ᵥ* M ^ k) '' Set.Iio m) := by
  rw [rowKrylovSubspace_def, Module.End.krylovSubspace_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (pow_mulVec_transpose_eq_vecMul x M k).symm.trans h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (pow_mulVec_transpose_eq_vecMul x M k).trans h⟩⟩

/-- Membership of `x ᵥ* M^k` in `rowKrylovSubspace x M m` for `k < m`. -/
theorem vecMul_pow_mem_rowKrylovSubspace [DecidableEq S] (x : S → F) (M : Matrix S S F)
    {k m : ℕ} (hk : k < m) :
    x ᵥ* M ^ k ∈ rowKrylovSubspace x M m := by
  rw [rowKrylovSubspace_eq_span]
  exact Submodule.subset_span ⟨k, hk, rfl⟩

end RowKrylov

section RowArnoldi

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `r`-th orthonormal row vector `q_{r+1}` produced by the row Arnoldi iteration
(`alg:arnoldi-iteration`). -/
noncomputable def rowArnoldiVec (x : S → ℝ) (M : Matrix S S ℝ) (r : ℕ) : S → ℝ :=
  (Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 x) r).ofLp

/-- Euclidean-space version of `rowArnoldiVec`. -/
noncomputable def rowArnoldiVecL2 (x : S → ℝ) (M : Matrix S S ℝ) (r : ℕ) : EuclideanSpace ℝ S :=
  Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 x) r

/-- Matrix `Q_j ∈ ℝ^{j × S}` whose rows are `q_0^T, ..., q_{j-1}^T`. -/
noncomputable def rowArnoldiQ (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) : Matrix (Fin j) S ℝ :=
  (Matrix.arnoldiQ Mᵀ (WithLp.toLp 2 x) j)ᵀ

/-- Lower-Hessenberg matrix `H_j ∈ ℝ^{j × j}` from row Arnoldi (`alg:arnoldi-iteration`). -/
noncomputable def rowArnoldiH (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  (Matrix.arnoldiH Mᵀ (WithLp.toLp 2 x) j)ᵀ

/-- Subdiagonal entry `h_{r+1, r+2}` (`‖r_{r+1}‖₂`) from row Arnoldi (`alg:arnoldi-iteration`). -/
noncomputable def rowArnoldiSubdiag (x : S → ℝ) (M : Matrix S S ℝ) (r : ℕ) : ℝ :=
  Matrix.arnoldiSubdiag Mᵀ (WithLp.toLp 2 x) r

/-- Remainder matrix `E ∈ ℝ^{j × S}` whose last row is `h_{j, j+1} q_{j+1}^T`
(`lem:arnoldi-relation`). -/
noncomputable def rowArnoldiErr (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) : Matrix (Fin j) S ℝ :=
  Matrix.of fun (r : Fin j) (s : S) ↦
    if (r : ℕ) + 1 = j then rowArnoldiSubdiag x M (j - 1) * rowArnoldiVec x M j s else 0

theorem rowArnoldiVec_def (x : S → ℝ) (M : Matrix S S ℝ) (r : ℕ) :
    rowArnoldiVec x M r = (Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 x) r).ofLp := rfl

/-- Initial row Arnoldi vector `q₀ = x / ‖x‖₂` (`alg:arnoldi-iteration`). -/
theorem rowArnoldiVec_zero (x : S → ℝ) (M : Matrix S S ℝ) :
    rowArnoldiVec x M 0 = (‖WithLp.toLp 2 x‖)⁻¹ • x := by
  simp [rowArnoldiVec]

/-- Scaling the initial row Arnoldi vector `q₀` by `‖x‖₂` recovers `x`. -/
theorem norm_smul_rowArnoldiVec_zero (x : S → ℝ) (M : Matrix S S ℝ) :
    ‖WithLp.toLp 2 x‖ • rowArnoldiVec x M 0 = x := by
  rw [rowArnoldiVec_zero, smul_smul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxL : ‖WithLp.toLp 2 x‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h)
    rw [mul_inv_cancel₀ hxL, one_smul]

theorem rowArnoldiQ_def (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) :
    rowArnoldiQ x M j = (Matrix.arnoldiQ Mᵀ (WithLp.toLp 2 x) j)ᵀ := rfl

@[simp]
theorem rowArnoldiQ_apply (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) (r : Fin j) (s : S) :
    rowArnoldiQ x M j r s = rowArnoldiVec x M r s := by
  simp [rowArnoldiQ, rowArnoldiVec]

theorem rowArnoldiH_def (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) :
    rowArnoldiH x M j = (Matrix.arnoldiH Mᵀ (WithLp.toLp 2 x) j)ᵀ := rfl

theorem rowArnoldiSubdiag_def (x : S → ℝ) (M : Matrix S S ℝ) (r : ℕ) :
    rowArnoldiSubdiag x M r = Matrix.arnoldiSubdiag Mᵀ (WithLp.toLp 2 x) r := rfl

@[simp]
theorem rowArnoldiErr_apply (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) (r : Fin j) (s : S) :
    rowArnoldiErr x M j r s =
      if (r : ℕ) + 1 = j then rowArnoldiSubdiag x M (j - 1) * rowArnoldiVec x M j s else 0 :=
  rfl

/-- `rowArnoldiH` is lower Hessenberg (`r + 1 < c → H r c = 0`). -/
theorem rowArnoldiH_apply_of_add_one_lt (x : S → ℝ) (M : Matrix S S ℝ) {j : ℕ} {r c : Fin j}
    (h : (r : ℕ) + 1 < (c : ℕ)) : rowArnoldiH x M j r c = 0 := by
  rw [rowArnoldiH, Matrix.transpose_apply]
  exact Matrix.isUpperHessenberg_fin_iff.mp
    (Matrix.isUpperHessenberg_arnoldiH Mᵀ (WithLp.toLp 2 x) j) c r h

/-- Leading principal submatrix coherence of `rowArnoldiH` across consecutive steps. -/
theorem rowArnoldiH_castSucc_castSucc (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) (r c : Fin j) :
    rowArnoldiH x M (j + 1) r.castSucc c.castSucc = rowArnoldiH x M j r c := by
  simp [rowArnoldiH]

private lemma krylovSubspace_toEuclideanLin_finrank (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) :
    Module.finrank ℝ (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 x) j) =
      Module.finrank ℝ (rowKrylovSubspace x M j) := by
  let e : EuclideanSpace ℝ S ≃ₗ[ℝ] (S → ℝ) := WithLp.linearEquiv 2 ℝ (S → ℝ)
  have hpow : ∀ m : ℕ, e ((Mᵀ.toEuclideanLin ^ m) (WithLp.toLp 2 x)) = (Mᵀ.mulVecLin ^ m) x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hl : (Mᵀ.toEuclideanLin ^ (m + 1)) (WithLp.toLp 2 x) =
          Mᵀ.toEuclideanLin ((Mᵀ.toEuclideanLin ^ m) (WithLp.toLp 2 x)) := by
        rw [pow_succ']
        rfl
      have hr : (Mᵀ.mulVecLin ^ (m + 1)) x = Mᵀ.mulVecLin ((Mᵀ.mulVecLin ^ m) x) := by
        rw [pow_succ']
        rfl
      rw [hl, hr, ← ih]
      rfl
  have hmap : (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 x) j).map
      e.toLinearMap = rowKrylovSubspace x M j := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, ← Set.image_comp,
      rowKrylovSubspace_def, Module.End.krylovSubspace_def]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (hpow k).symm.trans h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (hpow k).trans h⟩⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq e _).symm

/-- `prop:arnoldi-output-orthonorm-krylov`: whenever `x ≠ 0` and no prior subdiagonal vanishes
(`∀ r + 1 < j, rowArnoldiSubdiag x M r ≠ 0`), `q₀, ..., q_{j-1}` form an orthonormal basis of
`rowKrylovSubspace x M j` (`Q_j Q_j^T = I_j`). -/
theorem prop_arnoldi_output_orthonorm_krylov {x : S → ℝ} (hx : x ≠ 0) (M : Matrix S S ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hsub : ∀ r : ℕ, r + 1 < j → rowArnoldiSubdiag x M r ≠ 0) :
    Orthonormal ℝ (fun r : Fin j ↦ rowArnoldiVecL2 x M r) ∧
      Submodule.span ℝ (Set.range (fun r : Fin j ↦ rowArnoldiVec x M r)) =
        rowKrylovSubspace x M j ∧
      rowArnoldiQ x M j * (rowArnoldiQ x M j)ᵀ = 1 := by
  have hxL : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hdim_euc :
      Module.finrank ℝ (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 x) j) = j :=
    (Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hj).mpr ⟨hxL, hsub⟩
  refine ⟨Matrix.orthonormal_arnoldiVec hdim_euc, ?_, ?_⟩
  · simpa [rowArnoldiVec, rowArnoldiQ, rowKrylovSubspace] using
      Matrix.span_col_arnoldiQ_eq_krylovSubspace hdim_euc
  · have hQ := Matrix.conjTranspose_arnoldiQ_mul_self hdim_euc
    have hQ' := congrArg Matrix.transpose hQ
    rw [Matrix.transpose_mul, Matrix.transpose_one, conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose] at hQ'
    simpa [rowArnoldiQ] using hQ'

/-- Dimension of `rowKrylovSubspace x M j` equals `j` prior to Arnoldi breakdown. -/
theorem finrank_rowKrylovSubspace_eq {x : S → ℝ} (hx : x ≠ 0) (M : Matrix S S ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hsub : ∀ r : ℕ, r + 1 < j → rowArnoldiSubdiag x M r ≠ 0) :
    Module.finrank ℝ (rowKrylovSubspace x M j) = j := by
  have hxL : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  rw [← krylovSubspace_toEuclideanLin_finrank]
  exact (Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hj).mpr ⟨hxL, hsub⟩

/-- `cor:arnoldi-iter-line11-span`: when Algorithm `alg:arnoldi-iteration` finishes `m` steps at
line 11 (`∀ r < m, h_{r,r+1} ≠ 0`), `q₀, ..., q_m` form an orthonormal basis of `K^{m+1}(x, M)`. -/
theorem cor_arnoldi_iter_line11_span {x : S → ℝ} (hx : x ≠ 0) (M : Matrix S S ℝ) (m : ℕ)
    (hsub : ∀ r : ℕ, r < m → rowArnoldiSubdiag x M r ≠ 0) :
    Orthonormal ℝ (fun r : Fin (m + 1) ↦ rowArnoldiVecL2 x M r) ∧
      Submodule.span ℝ (Set.range (fun r : Fin (m + 1) ↦ rowArnoldiVec x M r)) =
        rowKrylovSubspace x M (m + 1) := by
  have h := prop_arnoldi_output_orthonorm_krylov hx M (Nat.succ_pos m)
    fun r hr ↦ hsub r (Nat.lt_of_succ_lt_succ hr)
  exact ⟨h.1, h.2.1⟩

/-- `prop:arnoldi-iter-l9-invariant`: if Algorithm `alg:arnoldi-iteration` terminates at line 9 at
step `j` (`h_{j, j+1} = 0`), then `K^t(x, M) = K^j(x, M)` for all `t ≥ j`. -/
theorem prop_arnoldi_iter_l9_invariant {x : S → ℝ} (hx : x ≠ 0) (M : Matrix S S ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hsub : ∀ r : ℕ, r + 1 < j → rowArnoldiSubdiag x M r ≠ 0)
    (hzero : rowArnoldiSubdiag x M (j - 1) = 0) :
    ∀ t : ℕ, j ≤ t → rowKrylovSubspace x M t = rowKrylovSubspace x M j := by
  have hxL : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hdim_euc :
      Module.finrank ℝ (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 x) j) = j :=
    (Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hj).mpr ⟨hxL, hsub⟩
  have hsucc_euc := (Matrix.krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero hj hdim_euc).mpr
    hzero
  let e : EuclideanSpace ℝ S ≃ₗ[ℝ] (S → ℝ) := WithLp.linearEquiv 2 ℝ (S → ℝ)
  have hpow : ∀ m : ℕ, e ((Mᵀ.toEuclideanLin ^ m) (WithLp.toLp 2 x)) = (Mᵀ.mulVecLin ^ m) x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hl : (Mᵀ.toEuclideanLin ^ (m + 1)) (WithLp.toLp 2 x) =
          Mᵀ.toEuclideanLin ((Mᵀ.toEuclideanLin ^ m) (WithLp.toLp 2 x)) := by
        rw [pow_succ']
        rfl
      have hr : (Mᵀ.mulVecLin ^ (m + 1)) x = Mᵀ.mulVecLin ((Mᵀ.mulVecLin ^ m) x) := by
        rw [pow_succ']
        rfl
      rw [hl, hr, ← ih]
      rfl
  have hmap : ∀ m, (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 x) m).map
      e.toLinearMap = rowKrylovSubspace x M m := fun m ↦ by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, ← Set.image_comp,
      rowKrylovSubspace_def, Module.End.krylovSubspace_def]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (hpow k).symm.trans h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (hpow k).trans h⟩⟩
  have hsucc : rowKrylovSubspace x M (j + 1) = rowKrylovSubspace x M j := by
    rw [← hmap (j + 1), ← hmap j, hsucc_euc]
  intro t ht
  exact Module.End.krylovSubspace_eq_of_succ_eq hsucc ht

/-- Effective state space size `j` returned by Algorithm `alg:arnoldi-iteration` on bound `m`. -/
noncomputable def arnoldiSize (x : S → ℝ) (M : Matrix S S ℝ) (m : ℕ) : ℕ :=
  @dite ℕ (∃ r < m, rowArnoldiSubdiag x M r = 0) (Classical.propDecidable _)
    (fun h ↦ Nat.find h + 1) (fun _ ↦ m)

theorem arnoldiSize_def (x : S → ℝ) (M : Matrix S S ℝ) (m : ℕ) :
    arnoldiSize x M m =
      @dite ℕ (∃ r < m, rowArnoldiSubdiag x M r = 0) (Classical.propDecidable _)
        (fun h ↦ Nat.find h + 1) (fun _ ↦ m) := rfl

/-- When some subdiagonal entry `< m` vanishes, `arnoldiSize` stops at the first breakdown index
plus one. -/
theorem arnoldiSize_eq_find_add_one {x : S → ℝ} {M : Matrix S S ℝ} {m : ℕ}
    (h : ∃ r < m, rowArnoldiSubdiag x M r = 0) :
    arnoldiSize x M m = Nat.find h + 1 := by
  classical
  rw [arnoldiSize_def]
  split_ifs
  rfl

/-- When no subdiagonal entry `< m` vanishes, `arnoldiSize` equals `m`. -/
theorem arnoldiSize_eq_self {x : S → ℝ} {M : Matrix S S ℝ} {m : ℕ}
    (h : ¬ ∃ r < m, rowArnoldiSubdiag x M r = 0) :
    arnoldiSize x M m = m := by
  classical
  rw [arnoldiSize_def]
  split_ifs
  rfl

/-- `arnoldiSize` is always bounded above by the iteration limit `m`. -/
theorem arnoldiSize_le (x : S → ℝ) (M : Matrix S S ℝ) (m : ℕ) : arnoldiSize x M m ≤ m := by
  rw [arnoldiSize]
  split_ifs with h
  · exact Nat.find_spec h |>.1
  · exact le_rfl

/-- For `1 ≤ m`, `arnoldiSize` is at least `1`. -/
theorem one_le_arnoldiSize (x : S → ℝ) (M : Matrix S S ℝ) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ arnoldiSize x M m := by
  rw [arnoldiSize]
  split_ifs <;> omega

/-- Every subdiagonal strictly prior to termination at `arnoldiSize x M m` is nonzero. -/
theorem rowArnoldiSubdiag_ne_zero_of_lt_arnoldiSize (x : S → ℝ) (M : Matrix S S ℝ) (m : ℕ)
    {r : ℕ} (hr : r + 1 < arnoldiSize x M m) : rowArnoldiSubdiag x M r ≠ 0 := by
  rw [arnoldiSize] at hr
  split_ifs at hr with h
  · intro hz
    have hlt : r < Nat.find h := by omega
    exact Nat.find_min h hlt ⟨hlt.trans (Nat.find_spec h).1, hz⟩
  · intro hz
    exact h ⟨r, Nat.lt_of_succ_lt hr, hz⟩

/-- At a line-9 early breakdown, the final subdiagonal at `arnoldiSize x M m - 1` vanishes. -/
theorem rowArnoldiSubdiag_arnoldiSize_sub_one_eq_zero (x : S → ℝ) (M : Matrix S S ℝ) (m : ℕ)
    (h : ∃ r < m, rowArnoldiSubdiag x M r = 0) :
    rowArnoldiSubdiag x M (arnoldiSize x M m - 1) = 0 := by
  simp only [arnoldiSize, h, ↓reduceDIte, Nat.add_sub_cancel]
  exact (Nat.find_spec h).2

/-- `prop:arnoldi-k-n1-terminate-9`: when `x ≠ 0` and `m ≥ |S|`, Algorithm `alg:arnoldi-iteration`
must return at line 9 (i.e. some subdiagonal `h_{r+1, r+2}` with `r < |S| ≤ m` vanishes). -/
theorem prop_arnoldi_k_n1_terminate_9 {x : S → ℝ} (hx : x ≠ 0) (M : Matrix S S ℝ)
    {m : ℕ} (hm : Fintype.card S ≤ m) :
    ∃ r < m, rowArnoldiSubdiag x M r = 0 := by
  by_contra hno
  have hxL : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hsub : ∀ r : ℕ, r + 1 < Fintype.card S + 1 → rowArnoldiSubdiag x M r ≠ 0 := fun r hr hz ↦
    hno ⟨r, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ hr) hm, hz⟩
  have hdim_euc :
      Module.finrank ℝ (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 x)
        (Fintype.card S + 1)) = Fintype.card S + 1 :=
    (Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero
      (Nat.succ_pos (Fintype.card S))).mpr ⟨hxL, hsub⟩
  have hle : Module.finrank ℝ (rowKrylovSubspace x M (Fintype.card S + 1)) ≤ Fintype.card S := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (rowKrylovSubspace x M (Fintype.card S + 1))
  rw [← krylovSubspace_toEuclideanLin_finrank, hdim_euc] at hle
  omega

/-- For any `x ≠ 0`, `arnoldiSize x M m` never exceeds the state space cardinality `|S|`. -/
theorem arnoldiSize_le_card {x : S → ℝ} (hx : x ≠ 0) (M : Matrix S S ℝ) (m : ℕ) :
    arnoldiSize x M m ≤ Fintype.card S := by
  by_contra hgt
  push Not at hgt
  have hne : ∀ r < Fintype.card S, rowArnoldiSubdiag x M r ≠ 0 := fun r hr ↦
    rowArnoldiSubdiag_ne_zero_of_lt_arnoldiSize x M m (by omega)
  have h0 := prop_arnoldi_k_n1_terminate_9 hx M (le_refl (Fintype.card S))
  obtain ⟨r, hr, hrz⟩ := h0
  exact hne r hr hrz

/-- `lem:arnoldi-relation`: row-matrix Arnoldi relation `H_j Q_j + E = Q_j M`. -/
theorem lem_arnoldi_relation (x : S → ℝ) (M : Matrix S S ℝ) (j : ℕ) :
    rowArnoldiH x M j * rowArnoldiQ x M j + rowArnoldiErr x M j = rowArnoldiQ x M j * M := by
  have hcol := congrArg Matrix.transpose (Matrix.mul_arnoldiQ_eq Mᵀ (WithLp.toLp 2 x) j)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_mul] at hcol
  ext r s
  have hrs := congr_fun (congr_fun hcol.symm r) s
  simpa [rowArnoldiH, rowArnoldiQ, rowArnoldiErr, rowArnoldiSubdiag, rowArnoldiVec] using hrs

/-- `cor:arnoldi-iteration-zero-case`: on line 9 return (`h_{j, j+1} = 0`), `H_j Q_j = Q_j M`. -/
theorem cor_arnoldi_iteration_zero_case {x : S → ℝ} (M : Matrix S S ℝ) {j : ℕ}
    (hzero : rowArnoldiSubdiag x M (j - 1) = 0) :
    rowArnoldiH x M j * rowArnoldiQ x M j = rowArnoldiQ x M j * M := by
  have herr : rowArnoldiErr x M j = 0 := by
    ext r s
    simp [rowArnoldiErr, hzero]
  have hrel := lem_arnoldi_relation x M j
  rwa [herr, add_zero] at hrel

/-- Unlabeled Corollary (lines 742–748): when `x ≠ 0` and `m ≥ |S|`, choosing `j = arnoldiSize`
guarantees `H_j Q_j = Q_j M` (and `1 ≤ j ≤ |S|`). -/
theorem cor_arnoldi_iteration_ge_card {x : S → ℝ} (hx : x ≠ 0) (M : Matrix S S ℝ) {m : ℕ}
    (hm : Fintype.card S ≤ m) :
    let j := arnoldiSize x M m
    1 ≤ j ∧ j ≤ Fintype.card S ∧
      rowArnoldiH x M j * rowArnoldiQ x M j = rowArnoldiQ x M j * M := by
  have h1 : 1 ≤ m := Nat.lt_of_lt_of_le (Fintype.card_pos_iff.mpr
    (by by_contra h; exact hx (funext fun s ↦ False.elim (h ⟨s⟩)))) hm
  have h9 := prop_arnoldi_k_n1_terminate_9 hx M hm
  refine ⟨one_le_arnoldiSize x M h1, arnoldiSize_le_card hx M m,
    cor_arnoldi_iteration_zero_case M (rowArnoldiSubdiag_arnoldiSize_sub_one_eq_zero x M m h9)⟩

end RowArnoldi

/-! ### 4. Runtime and Memory Complexity Arithmetic (`tab:complexity-arnoldi`, §4.1.4) -/

section Complexity

/-- Line-by-line floating-point operation count from Table `tab:complexity-arnoldi` (`§4.1.4`). -/
def arnoldiFlops (n j : ℕ) : ℚ :=
  (2 * n + n + 0) +
    j * (2 * n ^ 2 + 0 + 2 * n + 0 + n + n + ((j : ℚ) / 2) * (2 * n + 0 + n + n + 0))

/-- Line-by-line memory allocation count from Table `tab:complexity-arnoldi` (`§4.1.4`). -/
def arnoldiAllocs (n j : ℕ) : ℚ :=
  (n + n + 2 * n) +
    j * (n ^ 2 + 2 * n + n + 1 + n + 2 * n + ((j : ℚ) / 2) * (2 * n + 2 * n + n + n + 2 * n))

/-- Simplified polynomial form of `arnoldiFlops` (`tab:complexity-arnoldi`, §4.1.4). -/
theorem arnoldiFlops_eq (n j : ℕ) :
    arnoldiFlops n j = 2 * n ^ 2 * j + 4 * n * j + 2 * j ^ 2 * n + 3 * n := by
  rw [arnoldiFlops]
  ring

/-- Simplified polynomial form of `arnoldiAllocs` (`tab:complexity-arnoldi`, §4.1.4). -/
theorem arnoldiAllocs_eq (n j : ℕ) :
    arnoldiAllocs n j = n ^ 2 * j + 6 * n * j + j + 4 * j ^ 2 * n + 4 * n := by
  rw [arnoldiAllocs]
  ring

/-- Asymptotic `O(n^2 j + j^2 n)` upper bound on `arnoldiFlops` (`§4.1.4`). -/
theorem arnoldiFlops_le {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    arnoldiFlops n j ≤ 11 * ((n : ℚ) ^ 2 * j + j ^ 2 * n) := by
  rw [arnoldiFlops_eq]
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast hj
  nlinarith [mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℚ) ≤ j),
    mul_le_mul_of_nonneg_left hj1 (by positivity : (0 : ℚ) ≤ n)]

/-- Asymptotic `O(n^2 j + j^2 n)` upper bound on `arnoldiAllocs` (`§4.1.4`). -/
theorem arnoldiAllocs_le {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    arnoldiAllocs n j ≤ 16 * ((n : ℚ) ^ 2 * j + j ^ 2 * n) := by
  rw [arnoldiAllocs_eq]
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast hj
  nlinarith [mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℚ) ≤ j),
    mul_le_mul_of_nonneg_left hj1 (by positivity : (0 : ℚ) ≤ n)]

/-- Sparse-transition-matrix complexity (`§4.1.4`, line 1344) replaces `2n^2` by `O(n)` per step,
yielding `O(j^2 n)`. -/
def arnoldiSparseFlops (n j : ℕ) : ℚ :=
  3 * n + j * (2 * n + 4 * n + ((j : ℚ) / 2) * (4 * n))

/-- Simplified polynomial form of `arnoldiSparseFlops` (`§4.1.4`). -/
theorem arnoldiSparseFlops_eq (n j : ℕ) :
    arnoldiSparseFlops n j = 3 * n + 6 * n * j + 2 * j ^ 2 * n := by
  rw [arnoldiSparseFlops]
  ring

/-- Asymptotic `O(j^2 n)` upper bound on `arnoldiSparseFlops` (`§4.1.4`). -/
theorem arnoldiSparseFlops_le {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    arnoldiSparseFlops n j ≤ 11 * ((j : ℚ) ^ 2 * n) := by
  rw [arnoldiSparseFlops_eq]
  have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have hn0 : (0 : ℚ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hj1 hn0]

private lemma sum_range_succ_cube_le (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), (k : ℚ) ^ 3 ≤ (j : ℚ) ^ 4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hj0 : (0 : ℚ) ≤ j := by positivity
    push_cast
    nlinarith [sq_nonneg (j : ℚ)]

/-- Total floating-point operation count for QR-assisted Arnoldi termination detection
(`§4.1.4`, line 1353) with step-`k` QR cost `qrCost k`. -/
def arnoldiQRFlops (n j : ℕ) (qrCost : ℕ → ℚ) : ℚ :=
  arnoldiFlops n j + ∑ k ∈ Finset.range (j + 1), qrCost k

/-- Sparse-matrix variant of QR-assisted Arnoldi termination operation count (`§4.1.4`). -/
def arnoldiQRSparseFlops (n j : ℕ) (qrCost : ℕ → ℚ) : ℚ :=
  arnoldiSparseFlops n j + ∑ k ∈ Finset.range (j + 1), qrCost k

/-- `§4.1.4` line 1353 bound: with per-step `O(k^3)` QR cost, total operations are
`O(n^2 j + j^2 n + j^4)`. -/
theorem arnoldiQRFlops_le {n j : ℕ} {c : ℚ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hc : 0 ≤ c)
    {qrCost : ℕ → ℚ} (hqr : ∀ k ≤ j, qrCost k ≤ c * (k : ℚ) ^ 3) :
    arnoldiQRFlops n j qrCost ≤ max 11 c * ((n : ℚ) ^ 2 * j + j ^ 2 * n + j ^ 4) := by
  have harn : arnoldiFlops n j ≤ max 11 c * ((n : ℚ) ^ 2 * j + j ^ 2 * n) :=
    (arnoldiFlops_le hn hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsum : ∑ k ∈ Finset.range (j + 1), qrCost k ≤ max 11 c * (j : ℚ) ^ 4 := by
    calc
      ∑ k ∈ Finset.range (j + 1), qrCost k
          ≤ ∑ k ∈ Finset.range (j + 1), c * (k : ℚ) ^ 3 :=
        Finset.sum_le_sum fun k hk ↦ hqr k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = c * ∑ k ∈ Finset.range (j + 1), (k : ℚ) ^ 3 := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (j : ℚ) ^ 4 := mul_le_mul_of_nonneg_left (sum_range_succ_cube_le j) hc
      _ ≤ max 11 c * (j : ℚ) ^ 4 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [arnoldiQRFlops]
  linarith

/-- `§4.1.4` line 1353 sparse bound: with per-step `O(k^3)` QR cost, total operations are
`O(j^2 n + j^4)`. -/
theorem arnoldiQRSparseFlops_le {n j : ℕ} {c : ℚ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hc : 0 ≤ c)
    {qrCost : ℕ → ℚ} (hqr : ∀ k ≤ j, qrCost k ≤ c * (k : ℚ) ^ 3) :
    arnoldiQRSparseFlops n j qrCost ≤ max 11 c * ((j : ℚ) ^ 2 * n + j ^ 4) := by
  have harn : arnoldiSparseFlops n j ≤ max 11 c * ((j : ℚ) ^ 2 * n) :=
    (arnoldiSparseFlops_le hn hj).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsum : ∑ k ∈ Finset.range (j + 1), qrCost k ≤ max 11 c * (j : ℚ) ^ 4 := by
    calc
      ∑ k ∈ Finset.range (j + 1), qrCost k
          ≤ ∑ k ∈ Finset.range (j + 1), c * (k : ℚ) ^ 3 :=
        Finset.sum_le_sum fun k hk ↦ hqr k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = c * ∑ k ∈ Finset.range (j + 1), (k : ℚ) ^ 3 := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (j : ℚ) ^ 4 := mul_le_mul_of_nonneg_left (sum_range_succ_cube_le j) hc
      _ ≤ max 11 c * (j : ℚ) ^ 4 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [arnoldiQRSparseFlops]
  linarith

end Complexity

end Papers.arxiv_2507_11157
