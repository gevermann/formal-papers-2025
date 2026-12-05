module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.GChainEquivalence
public import Papers.arxiv_2504_15750.RatioBound
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Existence and Variation Bounds for Limiting `g`-Functions

Ratio-variation sequence definitions for `[0, n]` specification sequences (`specSeqLowerVar`,
`specSeqR`, `specSeqRightSup`, `specSeqLeftSup`), uniform convergence and variation bounds for the
limiting `g`-function (`thm_g`), the elementary Abelian Gamma lower bound
(`abelian_gamma_lower_bound`), and the asymptotic variation estimate (`lem_g`, `lem_g_real`,
`lem_g_eventually_le`).

## Main declarations (`Papers.arxiv_2504_15750.*`)

- `specSeqLowerVar`, `specSeqR`, `specSeqRightSup`, `specSeqLeftSup`: ratio-variation sequences
  and cumulative product sums associated with a specification sequence.
- `thm_g`, `posLog_eratioSup_gLimit_le`, `log_ratioSup_gLimit_le`: uniform convergence of
  $\pi_{[0,n]}^{\mathcal{V}}([x]_{\{0\}} \mid x)$ to `V.gLimit`, positivity, continuity,
  Gibbs-state/`g`-chain equivalence, and the variation bound
  $r_{[-n,0]}(g_{\mathcal{V}}) \le (1 + R_n^{-1})^2$.
- `abelian_gamma_lower_bound`, `hdiv_of_hyp2b`, `lem_g_eventually_le`, `lem_g`, `lem_g_real`:
  elementary Abelian Gamma lower bound and asymptotic variation control of `V.gLimit` in terms of
  $\sup_{i \ge 0} r_{[-n,\infty)}(f_i)$.

## Source correspondence

In `main.tex` (Section 4):
- Lines 1003–1090: `specSeqLowerVar`, `specSeqR`, `thm_g`.
- Lines 1106–1180 (`\label{lem:g}`, `\eqref{hyp2b}`): `specSeqRightSup`, `specSeqLeftSup`,
  `abelian_gamma_lower_bound`, `hdiv_of_hyp2b`, `lem_g_eventually_le`, `lem_g`, `lem_g_real`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology
open scoped ENNReal Topology

/-! ### Ratio-variation sequences for specification sequences -/

section SpecSeqVariations
variable {S : Type*} [MeasurableSpace S]

/-- Lower ratio-variation sequence $v_k(A) = \inf_{i \ge 0} \bar r_{A \cup [0, i+k]}(f_i)$. -/
noncomputable def specSeqLowerVar (seq : SpecSeq ℤ S) (A : Set ℤ) (k : ℕ) : ℝ :=
  sInf (Set.range fun i : ℕ ↦ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i))
/-- Definitional unfolding of `specSeqLowerVar`. -/
theorem specSeqLowerVar_def (seq : SpecSeq ℤ S) (A : Set ℤ) (k : ℕ) :
    specSeqLowerVar seq A k = sInf (Set.range fun i : ℕ ↦
      ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i)) := by rfl
/-- Cumulative product series $R_n = \sum_{k=0}^\infty \prod_{j=0}^k \inf_{i \ge 0}
\bar r_{[-n, i+j]}(f_i)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def specSeqR (seq : SpecSeq ℤ S) (n : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (sInf (Set.range fun i : ℕ ↦
    ratioInf (Set.Icc (-(n : ℤ)) ((i + j : ℕ) : ℤ)) (seq.f i)))
/-- Definitional unfolding of `specSeqR`. -/
theorem specSeqR_def (seq : SpecSeq ℤ S) (n : ℕ) :
    specSeqR seq n = ∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (sInf (Set.range
      fun i : ℕ ↦ ratioInf (Set.Icc (-(n : ℤ)) ((i + j : ℕ) : ℤ)) (seq.f i))) := by rfl
/-- Right-tail supremum ratio variation $\sup_{j \ge 0} r_{(-\infty, k+j]}(f_j)$. -/
noncomputable def specSeqRightSup (seq : SpecSeq ℤ S) (k : ℕ) : ℝ≥0∞ :=
  ⨆ j : ℕ, eratioSup (Set.Iic ((k + j : ℕ) : ℤ)) (seq.f j)
/-- Definitional unfolding of `specSeqRightSup`. -/
theorem specSeqRightSup_def (seq : SpecSeq ℤ S) (k : ℕ) :
    specSeqRightSup seq k = ⨆ j : ℕ, eratioSup (Set.Iic ((k + j : ℕ) : ℤ)) (seq.f j) := by rfl
/-- Left-tail supremum ratio variation $\sup_{i \ge 0} r_{[-n, \infty)}(f_i)$. -/
noncomputable def specSeqLeftSup (seq : SpecSeq ℤ S) (n : ℕ) : ℝ≥0∞ :=
  ⨆ i : ℕ, eratioSup (Set.Ici (-(n : ℤ))) (seq.f i)
/-- Definitional unfolding of `specSeqLeftSup`. -/
theorem specSeqLeftSup_def (seq : SpecSeq ℤ S) (n : ℕ) :
    specSeqLeftSup seq n = ⨆ i : ℕ, eratioSup (Set.Ici (-(n : ℤ))) (seq.f i) := by rfl

private lemma Iio_zero_union_Icc_nat (m : ℕ) :
    Set.Iio (0 : ℤ) ∪ Set.Icc (0 : ℤ) (m : ℤ) = Set.Iic (m : ℤ) := by
  ext z; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Iic]; omega
private lemma Icc_neg_union_Icc_nat (n m : ℕ) :
    Set.Icc (-(n : ℤ)) (-1) ∪ Set.Icc (0 : ℤ) (m : ℤ) = Set.Icc (-(n : ℤ)) (m : ℤ) := by
  ext z; simp only [Set.mem_union, Set.mem_Icc]; omega
private lemma ofReal_sInf_range_eq_iInf {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (sInf (Set.range f)) = ⨅ i : ℕ, ENNReal.ofReal (f i) := by
  have hne : (⨅ i : ℕ, ENNReal.ofReal (f i)) ≠ ⊤ :=
    ((iInf_le (fun i ↦ ENNReal.ofReal (f i)) 0).trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm (le_iInf fun i ↦
    ENNReal.ofReal_le_ofReal (csInf_le ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ hf j⟩ ⟨i, rfl⟩)) ?_
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (le_csInf ⟨f 0, 0, rfl⟩ fun _ ⟨i, hi⟩ ↦ hi ▸
    ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr (iInf_le _ i)).trans_eq
      (ENNReal.toReal_ofReal (hf i)))
private lemma inv_iSup_eq_iInf_inv {ι : Sort*} (f : ι → ℝ≥0∞) : (⨆ i, f i)⁻¹ = ⨅ i, (f i)⁻¹ := by
  refine le_antisymm (le_iInf fun i ↦ ENNReal.inv_le_inv.mpr (le_iSup f i)) ?_
  rw [← ENNReal.inv_le_inv, inv_inv]
  exact iSup_le fun i ↦ by rw [← inv_inv (f i), ENNReal.inv_le_inv]; exact iInf_le _ i

/-- Nonnegativity of `specSeqLowerVar`. -/
theorem specSeqLowerVar_nonneg (seq : SpecSeq ℤ S) (A : Set ℤ) (k : ℕ) :
    0 ≤ specSeqLowerVar seq A k := by
  rw [specSeqLowerVar_def]
  exact Real.sInf_nonneg fun _ ⟨i, hi⟩ ↦ hi ▸ ratioInf_nonneg (seq.nonneg i)
/-- Pointwise upper bound `specSeqLowerVar seq A k ≤ ratioInf (A ∪ [0, i+k]) (seq.f i)`. -/
theorem specSeqLowerVar_le (seq : SpecSeq ℤ S) (A : Set ℤ) (k i : ℕ) :
    specSeqLowerVar seq A k ≤ ratioInf (A ∪ Set.Icc (0 : ℤ) ((i + k : ℕ) : ℤ)) (seq.f i) := by
  rw [specSeqLowerVar_def]
  exact csInf_le ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ ratioInf_nonneg (seq.nonneg j)⟩ ⟨i, rfl⟩
/-- `specSeqLowerVar seq A k ≤ 1`. -/
theorem specSeqLowerVar_le_one (seq : SpecSeq ℤ S) (A : Set ℤ) (k : ℕ) :
    specSeqLowerVar seq A k ≤ 1 :=
  (specSeqLowerVar_le seq A k 0).trans (ratioInf_le_one (seq.pos 0))
/-- Monotonicity of `specSeqLowerVar seq A` in `k`. -/
theorem specSeqLowerVar_mono (seq : SpecSeq ℤ S) (A : Set ℤ) :
    Monotone (specSeqLowerVar seq A) := fun _ _ hk ↦ by
  rw [specSeqLowerVar_def]
  refine le_csInf ⟨_, 0, rfl⟩ fun _ ⟨i, hi⟩ ↦ hi ▸ (specSeqLowerVar_le seq A _ i).trans
    (ratioInf_mono (seq.nonneg i)
      (Set.union_subset_union_right A (Set.Icc_subset_Icc le_rfl (by omega))))
/-- Identification of `specSeqLowerVar seq (Set.Iio 0) k` with the half-line infimum. -/
theorem specSeqLowerVar_Iio_zero_eq (seq : SpecSeq ℤ S) (k : ℕ) :
    specSeqLowerVar seq (Set.Iio (0 : ℤ)) k =
      sInf (Set.range fun i : ℕ ↦ ratioInf (Set.Iic ((i + k : ℕ) : ℤ)) (seq.f i)) := by
  rw [specSeqLowerVar_def]; simp_rw [Iio_zero_union_Icc_nat]
/-- Identification of `specSeqLowerVar seq (Set.Icc (-n) (-1)) k` with the `[-n, i+k]` infimum. -/
theorem specSeqLowerVar_Icc_neg_eq (seq : SpecSeq ℤ S) (n k : ℕ) :
    specSeqLowerVar seq (Set.Icc (-(n : ℤ)) (-1)) k =
      sInf (Set.range fun i : ℕ ↦ ratioInf (Set.Icc (-(n : ℤ)) ((i + k : ℕ) : ℤ)) (seq.f i)) := by
  rw [specSeqLowerVar_def]; simp_rw [Icc_neg_union_Icc_nat]
/-- `1 ≤ specSeqRightSup seq k` for nonempty `S`. -/
theorem one_le_specSeqRightSup [Nonempty S] (seq : SpecSeq ℤ S) (k : ℕ) :
    1 ≤ specSeqRightSup seq k := by
  rw [specSeqRightSup_def]
  exact (one_le_eratioSup (Λ := Set.Iic ((k + 0 : ℕ) : ℤ)) (seq.pos 0)).trans
    (le_iSup (fun j : ℕ ↦ eratioSup (Set.Iic ((k + j : ℕ) : ℤ)) (seq.f j)) 0)
/-- Antitonicity of `specSeqRightSup seq` in `k`. -/
theorem specSeqRightSup_antitone (seq : SpecSeq ℤ S) :
    Antitone (specSeqRightSup seq) := fun _ _ hk ↦ by
  rw [specSeqRightSup_def, specSeqRightSup_def]
  exact iSup_mono fun _ ↦ eratioSup_mono (Set.Iic_subset_Iic.mpr (by omega))
/-- `1 ≤ specSeqLeftSup seq n` for nonempty `S`. -/
theorem one_le_specSeqLeftSup [Nonempty S] (seq : SpecSeq ℤ S) (n : ℕ) :
    1 ≤ specSeqLeftSup seq n := by
  rw [specSeqLeftSup_def]
  exact (one_le_eratioSup (Λ := Set.Ici (-(n : ℤ))) (seq.pos 0)).trans
    (le_iSup (fun i : ℕ ↦ eratioSup (Set.Ici (-(n : ℤ))) (seq.f i)) 0)
/-- Antitonicity of `specSeqLeftSup seq` in `n`. -/
theorem specSeqLeftSup_antitone (seq : SpecSeq ℤ S) :
    Antitone (specSeqLeftSup seq) := fun _ _ hn ↦ by
  rw [specSeqLeftSup_def, specSeqLeftSup_def]
  exact iSup_mono fun _ ↦ eratioSup_mono (Set.Ici_subset_Ici.mpr (by omega))
/-- Reciprocal bridge between `specSeqLowerVar seq (Set.Iio 0)` and `specSeqRightSup`. -/
theorem ofReal_specSeqLowerVar_Iio_zero [Nonempty S] (seq : SpecSeq ℤ S) (k : ℕ) :
    ENNReal.ofReal (specSeqLowerVar seq (Set.Iio (0 : ℤ)) k) = (specSeqRightSup seq k)⁻¹ := by
  rw [specSeqLowerVar_Iio_zero_eq, specSeqRightSup_def, inv_iSup_eq_iInf_inv,
    ofReal_sInf_range_eq_iInf fun i ↦ ratioInf_nonneg (seq.nonneg i)]
  exact iInf_congr fun j ↦ by
    rw [eratioSup_eq_inv_eratioInf _ (seq.pos j), inv_inv,
      eratioInf_eq_ofReal_ratioInf (seq.nonneg j), add_comm j k]
/-- Reciprocal bridge between the left-tail `ratioInf` infimum and `specSeqLeftSup`. -/
theorem ofReal_sInf_ratioInf_Ici_eq_inv_specSeqLeftSup [Nonempty S] (seq : SpecSeq ℤ S) (n : ℕ) :
    ENNReal.ofReal (sInf (Set.range fun i : ℕ ↦ ratioInf (Set.Ici (-(n : ℤ))) (seq.f i))) =
      (specSeqLeftSup seq n)⁻¹ := by
  rw [ofReal_sInf_range_eq_iInf fun i ↦ ratioInf_nonneg (seq.nonneg i),
    specSeqLeftSup_def, inv_iSup_eq_iInf_inv]
  exact iInf_congr fun i ↦ by
    rw [eratioSup_eq_inv_eratioInf _ (seq.pos i), inv_inv,
      eratioInf_eq_ofReal_ratioInf (seq.nonneg i)]
/-- Monotonicity of `specSeqR seq` in `n`. -/
theorem specSeqR_mono (seq : SpecSeq ℤ S) : Monotone (specSeqR seq) := fun _ _ hn ↦ by
  rw [specSeqR_def, specSeqR_def]
  refine tsum_le_tsum fun _ ↦ Finset.prod_le_prod fun j _ ↦ ENNReal.ofReal_le_ofReal ?_
  rw [← specSeqLowerVar_Icc_neg_eq, ← specSeqLowerVar_Icc_neg_eq, specSeqLowerVar_def]
  refine le_csInf ⟨_, 0, rfl⟩ fun _ ⟨i, hi⟩ ↦ hi ▸ (specSeqLowerVar_le seq _ j i).trans
    (ratioInf_mono (seq.nonneg i)
      (Set.union_subset_union_left _ (Set.Icc_subset_Icc (by omega) le_rfl)))
/-- Convergence of `ENNReal.ofReal (rbPartialSum v m)` to `specSeqR seq n` for the
`[-n, -1]` lower variation sequence `v`. -/
theorem tendsto_ofReal_rbPartialSum_specSeqR (seq : SpecSeq ℤ S) (n : ℕ) :
    Tendsto (fun m : ℕ ↦
        ENNReal.ofReal (rbPartialSum (specSeqLowerVar seq (Set.Icc (-(n : ℤ)) (-1))) m))
      atTop (𝓝 (specSeqR seq n)) := by
  have hv_nn : ∀ j, 0 ≤ specSeqLowerVar seq (Set.Icc (-(n : ℤ)) (-1)) j :=
    specSeqLowerVar_nonneg seq _
  have hterm : ∀ m : ℕ, ENNReal.ofReal
      (rbPartialSum (specSeqLowerVar seq (Set.Icc (-(n : ℤ)) (-1))) m) =
      ∑ k ∈ Finset.range (m + 1), ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (sInf (Set.range
        fun i : ℕ ↦ ratioInf (Set.Icc (-(n : ℤ)) ((i + j : ℕ) : ℤ)) (seq.f i))) := fun m ↦ by
    rw [rbPartialSum_def,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ hv_nn j]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hv_nn j]
      exact Finset.prod_congr rfl fun j _ ↦
        congrArg ENNReal.ofReal (specSeqLowerVar_Icc_neg_eq seq n j)
  simp_rw [hterm]; rw [specSeqR_def]
  exact (ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)
/-- Splicing lower bound on `specSeqR seq n` in terms of `specSeqRightSup` and `specSeqLeftSup`. -/
theorem tsum_prod_inv_specSeqRightSup_mul_pow_le_specSeqR [Nonempty S] (seq : SpecSeq ℤ S) (n : ℕ) :
    (∑' k : ℕ, (∏ j ∈ Finset.range (k + 1), (specSeqRightSup seq j)⁻¹) *
        ((specSeqLeftSup seq n)⁻¹) ^ (k + 1)) ≤ specSeqR seq n := by
  rw [specSeqR_def]; refine tsum_le_tsum fun k ↦ ?_
  rw [show ((specSeqLeftSup seq n)⁻¹) ^ (k + 1) =
      ∏ _j ∈ Finset.range (k + 1), (specSeqLeftSup seq n)⁻¹ by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ ↦ ?_
  rw [ofReal_sInf_range_eq_iInf (fun i ↦ ratioInf_nonneg (seq.nonneg i)),
    ← ofReal_specSeqLowerVar_Iio_zero seq j,
    ← ofReal_sInf_ratioInf_Ici_eq_inv_specSeqLeftSup seq n, specSeqLowerVar_Iio_zero_eq,
    ofReal_sInf_range_eq_iInf (fun i ↦ ratioInf_nonneg (seq.nonneg i)),
    ofReal_sInf_range_eq_iInf (fun i ↦ ratioInf_nonneg (seq.nonneg i))]
  refine le_iInf fun i ↦ ?_; rw [← eratioInf_eq_ofReal_ratioInf (seq.nonneg i)]
  exact (mul_le_mul' (by rw [eratioInf_eq_ofReal_ratioInf (seq.nonneg i)]; exact iInf_le _ i)
    (by rw [eratioInf_eq_ofReal_ratioInf (seq.nonneg i)]; exact iInf_le _ i)).trans
    (eratioInf_splice_ge (-(n : ℤ)) ((i + j : ℕ) : ℤ) (seq.pos i))
end SpecSeqVariations

/-! ### Uniform convergence and variation bound for `V.gLimit` -/

section TheoremG

section PiSetAux
variable {S : Type*} [Fintype S] [MeasurableSpace S]

private lemma piSet_le_one' (V : Specification ℤ S) {Λ : Finset ℤ} (hΛ : Λ.Nonempty)
    (E : Set (ℤ → S)) (x : ℤ → S) : V.piSet Λ E x ≤ 1 := by
  rw [V.piSet_apply, V.piEval_apply]
  exact (sumOutside_mono Λ x fun y ↦ by by_cases hy : y ∈ E <;> simp [hy, V.nonneg Λ y]).trans_eq
    (V.sum_eq_one Λ x hΛ)
private lemma piSet_cylinder_pos (V : Specification ℤ S) (hpos : V.IsPositive)
    {K Λ : Finset ℤ} (hKΛ : K ⊆ Λ) (hΛ : Λ.Nonempty) (z x : ℤ → S) :
    0 < V.piSet Λ (cylinder K z) x := by
  rw [V.piSet_apply, V.piEval_apply, sumOutside_eq_sum_patch]
  have hmem : patch Λ x (Λ.restrict z) ∈ cylinder K z :=
    SymbolicDynamics.FullShift.mem_cylinder.mpr fun _ hi ↦ by rw [patch_of_mem (hKΛ hi)]; rfl
  exact lt_of_lt_of_le (by simp [hmem, (V.isPositive_iff).mp hpos Λ _ hΛ])
    (Finset.single_le_sum
      (f := fun ζ : Λ → S ↦ V.phi Λ (patch Λ x ζ) * (cylinder K z).indicator 1 (patch Λ x ζ))
      (fun _ _ ↦ mul_nonneg (V.nonneg Λ _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (Finset.mem_univ (Λ.restrict z)))
private lemma piSet_tower_eq (V : Specification ℤ S) {K Λ : Finset ℤ}
    (hK : K.Nonempty) (hKΛ : K ⊆ Λ) (E : Set (ℤ → S)) (x : ℤ → S) :
    V.piSet Λ E x = sumOutside (Λ \ K) x (fun w ↦ sumOutside K w (V.phi Λ) * V.piSet K E w) := by
  rw [V.piSet_apply, V.piEval_apply, sumOutside_subset_eq hKΛ x,
    sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [V.piSet_apply, V.piEval_apply, ← sumOutside_mul_left,
    sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
  exact Finset.sum_congr rfl fun ζ _ ↦ by
    rw [V.consistent hK hKΛ (patch K _ ζ),
      sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl K _ ζ) (V.phi Λ)]; ring
private lemma continuous_piSet_Icc_zero [TopologicalSpace S] (V : Specification ℤ S)
    (hcont : V.IsContinuous) (m : ℕ) :
    Continuous fun x : ℤ → S ↦
      V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) x) x := by
  let Λ : Finset ℤ := Finset.Icc (0 : ℤ) (m : ℤ)
  have h0Λ : ({0} : Finset ℤ) ⊆ Λ :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩)
  rw [show (fun x : ℤ → S ↦ V.piSet Λ (cylinder ({0} : Finset ℤ) x) x) =
      fun x : ℤ → S ↦ sumOutside (Λ \ {0}) x (V.phi Λ) from funext fun x ↦ by
    rw [V.piSet_apply, V.piEval_apply, sumOutside_subset_eq Finset.sdiff_subset x,
      Finset.sdiff_sdiff_eq_self h0Λ, sumOutside_eq_sum_patch,
      Finset.sum_eq_single (({0} : Finset ℤ).restrict x)]
    · rw [patch_restrict, sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [SymbolicDynamics.FullShift.mem_cylinder.mpr fun _ hi ↦
          patch_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 hi]
    · intro ζ _ hne; rw [sumOutside_eq_sum_patch]
      refine Finset.sum_eq_zero fun η _ ↦ by
        simp [show patch (Λ \ {0}) (patch {0} x ζ) η ∉ cylinder ({0} : Finset ℤ) x from fun hm ↦
          hne <| funext fun i ↦ by
            have h1 := SymbolicDynamics.FullShift.mem_cylinder.mp hm i.1 i.2
            rw [patch_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 i.2, patch_of_mem i.2] at h1
            simpa [Finset.restrict_def] using h1]
    · exact fun h ↦ absurd (Finset.mem_univ _) h]
  exact continuous_sumOutside (Λ \ {0}) ((V.isContinuous_iff).mp hcont Λ
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩⟩)
end PiSetAux

private lemma tendsto_rbPartialSum_div_sq_of_eq_top {v : ℕ → ℝ} (hv_nn : ∀ k, 0 ≤ v k)
    (hdiv : (∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (v j)) = ⊤) :
    Tendsto (fun m : ℕ ↦ (rbPartialSum v m / (1 + rbPartialSum v m)) ^ 2) atTop (𝓝 1) := by
  have hof : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (rbPartialSum v m)) atTop (𝓝 ⊤) := by
    have hterm : ∀ m : ℕ, ENNReal.ofReal (rbPartialSum v m) =
        ∑ k ∈ Finset.range (m + 1), ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (v j) := fun m ↦ by
      rw [rbPartialSum_def,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ hv_nn j]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hv_nn j
    simp_rw [hterm, ← hdiv]; exact (ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)
  have hS : Tendsto (rbPartialSum v) atTop atTop := Filter.tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hof.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := M))))
    refine ⟨N, fun m hm ↦ (le_or_gt M 0).elim (fun h ↦ h.trans (rbPartialSum_nonneg hv_nn m))
      fun _ ↦ ((ENNReal.ofReal_lt_ofReal_iff (by
        by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (rbPartialSum_nonneg hv_nn m)
        have hlt := hN m hm; rw [h0, ENNReal.ofReal_zero] at hlt
        exact not_lt_of_ge zero_le hlt)).mp (hN m hm)).le⟩
  simpa using ((by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_inv_atTop_zero.comp hS)).inv₀ (by norm_num) :
    Tendsto (fun m : ℕ ↦ (1 + (rbPartialSum v m)⁻¹)⁻¹) atTop (𝓝 1)).congr' <| by
    filter_upwards [hS.eventually_gt_atTop 0] with m hm
    field_simp [hm.ne', (show 1 + rbPartialSum v m ≠ 0 by linarith)]; ring).pow 2

private lemma one_add_inv_sq_eq_ofReal {r : ℝ≥0∞} (h0 : r ≠ 0) (htop : r ≠ ⊤) :
    (1 + r⁻¹) ^ 2 = ENNReal.ofReal ((1 + (r.toReal)⁻¹) ^ 2) := by
  have hr : 0 < r.toReal := ENNReal.toReal_pos h0 htop
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal htop]

section TheoremGMain
variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
  (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
  (hshift : V.IsShiftInvariant) (seq : SpecSeq ℤ S)
  (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) (hfor : seq.IsFor V)
  (hdiv : (∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (sInf (Set.range fun i : ℕ ↦
    ratioInf (Set.Iic ((i + j : ℕ) : ℤ)) (seq.f i)))) = ⊤)
include hpos hcont hshift hΛ hfor hdiv

/-- If the cumulative-product variation series of a `[0, n]` specification sequence diverges, then
$\pi_{[0,n]}^{\mathcal{V}}([x]_{\{0\}} \mid x)$ converges uniformly to a positive continuous
`g`-function `V.gLimit` whose `g`-chains coincide with the Gibbs states of `V` and whose variation
satisfies $r_{[-n,0]}(g_{\mathcal{V}}) \le (1 + R_n^{-1})^2$. -/
theorem thm_g :
    TendstoUniformly (fun (n : ℕ) (x : ℤ → S) ↦
        V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x) V.gLimit atTop ∧
      IsGFunction V.gLimit ∧ (∀ x, 0 < V.gLimit x) ∧ Continuous V.gLimit ∧
      (∀ μ : Measure (ℤ → S), V.IsGibbsState μ ↔ IsGChain V.gLimit μ) ∧
      ∀ n : ℕ, eratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit ≤ (1 + (specSeqR seq n)⁻¹) ^ 2 := by
  obtain ⟨L, hL_tend, hL_liminf⟩ := prop_rb_repaired_zero seq hΛ (Subset.rfl : Set.Iio (0 : ℤ) ⊆ _)
  rw [tendsto_nhds_unique hL_tend (tendsto_rbPartialSum_div_sq_of_eq_top
    (specSeqLowerVar_nonneg seq _) (by simpa only [specSeqLowerVar_def, Iio_zero_union_Icc_nat]
      using hdiv))] at hL_liminf
  have hosc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x y : ℤ → S, agreeOn (Set.Iio (0 : ℤ)) x y →
      |V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) x) x -
       V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) x) y| ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : (1 - ε : ℝ) < 1)) hL_liminf))
    refine ⟨N, fun m hm x y hxy ↦ ?_⟩
    have hbd : ∀ u w : ℤ → S, agreeOn (Set.Iio (0 : ℤ)) u w →
        1 - ε ≤ rhoAt seq 0 m 0 u w * rhoAt seq 0 m 0 w u := fun u w huw ↦
      (EReal.coe_lt_coe_iff.mp (hN m hm)).le.trans (csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦
        hr ▸ mul_nonneg (rhoAt_nonneg _ _ _ _ _ _) (rhoAt_nonneg _ _ _ _ _ _)⟩ ⟨u, w, huw, rfl⟩)
    let Λm := Finset.Icc (0 : ℤ) (m : ℤ)
    have hΛm : Λm.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩⟩
    have h0Λ : ({0} : Finset ℤ) ⊆ Λm :=
      Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩)
    have hpx_pos := piSet_cylinder_pos V hpos h0Λ hΛm x x
    have hpy_pos := piSet_cylinder_pos V hpos h0Λ hΛm x y
    have hpx_le1 := piSet_le_one' V hΛm (cylinder ({0} : Finset ℤ) x) x
    have hpy_le1 := piSet_le_one' V hΛm (cylinder ({0} : Finset ℤ) x) y
    have h1 := (le_div_iff₀ hpy_pos).mp ((hbd x y hxy).trans (rhoAt_mul_le_piSet_div hfor hΛ m x y))
    let y' := updateCoord y 0 (x 0)
    have h2 : (1 - ε) * V.piSet Λm (cylinder ({0} : Finset ℤ) x) x ≤
        V.piSet Λm (cylinder ({0} : Finset ℤ) x) y := by
      have h := (hbd y' x (agreeOn_iff.mpr fun i hi ↦ by
        dsimp only [y']; rw [updateCoord_of_ne (by simp only [Set.mem_Iio] at hi; omega)]
        exact (agreeOn_iff.mp hxy i hi).symm)).trans (rhoAt_mul_le_piSet_div hfor hΛ m y' x)
      rw [show cylinder ({0} : Finset ℤ) y' = cylinder ({0} : Finset ℤ) x by
        ext z; simp only [SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_singleton]
        exact forall_congr' fun _ ↦ imp_congr_right fun hi ↦ by subst hi; simp [y'],
        show V.piSet Λm (cylinder ({0} : Finset ℤ) x) y' =
            V.piSet Λm (cylinder ({0} : Finset ℤ) x) y by
          rw [V.piSet_apply, V.piEval_apply, V.piSet_apply, V.piEval_apply]
          exact sumOutside_eq_of_agreeOn_compl (agreeOn_mono (fun i hi ↦ by
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, Set.mem_singleton_iff,
              Λm] at hi ⊢; omega) (agreeOn_updateCoord_compl y 0 (x 0))) _] at h
      exact (le_div_iff₀ hpx_pos).mp h
    rw [abs_le]; constructor <;> nlinarith
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ m, ∀ x : ℤ → S,
      |V.piSet (Finset.Icc (0 : ℤ) (k : ℤ)) (cylinder ({0} : Finset ℤ) x) x -
       V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) x) x| ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hosc ε hε; refine ⟨N, fun m hm k hmk x ↦ ?_⟩
    let Λm := Finset.Icc (0 : ℤ) (m : ℤ); let Λk := Finset.Icc (0 : ℤ) (k : ℤ)
    have hΛm : Λm.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩⟩
    have hsub : Λm ⊆ Λk := Finset.Icc_subset_Icc le_rfl (by omega)
    have hwsum : sumOutside (Λk \ Λm) x (fun w ↦ sumOutside Λm w (V.phi Λk)) = 1 := by
      rw [← sumOutside_subset_eq hsub x (V.phi Λk)]
      exact V.sum_eq_one Λk x ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg k⟩⟩
    let E := cylinder ({0} : Finset ℤ) x
    rw [show V.piSet Λk E x - V.piSet Λm E x = ∑ ζ : (Λk \ Λm : Finset ℤ) → S,
        sumOutside Λm (patch (Λk \ Λm) x ζ) (V.phi Λk) *
          (V.piSet Λm E (patch (Λk \ Λm) x ζ) - V.piSet Λm E x) by
      rw [piSet_tower_eq V hΛm hsub _ x]
      conv_lhs => rw [show V.piSet Λm E x = sumOutside (Λk \ Λm) x
        (fun w ↦ sumOutside Λm w (V.phi Λk) * V.piSet Λm E x) by
          rw [sumOutside_mul_right, hwsum, one_mul]]
      rw [sumOutside_eq_sum_patch, sumOutside_eq_sum_patch, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun ζ ↦ sumOutside Λm (patch (Λk \ Λm) x ζ) (V.phi Λk) * ε)
        fun ζ _ ↦ by
          rw [abs_mul, abs_of_nonneg (sumOutside_nonneg Λm _ (V.nonneg Λk)), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hN m hm x _ (agreeOn_iff.mpr fun i hi ↦
            (patch_of_notMem (by simp only [Finset.mem_sdiff, Finset.mem_Icc, Λk, Λm]
                                 simp only [Set.mem_Iio] at hi; omega)).symm))
            (sumOutside_nonneg Λm _ (V.nonneg Λk))).trans_eq <| by
      rw [← Finset.sum_mul, ← sumOutside_eq_sum_patch (Λ := Λk \ Λm) (x := x)
        (g := fun w ↦ sumOutside Λm w (V.phi Λk)), hwsum, one_mul]
  have hlim : ∀ x : ℤ → S, Tendsto (fun n : ℕ ↦
      V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x)
      atTop (𝓝 (V.gLimit x)) := fun x ↦ by
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε); refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [Real.dist_eq]; rcases le_total m k with hmk | hkm
      · rw [abs_sub_comm]; exact (hN m hm k hmk x).trans_lt (half_lt_self hε)
      · exact (hN k hk m hkm x).trans_lt (half_lt_self hε)
    rwa [V.gLimit_eq_of_tendsto hg]
  have hunif : TendstoUniformly (fun (n : ℕ) (x : ℤ → S) ↦
      V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x) V.gLimit atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε; obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm x; rw [Real.dist_eq]
    exact (le_of_tendsto (((hlim x).sub tendsto_const_nhds).abs)
      (Filter.eventually_ge_atTop m |>.mono fun k hmk ↦ hN m hm k hmk x)).trans_lt (half_lt_self hε)
  have hg_cont : Continuous V.gLimit := hunif.continuous
    (Filter.Eventually.of_forall fun m ↦ continuous_piSet_Icc_zero V hcont m).frequently
  obtain ⟨hg, hg_pos, -, hgibbs⟩ := prop_g V hpos hcont hshift V.gLimit hg_cont hlim
  have hvar : ∀ n : ℕ, eratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit ≤
      (1 + (specSeqR seq n)⁻¹) ^ 2 := fun n ↦ by
    by_cases hR0 : specSeqR seq n = 0; · simp [hR0]
    let A : Set ℤ := Set.Icc (-(n : ℤ)) (-1)
    have hA : A ⊆ Set.Iio (0 : ℤ) := fun i hi ↦ by
      simp only [A, Set.mem_Icc, Set.mem_Iio] at hi ⊢; omega
    obtain ⟨Ln, hLn_tend, hLn_liminf⟩ := prop_rb_repaired_zero seq hΛ hA
    have hLn_le : ∀ x y : ℤ → S, agreeOn (Set.Icc (-(n : ℤ)) 0) x y →
        Ln ≤ V.gLimit x / V.gLimit y := fun x y hxy ↦ by
      have hcyl : cylinder ({0} : Finset ℤ) x = cylinder ({0} : Finset ℤ) y := by
        ext z; simp only [SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_singleton]
        exact forall_congr' fun _ ↦ imp_congr_right fun hi ↦ by
          subst hi; rw [agreeOn_iff.mp hxy 0 ⟨by omega, le_rfl⟩]
      have hquot : Tendsto (fun m : ℕ ↦
          ((V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) x) x /
            V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) y) y : ℝ) : EReal))
          atTop (𝓝 ((V.gLimit x / V.gLimit y : ℝ) : EReal)) :=
        (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
          ((hlim x).div (hlim y) (hg_pos y).ne')
      have hle : Filter.liminf (fun m ↦ ((sInf {r : ℝ | ∃ u w, agreeOn A u w ∧
          r = rhoAt seq 0 m 0 u w * rhoAt seq 0 m 0 w u} : ℝ) : EReal)) atTop ≤
          Filter.liminf (fun m : ℕ ↦
            ((V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) x) x /
              V.piSet (Finset.Icc (0 : ℤ) (m : ℤ)) (cylinder ({0} : Finset ℤ) y) y : ℝ) : EReal))
            atTop := Filter.liminf_le_liminf <| Filter.Eventually.of_forall fun m ↦
        EReal.coe_le_coe_iff.mpr <| by
          rw [← hcyl]
          exact (csInf_le (s := {r : ℝ | ∃ u w, agreeOn A u w ∧
            r = rhoAt seq 0 m 0 u w * rhoAt seq 0 m 0 w u})
            ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ mul_nonneg (rhoAt_nonneg _ _ _ _ _ _)
              (rhoAt_nonneg _ _ _ _ _ _)⟩
            ⟨x, y, agreeOn_mono (Set.Icc_subset_Icc le_rfl (by norm_num)) hxy, rfl⟩).trans
            (rhoAt_mul_le_piSet_div hfor hΛ m x y)
      exact EReal.coe_le_coe_iff.mp (hLn_liminf.trans (hle.trans_eq hquot.liminf_eq))
    by_cases hRtop : specSeqR seq n = ⊤
    · have hLn1 : Ln = 1 := tendsto_nhds_unique hLn_tend
        (tendsto_rbPartialSum_div_sq_of_eq_top (specSeqLowerVar_nonneg seq A) (by
          simpa only [A, specSeqLowerVar_def, Icc_neg_union_Icc_nat, ← specSeqR_def] using hRtop))
      rw [hRtop, ENNReal.inv_top, add_zero, one_pow]
      exact eratioSup_le fun x y hxy ↦ (ENNReal.ofReal_le_ofReal ((div_le_one (hg_pos y)).mpr
        ((one_le_div (hg_pos x)).mp (hLn1 ▸ hLn_le y x (agreeOn_symm hxy))))).trans_eq
        ENNReal.ofReal_one
    · have hR_pos : 0 < (specSeqR seq n).toReal := ENNReal.toReal_pos hR0 hRtop
      have hS_tend : Tendsto (rbPartialSum (specSeqLowerVar seq A)) atTop
          (𝓝 (specSeqR seq n).toReal) := ((ENNReal.continuousAt_toReal hRtop).tendsto.comp
        (tendsto_ofReal_rbPartialSum_specSeqR seq n)).congr fun m ↦
          ENNReal.toReal_ofReal (rbPartialSum_nonneg (specSeqLowerVar_nonneg seq A) m)
      have hLn_val : Ln = ((specSeqR seq n).toReal / (1 + (specSeqR seq n).toReal)) ^ 2 :=
        tendsto_nhds_unique hLn_tend
          ((hS_tend.div ((tendsto_const_nhds (x := (1 : ℝ))).add hS_tend) (by linarith)).pow 2)
      rw [one_add_inv_sq_eq_ofReal hR0 hRtop]
      refine eratioSup_le_ofReal fun x y hxy ↦ ?_
      rw [show (1 + ((specSeqR seq n).toReal)⁻¹) ^ 2 = Ln⁻¹ by
        rw [hLn_val]; field_simp [hR_pos.ne', (show 1 + (specSeqR seq n).toReal ≠ 0 by linarith)]
        ring, ← inv_div (V.gLimit y) (V.gLimit x)]
      exact inv_anti₀ (by rw [hLn_val]; positivity) (hLn_le y x (agreeOn_symm hxy))
  exact ⟨hunif, hg, hg_pos, hg_cont, hgibbs, hvar⟩

/-- Logarithmic variation bound in $\mathbb{R}_{\ge 0}^\infty$:
$\log^+ r_{[-n,0]}(g_{\mathcal{V}}) \le 2 R_n^{-1}$. -/
theorem posLog_eratioSup_gLimit_le (n : ℕ) :
    posLog (eratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit) ≤ 2 * (specSeqR seq n)⁻¹ := by
  have hvar := (thm_g V hpos hcont hshift seq hΛ hfor hdiv).2.2.2.2.2 n
  by_cases hR0 : specSeqR seq n = 0
  · rw [hR0, ENNReal.inv_zero, ENNReal.mul_top (by norm_num)]; exact le_top
  by_cases hRtop : specSeqR seq n = ⊤
  · rw [hRtop, ENNReal.inv_top, add_zero, one_pow] at hvar
    rw [hRtop, ENNReal.inv_top, mul_zero]; exact (posLog_mono hvar).trans_eq posLog_one
  have hR_pos : 0 < (specSeqR seq n).toReal := ENNReal.toReal_pos hR0 hRtop
  calc posLog (eratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit)
      ≤ posLog ((1 + (specSeqR seq n)⁻¹) ^ 2) := posLog_mono hvar
    _ = ENNReal.ofReal (Real.log ((1 + ((specSeqR seq n).toReal)⁻¹) ^ 2)) := by
        rw [one_add_inv_sq_eq_ofReal hR0 hRtop,
          posLog_ofReal_of_one_le (by have := inv_pos.mpr hR_pos; nlinarith)]
    _ ≤ ENNReal.ofReal (2 * ((specSeqR seq n).toReal)⁻¹) := ENNReal.ofReal_le_ofReal <| by
        rw [Real.log_pow, Nat.cast_ofNat]
        have hpos1 : 0 < 1 + ((specSeqR seq n).toReal)⁻¹ := by positivity
        linarith [Real.log_le_sub_one_of_pos hpos1]
    _ = 2 * (specSeqR seq n)⁻¹ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_inv_of_pos hR_pos, ENNReal.ofReal_toReal hRtop]

/-- Real-valued logarithmic variation bound when `specSeqR seq n ≠ 0`. -/
theorem log_ratioSup_gLimit_le {n : ℕ} (hR0 : specSeqR seq n ≠ 0) :
    Real.log (ratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit) ≤ 2 * ((specSeqR seq n)⁻¹).toReal := by
  obtain ⟨-, -, hg_pos, hg_cont, -, -⟩ := thm_g V hpos hcont hshift seq hΛ hfor hdiv
  have hbound := posLog_eratioSup_gLimit_le V hpos hcont hshift seq hΛ hfor hdiv n
  rw [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hg_pos hg_cont),
    posLog_ofReal_of_one_le (one_le_ratioSup_of_continuous _ hg_pos hg_cont),
    ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr hR0))]
    at hbound
  simpa [ENNReal.toReal_mul] using (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbound
end TheoremGMain
end TheoremG

/-! ### Elementary Abelian Gamma lower bound and asymptotic variation estimate -/

section LemmaG

/-- Elementary Abelian Gamma lower bound: if $a_k \ge c k^{\alpha - 1}$ for $k \ge N \ge 1$ with
$0 < \alpha \le 1$ and $c > 0$, then for every $\delta > 0$,
$(\Gamma(\alpha) - \delta) c \le s^\alpha \sum_{k=0}^\infty a_k e^{-s k}$ for all sufficiently
small $s > 0$. -/
theorem abelian_gamma_lower_bound {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_ge : ∀ k, N ≤ k → c * (k : ℝ) ^ (α - 1) ≤ a k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Set.Ioo 0 s₀,
      ENNReal.ofReal ((Real.Gamma α - δ) * c) ≤
        ENNReal.ofReal (s ^ α) * ∑' k : ℕ, ENNReal.ofReal (a k * Real.exp (-s * (k : ℝ))) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ (α - 1)
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := Real.GammaIntegral_convergent hα0
  have htend_Ioi : Tendsto (fun t : ℝ ↦ ∫ u in Set.Ioi t, g u) (𝓝[>] 0) (𝓝 (Real.Gamma α)) := by
    rw [Real.Gamma_eq_integral hα0]
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun t u ↦ (Set.Ioi t).indicator g u) (fun u ↦ ‖g u‖)
      (Filter.Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun u ↦ by
        by_cases hu : u ∈ Set.Ioi t <;> simp [hu]) hg_int.norm
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsGT (Set.mem_Ioi.mp hu)] with t ht
        simp [g, Set.mem_Ioi.mpr ht.2])).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp ht).le)]
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend_Ioi (Ioi_mem_nhds (by linarith : Real.Gamma α - δ < Real.Gamma α)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨t₀ / (N : ℝ), div_pos ht₀_pos hN_pos, fun s ⟨hs0, hst⟩ ↦ ?_⟩
  have hsN_pos : 0 < s * (N : ℝ) := mul_pos hs0 hN_pos
  have hball : s * (N : ℝ) ∈ Metric.ball 0 t₀ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs0, abs_of_pos hsN_pos] using
      (lt_div_iff₀ hN_pos).mp hst
  have hgamma_le : Real.Gamma α - δ ≤ ∫ u in Set.Ioi (s * (N : ℝ)), g u :=
    (Set.mem_Ioi.mp (ht₀ ⟨hball, hsN_pos⟩)).le
  have hstep : ∀ M : ℕ, N ≤ M → ENNReal.ofReal (c * ∫ u in (s * (N : ℝ))..(s * (M : ℝ)), g u) ≤
      ENNReal.ofReal (s ^ α) * ∑' k : ℕ, ENNReal.ofReal (a k * Real.exp (-s * (k : ℝ))) := by
    intro M hNM
    let f : ℝ → ℝ := fun x ↦ Real.exp (-s * x) * x ^ (α - 1)
    have hf_cont : ∀ k, N ≤ k → k < M →
        ContinuousOn f (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun k hkN _ ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl <| by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          exact ((Nat.cast_pos.mpr (by omega : 0 < k) : (0 : ℝ) < k).trans_le hx.1).ne')
    have hsub_eq : ∫ u in (s * (N : ℝ))..(s * (M : ℝ)), g u =
        s ^ α * ∫ x in (N : ℝ)..(M : ℝ), f x := by
      rw [← intervalIntegral.mul_integral_comp_mul_left, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hNM)] at hx
      dsimp only [g, f]; rw [Real.mul_rpow hs0.le (hN_pos.trans_le hx.1).le, neg_mul]
      have hpow : s * s ^ (α - 1) = s ^ α := by
        rw [mul_comm, ← Real.rpow_add_one hs0.ne', sub_add_cancel]
      linear_combination (Real.exp (-(s * x)) * x ^ (α - 1)) * hpow
    have hint_le : ∫ x in (N : ℝ)..(M : ℝ), f x ≤
        ∑ k ∈ Finset.Ico N M, (k : ℝ) ^ (α - 1) * Real.exp (-s * (k : ℝ)) := by
      rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hNM
        (a := fun k : ℕ ↦ (k : ℝ)) fun k hk ↦ (hf_cont k hk.1 hk.2).intervalIntegrable]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
      refine (intervalIntegral.integral_mono_on
        (g := fun _ ↦ (k : ℝ) ^ (α - 1) * Real.exp (-s * (k : ℝ))) (by push_cast; linarith)
        (hf_cont k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2).intervalIntegrable
        intervalIntegrable_const fun x hx ↦ by
          rw [mul_comm ((k : ℝ) ^ (α - 1))]
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.1]))
            (Real.rpow_le_rpow_of_nonpos hkp hx.1 (by linarith))
            (Real.rpow_nonneg (hkp.trans_le hx.1).le _) (Real.exp_pos _).le).trans_eq ?_
      rw [intervalIntegral.integral_const]; push_cast; ring
    have hreal_le : c * ∫ u in (s * (N : ℝ))..(s * (M : ℝ)), g u ≤
        s ^ α * ∑ k ∈ Finset.Ico N M, a k * Real.exp (-s * (k : ℝ)) := by
      rw [hsub_eq, ← mul_assoc, mul_comm c (s ^ α), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hint_le hc.le).trans ?_)
        (Real.rpow_nonneg hs0.le _)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (ha_ge k (Finset.mem_Ico.mp hk).1) (Real.exp_pos _).le
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans <| by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (ha_nn k) (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (sum_le_tsum (Finset.Ico N M)) zero_le
  exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans <|
    le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (s * (N : ℝ))
        (hg_int.mono_set (Set.Ioi_subset_Ioi hsN_pos.le))
        (Filter.Tendsto.const_mul_atTop hs0 tendsto_natCast_atTop_atTop)).const_mul c))
      (Filter.eventually_ge_atTop N |>.mono hstep)

private lemma prod_inv_specSeqRightSup {S : Type*} [Nonempty S] [MeasurableSpace S]
    (seq : SpecSeq ℤ S) (k : ℕ) :
    (∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j)⁻¹ =
      ∏ j ∈ Finset.range (k + 1), (specSeqRightSup seq j)⁻¹ :=
  ENNReal.prod_inv_distrib fun i _ _ _ _ ↦
    Or.inl (lt_of_lt_of_le zero_lt_one (one_le_specSeqRightSup seq i)).ne'

private lemma inv_mul_rpow_le_toReal_prod_inv {S : Type*} [Nonempty S] [MeasurableSpace S]
    (seq : SpecSeq ℤ S) {α K' : ℝ} (hK' : 0 < K') {k : ℕ}
    (hprod : ENNReal.ofReal ((k : ℝ) ^ (α - 1)) *
      ∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j < ENNReal.ofReal K') :
    K'⁻¹ * (k : ℝ) ^ (α - 1) ≤ ((∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j)⁻¹).toReal := by
  have hbk : ENNReal.ofReal (K'⁻¹ * (k : ℝ) ^ (α - 1)) ≤
      (∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j)⁻¹ := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hK',
      ENNReal.le_inv_iff_mul_le, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod.le zero_le).trans_eq
      (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK').ne' ENNReal.ofReal_ne_top)
  have hb_ne : (∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j)⁻¹ ≠ ⊤ := by
    rw [prod_inv_specSeqRightSup]
    exact ((Finset.prod_le_one fun j _ ↦
      ENNReal.inv_le_one.mpr (one_le_specSeqRightSup seq j)).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_toReal hb_ne] at hbk
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbk

/-- An upper bound on the power-weighted product of `specSeqRightSup` implies divergence of the
cumulative-product variation series required by `thm_g`. -/
theorem hdiv_of_hyp2b {S : Type*} [Nonempty S] [MeasurableSpace S] (seq : SpecSeq ℤ S)
    {α K : ℝ} (hα0 : 0 < α) (hK : 0 < K)
    (h2b : Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (α - 1)) * ∏ i ∈ Finset.range (n + 1), specSeqRightSup seq i)
      atTop ≤ ENNReal.ofReal K) :
    (∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (sInf (Set.range fun i : ℕ ↦
      ratioInf (Set.Iic ((i + j : ℕ) : ℤ)) (seq.f i)))) = ⊤ := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
    (h2b.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith : K < K + 1))))
  let b : ℕ → ℝ≥0∞ := fun k ↦ (∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j)⁻¹
  simp_rw [show ∀ k : ℕ, ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal (sInf (Set.range fun i : ℕ ↦
      ratioInf (Set.Iic ((i + j : ℕ) : ℤ)) (seq.f i))) = b k from fun k ↦ by
    dsimp only [b]; rw [prod_inv_specSeqRightSup]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← specSeqLowerVar_Iio_zero_eq, ofReal_specSeqLowerVar_Iio_zero]]
  by_contra hne
  have hsum_pow : Summable fun k : ℕ ↦ (K + 1)⁻¹ * (k : ℝ) ^ (α - 1) :=
    (summable_nat_add_iff (max N₀ 1)).mp (((summable_nat_add_iff (max N₀ 1)).mpr
      (ENNReal.summable_toReal hne)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
        inv_mul_rpow_le_toReal_prod_inv seq (by linarith)
          (hN₀ (k + max N₀ 1) (le_trans (le_max_left _ _) (Nat.le_add_left _ k))))
  exact (not_lt.mpr (by linarith : (-1 : ℝ) ≤ α - 1)) (Real.summable_nat_rpow.mp <|
    (hsum_pow.mul_left (K + 1)).congr fun _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul])

section AsymptoticBounds
variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
  (V : Specification ℤ S) (hpos : V.IsPositive) (hcont : V.IsContinuous)
  (hshift : V.IsShiftInvariant) (seq : SpecSeq ℤ S)
  (hΛ : ∀ n, seq.Λ n = Finset.Icc (0 : ℤ) (n : ℤ)) (hfor : seq.IsFor V)
  {α K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 < K)
  (h2b : Filter.limsup (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ (α - 1)) * ∏ i ∈ Finset.range (n + 1), specSeqRightSup seq i)
    atTop ≤ ENNReal.ofReal K)
include hpos hcont hshift hΛ hfor hα0 hα1 hK h2b

/-- Multiplicative asymptotic variation estimate for `V.gLimit` in terms of `specSeqLeftSup`. -/
theorem lem_g_eventually_le :
    TendstoUniformly (fun (n : ℕ) (x : ℤ → S) ↦
        V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x) V.gLimit atTop ∧
      IsGFunction V.gLimit ∧ (∀ x, 0 < V.gLimit x) ∧ Continuous V.gLimit ∧
      (∀ μ : Measure (ℤ → S), V.IsGibbsState μ ↔ IsGChain V.gLimit μ) ∧
      ∀ C : ℝ, 2 * (Real.Gamma α)⁻¹ * K < C →
        ∀ᶠ n : ℕ in atTop, posLog (eratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit) ≤
          ENNReal.ofReal C * (posLog (specSeqLeftSup seq n)) ^ α := by
  have hdiv := hdiv_of_hyp2b seq hα0 hK h2b
  obtain ⟨hunif, hg, hg_pos, hg_cont, hgibbs, -⟩ := thm_g V hpos hcont hshift seq hΛ hfor hdiv
  refine ⟨hunif, hg, hg_pos, hg_cont, hgibbs, fun C hC ↦ ?_⟩
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hC_pos : 0 < C := lt_trans (by positivity) hC
  let u : ℕ → ℝ≥0∞ := specSeqLeftSup seq; let L : ℝ≥0∞ := ⨅ n : ℕ, u n
  have hL_ge : 1 ≤ L := le_iInf (one_le_specSeqLeftSup seq)
  have hu_tend : Tendsto u atTop (𝓝 L) := tendsto_atTop_iInf (specSeqLeftSup_antitone seq)
  rcases hL_ge.eq_or_lt with hL1 | hLgt
  · rw [← hL1] at hu_tend
    have hK_lt_half : K < C * Real.Gamma α / 2 := by
      have : 2 * K = 2 * (Real.Gamma α)⁻¹ * K * Real.Gamma α := by field_simp [hGamma_pos.ne']
      linarith [mul_lt_mul_of_pos_right hC hGamma_pos]
    let K' : ℝ := (K + C * Real.Gamma α / 2) / 2
    have hKK' : K < K' := by dsimp only [K']; linarith
    have hK'_pos : 0 < K' := hK.trans hKK'
    let M : ℝ := 2 * K' / C; have hM_pos : 0 < M := by positivity
    have hM_lt : M < Real.Gamma α := (div_lt_iff₀ hC_pos).mpr (by dsimp only [K']; linarith)
    let δ : ℝ := (Real.Gamma α - M) / 2
    have hGδ_gt : M < Real.Gamma α - δ := by dsimp only [δ]; linarith
    have hGδ_pos : 0 < Real.Gamma α - δ := hM_pos.trans hGδ_gt
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
      (h2b.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hK'_pos).mpr hKK')))
    let b : ℕ → ℝ≥0∞ := fun k ↦ (∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j)⁻¹
    let a : ℕ → ℝ := fun k ↦ (b k).toReal
    have ha_ofReal : ∀ k, ENNReal.ofReal (a k) = b k := fun k ↦ ENNReal.ofReal_toReal <| by
      dsimp only [b]; rw [prod_inv_specSeqRightSup]
      exact ((Finset.prod_le_one fun j _ ↦ ENNReal.inv_le_one.mpr
        (one_le_specSeqRightSup seq j)).trans_lt ENNReal.one_lt_top).ne
    obtain ⟨s₁, hs₁_pos, hs₁⟩ := abelian_gamma_lower_bound hα0 hα1 (inv_pos.mpr hK'_pos)
      (le_max_right N₀ 1) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun k hk ↦ inv_mul_rpow_le_toReal_prod_inv seq hK'_pos
        (hN₀ k (le_trans (le_max_left _ _) hk)))
      (show 0 < δ by dsimp only [δ]; linarith)
    let s₂ : ℝ := min s₁ (Real.log ((Real.Gamma α - δ) / M))
    have hs₂_pos : 0 < s₂ := lt_min hs₁_pos (Real.log_pos ((one_lt_div hM_pos).mpr hGδ_gt))
    filter_upwards [hu_tend.eventually (Iio_mem_nhds (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.mpr hs₂_pos)))]
      with n hn
    by_cases hu1 : u n = 1
    · have hRtop : specSeqR seq n = ⊤ := eq_top_iff.mpr <|
        (hdiv.symm.trans (tsum_congr fun _ ↦ by
          rw [show specSeqLeftSup seq n = 1 from hu1, inv_one, one_pow, mul_one]
          exact Finset.prod_congr rfl fun j _ ↦ by
            rw [← specSeqLowerVar_Iio_zero_eq, ofReal_specSeqLowerVar_Iio_zero])).le.trans
          (tsum_prod_inv_specSeqRightSup_mul_pow_le_specSeqR seq n)
      have h0 := posLog_eratioSup_gLimit_le V hpos hcont hshift seq hΛ hfor hdiv n
      rw [hRtop, ENNReal.inv_top, mul_zero] at h0; exact h0.trans zero_le
    · have hu_ne_top : u n ≠ ⊤ := (hn.trans ENNReal.ofReal_lt_top).ne
      have hu_gt1 : 1 < (u n).toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hu_ne_top).mpr
          (lt_of_le_of_ne (one_le_specSeqLeftSup seq n) (Ne.symm hu1))
      let s : ℝ := Real.log (u n).toReal; have hs_pos : 0 < s := Real.log_pos hu_gt1
      have hs_lt_s₂ : s < s₂ := by
        have h := (ENNReal.toReal_lt_toReal hu_ne_top ENNReal.ofReal_ne_top).mpr hn
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
        rw [← Real.log_exp s₂]; exact Real.log_lt_log (zero_lt_one.trans hu_gt1) h
      have hposLog_pow : (posLog (u n)) ^ α = ENNReal.ofReal (s ^ α) := by
        rw [posLog_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu_ne_top,
          ENNReal.ofReal_rpow_of_pos hs_pos]
      have hR_ge : ENNReal.ofReal (Real.exp (-s)) *
          (∑' k : ℕ, ENNReal.ofReal (a k * Real.exp (-s * (k : ℝ)))) ≤ specSeqR seq n := by
        rw [← ENNReal.tsum_mul_left]
        refine (tsum_congr fun k ↦ ?_).le.trans
          (tsum_prod_inv_specSeqRightSup_mul_pow_le_specSeqR seq n)
        rw [← prod_inv_specSeqRightSup, show (∏ j ∈ Finset.range (k + 1), specSeqRightSup seq j)⁻¹ =
            b k from rfl, ← ha_ofReal k, show specSeqLeftSup seq n = u n from rfl,
          show (u n)⁻¹ = ENNReal.ofReal (Real.exp (-s)) by
            rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hu_gt1),
              ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hu_gt1),
              ENNReal.ofReal_toReal hu_ne_top],
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        congr 1; rw [← Real.exp_nat_mul]; dsimp only [a]
        rw [show Real.exp (-s) * ((b k).toReal * Real.exp (-s * (k : ℝ))) =
          (b k).toReal * (Real.exp (-s) * Real.exp (-s * (k : ℝ))) by ring, ← Real.exp_add]
        congr 2; push_cast; ring
      have h2C_le : ENNReal.ofReal (2 / C) ≤ (posLog (u n)) ^ α * specSeqR seq n := by
        have h1 : M ≤ Real.exp (-s) * (Real.Gamma α - δ) := by
          have hexp : M / (Real.Gamma α - δ) ≤ Real.exp (-s) := by
            rw [Real.exp_neg, ← inv_div (Real.Gamma α - δ) M]
            exact inv_anti₀ (Real.exp_pos s) ((Real.exp_le_exp.mpr (hs_lt_s₂.le.trans
              (min_le_right _ _))).trans_eq (Real.exp_log (div_pos hGδ_pos hM_pos)))
          simpa [div_mul_cancel₀ _ hGδ_pos.ne'] using mul_le_mul_of_nonneg_right hexp hGδ_pos.le
        have hnum : 2 / C ≤ Real.exp (-s) * ((Real.Gamma α - δ) * K'⁻¹) := by
          rw [show 2 / C = M * K'⁻¹ by dsimp only [M]; field_simp [hC_pos.ne', hK'_pos.ne'],
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hK'_pos).le
        have hstep1 : ENNReal.ofReal (2 / C) ≤
            ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal ((Real.Gamma α - δ) * K'⁻¹) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; exact ENNReal.ofReal_le_ofReal hnum
        have hstep2 := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (Real.exp (-s)))
          (hs₁ s ⟨hs_pos, hs_lt_s₂.trans_le (min_le_left _ _)⟩) zero_le
        rw [mul_left_comm (ENNReal.ofReal (Real.exp (-s)))] at hstep2
        exact (hstep1.trans hstep2).trans <| by
          rw [hposLog_pow]; exact mul_le_mul_of_nonneg_left hR_ge zero_le
      refine (posLog_eratioSup_gLimit_le V hpos hcont hshift seq hΛ hfor hdiv n).trans ?_
      by_cases hRtop : specSeqR seq n = ⊤
      · rw [hRtop, ENNReal.inv_top, mul_zero]; exact zero_le
      have hR0 : specSeqR seq n ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at h2C_le
        exact not_lt_of_ge h2C_le (ENNReal.ofReal_pos.mpr (by positivity))
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal C * ENNReal.ofReal (2 / C) := by
        rw [← ENNReal.ofReal_mul hC_pos.le, mul_div_cancel₀ _ hC_pos.ne', ENNReal.ofReal_ofNat]
      rw [h2eq]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2C_le zero_le) zero_le).trans_eq
        (by rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hR0 hRtop, mul_one])
  · have hLpos : 0 < posLog L := by
      by_cases hLt : L = ⊤; · simp [hLt]
      rw [posLog_def, ite_eq_right_iff.mpr fun h ↦ absurd h hLt, ENNReal.ofReal_pos]
      exact Real.log_pos (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hLt).mpr hLgt)
    have hnum_tend : Tendsto (fun n : ℕ ↦ posLog (eratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit))
        atTop (𝓝 0) := by
      have hlog : Tendsto (fun n : ℕ ↦ Real.log (ratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit))
          atTop (𝓝 0) := by
        simpa only [Real.log_one, Function.comp_def, ratioSup_eq_configRatioSup] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp
            (hg.tendsto_configRatioSup_Icc_neg_zero_one hg_pos hg_cont)
      have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlog
      rw [ENNReal.ofReal_zero] at hof
      exact hof.congr fun n ↦ by
        rw [Function.comp_apply,
          eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hg_pos hg_cont),
          posLog_ofReal_of_one_le (one_le_ratioSup_of_continuous _ hg_pos hg_cont)]
    filter_upwards [hnum_tend.eventually (Iio_mem_nhds (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr hC_pos).ne' (ENNReal.rpow_pos_of_nonneg hLpos hα0.le).ne'))]
      with n hn
    exact hn.le.trans (mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow (posLog_mono (iInf_le u n)) hα0.le) zero_le)

/-- Under the power-weighted right-tail variation bound, `V.gLimit` is uniformly well defined,
positive, continuous, a `g`-function with the same Gibbs states, and satisfies
$\limsup_{n \to \infty} \log^+ r_{[-n,0]}(g_{\mathcal{V}}) /
  (\log^+ \sup_{i \ge 0} r_{[-n,\infty)}(f_i))^\alpha \le 2 \Gamma(\alpha)^{-1} K$
in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem lem_g :
    TendstoUniformly (fun (n : ℕ) (x : ℤ → S) ↦
        V.piSet (Finset.Icc (0 : ℤ) (n : ℤ)) (cylinder ({0} : Finset ℤ) x) x) V.gLimit atTop ∧
      IsGFunction V.gLimit ∧ (∀ x, 0 < V.gLimit x) ∧ Continuous V.gLimit ∧
      (∀ μ : Measure (ℤ → S), V.IsGibbsState μ ↔ IsGChain V.gLimit μ) ∧
      Filter.limsup (fun n : ℕ ↦ posLog (eratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit) /
        (posLog (specSeqLeftSup seq n)) ^ α) atTop ≤ ENNReal.ofReal (2 * (Real.Gamma α)⁻¹ * K) := by
  obtain ⟨hunif, hg, hg_pos, hg_cont, hgibbs, hev⟩ :=
    lem_g_eventually_le V hpos hcont hshift seq hΛ hfor hα0 hα1 hK h2b
  refine ⟨hunif, hg, hg_pos, hg_cont, hgibbs, le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_⟩
  by_cases hct : c = ⊤; · subst hct; exact le_top
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hc_gt : 2 * (Real.Gamma α)⁻¹ * K < c.toReal := by
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hct).mpr hc
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  rw [← ENNReal.ofReal_toReal hct]
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ zero_le) ?_
  filter_upwards [hev c.toReal hc_gt] with n hn
  by_cases hb0 : (posLog (specSeqLeftSup seq n)) ^ α = 0
  · rw [hb0, mul_zero] at hn; rw [le_zero_iff.mp hn, hb0, ENNReal.zero_div]; exact zero_le
  by_cases hbt : (posLog (specSeqLeftSup seq n)) ^ α = ⊤
  · rw [hbt, ENNReal.div_top]; exact zero_le
  exact (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mpr hn

/-- Real-valued `EReal` form of the asymptotic variation estimate when `specSeqLeftSup seq n` is
eventually finite. -/
theorem lem_g_real (hfin : ∀ᶠ n : ℕ in atTop, specSeqLeftSup seq n ≠ ⊤) :
    Filter.limsup (fun n : ℕ ↦ ((Real.log (ratioSup (Set.Icc (-(n : ℤ)) 0) V.gLimit) /
      ((posLog (specSeqLeftSup seq n)).toReal) ^ α : ℝ) : EReal)) atTop ≤
      ((2 * (Real.Gamma α)⁻¹ * K : ℝ) : EReal) := by
  obtain ⟨-, -, hg_pos, hg_cont, -, hev⟩ :=
    lem_g_eventually_le V hpos hcont hshift seq hΛ hfor hα0 hα1 hK h2b
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot => exact absurd hc (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe r =>
    have hr_gt : 2 * (Real.Gamma α)⁻¹ * K < r := EReal.coe_lt_coe_iff.mp hc
    have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ bot_le) ?_
    filter_upwards [hev r hr_gt, hfin] with n hn hfn
    rw [EReal.coe_le_coe_iff]
    rw [eratioSup_eq_ofReal_ratioSup (eratioSup_ne_top_of_continuous _ hg_pos hg_cont),
      posLog_ofReal_of_one_le (one_le_ratioSup_of_continuous _ hg_pos hg_cont),
      show (posLog (specSeqLeftSup seq n)) ^ α =
        ENNReal.ofReal (((posLog (specSeqLeftSup seq n)).toReal) ^ α) by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
          ENNReal.ofReal_toReal ((posLog_eq_top_iff.not).mpr hfn)],
      ← ENNReal.ofReal_mul hr_pos.le] at hn
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr_pos.le
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp hn
    rcases eq_or_lt_of_le
      (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := posLog (specSeqLeftSup seq n))) α) with
      hden0 | hden_pos
    · rw [← hden0, div_zero]; exact hr_pos.le
    · exact (div_le_iff₀ hden_pos).mpr hreal

end AsymptoticBounds
end LemmaG

end Papers.arxiv_2504_15750
