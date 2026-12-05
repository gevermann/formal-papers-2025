module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.ExampleSetup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 6 Scaling Matrices, Column-Sum Erratum, and Spectral Radius Bounds

Formalizes the Section 6 matrix computations for `exampleRFIF` (`L1844-L1855`, `L1915-L1924`):
exact SCC cardinalities and grid counts, the level-`2` lower scaling matrix
$\underline{M}_{2, 2}|_{\Theta_{2, 2}}$, the Case-1 column-sum erratum at `L1855` (column `0` sums
to $6/5$ while all columns have sum $\ge 6/5$), and sharp spectral radius bounds
$\overline{\rho}_1 \ge 17/10$ and $\overline{\rho}_2 \le 13/10$ yielding
$\log \overline{\rho}_2 / \log 2 < \log \overline{\rho}_1 / \log 3$.

## Main declarations

- `Papers.arxiv_2510_02754.ExampleRFIF.eVariationOn_affine`
- `Papers.arxiv_2510_02754.ExampleRFIF.sccCard_rOne`,
  `Papers.arxiv_2510_02754.ExampleRFIF.sccCard_rTwo`,
  `Papers.arxiv_2510_02754.ExampleRFIF.gridCount_rOne_zero`,
  `Papers.arxiv_2510_02754.ExampleRFIF.gridCount_rTwo_zero`,
  `Papers.arxiv_2510_02754.ExampleRFIF.gridCount_rTwo_one`
- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_basicSet_two_eq`,
  `Papers.arxiv_2510_02754.ExampleRFIF.thetaSet_rTwo_one_eq_univ`
- `Papers.arxiv_2510_02754.ExampleRFIF.rTwoGridEquiv`,
  `Papers.arxiv_2510_02754.ExampleRFIF.gridData_rTwo_one_equiv`
- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_lowerMatrix_col0_sum_eq` (`L1855`)
- `Papers.arxiv_2510_02754.ExampleRFIF.upperRho_rOne_ge`,
  `Papers.arxiv_2510_02754.ExampleRFIF.upperRho_rTwo_le`,
  `Papers.arxiv_2510_02754.ExampleRFIF.log_upperRho_rTwo_lt_rOne`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 6 (`L1842-L1855`, `L1915-L1924`, Table 1), plus Case-1 erratum at `L1855`.
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal Matrix NNReal Topology

namespace ExampleRFIF

section AffineVariationHelpers

private lemma eVariationOn_neg (h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun u ↦ -h u) s = eVariationOn h s := by
  simp only [eVariationOn, edist_neg_neg]

/-- Exact total variation of an affine function `u ↦ c * u + d` on `Icc u₀ u₁` (`u₀ ≤ u₁`). -/
theorem eVariationOn_affine {c d u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) :
    eVariationOn (fun u ↦ c * u + d) (Icc u₀ u₁) = ENNReal.ofReal (|c| * (u₁ - u₀)) := by
  rcases le_or_gt 0 c with hc | hc
  · have hm : MonotoneOn (fun u ↦ c * u + d) (Icc u₀ u₁) :=
      fun x _ y _ hxy ↦ by dsimp only; gcongr
    have heq := hm.eVariationOn_eq (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
    rw [inter_self] at heq
    rw [heq, abs_of_nonneg hc]; ring_nf
  · have hc' : 0 ≤ -c := by linarith
    have hm : MonotoneOn (fun u ↦ (-c) * u + (-d)) (Icc u₀ u₁) :=
      fun x _ y _ hxy ↦ by dsimp only; gcongr
    have heq := hm.eVariationOn_eq (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
    rw [inter_self] at heq
    have hneg : eVariationOn (fun u ↦ c * u + d) (Icc u₀ u₁) =
        eVariationOn (fun u ↦ (-c) * u + (-d)) (Icc u₀ u₁) := by
      have hfn : (fun u ↦ (-c) * u + (-d)) = (fun u ↦ -(c * u + d)) := by ext u; ring
      rw [hfn, eVariationOn_neg]
    rw [hneg, heq, abs_of_neg hc]; ring_nf

private lemma absSupOn_affine {c d u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) :
    absSupOn (fun u ↦ c * u + d) (Icc u₀ u₁) = max |c * u₀ + d| |c * u₁ + d| := by
  have hcont : ContinuousOn (fun u ↦ c * u + d) (Icc u₀ u₁) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  refine le_antisymm ?_ (max_le
    (abs_le_absSupOn isCompact_Icc hcont (left_mem_Icc.mpr hu))
    (abs_le_absSupOn isCompact_Icc hcont (right_mem_Icc.mpr hu)))
  rw [absSupOn_def]
  refine csSup_le ⟨|c * u₀ + d|, ⟨u₀, left_mem_Icc.mpr hu, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
  rcases le_total 0 c with hc | hc
  · rw [abs_le]
    have hm := le_max_left |c * u₀ + d| |c * u₁ + d|
    have hM := le_max_right |c * u₀ + d| |c * u₁ + d|
    exact ⟨by nlinarith [abs_le.mp hm], by nlinarith [abs_le.mp hM]⟩
  · rw [abs_le]
    have hm := le_max_left |c * u₀ + d| |c * u₁ + d|
    have hM := le_max_right |c * u₀ + d| |c * u₁ + d|
    exact ⟨by nlinarith [abs_le.mp hM], by nlinarith [abs_le.mp hm]⟩

private lemma absInfOn_affine_of_nonneg {c d u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    (h0 : 0 ≤ c * u₀ + d) (h1 : 0 ≤ c * u₁ + d) :
    absInfOn (fun u ↦ c * u + d) (Icc u₀ u₁) = min (c * u₀ + d) (c * u₁ + d) := by
  have hlt0 := absInfOn_le_abs (h := fun u ↦ c * u + d) (left_mem_Icc.mpr hu)
  have hlt1 := absInfOn_le_abs (h := fun u ↦ c * u + d) (right_mem_Icc.mpr hu)
  rw [abs_of_nonneg h0] at hlt0
  rw [abs_of_nonneg h1] at hlt1
  refine le_antisymm (le_min hlt0 hlt1) ?_
  rw [absInfOn_def]
  refine le_csInf ⟨|c * u₀ + d|, ⟨u₀, left_mem_Icc.mpr hu, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨ha, hb⟩, rfl⟩
  dsimp only
  rcases le_total 0 c with hc | hc
  · have hpos : 0 ≤ c * u + d := by nlinarith
    rw [abs_of_nonneg hpos]; exact (min_le_left _ _).trans (by nlinarith)
  · have hpos : 0 ≤ c * u + d := by nlinarith
    rw [abs_of_nonneg hpos]; exact (min_le_right _ _).trans (by nlinarith)

private lemma absInfOn_const {c u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) :
    absInfOn (fun _ ↦ c) (Icc u₀ u₁) = |c| := by
  rw [absInfOn_def, (nonempty_Icc.mpr hu).image_const, csInf_singleton]

private lemma absSupOn_const {c u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) :
    absSupOn (fun _ ↦ c) (Icc u₀ u₁) = |c| := by
  rw [absSupOn_def, (nonempty_Icc.mpr hu).image_const, csSup_singleton]

end AffineVariationHelpers

section CardinalitiesAndBasicSets

/-- Cardinality of first SCC: `exampleRFIF.sccCard rOne = 3`. -/
theorem sccCard_rOne : exampleRFIF.sccCard rOne = 3 := by
  change (exampleRFIF.toRFIFData.scc rOne).card = 3
  rw [scc_rOne,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        exampleRFIF_fin1, exampleRFIF_fin2, exampleRFIF_fin3]; omega),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton, Fin.ext_iff,
        exampleRFIF_fin2, exampleRFIF_fin3]; omega),
    Finset.card_singleton]

/-- Cardinality of second SCC: `exampleRFIF.sccCard rTwo = 2`. -/
theorem sccCard_rTwo : exampleRFIF.sccCard rTwo = 2 := by
  change (exampleRFIF.toRFIFData.scc rTwo).card = 2
  rw [scc_rTwo,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton, Fin.ext_iff,
        exampleRFIF_fin4, exampleRFIF_fin5]; omega),
    Finset.card_singleton]

/-- Level-1 grid count for `rOne`: `exampleRFIF.gridCount rOne 0 = 3`. -/
theorem gridCount_rOne_zero : exampleRFIF.gridCount rOne 0 = 3 := by
  change exampleRFIF.sccCard rOne * exampleRFIF.period rOne ^ 0 = 3
  rw [period_rOne, pow_zero, mul_one, sccCard_rOne]

/-- Level-1 grid count for `rTwo`: `exampleRFIF.gridCount rTwo 0 = 2`. -/
theorem gridCount_rTwo_zero : exampleRFIF.gridCount rTwo 0 = 2 := by
  change exampleRFIF.sccCard rTwo * exampleRFIF.period rTwo ^ 0 = 2
  rw [period_rTwo, pow_zero, mul_one, sccCard_rTwo]

/-- Level-2 grid count for `rTwo`: `exampleRFIF.gridCount rTwo 1 = 4`. -/
theorem gridCount_rTwo_one : exampleRFIF.gridCount rTwo 1 = 4 := by
  change exampleRFIF.sccCard rTwo * exampleRFIF.period rTwo ^ 1 = 4
  rw [period_rTwo, pow_one, sccCard_rTwo]

/-- Explicit enumeration of elements of `scc rOne = {1, 2, 3}`. -/
theorem sccElem_rOne_apply (t : Fin (exampleRFIF.sccCard rOne)) :
    (t.1 = 0 → exampleRFIF.sccElem rOne t = 1) ∧
    (t.1 = 1 → exampleRFIF.sccElem rOne t = 2) ∧
    (t.1 = 2 → exampleRFIF.sccElem rOne t = 3) := by
  have hcard : exampleRFIF.sccCard rOne = 3 := sccCard_rOne
  have hmem : ∀ u : Fin (exampleRFIF.sccCard rOne),
      (exampleRFIF.sccElem rOne u).1 = 1 ∨
      (exampleRFIF.sccElem rOne u).1 = 2 ∨
      (exampleRFIF.sccElem rOne u).1 = 3 := fun u ↦ by
    have hm := scc_rOne ▸ exampleRFIF.sccElem_mem_scc rOne u
    simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin1, exampleRFIF_fin2, exampleRFIF_fin3] using hm
  let t0 : Fin (exampleRFIF.sccCard rOne) := ⟨0, by omega⟩
  let t1 : Fin (exampleRFIF.sccCard rOne) := ⟨1, by omega⟩
  let t2 : Fin (exampleRFIF.sccCard rOne) := ⟨2, by omega⟩
  have h01 : (exampleRFIF.sccElem rOne t0).1 < (exampleRFIF.sccElem rOne t1).1 :=
    (exampleRFIF.sccElem rOne).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : (exampleRFIF.sccElem rOne t1).1 < (exampleRFIF.sccElem rOne t2).1 :=
    (exampleRFIF.sccElem rOne).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hm0 := hmem t0; have hm1 := hmem t1; have hm2 := hmem t2
  have he0 : exampleRFIF.sccElem rOne t0 = 1 :=
    Fin.ext (by rw [exampleRFIF_fin1]; omega)
  have he1 : exampleRFIF.sccElem rOne t1 = 2 :=
    Fin.ext (by rw [exampleRFIF_fin2]; omega)
  have he2 : exampleRFIF.sccElem rOne t2 = 3 :=
    Fin.ext (by rw [exampleRFIF_fin3]; omega)
  refine ⟨fun h ↦ (congrArg (exampleRFIF.sccElem rOne) (Fin.ext h)).trans he0,
    fun h ↦ (congrArg (exampleRFIF.sccElem rOne) (Fin.ext h)).trans he1,
    fun h ↦ (congrArg (exampleRFIF.sccElem rOne) (Fin.ext h)).trans he2⟩

/-- Explicit enumeration of elements of `scc rTwo = {4, 5}`. -/
theorem sccElem_rTwo_apply (t : Fin (exampleRFIF.sccCard rTwo)) :
    (t.1 = 0 → exampleRFIF.sccElem rTwo t = 4) ∧
    (t.1 = 1 → exampleRFIF.sccElem rTwo t = 5) := by
  have hcard : exampleRFIF.sccCard rTwo = 2 := sccCard_rTwo
  have hmem : ∀ u : Fin (exampleRFIF.sccCard rTwo),
      (exampleRFIF.sccElem rTwo u).1 = 4 ∨
      (exampleRFIF.sccElem rTwo u).1 = 5 := fun u ↦ by
    have hm := scc_rTwo ▸ exampleRFIF.sccElem_mem_scc rTwo u
    simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin4, exampleRFIF_fin5] using hm
  let t0 : Fin (exampleRFIF.sccCard rTwo) := ⟨0, by omega⟩
  let t1 : Fin (exampleRFIF.sccCard rTwo) := ⟨1, by omega⟩
  have h01 : (exampleRFIF.sccElem rTwo t0).1 < (exampleRFIF.sccElem rTwo t1).1 :=
    (exampleRFIF.sccElem rTwo).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hm0 := hmem t0; have hm1 := hmem t1
  have he0 : exampleRFIF.sccElem rTwo t0 = 4 :=
    Fin.ext (by rw [exampleRFIF_fin4]; omega)
  have he1 : exampleRFIF.sccElem rTwo t1 = 5 :=
    Fin.ext (by rw [exampleRFIF_fin5]; omega)
  refine ⟨fun h ↦ (congrArg (exampleRFIF.sccElem rTwo) (Fin.ext h)).trans he0,
    fun h ↦ (congrArg (exampleRFIF.sccElem rTwo) (Fin.ext h)).trans he1⟩

private lemma exampleRFIF_rTwo_union_domain_eq_subinterval :
    (⋃ n ∈ exampleRFIF.toRFIFData.scc rTwo, exampleRFIF.domainInterval n) =
      (⋃ n ∈ exampleRFIF.toRFIFData.scc rTwo, exampleRFIF.subinterval n) := by
  rw [scc_rTwo]
  ext x
  simp only [mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
  constructor
  · rintro ⟨n, rfl | rfl, hx⟩
    · rw [(exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4, mem_Icc] at hx
      rcases le_total x (5 / 6) with hx5 | hx5
      · refine ⟨4, Or.inl rfl, ?_⟩
        rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4, mem_Icc]
        exact ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx5]⟩
      · refine ⟨5, Or.inr rfl, ?_⟩
        rw [exampleRFIF_subinterval_eq, exampleRFIF_fin5, mem_Icc]
        exact ⟨by norm_num; linarith [hx5], by norm_num; linarith [hx.2]⟩
    · rw [(exampleRFIF_domainInterval_of_val 5).2.2.2.2.2 exampleRFIF_fin5, mem_Icc] at hx
      rcases le_total x (5 / 6) with hx5 | hx5
      · refine ⟨4, Or.inl rfl, ?_⟩
        rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4, mem_Icc]
        exact ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx5]⟩
      · refine ⟨5, Or.inr rfl, ?_⟩
        rw [exampleRFIF_subinterval_eq, exampleRFIF_fin5, mem_Icc]
        exact ⟨by norm_num; linarith [hx5], by norm_num; linarith [hx.2]⟩
  · rintro ⟨n, rfl | rfl, hx⟩
    · rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4, mem_Icc] at hx
      refine ⟨4, Or.inl rfl, ?_⟩
      rw [(exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4, mem_Icc]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [exampleRFIF_subinterval_eq, exampleRFIF_fin5, mem_Icc] at hx
      refine ⟨4, Or.inl rfl, ?_⟩
      rw [(exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4, mem_Icc]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Basic sets on $\Lambda_2$ stabilize at `[2/3, 1]` for all `k ≥ 1` (`L1842`). -/
theorem exampleRFIF_basicSet_two_eq (k : ℕ) (hk : 1 ≤ k) :
    exampleRFIF.basicSet rTwo k = Icc (2 / 3) 1 := by
  have h0 := exampleRFIF_rTwo_union_domain_eq_subinterval
  have htfae := (exampleRFIF.equivalent_cr_tfae rTwo).out 1 3
  have heq_all : ∀ m ≥ 1, exampleRFIF.basicSet rTwo m = exampleRFIF.basicSet rTwo 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h1 | hlt
      · have hm0 : m = 0 := by omega
        subst hm0; rfl
      · rw [← (htfae.mp h0) m (by omega), ih (by omega)]
  rw [heq_all k hk, exampleRFIF.basicSet_one, scc_rTwo]
  ext x
  simp only [mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop, mem_Icc]
  constructor
  · rintro ⟨n, rfl | rfl, hx⟩
    · rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4, mem_Icc] at hx
      norm_num at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [exampleRFIF_subinterval_eq, exampleRFIF_fin5, mem_Icc] at hx
      norm_num at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨h1, h2⟩
    rcases le_total x (5 / 6) with hx | hx
    · refine ⟨4, Or.inl rfl, ?_⟩
      rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4, mem_Icc]
      norm_num; exact ⟨by linarith, hx⟩
    · refine ⟨5, Or.inr rfl, ?_⟩
      rw [exampleRFIF_subinterval_eq, exampleRFIF_fin5, mem_Icc]
      norm_num; exact ⟨hx, by linarith⟩

/-- Restricted level-2 index set $\Theta_{2, 2} = \mathrm{Fin}\, 4$ (`L1847`). -/
theorem thetaSet_rTwo_one_eq_univ : exampleRFIF.thetaSet rTwo 1 = Finset.univ := by
  have h0 := exampleRFIF_rTwo_union_domain_eq_subinterval
  have htfae := (exampleRFIF.equivalent_cr_tfae rTwo).out 1 5
  have h4 := (htfae.mp h0) 0
  rw [h4]
  ext i'
  simp only [Finset.mem_univ, iff_true, GenAffineRFIF.mem_thetaTilde_iff,
    exampleRFIF.thetaSet_zero rTwo, true_and]
  exact exampleRFIF.exists_gridChild_eq rTwo 0 i'

end CardinalitiesAndBasicSets

section GridEquivalences

private lemma card_set_eq_of_eq_univ {α : Type*} [Fintype α] {s : Finset α}
    (hs : s = Finset.univ) : Fintype.card ↥(s : Set α) = Fintype.card α :=
  Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by
    simp only [Finset.mem_coe, hs, Finset.mem_univ, Set.mem_univ]).trans (Equiv.Set.univ α))

private noncomputable def rTwoGridFun (a : Fin 4) :
    ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))) :=
  ⟨exampleRFIF.gridChild rTwo 0
    (exampleRFIF.gridIndexEquiv rTwo 0 (⟨a.1 / 2, by rw [sccCard_rTwo]; omega⟩, 0))
    ⟨a.1 % 2, by rw [period_rTwo]; omega⟩,
   by rw [thetaSet_rTwo_one_eq_univ]; exact Finset.mem_univ _⟩

private lemma rTwoGridFun_injective : Function.Injective rTwoGridFun := by
  intro a b hab
  have hv := congrArg Subtype.val hab
  dsimp only [rTwoGridFun] at hv
  have hp := Prod.mk.inj (exampleRFIF.gridChild_injective rTwo 0 hv)
  have hq := (Prod.mk.inj ((exampleRFIF.gridIndexEquiv rTwo 0).injective hp.1)).1
  have hdiv : a.1 / 2 = b.1 / 2 :=
    congrArg (fun x : Fin (exampleRFIF.sccCard rTwo) ↦ x.1) hq
  have hmod : a.1 % 2 = b.1 % 2 := congrArg (fun x : Fin (exampleRFIF.period rTwo) ↦ x.1) hp.2
  exact Fin.ext (by omega)

/-- Equivalence identifying `Fin 4` with `exampleRFIF.thetaSet rTwo 1` ordered from left to
right across `[2/3, 3/4]`, `[3/4, 5/6]`, `[5/6, 11/12]`, `[11/12, 1]`. -/
noncomputable def rTwoGridEquiv :
    Fin 4 ≃ ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))) :=
  Equiv.ofBijective rTwoGridFun ((Fintype.bijective_iff_injective_and_card rTwoGridFun).mpr
    ⟨rTwoGridFun_injective, by
      rw [Fintype.card_fin, card_set_eq_of_eq_univ thetaSet_rTwo_one_eq_univ,
        Fintype.card_fin, gridCount_rTwo_one]⟩)

/-- Exact grid data for `rTwoGridEquiv a` at level `k = 2` (`m = 1`). -/
theorem gridData_rTwo_one_equiv (a : Fin 4) :
    (a.1 = 0 → exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 4 ∧
      exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 0 ∧
      exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 2 / 3 ∧
      exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 3 / 4 ∧
      exampleRFIF.gridDomain rTwo 1 (rTwoGridEquiv a).1 = Icc (2 / 3) (5 / 6)) ∧
    (a.1 = 1 → exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 4 ∧
      exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 1 ∧
      exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 3 / 4 ∧
      exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 5 / 6 ∧
      exampleRFIF.gridDomain rTwo 1 (rTwoGridEquiv a).1 = Icc (5 / 6) 1) ∧
    (a.1 = 2 → exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 5 ∧
      exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 0 ∧
      exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 5 / 6 ∧
      exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 11 / 12 ∧
      exampleRFIF.gridDomain rTwo 1 (rTwoGridEquiv a).1 = Icc (5 / 6) 1) ∧
    (a.1 = 3 → exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 5 ∧
      exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 1 ∧
      exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 11 / 12 ∧
      exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 1 ∧
      exampleRFIF.gridDomain rTwo 1 (rTwoGridEquiv a).1 = Icc (2 / 3) (5 / 6)) := by
  have hlen : exampleRFIF.gridLen rTwo 1 = 1 / 12 := by
    rw [exampleRFIF.gridLen_def, exampleRFIF_stepLen_eq, period_rTwo]; norm_num
  have hown_eq : exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 =
      exampleRFIF.sccElem rTwo ⟨a.1 / 2, by rw [sccCard_rTwo]; omega⟩ := by
    change exampleRFIF.gridOwner rTwo 1 (rTwoGridFun a).1 = _
    dsimp only [rTwoGridFun]
    rw [exampleRFIF.gridOwner_gridChild, exampleRFIF.gridOwner_gridIndexEquiv]
  have hoff_eq : exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = a.1 % 2 := by
    change exampleRFIF.gridOffset rTwo 1 (rTwoGridFun a).1 = _
    dsimp only [rTwoGridFun]
    rw [exampleRFIF.gridOffset_gridChild, exampleRFIF.gridOffset_gridIndexEquiv, Fin.val_zero,
      zero_mul, zero_add]
  have dom_eq4 : ∀ u v c d : ℝ,
      exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 4 →
      exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = u →
      exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = v →
      (1 / 2 : ℝ) * c + 1 / 3 = u → (1 / 2 : ℝ) * d + 1 / 3 = v →
      (2 / 3 : ℝ) ≤ c → d ≤ 1 → c ≤ d →
      exampleRFIF.gridDomain rTwo 1 (rTwoGridEquiv a).1 = Icc c d :=
    fun u v c d ho hl hr hLc hLd hc hd hcd ↦ by
      have him_I : exampleRFIF.gridInterval rTwo 1 (rTwoGridEquiv a).1 = Icc u v := by
        rw [exampleRFIF.gridInterval_eq_Icc, hl, hr]
      have hD_sub : Icc c d ⊆ exampleRFIF.domainInterval 4 := by
        rw [(exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4]
        exact Icc_subset_Icc hc hd
      have hL_im : exampleRFIF.L 4 '' Icc c d = Icc u v := by
        rw [exampleRFIF.image_L_Icc_min_max 4 hcd,
          (exampleRFIF_L_of_val 4 c).2.2.2.2.1 exampleRFIF_fin4,
          (exampleRFIF_L_of_val 4 d).2.2.2.2.1 exampleRFIF_fin4, hLc, hLd]
        have huv : u ≤ v := by linarith
        rw [min_eq_left huv, max_eq_right huv]
      rw [GenAffineRFIF.gridDomain_def, ho, him_I, ← hL_im,
        exampleRFIF.image_domainMapInv_image_L 4 hD_sub]
  have dom_eq5 : ∀ u v c d : ℝ,
      exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 5 →
      exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = u →
      exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = v →
      (-1 / 2 : ℝ) * d + 4 / 3 = u → (-1 / 2 : ℝ) * c + 4 / 3 = v →
      (2 / 3 : ℝ) ≤ c → d ≤ 1 → c ≤ d →
      exampleRFIF.gridDomain rTwo 1 (rTwoGridEquiv a).1 = Icc c d :=
    fun u v c d ho hl hr hLd hLc hc hd hcd ↦ by
      have him_I : exampleRFIF.gridInterval rTwo 1 (rTwoGridEquiv a).1 = Icc u v := by
        rw [exampleRFIF.gridInterval_eq_Icc, hl, hr]
      have hD_sub : Icc c d ⊆ exampleRFIF.domainInterval 5 := by
        rw [(exampleRFIF_domainInterval_of_val 5).2.2.2.2.2 exampleRFIF_fin5]
        exact Icc_subset_Icc hc hd
      have hL_im : exampleRFIF.L 5 '' Icc c d = Icc u v := by
        rw [exampleRFIF.image_L_Icc_min_max 5 hcd,
          (exampleRFIF_L_of_val 5 c).2.2.2.2.2 exampleRFIF_fin5,
          (exampleRFIF_L_of_val 5 d).2.2.2.2.2 exampleRFIF_fin5, hLc, hLd]
        have huv : u ≤ v := by linarith
        rw [min_eq_right huv, max_eq_left huv]
      rw [GenAffineRFIF.gridDomain_def, ho, him_I, ← hL_im,
        exampleRFIF.image_domainMapInv_image_L 5 hD_sub]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have ho : exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 4 :=
      hown_eq.trans ((sccElem_rTwo_apply _).1 (by dsimp; omega))
    have hf : exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 0 := hoff_eq.trans (by omega)
    have hl : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 2 / 3 := by
      rw [GenAffineRFIF.gridLeft_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin4]; norm_num
    have hr : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 3 / 4 := by
      rw [GenAffineRFIF.gridRight_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin4]; norm_num
    exact ⟨ho, hf, hl, hr, dom_eq4 _ _ _ _ ho hl hr (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  · have ho : exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 4 :=
      hown_eq.trans ((sccElem_rTwo_apply _).1 (by dsimp; omega))
    have hf : exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 1 := hoff_eq.trans (by omega)
    have hl : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 3 / 4 := by
      rw [GenAffineRFIF.gridLeft_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin4]; norm_num
    have hr : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 5 / 6 := by
      rw [GenAffineRFIF.gridRight_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin4]; norm_num
    exact ⟨ho, hf, hl, hr, dom_eq4 _ _ _ _ ho hl hr (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  · have ho : exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 5 :=
      hown_eq.trans ((sccElem_rTwo_apply _).2 (by dsimp; omega))
    have hf : exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 0 := hoff_eq.trans (by omega)
    have hl : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 5 / 6 := by
      rw [GenAffineRFIF.gridLeft_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin5]; norm_num
    have hr : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 11 / 12 := by
      rw [GenAffineRFIF.gridRight_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin5]; norm_num
    exact ⟨ho, hf, hl, hr, dom_eq5 _ _ _ _ ho hl hr (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  · have ho : exampleRFIF.gridOwner rTwo 1 (rTwoGridEquiv a).1 = 5 :=
      hown_eq.trans ((sccElem_rTwo_apply _).2 (by dsimp; omega))
    have hf : exampleRFIF.gridOffset rTwo 1 (rTwoGridEquiv a).1 = 1 := hoff_eq.trans (by omega)
    have hl : exampleRFIF.gridLeft rTwo 1 (rTwoGridEquiv a).1 = 11 / 12 := by
      rw [GenAffineRFIF.gridLeft_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin5]; norm_num
    have hr : exampleRFIF.gridRight rTwo 1 (rTwoGridEquiv a).1 = 1 := by
      rw [GenAffineRFIF.gridRight_def, ho, hf, hlen, exampleRFIF_x_eq, Fin.val_castSucc,
        exampleRFIF_fin5]; norm_num
    exact ⟨ho, hf, hl, hr, dom_eq5 _ _ _ _ ho hl hr (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

private noncomputable def rOneBaseFun (a : Fin 3) :
    ↥(exampleRFIF.thetaSet rOne 0 : Set (Fin (exampleRFIF.gridCount rOne 0))) :=
  ⟨exampleRFIF.gridIndexEquiv rOne 0 (⟨a.1, by rw [sccCard_rOne]; omega⟩, 0),
   by rw [exampleRFIF.thetaSet_zero rOne]; exact Finset.mem_univ _⟩

private lemma rOneBaseFun_injective : Function.Injective rOneBaseFun := by
  intro a b hab
  have hv := congrArg Subtype.val hab
  dsimp only [rOneBaseFun] at hv
  have hq := (Prod.mk.inj ((exampleRFIF.gridIndexEquiv rOne 0).injective hv)).1
  exact Fin.ext (congrArg (fun x : Fin (exampleRFIF.sccCard rOne) ↦ x.1) hq)

private noncomputable def rOneBaseEquiv :
    Fin 3 ≃ ↥(exampleRFIF.thetaSet rOne 0 : Set (Fin (exampleRFIF.gridCount rOne 0))) :=
  Equiv.ofBijective rOneBaseFun ((Fintype.bijective_iff_injective_and_card rOneBaseFun).mpr
    ⟨rOneBaseFun_injective, by
      rw [Fintype.card_fin, card_set_eq_of_eq_univ (exampleRFIF.thetaSet_zero rOne),
        Fintype.card_fin, gridCount_rOne_zero]⟩)

private lemma rOneBaseEquiv_owner (a : Fin 3) :
    (a.1 = 0 → exampleRFIF.gridOwner rOne 0 (rOneBaseEquiv a).1 = 1) ∧
    (a.1 = 1 → exampleRFIF.gridOwner rOne 0 (rOneBaseEquiv a).1 = 2) ∧
    (a.1 = 2 → exampleRFIF.gridOwner rOne 0 (rOneBaseEquiv a).1 = 3) := by
  have hown : exampleRFIF.gridOwner rOne 0 (rOneBaseEquiv a).1 =
      exampleRFIF.sccElem rOne ⟨a.1, by rw [sccCard_rOne]; omega⟩ := by
    change exampleRFIF.gridOwner rOne 0 (rOneBaseFun a).1 = _
    dsimp only [rOneBaseFun]
    rw [exampleRFIF.gridOwner_gridIndexEquiv]
  refine ⟨fun ha ↦ hown.trans ((sccElem_rOne_apply _).1 (by dsimp; omega)),
    fun ha ↦ hown.trans ((sccElem_rOne_apply _).2.1 (by dsimp; omega)),
    fun ha ↦ hown.trans ((sccElem_rOne_apply _).2.2 (by dsimp; omega))⟩

private noncomputable def rTwoBaseFun (a : Fin 2) :
    ↥(exampleRFIF.thetaSet rTwo 0 : Set (Fin (exampleRFIF.gridCount rTwo 0))) :=
  ⟨exampleRFIF.gridIndexEquiv rTwo 0 (⟨a.1, by rw [sccCard_rTwo]; omega⟩, 0),
   by rw [exampleRFIF.thetaSet_zero rTwo]; exact Finset.mem_univ _⟩

private lemma rTwoBaseFun_injective : Function.Injective rTwoBaseFun := by
  intro a b hab
  have hv := congrArg Subtype.val hab
  dsimp only [rTwoBaseFun] at hv
  have hq := (Prod.mk.inj ((exampleRFIF.gridIndexEquiv rTwo 0).injective hv)).1
  exact Fin.ext (congrArg (fun x : Fin (exampleRFIF.sccCard rTwo) ↦ x.1) hq)

/-- Equivalence identifying `Fin 2` with `exampleRFIF.thetaSet rTwo 0` ordered on `{4, 5}`. -/
noncomputable def rTwoBaseEquiv :
    Fin 2 ≃ ↥(exampleRFIF.thetaSet rTwo 0 : Set (Fin (exampleRFIF.gridCount rTwo 0))) :=
  Equiv.ofBijective rTwoBaseFun ((Fintype.bijective_iff_injective_and_card rTwoBaseFun).mpr
    ⟨rTwoBaseFun_injective, by
      rw [Fintype.card_fin, card_set_eq_of_eq_univ (exampleRFIF.thetaSet_zero rTwo),
        Fintype.card_fin, gridCount_rTwo_zero]⟩)

/-- Ownership formula for `rTwoBaseEquiv a` at level `k = 1` (`m = 0`). -/
theorem rTwoBaseEquiv_owner (a : Fin 2) :
    (a.1 = 0 → exampleRFIF.gridOwner rTwo 0 (rTwoBaseEquiv a).1 = 4) ∧
    (a.1 = 1 → exampleRFIF.gridOwner rTwo 0 (rTwoBaseEquiv a).1 = 5) := by
  have hown : exampleRFIF.gridOwner rTwo 0 (rTwoBaseEquiv a).1 =
      exampleRFIF.sccElem rTwo ⟨a.1, by rw [sccCard_rTwo]; omega⟩ := by
    change exampleRFIF.gridOwner rTwo 0 (rTwoBaseFun a).1 = _
    dsimp only [rTwoBaseFun]
    rw [exampleRFIF.gridOwner_gridIndexEquiv]
  refine ⟨fun ha ↦ hown.trans ((sccElem_rTwo_apply _).1 (by dsimp; omega)),
    fun ha ↦ hown.trans ((sccElem_rTwo_apply _).2 (by dsimp; omega))⟩

end GridEquivalences

section ExplicitMatrices

/-- Explicit $4 \times 4$ matrix $\underline{M}_{2, 2}|_{\Theta_{2, 2}}$ (`L1847-L1853`). -/
noncomputable def expLowerMat2 : Fin 4 → Fin 4 → ℝ :=
  ![![7 / 10, 11 / 15, 0, 0],
    ![0, 0, 23 / 30, 4 / 5],
    ![0, 0, 1 / 2, 1 / 2],
    ![1 / 2, 1 / 2, 0, 0]]

/-- Definitional unfolding of `expLowerMat2`. -/
lemma expLowerMat2_def :
    expLowerMat2 =
      ![![7 / 10, 11 / 15, 0, 0],
        ![0, 0, 23 / 30, 4 / 5],
        ![0, 0, 1 / 2, 1 / 2],
        ![1 / 2, 1 / 2, 0, 0]] := by
  rfl

/-- Exact entry evaluation for `exampleRFIF.restrictedLowerMatrix rTwo 1` via `rTwoGridEquiv`. -/
theorem restrictedLowerMatrix_rTwo_one_equiv (a b : Fin 4) :
    exampleRFIF.restrictedLowerMatrix rTwo 1 (rTwoGridEquiv a) (rTwoGridEquiv b) =
      expLowerMat2 a b := by
  rw [GenAffineRFIF.restrictedLowerMatrix_apply, exampleRFIF.lowerMatrix_apply,
    exampleRFIF.gridInterval_eq_Icc]
  have da := gridData_rTwo_one_equiv a
  have db := gridData_rTwo_one_equiv b
  have hS4 : exampleRFIF.S 4 = fun u ↦ (2 / 5 : ℝ) * u + 13 / 30 :=
    funext fun u ↦ (exampleRFIF_S_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4
  have hS5 : exampleRFIF.S 5 = fun u ↦ (-1 / 2 : ℝ) :=
    funext fun u ↦ (exampleRFIF_S_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl | rfl <;>
    first
    | (obtain ⟨ho, _, _, _, hd⟩ := da.1 rfl; rw [ho, hd, hS4])
    | (obtain ⟨ho, _, _, _, hd⟩ := da.2.1 rfl; rw [ho, hd, hS4])
    | (obtain ⟨ho, _, _, _, hd⟩ := da.2.2.1 rfl; rw [ho, hd, hS5])
    | (obtain ⟨ho, _, _, _, hd⟩ := da.2.2.2 rfl; rw [ho, hd, hS5])
  all_goals rcases hb with rfl | rfl | rfl | rfl
  all_goals first
    | (obtain ⟨_, _, hl, hr, _⟩ := db.1 rfl; rw [hl, hr])
    | (obtain ⟨_, _, hl, hr, _⟩ := db.2.1 rfl; rw [hl, hr])
    | (obtain ⟨_, _, hl, hr, _⟩ := db.2.2.1 rfl; rw [hl, hr])
    | (obtain ⟨_, _, hl, hr, _⟩ := db.2.2.2 rfl; rw [hl, hr])
  all_goals
    split_ifs with hsub
    · first
      | (exfalso; rw [Icc_subset_Icc_iff (by norm_num)] at hsub
         rcases hsub with ⟨_, _⟩; linarith)
      | (rw [absInfOn_affine_of_nonneg (by norm_num) (by norm_num) (by norm_num)]
         norm_num [expLowerMat2])
      | (rw [absInfOn_const (by norm_num)]; norm_num [expLowerMat2])
    · solve
      | norm_num [expLowerMat2]
      | (exfalso; exact hsub (Icc_subset_Icc (by norm_num) (by norm_num)))

/-- **Case-1 Erratum Counterexample (`RFIF-JLLR-1002.tex:1855`)**:
column `0` of $\underline{M}_{2, 2}|_{\Theta_{2, 2}}$ sums to $7/10 + 1/2 = 6/5$, refuting the
literal strict claim `"bigger than 6/5"`, while `6/5 ≤ ∑ i, M_{2,2} i j` holds for every `j`. -/
theorem exampleRFIF_lowerMatrix_col0_sum_eq :
    ∃ j₀ : ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))),
      (∑ i : ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))),
        exampleRFIF.restrictedLowerMatrix rTwo 1 i j₀) = 6 / 5 ∧
      ∀ j : ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))),
        6 / 5 ≤ ∑ i : ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))),
          exampleRFIF.restrictedLowerMatrix rTwo 1 i j := by
  have hcol : ∀ b : Fin 4,
      (∑ i : ↥(exampleRFIF.thetaSet rTwo 1 : Set (Fin (exampleRFIF.gridCount rTwo 1))),
        exampleRFIF.restrictedLowerMatrix rTwo 1 i (rTwoGridEquiv b)) =
          ∑ a : Fin 4, expLowerMat2 a b := fun b ↦ by
    rw [← rTwoGridEquiv.sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ restrictedLowerMatrix_rTwo_one_equiv a b
  refine ⟨rTwoGridEquiv 0, ?_, fun j ↦ ?_⟩
  · rw [hcol 0, Fin.sum_univ_four]; norm_num [expLowerMat2]
  · rw [← rTwoGridEquiv.apply_symm_apply j, hcol]
    generalize rTwoGridEquiv.symm j = b
    fin_cases b <;> rw [Fin.sum_univ_four] <;> norm_num [expLowerMat2]

end ExplicitMatrices

section SpectralRadiusBounds

private noncomputable def expLowerMat1 : Fin 3 → Fin 3 → ℝ :=
  ![![41 / 60, 37 / 60, 11 / 20],
    ![43 / 60, 41 / 60, 13 / 20],
    ![0, 3 / 5, 7 / 10]]

private lemma restrictedLowerMatrix_rOne_zero_equiv (a b : Fin 3) :
    exampleRFIF.restrictedLowerMatrix rOne 0 (rOneBaseEquiv a) (rOneBaseEquiv b) =
      expLowerMat1 a b := by
  rw [GenAffineRFIF.restrictedLowerMatrix_apply, exampleRFIF.lowerMatrix_apply,
    exampleRFIF.gridInterval_zero, exampleRFIF.gridDomain_zero]
  have oa := rOneBaseEquiv_owner a
  have ob := rOneBaseEquiv_owner b
  have hsub1 : exampleRFIF.subinterval 1 = Icc (1 / 6) (1 / 3) := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin1]; norm_num
  have hsub2 : exampleRFIF.subinterval 2 = Icc (1 / 3) (1 / 2) := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin2]; norm_num
  have hsub3 : exampleRFIF.subinterval 3 = Icc (1 / 2) (2 / 3) := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin3]; norm_num
  have hdom1 : exampleRFIF.domainInterval 1 = Icc (1 / 6) (2 / 3) :=
    (exampleRFIF_domainInterval_of_val 1).2.1 exampleRFIF_fin1
  have hdom2 : exampleRFIF.domainInterval 2 = Icc (1 / 6) (2 / 3) :=
    (exampleRFIF_domainInterval_of_val 2).2.2.1 exampleRFIF_fin2
  have hdom3 : exampleRFIF.domainInterval 3 = Icc (1 / 3) (5 / 6) :=
    (exampleRFIF_domainInterval_of_val 3).2.2.2.1 exampleRFIF_fin3
  have hS1 : exampleRFIF.S 1 = fun u ↦ (-2 / 5 : ℝ) * u + 49 / 60 :=
    funext fun u ↦ (exampleRFIF_S_of_val 1 u).2.1 exampleRFIF_fin1
  have hS2 : exampleRFIF.S 2 = fun u ↦ (-1 / 5 : ℝ) * u + 47 / 60 :=
    funext fun u ↦ (exampleRFIF_S_of_val 2 u).2.2.1 exampleRFIF_fin2
  have hS3 : exampleRFIF.S 3 = fun u ↦ (3 / 5 : ℝ) * u + 2 / 5 :=
    funext fun u ↦ (exampleRFIF_S_of_val 3 u).2.2.2.1 exampleRFIF_fin3
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;>
    first
    | rw [oa.1 rfl, hdom1, hS1]
    | rw [oa.2.1 rfl, hdom2, hS2]
    | rw [oa.2.2 rfl, hdom3, hS3]
  all_goals rcases hb with rfl | rfl | rfl
  all_goals first
    | rw [ob.1 rfl, hsub1]
    | rw [ob.2.1 rfl, hsub2]
    | rw [ob.2.2 rfl, hsub3]
  all_goals
    split_ifs with hsub
    · first
      | (exfalso; rw [Icc_subset_Icc_iff (by norm_num)] at hsub
         rcases hsub with ⟨_, _⟩; linarith)
      | (rw [absInfOn_affine_of_nonneg (by norm_num) (by norm_num) (by norm_num)]
         norm_num [expLowerMat1])
    · solve
      | norm_num [expLowerMat1]
      | (exfalso; exact hsub (Icc_subset_Icc (by norm_num) (by norm_num)))

/-- Lower bound `17 / 10 ≤ exampleRFIF.upperRho rOne` (`L1916`, Table 1). -/
theorem upperRho_rOne_ge : 17 / 10 ≤ exampleRFIF.upperRho rOne := by
  let Θ₁ := ↥(exampleRFIF.thetaSet rOne 0 : Set (Fin (exampleRFIF.gridCount rOne 0)))
  let v : Θ₁ → ℝ := fun i ↦ ![9, 10, 6] (rOneBaseEquiv.symm i)
  have hv0 : 0 ≤ v := fun i ↦ by
    dsimp only [v]
    generalize rOneBaseEquiv.symm i = a
    fin_cases a <;> norm_num
  have hvne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h (rOneBaseEquiv 0)
    simp [v] at h0
  have hMv : ((17 / 10 : ℝ) • v) ≤ exampleRFIF.restrictedLowerMatrix rOne 0 *ᵥ v := fun i ↦ by
    rw [← rOneBaseEquiv.apply_symm_apply i]
    have heq : ∀ a : Fin 3,
        (exampleRFIF.restrictedLowerMatrix rOne 0 *ᵥ v) (rOneBaseEquiv a) =
          ∑ b : Fin 3, expLowerMat1 a b * ![9, 10, 6] b := fun a ↦ by
      rw [Matrix.mulVec, dotProduct, ← rOneBaseEquiv.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [restrictedLowerMatrix_rOne_zero_equiv a b]
      dsimp only [v]; rw [Equiv.symm_apply_apply]
    generalize rOneBaseEquiv.symm i = a
    rw [Pi.smul_apply, smul_eq_mul, heq a]
    dsimp only [v]; rw [Equiv.symm_apply_apply]
    fin_cases a <;> simp only [Fin.sum_univ_three] <;> norm_num [expLowerMat1]
  have hper := le_perronRoot_of_smul_le_mulVec
    (exampleRFIF.isEntrywiseNonneg_restrictedLowerMatrix rOne 0) hv0 hvne hMv
  exact hper.trans (exampleRFIF.perronRoot_restrictedLowerMatrix_le_upperRho rOne 0)

private noncomputable def expUpperMat2 : Fin 2 → Fin 2 → ℝ :=
  ![![23 / 30, 5 / 6],
    ![1 / 2, 1 / 2]]

private lemma restrictedUpperMatrix_rTwo_zero_equiv (a b : Fin 2) :
    exampleRFIF.restrictedUpperMatrix rTwo 0 (rTwoBaseEquiv a) (rTwoBaseEquiv b) =
      expUpperMat2 a b := by
  rw [GenAffineRFIF.restrictedUpperMatrix_apply]
  have oa := rTwoBaseEquiv_owner a
  have ob := rTwoBaseEquiv_owner b
  have hsub4 : exampleRFIF.subinterval 4 = Icc (2 / 3) (5 / 6) := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin4]; norm_num
  have hsub5 : exampleRFIF.subinterval 5 = Icc (5 / 6) 1 := by
    rw [exampleRFIF_subinterval_eq, exampleRFIF_fin5]; norm_num
  have hdom4 : exampleRFIF.domainInterval 4 = Icc (2 / 3) 1 :=
    (exampleRFIF_domainInterval_of_val 4).2.2.2.2.1 exampleRFIF_fin4
  have hdom5 : exampleRFIF.domainInterval 5 = Icc (2 / 3) 1 :=
    (exampleRFIF_domainInterval_of_val 5).2.2.2.2.2 exampleRFIF_fin5
  have hsub :
      exampleRFIF.gridInterval rTwo 0 (rTwoBaseEquiv b).1 ⊆
        exampleRFIF.gridDomain rTwo 0 (rTwoBaseEquiv a).1 := by
    rw [exampleRFIF.gridInterval_zero, exampleRFIF.gridDomain_zero]
    fin_cases a
    all_goals first | rw [oa.1 rfl, hdom4] | rw [oa.2 rfl, hdom5]
    all_goals fin_cases b
    all_goals first | rw [ob.1 rfl, hsub4] | rw [ob.2 rfl, hsub5]
    all_goals exact Icc_subset_Icc (by norm_num) (by norm_num)
  rw [exampleRFIF.upperMatrix_apply_of_subset rTwo 0 hsub, exampleRFIF.gridInterval_zero]
  have hS4 : exampleRFIF.S 4 = fun u ↦ (2 / 5 : ℝ) * u + 13 / 30 :=
    funext fun u ↦ (exampleRFIF_S_of_val 4 u).2.2.2.2.1 exampleRFIF_fin4
  have hS5 : exampleRFIF.S 5 = fun u ↦ (-1 / 2 : ℝ) :=
    funext fun u ↦ (exampleRFIF_S_of_val 5 u).2.2.2.2.2 exampleRFIF_fin5
  fin_cases a
  all_goals first | rw [oa.1 rfl, hS4] | rw [oa.2 rfl, hS5]
  all_goals fin_cases b
  all_goals first | rw [ob.1 rfl, hsub4] | rw [ob.2 rfl, hsub5]
  all_goals first
    | (rw [expUpperMat2, absSupOn_affine (by norm_num)]; norm_num)
    | (rw [expUpperMat2, absSupOn_const (by norm_num)]; norm_num)

/-- Upper bound `exampleRFIF.upperRho rTwo ≤ 13 / 10` (`L1916`, Table 1). -/
theorem upperRho_rTwo_le : exampleRFIF.upperRho rTwo ≤ 13 / 10 := by
  let Θ₂ := ↥(exampleRFIF.thetaSet rTwo 0 : Set (Fin (exampleRFIF.gridCount rTwo 0)))
  have : Nonempty Θ₂ := ⟨rTwoBaseEquiv 0⟩
  let w : Θ₂ → ℝ := fun i ↦ ![8, 5] (rTwoBaseEquiv.symm i)
  have hw_pos : ∀ i : Θ₂, 0 < w i := fun i ↦ by
    dsimp only [w]
    generalize rTwoBaseEquiv.symm i = a
    fin_cases a <;> norm_num
  have hcol : Matrix.collatzQuotient (exampleRFIF.restrictedUpperMatrix rTwo 0) w ≤ 13 / 10 := by
    rw [Matrix.collatzQuotient_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← rTwoBaseEquiv.apply_symm_apply i]
    have heq : ∀ a : Fin 2,
        (exampleRFIF.restrictedUpperMatrix rTwo 0 *ᵥ w) (rTwoBaseEquiv a) =
          ∑ b : Fin 2, expUpperMat2 a b * ![8, 5] b := fun a ↦ by
      rw [Matrix.mulVec, dotProduct, ← rTwoBaseEquiv.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [restrictedUpperMatrix_rTwo_zero_equiv a b]
      dsimp only [w]; rw [Equiv.symm_apply_apply]
    generalize rTwoBaseEquiv.symm i = a
    rw [heq a]
    dsimp only [w]; rw [Equiv.symm_apply_apply]
    fin_cases a <;> simp only [Fin.sum_univ_two] <;> norm_num [expUpperMat2]
  have hper := Matrix.perronRoot_le_collatzQuotient
    (exampleRFIF.isEntrywiseNonneg_restrictedUpperMatrix rTwo 0) hw_pos
  exact (exampleRFIF.upperRho_le rTwo 0).trans (hper.trans hcol)

/-- Strict comparison `0 < log ρ_1 / log 3` and `log ρ_2 / log 2 < log ρ_1 / log 3` (`L1922`). -/
theorem log_upperRho_rTwo_lt_rOne :
    0 < Real.log (exampleRFIF.upperRho rOne) / Real.log 3 ∧
      Real.log (exampleRFIF.upperRho rTwo) / Real.log 2 <
        Real.log (exampleRFIF.upperRho rOne) / Real.log 3 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hr1_ge : 17 / 10 ≤ exampleRFIF.upperRho rOne := upperRho_rOne_ge
  have hr1_pos : 0 < exampleRFIF.upperRho rOne := by linarith
  have h17_lt : 2 / 5 < Real.log (17 / 10 : ℝ) / Real.log 3 := by
    have hpow : ((3 : ℝ) ^ 2) < (17 / 10 : ℝ) ^ 5 := by norm_num
    have hlog_pow := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    rw [lt_div_iff₀ hlog3]
    linarith
  have hlog_r1 : 2 / 5 < Real.log (exampleRFIF.upperRho rOne) / Real.log 3 :=
    h17_lt.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) hr1_ge) hlog3.le)
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt (exampleRFIF.upperRho rTwo) 0 with hr2_le0 | hr2_pos
  · have hlog_r2_le0 : Real.log (exampleRFIF.upperRho rTwo) / Real.log 2 ≤ 0 := by
      have hr2_0 : exampleRFIF.upperRho rTwo = 0 :=
        le_antisymm hr2_le0 (exampleRFIF.upperRho_nonneg rTwo)
      rw [hr2_0, Real.log_zero, zero_div]
    linarith
  · have hr2_le : exampleRFIF.upperRho rTwo ≤ 13 / 10 := upperRho_rTwo_le
    have h13_lt : Real.log (13 / 10 : ℝ) / Real.log 2 < 2 / 5 := by
      have hpow : ((13 / 10 : ℝ) ^ 5) < (2 : ℝ) ^ 2 := by norm_num
      have hlog_pow := Real.log_lt_log (by norm_num) hpow
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      push_cast at hlog_pow
      rw [div_lt_iff₀ hlog2]
      linarith
    have hlog_r2 : Real.log (exampleRFIF.upperRho rTwo) / Real.log 2 < 2 / 5 :=
      (div_le_div_of_nonneg_right (Real.log_le_log hr2_pos hr2_le) hlog2.le).trans_lt h13_lt
    exact hlog_r2.trans hlog_r1

end SpectralRadiusBounds

end ExampleRFIF

end Papers.arxiv_2510_02754
