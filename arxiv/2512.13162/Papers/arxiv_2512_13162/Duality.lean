module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13162.SmallLength
public import Papers.arxiv_2512_13162.LargeLength
public import TauCeti.InformationTheory.Coding.EuclideanDual

import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singleton-Like Rank Bound, MRD Incompatibility, and Euclidean Duality

This module formalizes under standard Lean axioms the Singleton-like rank-metric bound, maximum
rank distance (MRD) codes and their relationship with $L_{\mathrm{rk}}$-optimality, and the
behavior of $L_{\mathrm{rk}}$-optimal linear rank-metric codes under Euclidean duality from
Appendix A of Castello, Santonastaso, and Scotti, *The maximum number of nonzero weights of linear
rank-metric codes* (`arXiv:2512.13162v1`).

## Main declarations

* `Papers.arxiv_2512_13162.minRankDist_le_length_sub_finrank`,
  `Papers.arxiv_2512_13162.finrank_mul_le_singleton_bound`,
  `Papers.arxiv_2512_13162.IsMRDRankCode`,
  `Papers.arxiv_2512_13162.IsSimplexRankCode.isMRDRankCode`,
  `Papers.arxiv_2512_13162.IsSimplexRankCode.isLRkOptimal`:
  coordinate and field-degree Singleton-like rank bounds, the MRD code predicate, equivalence
  invariance, and proof that simplex rank-metric codes ($n = km$) are simultaneously MRD and
  $L_{\mathrm{rk}}$-optimal.
* `Papers.arxiv_2512_13162.not_isMRDRankCode_of_isLRkOptimal_of_le`,
  `Papers.arxiv_2512_13162.not_isMRDRankCode_of_isLRkOptimal_of_lt_mul`,
  `Papers.arxiv_2512_13162.isLRkOptimal_and_isMRDRankCode_iff_eq_mul`,
  `Papers.arxiv_2512_13162.thm_A_1_simplex_counterexample`,
  `Papers.arxiv_2512_13162.not_thm_A_1_unrestricted`,
  `Papers.arxiv_2512_13162.thm_A_1_repaired_witness`:
  incompatibility of $L_{\mathrm{rk}}$-optimality and the MRD property whenever $1 < k < n < km$,
  exact characterization $(L_{\mathrm{rk}}\text{-optimal} \wedge \mathrm{MRD}) \iff n = km$ for
  nondegenerate codes with $1 < k < n$, a concrete $[4, 2, 2]_{2^2/2}$ simplex counterexample, the
  universal disproof of the unrestricted $1 < k < n$ formulation, and a $[4, 2]_{2^3/2}$ non-vacuity
  witness for the repaired theorem.
* `Papers.arxiv_2512_13162.rankWeight_eq_one_iff`,
  `Papers.arxiv_2512_13162.isNondegenerateRankCode_iff_one_lt_minRankDist_euclideanDual`,
  `Papers.arxiv_2512_13162.div_two_zpow_lt_two_or`,
  `Papers.arxiv_2512_13162.div_two_pow_lt_two_or_nat`,
  `Papers.arxiv_2512_13162.not_isLRkOptimal_euclideanDual_of_le`:
  characterization of nondegeneracy via $d(\mathcal{C}^\perp) > 1$, the dyadic partition
  inequality for $n \ge 5$, and non-closure of $L_{\mathrm{rk}}$-optimality under Euclidean
  duality in the small-length regime $5 \le n \le m$.
* `Papers.arxiv_2512_13162.dualCounterexampleGen`,
  `Papers.arxiv_2512_13162.dualCounterexampleCheck`,
  `Papers.arxiv_2512_13162.euclideanDual_generatedBy_dualCounterexampleGen`,
  `Papers.arxiv_2512_13162.areEquivalentRankCodes_dualCounterexampleGen_check`,
  `Papers.arxiv_2512_13162.isLRkOptimal_dualCounterexampleGen_of_four_le`,
  `Papers.arxiv_2512_13162.rankWeightSpectrum_eq_of_isLRkOptimal_and_euclideanDual_of_four_le`:
  the self-equivalent dual pair $(G, G')$ at $n = 4, k = 2$, simultaneous $L_{\mathrm{rk}}$-
  optimality for $m \ge 4$ with spectrum $\{2, 3, 4\}$, and uniqueness of the dimension and
  weight spectrum.
* `Papers.arxiv_2512_13162.largeLengthA_dual_eq`,
  `Papers.arxiv_2512_13162.largeLengthT_add_dual_eq`,
  `Papers.arxiv_2512_13162.not_isLRkOptimal_euclideanDual_of_gt`,
  `Papers.arxiv_2512_13162.not_isLRkOptimal_euclideanDual_of_five_le`,
  `Papers.arxiv_2512_13162.rankWeightSpectrum_eq_of_both_isLRkOptimal_finrank_three`,
  `Papers.arxiv_2512_13162.isLRkOptimal_dualCounterexampleGen_of_finrank_eq_three`:
  invariance $a^\perp = a$ and sum formula for $t + t^\perp$, non-closure of
  $L_{\mathrm{rk}}$-optimality under Euclidean duality for $n > m$ ($m \ge 4$ or
  $m = 3, n \ge 5$), and complete analysis of the $(m, n) = (3, 4)$ exception with spectrum
  $\{2, 3\}$.

## Source correspondence

* `main.tex`, Appendix A.1 (`lines 2025–2155`),
  Equation `\label{eq:boundgen}` and Theorem A.1: `finrank_mul_le_singleton_bound`,
  `IsMRDRankCode`, `not_isMRDRankCode_of_isLRkOptimal_of_le`,
  `not_isMRDRankCode_of_isLRkOptimal_of_lt_mul`, `isLRkOptimal_and_isMRDRankCode_iff_eq_mul`,
  `thm_A_1_simplex_counterexample`, `not_thm_A_1_unrestricted`, `thm_A_1_repaired_witness`.
* `main.tex`, Appendix A.2 (`lines 2161–2225`), Lemma A.2, Lemma A.3, Theorem A.4, and Remark A.5:
  `isNondegenerateRankCode_iff_one_lt_minRankDist_euclideanDual`, `div_two_zpow_lt_two_or`,
  `not_isLRkOptimal_euclideanDual_of_le`, `dualCounterexampleGen`, `dualCounterexampleCheck`,
  `isLRkOptimal_dualCounterexampleGen_of_four_le`,
  `rankWeightSpectrum_eq_of_isLRkOptimal_and_euclideanDual_of_four_le`.
* `main.tex`, Appendix A.2 (`lines 2231–2302`), Theorem A.6 and Remark A.7:
  `largeLengthA_dual_eq`, `largeLengthT_add_dual_eq`,
  `not_isLRkOptimal_euclideanDual_of_gt`, `not_isLRkOptimal_euclideanDual_of_five_le`,
  `rankWeightSpectrum_eq_of_both_isLRkOptimal_finrank_three`,
  `isLRkOptimal_dualCounterexampleGen_of_finrank_eq_three`.

## Formalization notes

* In `arXiv:2512.13162v1`, Appendix A.1, Theorem A.1 (`lines 2037–2155`), the hypothesis
  $1 < k < n$ omits the upper bound $n < km$. In Case 1 of the $n > m$ argument ($t = 0$,
  `lines 2127–2130`), dividing $(km - n)/n \ge (km - n)/2$ by $km - n$ requires $km - n > 0$
  ($n < km$); at the simplex boundary $n = km$ with $k \ge 2$ and $m \ge 2$, every
  $[km, k, m]_{q^m/q}$ simplex code satisfies $1 < k < n$, is nondegenerate and
  $L_{\mathrm{rk}}$-optimal ($|\mathrm{WS}(\mathcal{C})| = 1 = L_{\mathrm{rk}}(km, m, k, q)$),
  and achieves equality $mk = km(m - m + 1)$ in `\label{eq:boundgen}` (additionally, Case 2 at
  `line 2152` writes $\lfloor (km - 2k)/m \rfloor \ge k - 1$, which does not hold when $2k > m$,
  though $2^t d \le m$ directly yields a contradiction for all $n < km$ with $t \ge 1$).
  `not_isMRDRankCode_of_isLRkOptimal_of_lt_mul` proves the theorem for all $1 < k < n < km$,
  `isLRkOptimal_and_isMRDRankCode_iff_eq_mul` establishes the exact equivalence with $n = km$,
  `thm_A_1_simplex_counterexample` exhibits a concrete $[4, 2, 2]_{2^2/2}$ simplex code that is
  both $L_{\mathrm{rk}}$-optimal and MRD, `not_thm_A_1_unrestricted` proves the universal disproof
  of the unrestricted $1 < k < n$ statement, and `thm_A_1_repaired_witness` constructs a concrete
  $[4, 2]_{2^3/2}$ non-vacuity witness satisfying $1 < k < n < km$.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2512_13162

/-! ### 1. Singleton-Like Rank Bound, MRD Codes, and Simplex Optimality -/

/-- Coordinate Singleton bound for linear rank-metric codes: for any nontrivial `E`-linear code
`C ≤ (Fin n → E)` (`C ≠ ⊥`), `minRankDist F C ≤ n - Module.finrank E C + 1`. -/
theorem minRankDist_le_length_sub_finrank (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hC : C ≠ ⊥) :
    minRankDist F C ≤ n - Module.finrank E C + 1 := by
  set k := Module.finrank E C
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Submodule.finrank_eq_zero.not.mpr hC)
  have hkn : k ≤ n := (Submodule.finrank_le C).trans (Module.finrank_fin_fun E).le
  let π : C →ₗ[E] (Fin (k - 1) → E) :=
    { toFun := fun x i ↦ x.1 (Fin.castLE (by omega) i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdim := π.finrank_range_add_finrank_ker
  have hrange : Module.finrank E (LinearMap.range π) ≤ k - 1 :=
    (Submodule.finrank_le (LinearMap.range π)).trans (Module.finrank_fin_fun E).le
  have hker_ne : LinearMap.ker π ≠ ⊥ :=
    Submodule.finrank_eq_zero.not.mp (by change _ + _ = k at hdim; omega)
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_ne : (x : Fin n → E) ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
  let tail : Fin (n - (k - 1)) → E := fun r ↦ x.1 ⟨(k - 1) + (r : ℕ), by omega⟩
  have hspan_le : entrySpan F (x : Fin n → E) ≤ entrySpan F tail := by
    rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < k - 1
    · have hj0 : x.1 j = 0 := by simpa [π] using congrFun (LinearMap.mem_ker.mp hx_ker) ⟨j, hj⟩
      rw [hj0]; exact Submodule.zero_mem _
    · have hjeq : x.1 j = tail ⟨(j : ℕ) - (k - 1), by omega⟩ :=
        congrArg x.1 (Fin.ext (by dsimp; omega))
      rw [hjeq]; exact mem_entrySpan_self F tail _
  have hwt : rankWeight F (x : Fin n → E) ≤ n - k + 1 := by
    have hle1 : rankWeight F (x : Fin n → E) ≤ rankWeight F tail := by
      rw [rankWeight_def, rankWeight_def]; exact Submodule.finrank_mono hspan_le
    have hle2 := rankWeight_le_length F tail; omega
  exact (minRankDist_le_rankWeight F x.2 hc_ne).trans hwt

/-- **Singleton-like rank bound**: for any nontrivial `E`-linear code `C ≤ (Fin n → E)` (`C ≠ ⊥`)
over a finite-dimensional field extension `E / F`,
`[E : F] * dim_E C ≤ max [E : F] n * (min n [E : F] - minRankDist F C + 1)`. -/
theorem finrank_mul_le_singleton_bound (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hC : C ≠ ⊥) :
    Module.finrank F E * Module.finrank E C ≤
      max (Module.finrank F E) n * (min n (Module.finrank F E) - minRankDist F C + 1) := by
  set m := Module.finrank F E; set k := Module.finrank E C; set d := minRankDist F C
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Submodule.finrank_eq_zero.not.mpr hC)
  have hkn : k ≤ n := (Submodule.finrank_le C).trans (Module.finrank_fin_fun E).le
  have hd1 : 1 ≤ d := one_le_minRankDist F hC
  have hd_min : d ≤ min m n :=
    (rankWeightSpectrum_subset_Icc F C (minRankDist_mem_rankWeightSpectrum F hC)).2
  rcases le_or_gt n m with hnm | hmn
  · rw [max_eq_left hnm, min_eq_left hnm]
    have hd_le := minRankDist_le_length_sub_finrank F hC
    exact Nat.mul_le_mul_left m (by omega)
  · rw [max_eq_right hmn.le, min_eq_right hmn.le]
    have hdm : d ≤ m := by rw [min_eq_left hmn.le] at hd_min; exact hd_min
    let b := Module.finBasis F E
    let u : Fin (d - 1) → E := fun i ↦ b (Fin.castLE (by omega) i)
    let V : Submodule F E := Submodule.span F (Set.range u)
    have hdimV : Module.finrank F V = d - 1 :=
      (finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective _))).trans
        (Fintype.card_fin _)
    let φ : (Fin n → V) →ₗ[F] (Fin n → E) :=
      { toFun := fun f j ↦ (f j).1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ := fun _ _ hf ↦ funext fun j ↦ Subtype.ext (congrFun hf j)
    let W : Submodule F (Fin n → E) := LinearMap.range φ
    have hdimW : Module.finrank F W = n * (d - 1) := by
      rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi_fintype F]; simp [hdimV]
    have hinf : C.restrictScalars F ⊓ W = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c ⟨hcC, hcW⟩; by_contra hc_ne
      obtain ⟨f, rfl⟩ := hcW
      have hspan_le : entrySpan F (φ f) ≤ V := by
        rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (f j).2
      have hwt_le : rankWeight F (φ f) ≤ d - 1 := by
        rw [rankWeight_def, ← hdimV]; exact Submodule.finrank_mono hspan_le
      have hd_le := minRankDist_le_rankWeight F hcC hc_ne; omega
    have hdimC : Module.finrank F (C.restrictScalars F) = m * k := by
      have heq : Module.finrank F (C.restrictScalars F) = Module.finrank F C :=
        LinearEquiv.finrank_eq
          { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [heq, ← Module.finrank_mul_finrank F E C]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (C.restrictScalars F) W
    have hsup_le : Module.finrank F ↥(C.restrictScalars F ⊔ W) ≤ n * m :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_pi_fintype F]; simp [m])
    rw [hinf, finrank_bot, add_zero, hdimC, hdimW] at hgrass
    have hsplit : n * (d - 1) + n * (m - d + 1) = n * m := by
      have : (d - 1) + (m - d + 1) = m := by omega
      nlinarith
    omega

/-- A nontrivial linear rank-metric code `C ≤ (Fin n → E)` is a maximum rank distance (MRD) code
over `F` if it achieves equality in the Singleton-like rank bound. -/
def IsMRDRankCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  C ≠ ⊥ ∧
    Module.finrank F E * Module.finrank E C =
      max (Module.finrank F E) n * (min n (Module.finrank F E) - minRankDist F C + 1)

/-- Unfolding characterization of `IsMRDRankCode`. -/
@[simp, grind =]
theorem isMRDRankCode_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) :
    IsMRDRankCode F C ↔
      C ≠ ⊥ ∧
        Module.finrank F E * Module.finrank E C =
          max (Module.finrank F E) n * (min n (Module.finrank F E) - minRankDist F C + 1) := by
  rfl

/-- Rank-metric code equivalence preserves `IsMRDRankCode`. -/
theorem AreEquivalentRankCodes.isMRDRankCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)} (h : AreEquivalentRankCodes F C C') :
    IsMRDRankCode F C ↔ IsMRDRankCode F C' := by
  have hne : C ≠ ⊥ ↔ C' ≠ ⊥ := by
    rw [ne_eq, ne_eq, ← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, h.finrank_eq]
  rw [isMRDRankCode_def, isMRDRankCode_def, hne, h.finrank_eq, h.minRankDist_eq]

/-- Every simplex rank-metric code (`n = k * [E : F]`) of dimension `k ≥ 1` is an MRD code. -/
theorem IsSimplexRankCode.isMRDRankCode {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hC : IsSimplexRankCode F C) (hk : 1 ≤ Module.finrank E C) : IsMRDRankCode F C := by
  obtain ⟨hnd, hn_eq⟩ := (isSimplexRankCode_def F C).mp hC
  have hm : 1 ≤ Module.finrank F E := Module.finrank_pos
  have hn1 : 1 ≤ n := by rw [hn_eq]; exact Nat.mul_pos hk hm
  have hmn : Module.finrank F E ≤ n := by
    rw [hn_eq]; simpa using Nat.mul_le_mul_right (Module.finrank F E) hk
  rw [isMRDRankCode_def]
  refine ⟨ne_bot_of_isNondegenerateRankCode F hn1 hnd, ?_⟩
  rw [max_eq_right hmn, min_eq_right hmn, hC.minRankDist_eq hk]
  have hsub : Module.finrank F E - Module.finrank F E + 1 = 1 := by omega
  rw [hsub, mul_one, mul_comm]; exact hn_eq.symm

/-- Over a finite field `E`, every simplex rank-metric code of dimension `k ≥ 1` is
$L_{\mathrm{rk}}$-optimal. -/
theorem IsSimplexRankCode.isLRkOptimal {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hC : IsSimplexRankCode F C) (hk : 1 ≤ Module.finrank E C) : IsLRkOptimal F C := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨hnd, hn_eq⟩ := (isSimplexRankCode_def F C).mp hC
  rw [isLRkOptimal_def]
  refine ⟨hnd, ?_⟩
  rw [hC.ncard_rankWeightSpectrum hk]
  exact ((congrArg (fun x ↦ maxCodeWeightSpectrumSize F E x (Module.finrank E C)) hn_eq).trans
    (maxCodeWeightSpectrumSize_mul_finrank F E hk)).symm

/-! ### 2. Incompatibility of $L_{\mathrm{rk}}$-Optimality and MRD Codes for $n < km$ -/

private lemma add_one_lt_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 1 < 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have hp : 1 ≤ 2 ^ (d + 2) := Nat.one_le_pow _ 2 two_pos
    rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]
    omega

/-- In the small-length regime `n ≤ [E : F]` with `1 < dim_E C < n`, no $L_{\mathrm{rk}}$-optimal
code is an MRD code. -/
theorem not_isMRDRankCode_of_isLRkOptimal_of_le (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hnm : n ≤ Module.finrank F E) (hk1 : 1 < Module.finrank E C)
    (hkn : Module.finrank E C < n) (hopt : IsLRkOptimal F C) :
    ¬ IsMRDRankCode F C := by
  intro hmrd
  rw [isMRDRankCode_def] at hmrd
  obtain ⟨hC_ne, heq⟩ := hmrd
  set m := Module.finrank F E
  set k := Module.finrank E C
  set d := minRankDist F C
  have hd_n : d ≤ n :=
    (rankWeightSpectrum_subset_Icc_length F C (minRankDist_mem_rankWeightSpectrum F hC_ne)).2
  rw [max_eq_left hnm, min_eq_left hnm] at heq
  have hm_pos : 0 < m := by omega
  have hk_eq : k = n - d + 1 := Nat.eq_of_mul_eq_mul_left hm_pos heq
  have hd_eq : d = n - k + 1 := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_le_s : d ≤ smallLengthParam n k :=
    minRankDist_le_smallLengthParam_of_isLRkOptimal F hnm hopt
  rw [smallLengthParam_def] at hd_le_s
  have hd_le_div : d ≤ n / 2 ^ (k - 1) := by omega
  have hmul_le : 2 ^ (k - 1) * (n - k + 1) ≤ n := by
    rw [← hd_eq]
    exact (Nat.mul_le_mul_left _ hd_le_div).trans (Nat.mul_div_le n (2 ^ (k - 1)))
  have hpow_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 two_pos
  have hpow_k : 2 ^ (k - 1) * 2 = 2 ^ k := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hdecomp : 2 ^ (k - 1) * (n - k + 1) = 2 ^ k + 2 ^ (k - 1) * (n - k - 1) := by
    rw [show n - k + 1 = 2 + (n - k - 1) by omega, mul_add, hpow_k]
  have hrem_le : n - k - 1 ≤ 2 ^ (k - 1) * (n - k - 1) := by
    simpa using Nat.mul_le_mul_right (n - k - 1) hpow_pos
  have h2k_le : 2 ^ k ≤ k + 1 := by omega
  exact absurd h2k_le (not_le_of_gt (add_one_lt_two_pow (by omega)))

/-- Whenever `1 < k < n < k * [E : F]` (`k = dim_E C`), an $L_{\mathrm{rk}}$-optimal linear
rank-metric code over a finite extension `E / F` cannot be an MRD code. -/
theorem not_isMRDRankCode_of_isLRkOptimal_of_lt_mul (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hk1 : 1 < Module.finrank E C) (hkn : Module.finrank E C < n)
    (hn : n < Module.finrank E C * Module.finrank F E) (hopt : IsLRkOptimal F C) :
    ¬ IsMRDRankCode F C := by
  rcases le_or_gt n (Module.finrank F E) with hnm | hmn
  · exact not_isMRDRankCode_of_isLRkOptimal_of_le F hnm hk1 hkn hopt
  · intro hmrd
    have _ : FiniteDimensional F E := Module.Finite.of_finite
    rw [isMRDRankCode_def] at hmrd
    obtain ⟨hC_ne, heq⟩ := hmrd
    set m := Module.finrank F E
    set k := Module.finrank E C
    set d := minRankDist F C
    have hm1 : 1 ≤ m := Module.finrank_pos
    have hdm : d ≤ m := by
      have hmem := rankWeightSpectrum_subset_Icc F C (minRankDist_mem_rankWeightSpectrum F hC_ne)
      rw [min_eq_left hmn.le] at hmem; exact hmem.2
    rw [max_eq_right hmn.le, min_eq_right hmn.le] at heq
    have hnd_eq : n * (m - d) = k * m - n := by
      have h1 : n * (m - d + 1) = n * (m - d) + n := by ring
      have hmk : m * k = k * m := mul_comm m k
      omega
    have hd2 : 2 ≤ d := by
      have hd1 := one_le_minRankDist F hC_ne
      by_contra hd_lt
      have hd_one : d = 1 := by omega
      rw [hd_one, show m - 1 + 1 = m by omega] at heq
      have hkn_eq : k = n := Nat.eq_of_mul_eq_mul_left hm1 (by linarith)
      omega
    set t := largeLengthT n m k
    set a := largeLengthA n m k
    have hd_le_div : d ≤ a / 2 ^ (t + 1) := by
      have hd_le_h := minRankDist_le_largeLengthParam_of_isLRkOptimal F rfl rfl hmn hn.le hopt
      rw [largeLengthParam_def] at hd_le_h
      change d ≤ max (a / 2 ^ (t + 1)) 1 at hd_le_h
      omega
    have hmul_a : 2 ^ (t + 1) * d ≤ a :=
      (Nat.mul_le_mul_left _ hd_le_div).trans (Nat.mul_div_le a (2 ^ (t + 1)))
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · have han := sub_largeLengthT_sub_two_mul_add_largeLengthA hmn hn.le
      change (k - t - 2) * m + a = n at han
      rw [ht0, Nat.sub_zero] at han
      have hkm_split : (k - 2) * m + 2 * m = k * m := by
        have : (k - 2) + 2 = k := by omega
        nlinarith only [this]
      have h2d_le : 2 * d ≤ a := by simpa [ht0] using hmul_a
      have h2md : k * m - n ≤ 2 * (m - d) := by omega
      have hmul_n : n * (k * m - n) ≤ 2 * (n * (m - d)) := by
        have := Nat.mul_le_mul_left n h2md
        linarith only [this]
      rw [hnd_eq] at hmul_n
      have hpos_def : 0 < k * m - n := by omega
      have hn3 : 3 ≤ n := by omega
      have hgt : 2 * (k * m - n) < n * (k * m - n) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos_def
      omega
    · have ha_le : a ≤ 2 * m := largeLengthA_le_two_mul hmn hn.le
      have hpow_d : 2 ^ t * d ≤ m := by
        rw [pow_succ'] at hmul_a; linarith only [hmul_a, ha_le]
      have hpow_lt_n : 2 ^ (t + 1) < n := by
        have h1 : 2 ^ (t + 1) ≤ m := by
          rw [pow_succ']
          have := Nat.mul_le_mul_left (2 ^ t) hd2
          linarith only [this, hpow_d]
        omega
      have hpt1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ 2 two_pos
      have h2t_md : (2 ^ t - 1) * m ≤ 2 ^ t * (m - d) := by
        have hsplit : (2 ^ t - 1) * m + m = 2 ^ t * m := by
          rw [← add_one_mul, Nat.sub_add_cancel hpt1]
        have hsub : 2 ^ t * (m - d) + 2 ^ t * d = 2 ^ t * m := by
          rw [← mul_add, Nat.sub_add_cancel hdm]
        omega
      have hdiv_lt : k * m - n < (t + 1) * m := by
        have hmod : (k * m - n) % m < m := Nat.mod_lt _ hm1
        have hdiv : m * t + (k * m - n) % m = k * m - n := by
          rw [show t = (k * m - n) / m from largeLengthT_def n m k]
          exact Nat.div_add_mod _ m
        have hmt : (t + 1) * m = m * t + m := by ring
        omega
      have hlt_m : (2 ^ t - 1) * n * m < 2 ^ t * (t + 1) * m := by
        have h1 : (2 ^ t - 1) * m * n ≤ 2 ^ t * (m - d) * n := Nat.mul_le_mul_right n h2t_md
        have h2 : 2 ^ t * (n * (m - d)) < 2 ^ t * ((t + 1) * m) :=
          Nat.mul_lt_mul_of_pos_left (hnd_eq ▸ hdiv_lt) hpt1
        have hr1 : (2 ^ t - 1) * n * m = (2 ^ t - 1) * m * n := by ring
        have hr2 : 2 ^ t * (m - d) * n = 2 ^ t * (n * (m - d)) := by ring
        have hr3 : 2 ^ t * ((t + 1) * m) = 2 ^ t * (t + 1) * m := by ring
        omega
      have hlt_n : (2 ^ t - 1) * n < 2 ^ t * (t + 1) :=
        Nat.lt_of_mul_lt_mul_right hlt_m
      have ht_pow : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
      have hge_n : 2 ^ t * (t + 1) < (2 ^ t - 1) * n := by
        have h2t_ge : 1 ≤ 2 ^ t - 1 := by omega
        have ht_le2 : t + 1 ≤ 2 * (2 ^ t - 1) := by omega
        have hstep1 : 2 ^ t * (t + 1) ≤ (2 ^ t - 1) * 2 ^ (t + 1) := by
          have hm1 := Nat.mul_le_mul_left (2 ^ t) ht_le2
          have hr : 2 ^ t * (2 * (2 ^ t - 1)) = (2 ^ t - 1) * 2 ^ (t + 1) := by
            rw [pow_succ']; ring
          omega
        have hstep2 : (2 ^ t - 1) * 2 ^ (t + 1) < (2 ^ t - 1) * n :=
          Nat.mul_lt_mul_of_pos_left hpow_lt_n h2t_ge
        omega
      omega

/-- **Exact characterization of simultaneous $L_{\mathrm{rk}}$-optimality and MRD property**: for
any nondegenerate `[n, k]` rank-metric code `C` over a finite extension `E / F` with `1 < k < n`,
`C` is both $L_{\mathrm{rk}}$-optimal and MRD if and only if `n = k * [E : F]` (i.e. `C` is a
simplex rank-metric code). -/
theorem isLRkOptimal_and_isMRDRankCode_iff_eq_mul (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hk1 : 1 < Module.finrank E C) (hkn : Module.finrank E C < n)
    (hnd : IsNondegenerateRankCode F C) :
    (IsLRkOptimal F C ∧ IsMRDRankCode F C) ↔
      n = Module.finrank E C * Module.finrank F E := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  refine ⟨fun ⟨hopt, hmrd⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have hle := length_le_mul_finrank_of_isNondegenerateRankCode F hnd
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd hmrd (not_isMRDRankCode_of_isLRkOptimal_of_lt_mul F hk1 hkn hlt hopt)
    · exact heq
  · have hS : IsSimplexRankCode F C := (isSimplexRankCode_def F C).mpr ⟨hnd, hn⟩
    exact ⟨hS.isLRkOptimal (by omega), hS.isMRDRankCode (by omega)⟩

/-- **Concrete `[4, 2, 2]_{2^2/2}` simplex counterexample at `n = k * m`**: over `F = ZMod 2` and
`E = GaloisField 2 2` (`m = 2, k = 2, n = 4 = k * m`, satisfying `1 < k < n`), there exists a
nondegenerate `[4, 2, 2]_{2^2/2}` code `C` that is simultaneously $L_{\mathrm{rk}}$-optimal and an
MRD code. -/
theorem thm_A_1_simplex_counterexample :
    ∃ C : TauCeti.LinearCode (GaloisField 2 2) (Fin 4),
      Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ∧
      Module.finrank (GaloisField 2 2) C = 2 ∧
      minRankDist (ZMod 2) C = 2 ∧
      IsNondegenerateRankCode (ZMod 2) C ∧
      IsLRkOptimal (ZMod 2) C ∧
      IsMRDRankCode (ZMod 2) C := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  obtain ⟨α, hα⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 2)
  let ns : Fin 2 → ℕ := ![2, 2]
  have hns_pos : ∀ i : Fin 2, 1 ≤ ns i := fun i ↦ by fin_cases i <;> decide
  have hns_le : ∀ i : Fin 2, ns i ≤ Module.finrank (ZMod 2) (GaloisField 2 2) := by
    rw [hm]; intro i; fin_cases i <;> decide
  have hn : ∑ i : Fin 2, ns i = 4 := by decide
  let C := blockPowerCode α ns hn
  have hk : Module.finrank (GaloisField 2 2) C = 2 := finrank_blockPowerCode α hns_pos hn
  have hnd : IsNondegenerateRankCode (ZMod 2) C :=
    isNondegenerateRankCode_blockPowerCode (ZMod 2) hα hns_pos hns_le hn
  have hS : IsSimplexRankCode (ZMod 2) C :=
    (isSimplexRankCode_def (ZMod 2) C).mpr ⟨hnd, by rw [hk, hm]⟩
  have hk1 : 1 ≤ Module.finrank (GaloisField 2 2) C := by omega
  exact ⟨C, hm, hk, (hS.minRankDist_eq hk1).trans hm, hnd, hS.isLRkOptimal hk1,
    hS.isMRDRankCode hk1⟩

/-- Universal disproof of the unrestricted `1 < k < n` formulation of Theorem A.1
(`main.tex` lines 2037–2039) omitting `n < k * [E : F]`: over `ZMod 2` and `GaloisField 2 2`,
the `[4, 2, 2]_{2^2/2}` simplex code satisfies `1 < dim_E C < 4`, is nondegenerate and
$L_{\mathrm{rk}}$-optimal, and is simultaneously an MRD code. -/
theorem not_thm_A_1_unrestricted :
    ¬ ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Finite E] {n : ℕ}
        (C : TauCeti.LinearCode E (Fin n)),
        1 < Module.finrank E C → Module.finrank E C < n →
        IsNondegenerateRankCode F C → IsLRkOptimal F C → ¬ IsMRDRankCode F C := by
  intro h
  obtain ⟨C, -, hk, -, hnd, hopt, hmrd⟩ := thm_A_1_simplex_counterexample
  exact h (ZMod 2) (GaloisField 2 2) C (by omega) (by omega) hnd hopt hmrd

/-- Non-vacuity witness for the repaired Theorem A.1 (`1 < k < n < k * [E : F]`): over
`F = ZMod 2` and `E = GaloisField 2 3` (`m = 3, k = 2, n = 4`, satisfying `1 < 2 < 4 < 6`),
there exists a nondegenerate $L_{\mathrm{rk}}$-optimal `[4, 2]_{2^3/2}` code `C` (with
rank-weight spectrum `{2, 3}`) that is not an MRD code. -/
theorem thm_A_1_repaired_witness :
    ∃ C : TauCeti.LinearCode (GaloisField 2 3) (Fin 4),
      Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
      Module.finrank (GaloisField 2 3) C = 2 ∧
      IsNondegenerateRankCode (ZMod 2) C ∧
      IsLRkOptimal (ZMod 2) C ∧
      ¬ IsMRDRankCode (ZMod 2) C := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 3)
  let C := largeLengthCode x (n := 4) (m := 3) (k := 2) (by decide) (by decide) (by decide)
  have hk : Module.finrank (GaloisField 2 3) C = 2 :=
    finrank_largeLengthCode x (by decide) (by decide) (by decide)
  have hnd : IsNondegenerateRankCode (ZMod 2) C :=
    isNondegenerateRankCode_largeLengthCode (ZMod 2) (by decide) (by decide) (by decide) hm hx
  have hopt : IsLRkOptimal (ZMod 2) C :=
    isLRkOptimal_largeLengthCode (ZMod 2) (by decide) (by decide) (by decide) hm hx
  have hnmrd : ¬ IsMRDRankCode (ZMod 2) C :=
    not_isMRDRankCode_of_isLRkOptimal_of_lt_mul (ZMod 2) (by omega) (by omega)
      (by rw [hk, hm]; decide) hopt
  exact ⟨C, hm, hk, hnd, hopt, hnmrd⟩

/-! ### 3. Euclidean Duality, Nondegeneracy Criterion, and the $n \le m$ Regime -/

/-- A word `y : Fin n → E` has rank weight `1` over `F` if and only if `y` is a nonzero `E`-scalar
multiple of a nonzero `F`-valued vector mapped into `E`. -/
theorem rankWeight_eq_one_iff (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {y : Fin n → E} :
    rankWeight F y = 1 ↔
      ∃ (α : E) (a : Fin n → F), α ≠ 0 ∧ a ≠ 0 ∧ y = α • fun i ↦ algebraMap F E (a i) := by
  constructor
  · intro h1
    rw [rankWeight_def] at h1
    let b := Module.finBasis F (entrySpan F y)
    let i0 : Fin (Module.finrank F (entrySpan F y)) := ⟨0, by omega⟩
    let α : E := (b i0).1
    have hα : α ≠ 0 := fun h0 ↦ b.ne_zero i0 (Subtype.ext h0)
    let a : Fin n → F := fun j ↦ b.repr ⟨y j, mem_entrySpan_self F y j⟩ i0
    have hy : y = α • fun j ↦ algebraMap F E (a j) := by
      ext j
      have hrep := b.sum_repr ⟨y j, mem_entrySpan_self F y j⟩
      have hsingle : ∀ idx : Fin (Module.finrank F (entrySpan F y)), idx ≠ i0 →
          b.repr ⟨y j, mem_entrySpan_self F y j⟩ idx • b idx = 0 := fun idx hidx ↦
        False.elim (by have := idx.2; dsimp [i0] at hidx; omega)
      rw [Fintype.sum_eq_single i0 hsingle] at hrep
      have hval := (congrArg Subtype.val hrep).symm
      change y j = a j • α at hval
      rw [hval, Algebra.smul_def, mul_comm]; rfl
    have ha : a ≠ 0 := by
      intro ha0
      have hy0 : y = 0 := by rw [hy, ha0]; ext j; simp
      rw [hy0, entrySpan_zero, finrank_bot] at h1
      omega
    exact ⟨α, a, hα, ha, hy⟩
  · rintro ⟨α, a, hα, ha, rfl⟩
    let v : Fin n → E := fun i ↦ algebraMap F E (a i)
    rw [rankWeight_smul_of_ne_zero F hα v, rankWeight_def]
    have ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hall; exact ha (funext hall)
    have hspan : entrySpan F v = Submodule.span F ({(1 : E)} : Set E) := by
      refine le_antisymm ?_ ?_
      · rw [entrySpan_def, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [show v i = a i • (1 : E) by simp [v, Algebra.smul_def]]
        exact Submodule.smul_mem _ (a i) (Submodule.mem_span_singleton_self 1)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hmem := Submodule.smul_mem (entrySpan F v) (a i0)⁻¹ (mem_entrySpan_self F v i0)
        rwa [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hi0, map_one] at hmem
    rw [hspan, finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)]

/-- **Dual minimum-distance criterion for nondegeneracy**: an `E`-linear code `C ≤ (Fin n → E)`
with `dim_E C < n` is nondegenerate over `F` if and only if `1 < minRankDist F C.euclideanDual`. -/
theorem isNondegenerateRankCode_iff_one_lt_minRankDist_euclideanDual (F : Type*) {E : Type*}
    [Field F] [Field E] [Algebra F E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hkn : Module.finrank E C < n) :
    IsNondegenerateRankCode F C ↔ 1 < minRankDist F C.euclideanDual := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  have hne_bot : C.euclideanDual ≠ ⊥ := Submodule.finrank_eq_zero.not.mp (by omega)
  have hd_ge1 : 1 ≤ minRankDist F C.euclideanDual := one_le_minRankDist F hne_bot
  rw [isNondegenerateRankCode_iff_forall_ne_zero_dotProduct]
  constructor
  · intro hnd
    obtain ⟨y, hy_mem, hy_ne, hy_wt⟩ :=
      (mem_rankWeightSpectrum_iff F).mp (minRankDist_mem_rankWeightSpectrum F hne_bot)
    by_contra hnot
    have hd_eq1 : minRankDist F C.euclideanDual = 1 := by omega
    rw [hd_eq1] at hy_wt
    obtain ⟨α, a, hα, ha, rfl⟩ := (rankWeight_eq_one_iff F).mp hy_wt
    have hv_mem : (fun i ↦ algebraMap F E (a i)) ∈ C.euclideanDual := by
      have hsmul := C.euclideanDual.smul_mem α⁻¹ hy_mem
      rwa [inv_smul_smul₀ hα] at hsmul
    obtain ⟨c, hc, hdot⟩ := hnd a ha
    exact hdot ((Submodule.mem_euclideanDual'.mp hv_mem) c hc)
  · intro hgt a ha
    by_contra! hall
    let v : Fin n → E := fun i ↦ algebraMap F E (a i)
    have hv_mem : v ∈ C.euclideanDual := Submodule.mem_euclideanDual'.mpr hall
    have hv_wt : rankWeight F v = 1 :=
      (rankWeight_eq_one_iff F).mpr ⟨1, a, one_ne_zero, ha, (one_smul E v).symm⟩
    have hv_ne : v ≠ 0 := (rankWeight_pos_iff F).mp (by omega)
    have hle := minRankDist_le_rankWeight F hv_mem hv_ne
    omega

private lemma two_mul_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m < 2 ^ m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have hp : 2 ≤ 2 ^ (d + 3) := by
      simpa using Nat.pow_le_pow_right two_pos (by omega : 1 ≤ d + 3)
    rw [show d + 1 + 3 = (d + 3) + 1 by omega, pow_succ]
    omega

/-- **Dyadic partition inequality over `ℤ`/`ℚ`**: for `5 ≤ n` and integers `a, b : ℤ` with
`a + b = n`, either `n / 2 ^ (a - 1) < 2` or `n / 2 ^ (b - 1) < 2`. -/
theorem div_two_zpow_lt_two_or {n : ℕ} (hn : 5 ≤ n) {a b : ℤ} (hab : a + b = (n : ℤ)) :
    (n : ℚ) / (2 : ℚ) ^ (a - 1) < 2 ∨ (n : ℚ) / (2 : ℚ) ^ (b - 1) < 2 := by
  have key : ∀ {x : ℤ}, (n : ℤ) ≤ 2 * x → (n : ℚ) / (2 : ℚ) ^ (x - 1) < 2 := by
    intro x hx
    have hx3 : 3 ≤ x := by omega
    lift x to ℕ using (by omega)
    have hm3 : 3 ≤ x := by exact_mod_cast hx3
    have hnm : n ≤ 2 * x := by exact_mod_cast hx
    have hexp : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, div_lt_iff₀ (by positivity)]
    have hpow : 2 * 2 ^ (x - 1) = 2 ^ x := by
      rw [mul_comm, ← pow_succ, show x - 1 + 1 = x by omega]
    have hlt_nat : n < 2 * 2 ^ (x - 1) := by
      rw [hpow]; exact hnm.trans_lt (two_mul_lt_two_pow hm3)
    exact_mod_cast hlt_nat
  rcases (by omega : (n : ℤ) ≤ 2 * a ∨ (n : ℤ) ≤ 2 * b) with ha | hb
  · exact Or.inl (key ha)
  · exact Or.inr (key hb)

/-- Natural-number floor corollary of `div_two_zpow_lt_two_or`: for `5 ≤ n` and `a + b = n`,
`n / 2 ^ (a - 1) < 2 ∨ n / 2 ^ (b - 1) < 2`. -/
theorem div_two_pow_lt_two_or_nat {n a b : ℕ} (hn : 5 ≤ n) (hab : a + b = n) :
    n / 2 ^ (a - 1) < 2 ∨ n / 2 ^ (b - 1) < 2 := by
  have key : ∀ {x : ℕ}, n ≤ 2 * x → n / 2 ^ (x - 1) < 2 := by
    intro x hx
    have hx3 : 3 ≤ x := by omega
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_succ', show x - 1 + 1 = x by omega]
    exact hx.trans_lt (two_mul_lt_two_pow hx3)
  rcases (by omega : n ≤ 2 * a ∨ n ≤ 2 * b) with ha | hb
  · exact Or.inl (key ha)
  · exact Or.inr (key hb)

private lemma two_le_minRankDist_and_finrank_lt_of_both_nondeg (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hn1 : 1 ≤ n)
    (hnd : IsNondegenerateRankCode F C) (hnd_dual : IsNondegenerateRankCode F C.euclideanDual) :
    1 ≤ Module.finrank E C ∧ Module.finrank E C < n ∧
      1 ≤ Module.finrank E C.euclideanDual ∧ Module.finrank E C.euclideanDual < n ∧
      2 ≤ minRankDist F C ∧ 2 ≤ minRankDist F C.euclideanDual := by
  have hne : C ≠ ⊥ := ne_bot_of_isNondegenerateRankCode F hn1 hnd
  have hne_dual : C.euclideanDual ≠ ⊥ := ne_bot_of_isNondegenerateRankCode F hn1 hnd_dual
  have hk1 : 1 ≤ Module.finrank E C :=
    Nat.one_le_iff_ne_zero.mpr (Submodule.finrank_eq_zero.not.mpr hne)
  have hk1_dual : 1 ≤ Module.finrank E C.euclideanDual :=
    Nat.one_le_iff_ne_zero.mpr (Submodule.finrank_eq_zero.not.mpr hne_dual)
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  have hkn : Module.finrank E C < n := by omega
  have hkn_dual : Module.finrank E C.euclideanDual < n := by omega
  have hd_dual : 1 < minRankDist F C.euclideanDual :=
    (isNondegenerateRankCode_iff_one_lt_minRankDist_euclideanDual F hkn).mp hnd
  have hd_primal : 1 < minRankDist F C := by
    have h := (isNondegenerateRankCode_iff_one_lt_minRankDist_euclideanDual F hkn_dual).mp hnd_dual
    rwa [Submodule.euclideanDual_euclideanDual] at h
  exact ⟨hk1, hkn, hk1_dual, hkn_dual, hd_primal, hd_dual⟩

/-- **Non-closure of $L_{\mathrm{rk}}$-optimality under Euclidean duality for `5 ≤ n ≤ [E : F]`**:
if `C` is $L_{\mathrm{rk}}$-optimal, then `C.euclideanDual` is not $L_{\mathrm{rk}}$-optimal. -/
theorem not_isLRkOptimal_euclideanDual_of_le (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hn : 5 ≤ n)
    (hnm : n ≤ Module.finrank F E) (hopt : IsLRkOptimal F C) :
    ¬ IsLRkOptimal F C.euclideanDual := by
  intro hopt_dual
  obtain ⟨hnd, -⟩ := (isLRkOptimal_def F C).mp hopt
  obtain ⟨hnd_dual, -⟩ := (isLRkOptimal_def F C.euclideanDual).mp hopt_dual
  obtain ⟨-, -, -, -, hd, hd_dual⟩ :=
    two_le_minRankDist_and_finrank_lt_of_both_nondeg F (by omega) hnd hnd_dual
  have hs := hd.trans (minRankDist_le_smallLengthParam_of_isLRkOptimal F hnm hopt)
  have hs_dual := hd_dual.trans (minRankDist_le_smallLengthParam_of_isLRkOptimal F hnm hopt_dual)
  rw [smallLengthParam_def] at hs hs_dual
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  rcases div_two_pow_lt_two_or_nat hn hsum with hlt | hlt_dual <;> omega

/-- Explicit disjunction form for `5 ≤ n ≤ [E : F]`: if `C` is $L_{\mathrm{rk}}$-optimal, then
`C.euclideanDual` is either degenerate or fails to attain the maximum weight-spectrum size. -/
theorem not_isNondegenerateRankCode_or_not_isLRkOptimal_euclideanDual_of_le (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} (hn : 5 ≤ n) (hnm : n ≤ Module.finrank F E)
    (hopt : IsLRkOptimal F C) :
    ¬ IsNondegenerateRankCode F C.euclideanDual ∨ ¬ IsLRkOptimal F C.euclideanDual :=
  Or.inr (not_isLRkOptimal_euclideanDual_of_le F hn hnm hopt)

/-! ### 4. The $n = 4, k = 2$ Dual Pair $(G, G')$ and $m \ge 4$ Exception -/

/-- The `2 × 4` generator matrix
$G = \begin{bmatrix} 1 & \lambda & 0 & 0 \\ 0 & 0 & 1 & \lambda \end{bmatrix}$. -/
def dualCounterexampleGen {E : Type*} [Field E] (lam : E) : Matrix (Fin 2) (Fin 4) E :=
  Matrix.of ![![1, lam, 0, 0], ![0, 0, 1, lam]]

/-- The `2 × 4` dual generator matrix
$G' = \begin{bmatrix} \lambda & -1 & 0 & 0 \\ 0 & 0 & \lambda & -1 \end{bmatrix}$. -/
def dualCounterexampleCheck {E : Type*} [Field E] (lam : E) : Matrix (Fin 2) (Fin 4) E :=
  Matrix.of ![![lam, -1, 0, 0], ![0, 0, lam, -1]]

/-- Entry unfolding of `dualCounterexampleGen`. -/
@[simp, grind =]
theorem dualCounterexampleGen_apply {E : Type*} [Field E] (lam : E) (i : Fin 2) (j : Fin 4) :
    dualCounterexampleGen lam i j = ![![1, lam, 0, 0], ![0, 0, 1, lam]] i j := by rfl

/-- Entry unfolding of `dualCounterexampleCheck`. -/
@[simp, grind =]
theorem dualCounterexampleCheck_apply {E : Type*} [Field E] (lam : E) (i : Fin 2) (j : Fin 4) :
    dualCounterexampleCheck lam i j = ![![lam, -1, 0, 0], ![0, 0, lam, -1]] i j := by rfl

/-- Exact identification of `dualCounterexampleGen lam` with `blockPowerMatrix lam ![2, 2]`. -/
theorem dualCounterexampleGen_eq_blockPowerMatrix {E : Type*} [Field E] (lam : E) :
    dualCounterexampleGen lam = blockPowerMatrix lam ![2, 2] (by decide) := by
  have hp0 : finSigmaFinEquiv.symm
      (Fin.cast (by decide : 4 = ∑ i : Fin 2, ![2, 2] i) ⟨0, by decide⟩) =
      (⟨0, ⟨0, by decide⟩⟩ : Σ i : Fin 2, Fin (![2, 2] i)) := by decide
  have hp1 : finSigmaFinEquiv.symm
      (Fin.cast (by decide : 4 = ∑ i : Fin 2, ![2, 2] i) ⟨1, by decide⟩) =
      (⟨0, ⟨1, by decide⟩⟩ : Σ i : Fin 2, Fin (![2, 2] i)) := by decide
  have hp2 : finSigmaFinEquiv.symm
      (Fin.cast (by decide : 4 = ∑ i : Fin 2, ![2, 2] i) ⟨2, by decide⟩) =
      (⟨1, ⟨0, by decide⟩⟩ : Σ i : Fin 2, Fin (![2, 2] i)) := by decide
  have hp3 : finSigmaFinEquiv.symm
      (Fin.cast (by decide : 4 = ∑ i : Fin 2, ![2, 2] i) ⟨3, by decide⟩) =
      (⟨1, ⟨1, by decide⟩⟩ : Σ i : Fin 2, Fin (![2, 2] i)) := by decide
  ext i j; rw [dualCounterexampleGen_apply, blockPowerMatrix_apply]; dsimp only
  fin_cases j
  · rw [hp0]; fin_cases i <;> simp
  · rw [hp1]; fin_cases i <;> simp
  · rw [hp2]; fin_cases i <;> simp
  · rw [hp3]; fin_cases i <;> simp

/-- Exact identification of `(dualCounterexampleGen lam).generatedBy` with
`blockPowerCode lam ![2, 2]`. -/
theorem generatedBy_dualCounterexampleGen_eq_blockPowerCode {E : Type*} [Field E] (lam : E) :
    (dualCounterexampleGen lam).generatedBy = blockPowerCode lam ![2, 2] (by decide) := by
  rw [dualCounterexampleGen_eq_blockPowerMatrix, blockPowerCode_def]

/-- `(dualCounterexampleGen lam).generatedBy` has `E`-dimension `2` for every `lam : E`. -/
theorem finrank_generatedBy_dualCounterexampleGen {E : Type*} [Field E] (lam : E) :
    Module.finrank E (dualCounterexampleGen lam).generatedBy = 2 := by
  rw [generatedBy_dualCounterexampleGen_eq_blockPowerCode]
  exact finrank_blockPowerCode lam (fun i ↦ by fin_cases i <;> decide) (by decide)

private def symplecticFourGL (F : Type*) [Field F] : Matrix.GeneralLinearGroup (Fin 4) F where
  val := Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]
  inv := Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma dualCounterexampleGen_mul_symplecticFourGL (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] (lam : E) :
    dualCounterexampleGen lam * (symplecticFourGL F).1.map (algebraMap F E) =
      dualCounterexampleCheck lam := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symplecticFourGL, Matrix.mul_apply, Fin.sum_univ_four]

/-- Over any field extension `E / F`, `(dualCounterexampleGen lam).generatedBy` and
`(dualCounterexampleCheck lam).generatedBy` are equivalent rank-metric codes over `F`. -/
theorem areEquivalentRankCodes_dualCounterexampleGen_check (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] (lam : E) :
    AreEquivalentRankCodes F (dualCounterexampleGen lam).generatedBy
      (dualCounterexampleCheck lam).generatedBy := by
  rw [areEquivalentRankCodes_def]; refine ⟨symplecticFourGL F, ?_⟩
  ext y; simp only [Matrix.mem_generatedBy_iff, Submodule.mem_map, Matrix.vecMulLinear_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x ᵥ* dualCounterexampleGen lam, ⟨x, rfl⟩,
    by rw [Matrix.vecMul_vecMul, dualCounterexampleGen_mul_symplecticFourGL, hx]⟩,
    fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x,
      by rw [← dualCounterexampleGen_mul_symplecticFourGL F lam, ← Matrix.vecMul_vecMul, hx]⟩⟩

/-- `(dualCounterexampleCheck lam).generatedBy` has `E`-dimension `2` for every `lam : E`. -/
theorem finrank_generatedBy_dualCounterexampleCheck {E : Type*} [Field E] (lam : E) :
    Module.finrank E (dualCounterexampleCheck lam).generatedBy = 2 :=
  (areEquivalentRankCodes_dualCounterexampleGen_check E lam).finrank_eq.symm.trans
    (finrank_generatedBy_dualCounterexampleGen lam)

/-- **Exact Euclidean duality of `dualCounterexampleGen` and `dualCounterexampleCheck`**:
over any field `E` and any `lam : E`,
`(dualCounterexampleGen lam).generatedBy.euclideanDual` equals
`(dualCounterexampleCheck lam).generatedBy`. -/
@[simp]
theorem euclideanDual_generatedBy_dualCounterexampleGen {E : Type*} [Field E] (lam : E) :
    (dualCounterexampleGen lam).generatedBy.euclideanDual =
      (dualCounterexampleCheck lam).generatedBy := by
  symm; apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.generatedBy_le_iff]; intro r; rw [Submodule.mem_euclideanDual']
    intro x hx; rw [Matrix.mem_generatedBy_iff] at hx; obtain ⟨a, rfl⟩ := hx
    fin_cases r <;>
      · simp [vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]; ring
  · have hsum := Submodule.finrank_add_finrank_euclideanDual (dualCounterexampleGen lam).generatedBy
    rw [finrank_generatedBy_dualCounterexampleGen, Fintype.card_fin] at hsum
    rw [finrank_generatedBy_dualCounterexampleCheck]; omega

/-- **Simultaneous $L_{\mathrm{rk}}$-optimality at `n = 4, k = 2` for `4 ≤ [E : F]`**: when `lam`
generates `E / F` over a finite field `E` with `4 ≤ [E : F]`, both
`C = (dualCounterexampleGen lam).generatedBy` and `C.euclideanDual` have `E`-dimension `2`,
rank-weight spectrum `{2, 3, 4}`, and are $L_{\mathrm{rk}}$-optimal. -/
theorem isLRkOptimal_dualCounterexampleGen_of_four_le (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {lam : E} (hm : 4 ≤ Module.finrank F E)
    (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    let C := (dualCounterexampleGen lam).generatedBy
    Module.finrank E C = 2 ∧
      C.euclideanDual = (dualCounterexampleCheck lam).generatedBy ∧
      rankWeightSpectrum F C = {2, 3, 4} ∧
      rankWeightSpectrum F C.euclideanDual = {2, 3, 4} ∧
      IsLRkOptimal F C ∧
      IsLRkOptimal F C.euclideanDual := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  dsimp only
  set C := (dualCounterexampleGen lam).generatedBy
  have hdual : C.euclideanDual = (dualCounterexampleCheck lam).generatedBy :=
    euclideanDual_generatedBy_dualCounterexampleGen lam
  have hequiv : AreEquivalentRankCodes F C C.euclideanDual := by
    rw [hdual]; exact areEquivalentRankCodes_dualCounterexampleGen_check F lam
  have hspec : rankWeightSpectrum F C = {2, 3, 4} := by
    rw [show C = blockPowerCode lam ![2, 2] (by decide) from
      generatedBy_dualCounterexampleGen_eq_blockPowerCode lam,
      rankWeightSpectrum_blockPowerCode_pair F hlam (a := 2) (b := 2) (n := 4)
        (by decide) (by decide) (by decide) hm]
    ext w; simp only [Set.mem_insert_iff, Set.mem_Icc, Set.mem_singleton_iff]; omega
  have hnd : IsNondegenerateRankCode F C := by
    rw [show C = blockPowerCode lam ![2, 2] (by decide) from
      generatedBy_dualCounterexampleGen_eq_blockPowerCode lam]
    exact isNondegenerateRankCode_blockPowerCode F hlam
      (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> simp <;> omega) (by decide)
  have hk : Module.finrank E C = 2 := finrank_generatedBy_dualCounterexampleGen lam
  have hopt : IsLRkOptimal F C := by
    rw [isLRkOptimal_def]; refine ⟨hnd, ?_⟩
    have hcard : ({2, 3, 4} : Set ℕ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp) (by simp),
        Set.ncard_insert_of_notMem (by simp) (by simp), Set.ncard_singleton]
    rw [hspec, hcard, hk,
      maxCodeWeightSpectrumSize_eq_of_le_finrank F E (by decide) (by decide) hm,
      smallLengthParam_def]
    decide
  exact ⟨hk, hdual, hspec, hequiv.rankWeightSpectrum_eq.symm.trans hspec, hopt,
    hequiv.isLRkOptimal_iff.mp hopt⟩

/-- **Uniqueness of dimension and weight spectrum at `n = 4 ≤ [E : F]`**: if both
`C : TauCeti.LinearCode E (Fin 4)` and `C.euclideanDual` are $L_{\mathrm{rk}}$-optimal over a
finite field `E` with `4 ≤ [E : F]`, then `dim_E C = 2` and both codes have rank-weight spectrum
`{2, 3, 4}`. -/
theorem rankWeightSpectrum_eq_of_isLRkOptimal_and_euclideanDual_of_four_le (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {C : TauCeti.LinearCode E (Fin 4)} (hm : 4 ≤ Module.finrank F E)
    (hopt : IsLRkOptimal F C) (hopt_dual : IsLRkOptimal F C.euclideanDual) :
    Module.finrank E C = 2 ∧
      rankWeightSpectrum F C = {2, 3, 4} ∧
      rankWeightSpectrum F C.euclideanDual = {2, 3, 4} := by
  obtain ⟨hnd, hcard⟩ := (isLRkOptimal_def F C).mp hopt
  obtain ⟨hnd_dual, hcard_dual⟩ := (isLRkOptimal_def F C.euclideanDual).mp hopt_dual
  obtain ⟨hk1, hkn, hk1_dual, hkn_dual, hd, hd_dual⟩ :=
    two_le_minRankDist_and_finrank_lt_of_both_nondeg F (by decide) hnd hnd_dual
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  have hs := hd.trans (minRankDist_le_smallLengthParam_of_isLRkOptimal F hm hopt)
  have hs_dual := hd_dual.trans (minRankDist_le_smallLengthParam_of_isLRkOptimal F hm hopt_dual)
  have hs43 : smallLengthParam 4 3 = 1 := by rw [smallLengthParam_def]; decide
  have hk_eq : Module.finrank E C = 2 := by
    have hk_cases : Module.finrank E C = 1 ∨ Module.finrank E C = 2 ∨ Module.finrank E C = 3 := by
      omega
    rcases hk_cases with hk | hk | hk
    · have hk' : Module.finrank E C.euclideanDual = 3 := by omega
      rw [hk', hs43] at hs_dual; omega
    · exact hk
    · rw [hk, hs43] at hs; omega
  have hk_dual_eq : Module.finrank E C.euclideanDual = 2 := by omega
  have hmax : maxCodeWeightSpectrumSize F E 4 2 = 3 := by
    rw [maxCodeWeightSpectrumSize_eq_of_le_finrank F E (by decide) (by decide) hm,
      smallLengthParam_def]
    decide
  have hIcc_eq : Set.Icc 2 4 = ({2, 3, 4} : Set ℕ) := by
    ext w; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hIcc_card : (Set.Icc 2 4).ncard = 3 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  have spec_eq : ∀ {D : TauCeti.LinearCode E (Fin 4)},
      2 ≤ minRankDist F D → (rankWeightSpectrum F D).ncard = 3 →
      rankWeightSpectrum F D = {2, 3, 4} := by
    intro D hdD hncD
    have hsub : rankWeightSpectrum F D ⊆ Set.Icc 2 4 := fun w hw ↦ by
      obtain ⟨c, hc, hne, rfl⟩ := (mem_rankWeightSpectrum_iff F).mp hw
      exact ⟨hdD.trans (minRankDist_le_rankWeight F hc hne), rankWeight_le_length F c⟩
    rw [← hIcc_eq]
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.finite_Icc 2 4)
  rw [hk_eq, hmax] at hcard
  rw [hk_dual_eq, hmax] at hcard_dual
  exact ⟨hk_eq, spec_eq hd hcard, spec_eq hd_dual hcard_dual⟩

/-- Concrete `[4, 2]_{2^4/2}` benchmark witnessing a code and its Euclidean dual that are both
$L_{\mathrm{rk}}$-optimal with rank-weight spectrum `{2, 3, 4}`. -/
theorem dualCounterexample_four_four_benchmark :
    ∃ C : TauCeti.LinearCode (GaloisField 2 4) (Fin 4),
      Module.finrank (ZMod 2) (GaloisField 2 4) = 4 ∧
      Module.finrank (GaloisField 2 4) C = 2 ∧
      rankWeightSpectrum (ZMod 2) C = {2, 3, 4} ∧
      rankWeightSpectrum (ZMod 2) C.euclideanDual = {2, 3, 4} ∧
      IsLRkOptimal (ZMod 2) C ∧
      IsLRkOptimal (ZMod 2) C.euclideanDual := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨lam, hlam⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 4)
  obtain ⟨hk, -, hspec, hspec_dual, hopt, hopt_dual⟩ :=
    isLRkOptimal_dualCounterexampleGen_of_four_le (ZMod 2) (by omega) hlam
  exact ⟨(dualCounterexampleGen lam).generatedBy, hm, hk, hspec, hspec_dual, hopt, hopt_dual⟩

/-! ### 5. Euclidean Duality in the Large-Length Regime ($n > m$) and the $(3, 4)$ Exception -/

private lemma mod_simplexDefect_eq {n m k : ℕ} (hm : 1 ≤ m) (hn : n ≤ k * m) :
    (k * m - n) % m = (m - n % m) % m := by
  set q := n / m
  set s := n % m
  have hs_lt : s < m := Nat.mod_lt n hm
  have hdiv : m * q + s = n := Nat.div_add_mod n m
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · have hsub : k * m - n = (k - q) * m := by
      have hq_le : q ≤ k := by nlinarith only [hdiv, hs0, hn, hm]
      have hsplit : (k - q) * m + m * q = k * m := by
        have : (k - q) + q = k := by omega
        nlinarith only [this]
      omega
    rw [hsub, hs0, Nat.sub_zero, Nat.mul_mod_left, Nat.mod_self]
  · have hq_lt : q + 1 ≤ k := by
      by_contra hnot; nlinarith only [hnot, hdiv, hs_pos, hn]
    have hsub : k * m - n = (m - s) + (k - q - 1) * m := by
      have : (k - q - 1 + q + 1) * m = k * m := by congr 1; omega
      have hring : (k - q - 1 + q + 1) * m = (k - q - 1) * m + m * q + m := by ring
      omega
    rw [hsub, Nat.add_mul_mod_self_right]

/-- **Dual invariance of `largeLengthA`**: when `m < n`, `n ≤ k * m`, and `n ≤ (n - k) * m`,
`largeLengthA n m (n - k) = largeLengthA n m k`. -/
theorem largeLengthA_dual_eq {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m)
    (hn_dual : n ≤ (n - k) * m) :
    largeLengthA n m (n - k) = largeLengthA n m k := by
  obtain ⟨hm, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  rw [largeLengthA_eq_two_mul_sub_mod hmn hn_dual, largeLengthA_eq_two_mul_sub_mod hmn hn,
    mod_simplexDefect_eq hm hn_dual, mod_simplexDefect_eq hm hn]

private lemma mul_largeLengthT_add_eq {n m k : ℕ} (hn : n ≤ k * m) :
    m * largeLengthT n m k + (n + (k * m - n) % m) = k * m := by
  have hdiv : m * ((k * m - n) / m) + (k * m - n) % m = k * m - n := Nat.div_add_mod _ m
  rw [largeLengthT_def]; omega

/-- Divisibility `m ∣ n + (k * m - n) % m` whenever `n ≤ k * m`. -/
theorem dvd_add_mod_simplexDefect {n m k : ℕ} (hn : n ≤ k * m) :
    m ∣ n + (k * m - n) % m := by
  refine ⟨k - largeLengthT n m k, ?_⟩
  have heq := mul_largeLengthT_add_eq hn
  have hle : largeLengthT n m k ≤ k := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [largeLengthT_def]
    · by_contra! hgt
      have hlt := Nat.mul_lt_mul_of_pos_left hgt hm
      have hmk : k * m = m * k := mul_comm k m
      omega
  have hsplit : m * (k - largeLengthT n m k) + m * largeLengthT n m k = k * m := by
    rw [← mul_add, Nat.sub_add_cancel hle, mul_comm]
  omega

/-- **Sum identity for `largeLengthT` and its dual**: when `1 ≤ m`, `k ≤ n`, `n ≤ k * m`, and
`n ≤ (n - k) * m`,
`largeLengthT n m k + largeLengthT n m (n - k) = n - 2 * ((n + (k * m - n) % m) / m)`. -/
theorem largeLengthT_add_dual_eq {n m k : ℕ} (hm : 1 ≤ m) (hkn : k ≤ n) (hn : n ≤ k * m)
    (hn_dual : n ≤ (n - k) * m) :
    largeLengthT n m k + largeLengthT n m (n - k) = n - 2 * ((n + (k * m - n) % m) / m) := by
  set r := (k * m - n) % m
  have hmod_eq : ((n - k) * m - n) % m = r := by
    dsimp [r]; rw [mod_simplexDefect_eq hm hn_dual, mod_simplexDefect_eq hm hn]
  have h1 : m * largeLengthT n m k + (n + r) = k * m := mul_largeLengthT_add_eq hn
  have h2 := mul_largeLengthT_add_eq hn_dual
  rw [hmod_eq] at h2
  have hdvd : m * ((n + r) / m) = n + r := Nat.mul_div_cancel' (dvd_add_mod_simplexDefect hn)
  have hkm : k * m + (n - k) * m = m * n := by
    rw [← add_mul, Nat.add_sub_cancel' hkn, mul_comm]
  have hmul : m * (largeLengthT n m k + largeLengthT n m (n - k) + 2 * ((n + r) / m)) = m * n := by
    have hring : m * (largeLengthT n m k + largeLengthT n m (n - k) + 2 * ((n + r) / m)) =
        m * largeLengthT n m k + m * largeLengthT n m (n - k) + 2 * (m * ((n + r) / m)) := by ring
    omega
  have hlin := Nat.eq_of_mul_eq_mul_left hm hmul
  omega

private lemma sq_lt_two_pow {a : ℕ} (ha : 5 ≤ a) : a ^ 2 < 2 ^ a := by
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 5 := ⟨a - 5, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have ih' := ih (by omega)
    have hquad : 2 * (d + 5) + 1 < (d + 5) ^ 2 := by nlinarith
    have hsq : ((d + 5) + 1) ^ 2 = (d + 5) ^ 2 + 2 * (d + 5) + 1 := by ring
    rw [show d + 1 + 5 = (d + 5) + 1 by omega, hsq, pow_succ 2 (d + 5)]
    linarith only [ih', hquad]

/-- **Non-closure of $L_{\mathrm{rk}}$-optimality under Euclidean duality for `[E : F] < n`**:
when `4 ≤ [E : F]` or `[E : F] = 3 ∧ 5 ≤ n` over a finite field `E`, if `C` is
$L_{\mathrm{rk}}$-optimal, then `C.euclideanDual` is not $L_{\mathrm{rk}}$-optimal. -/
theorem not_isLRkOptimal_euclideanDual_of_gt (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hmn : Module.finrank F E < n)
    (hm : 4 ≤ Module.finrank F E ∨ (Module.finrank F E = 3 ∧ 5 ≤ n))
    (hopt : IsLRkOptimal F C) :
    ¬ IsLRkOptimal F C.euclideanDual := by
  intro hopt_dual
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  set m := Module.finrank F E
  have hm3 : 3 ≤ m := by omega
  obtain ⟨hnd, -⟩ := (isLRkOptimal_def F C).mp hopt
  obtain ⟨hnd_dual, -⟩ := (isLRkOptimal_def F C.euclideanDual).mp hopt_dual
  obtain ⟨hk1, hkn, hk1_dual, hkn_dual, hd, hd_dual⟩ :=
    two_le_minRankDist_and_finrank_lt_of_both_nondeg F (by omega) hnd hnd_dual
  set k := Module.finrank E C
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  have hk_dual : Module.finrank E C.euclideanDual = n - k := by omega
  have hn_le : n ≤ k * m := length_le_mul_finrank_of_isNondegenerateRankCode F hnd
  have hn_le_dual : n ≤ (n - k) * m := by
    have h := length_le_mul_finrank_of_isNondegenerateRankCode F hnd_dual
    rwa [hk_dual] at h
  set t := largeLengthT n m k
  set t' := largeLengthT n m (n - k)
  set a := largeLengthA n m k
  have hh_div : 2 ≤ a / 2 ^ (t + 1) := by
    have hh := hd.trans (minRankDist_le_largeLengthParam_of_isLRkOptimal F rfl rfl hmn hn_le hopt)
    rw [largeLengthParam_def] at hh
    change 2 ≤ max (a / 2 ^ (t + 1)) 1 at hh
    omega
  have hh_dual_div : 2 ≤ a / 2 ^ (t' + 1) := by
    have hh_dual := hd_dual.trans
      (minRankDist_le_largeLengthParam_of_isLRkOptimal F rfl hk_dual hmn hn_le_dual hopt_dual)
    rw [largeLengthParam_def] at hh_dual
    change 2 ≤ max (largeLengthA n m (n - k) / 2 ^ (t' + 1)) 1 at hh_dual
    rw [largeLengthA_dual_eq hmn hn_le hn_le_dual] at hh_dual
    change 2 ≤ max (a / 2 ^ (t' + 1)) 1 at hh_dual
    omega
  have hpow_t : 2 ^ (t + 2) ≤ a := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ hh_div).trans (by rw [mul_comm]; exact Nat.mul_div_le a _)
  have hpow_t' : 2 ^ (t' + 2) ≤ a := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ hh_dual_div).trans (by rw [mul_comm]; exact Nat.mul_div_le a _)
  have hpow_prod : 2 ^ (t + t' + 4) ≤ a ^ 2 := by
    rw [show t + t' + 4 = (t + 2) + (t' + 2) by omega, pow_add, sq]
    exact Nat.mul_le_mul hpow_t hpow_t'
  set r := (k * m - n) % m
  set q' := (n + r) / m
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  have ha_eq : a = 2 * m - r := largeLengthA_eq_two_mul_sub_mod hmn hn_le
  have hmq : m * q' = n + r := Nat.mul_div_cancel' (dvd_add_mod_simplexDefect hn_le)
  have hq2 : 2 ≤ q' := by
    by_contra hlt
    have hq1 : q' ≤ 1 := by omega
    have hle_m : m * q' ≤ m := by simpa using Nat.mul_le_mul_left m hq1
    omega
  have htt_eq : t + t' = n - 2 * q' := largeLengthT_add_dual_eq (by omega) hkn.le hn_le hn_le_dual
  have hm2_ge : 2 * m + 2 * q' ≤ m * q' + 4 := by
    have hprod : 0 ≤ (m - 2) * (q' - 2) := Nat.zero_le _
    have hring : (m - 2) * (q' - 2) + (2 * m + 2 * q') = m * q' + 4 := by
      have hm_add : (m - 2) + 2 = m := by omega
      have hq_add : (q' - 2) + 2 = q' := by omega
      nlinarith only [hm_add, hq_add]
    omega
  have h2q_le : 2 * q' ≤ n := by omega
  have htt4_ge : a ≤ t + t' + 4 := by omega
  have h2a_le : 2 ^ a ≤ a ^ 2 :=
    (Nat.pow_le_pow_right two_pos htt4_ge).trans hpow_prod
  rcases hm with hm4 | ⟨hm_eq3, hn5⟩
  · have ha5 : 5 ≤ a := by omega
    exact absurd h2a_le (not_le_of_gt (sq_lt_two_pow ha5))
  · by_cases ha5 : 5 ≤ a
    · exact absurd h2a_le (not_le_of_gt (sq_lt_two_pow ha5))
    · rw [hm_eq3] at hr_lt ha_eq hmq
      have ha4 : a = 4 := by omega
      have hr2 : r = 2 := by omega
      have hq3 : 3 ≤ q' := by omega
      have htt4_ge5 : 5 ≤ t + t' + 4 := by omega
      have h32 : 32 ≤ 2 ^ (t + t' + 4) := by
        simpa using Nat.pow_le_pow_right two_pos htt4_ge5
      rw [ha4] at hpow_prod
      omega

/-- Explicit disjunction form for `[E : F] < n`: when `4 ≤ [E : F]` or `[E : F] = 3 ∧ 5 ≤ n`, if
`C` is $L_{\mathrm{rk}}$-optimal, then `C.euclideanDual` is either degenerate or not
$L_{\mathrm{rk}}$-optimal. -/
theorem not_isNondegenerateRankCode_or_not_isLRkOptimal_euclideanDual_of_gt (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} (hmn : Module.finrank F E < n)
    (hm : 4 ≤ Module.finrank F E ∨ (Module.finrank F E = 3 ∧ 5 ≤ n))
    (hopt : IsLRkOptimal F C) :
    ¬ IsNondegenerateRankCode F C.euclideanDual ∨ ¬ IsLRkOptimal F C.euclideanDual :=
  Or.inr (not_isLRkOptimal_euclideanDual_of_gt F hmn hm hopt)

/-- **Unified duality non-preservation for `5 ≤ n` and `3 ≤ [E : F]`**: across both regimes
`n ≤ [E : F]` and `[E : F] < n`, no $L_{\mathrm{rk}}$-optimal code of length `n ≥ 5` over a finite
extension of degree `[E : F] ≥ 3` has an $L_{\mathrm{rk}}$-optimal Euclidean dual. -/
theorem not_isLRkOptimal_euclideanDual_of_five_le (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hn : 5 ≤ n)
    (hm : 3 ≤ Module.finrank F E) (hopt : IsLRkOptimal F C) :
    ¬ IsLRkOptimal F C.euclideanDual := by
  rcases le_or_gt n (Module.finrank F E) with hnm | hmn
  · exact not_isLRkOptimal_euclideanDual_of_le F hn hnm hopt
  · exact not_isLRkOptimal_euclideanDual_of_gt F hmn (by omega) hopt

/-- **Uniqueness of dimension and weight spectrum at `[E : F] = 3` and `n = 4`**: if both
`C : TauCeti.LinearCode E (Fin 4)` and `C.euclideanDual` are $L_{\mathrm{rk}}$-optimal over a
finite field `E` with `[E : F] = 3`, then `dim_E C = 2` and both codes have rank-weight spectrum
`{2, 3}`. -/
theorem rankWeightSpectrum_eq_of_both_isLRkOptimal_finrank_three (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {C : TauCeti.LinearCode E (Fin 4)} (hm : Module.finrank F E = 3)
    (hopt : IsLRkOptimal F C) (hopt_dual : IsLRkOptimal F C.euclideanDual) :
    Module.finrank E C = 2 ∧
      rankWeightSpectrum F C = {2, 3} ∧
      rankWeightSpectrum F C.euclideanDual = {2, 3} := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨hnd, hcard⟩ := (isLRkOptimal_def F C).mp hopt
  obtain ⟨hnd_dual, hcard_dual⟩ := (isLRkOptimal_def F C.euclideanDual).mp hopt_dual
  obtain ⟨hk1, hkn, hk1_dual, hkn_dual, hd, hd_dual⟩ :=
    two_le_minRankDist_and_finrank_lt_of_both_nondeg F (by decide) hnd hnd_dual
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hsum
  have hn_le := length_le_mul_finrank_of_isNondegenerateRankCode F hnd
  have hn_le_dual := length_le_mul_finrank_of_isNondegenerateRankCode F hnd_dual
  rw [hm] at hn_le hn_le_dual
  have hk_eq : Module.finrank E C = 2 := by omega
  have hk_dual_eq : Module.finrank E C.euclideanDual = 2 := by omega
  have hparam : largeLengthParam 4 3 2 = 2 := by
    rw [largeLengthParam_def, largeLengthA_def, largeLengthT_def]; decide
  have hmax : maxCodeWeightSpectrumSize F E 4 2 = 2 := by
    rw [maxCodeWeightSpectrumSize_eq_of_finrank_lt F E (by omega) (by decide) (by omega), hm,
      hparam]
  have hIcc_eq : Set.Icc 2 3 = ({2, 3} : Set ℕ) := by
    ext w; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hIcc_card : (Set.Icc 2 3).ncard = 2 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  have spec_eq : ∀ {D : TauCeti.LinearCode E (Fin 4)},
      2 ≤ minRankDist F D → (rankWeightSpectrum F D).ncard = 2 →
      rankWeightSpectrum F D = {2, 3} := by
    intro D hdD hncD
    have hsub : rankWeightSpectrum F D ⊆ Set.Icc 2 3 := fun w hw ↦ by
      obtain ⟨c, hc, hne, rfl⟩ := (mem_rankWeightSpectrum_iff F).mp hw
      exact ⟨hdD.trans (minRankDist_le_rankWeight F hc hne), hm ▸ rankWeight_le_finrank F c⟩
    rw [← hIcc_eq]
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.finite_Icc 2 3)
  rw [hk_eq, hmax] at hcard
  rw [hk_dual_eq, hmax] at hcard_dual
  exact ⟨hk_eq, spec_eq hd hcard, spec_eq hd_dual hcard_dual⟩

/-- **Simultaneous $L_{\mathrm{rk}}$-optimality at `[E : F] = 3`, `n = 4`, `k = 2`**: when `lam`
generates `E / F` over a finite field `E` with `[E : F] = 3`, both
`C = (dualCounterexampleGen lam).generatedBy` and `C.euclideanDual` have `E`-dimension `2`,
rank-weight spectrum `{2, 3}`, and are $L_{\mathrm{rk}}$-optimal. -/
theorem isLRkOptimal_dualCounterexampleGen_of_finrank_eq_three (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {lam : E} (hm : Module.finrank F E = 3)
    (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    let C := (dualCounterexampleGen lam).generatedBy
    Module.finrank E C = 2 ∧
      C.euclideanDual = (dualCounterexampleCheck lam).generatedBy ∧
      rankWeightSpectrum F C = {2, 3} ∧
      rankWeightSpectrum F C.euclideanDual = {2, 3} ∧
      IsLRkOptimal F C ∧
      IsLRkOptimal F C.euclideanDual := by
  dsimp only
  set C := (dualCounterexampleGen lam).generatedBy
  have hdual : C.euclideanDual = (dualCounterexampleCheck lam).generatedBy :=
    euclideanDual_generatedBy_dualCounterexampleGen lam
  have hequiv : AreEquivalentRankCodes F C C.euclideanDual := by
    rw [hdual]; exact areEquivalentRankCodes_dualCounterexampleGen_check F lam
  have htup : largeLengthTuple 4 3 2 = ![2, 2] := by
    have ht : largeLengthT 4 3 2 = 0 := by rw [largeLengthT_def]
    have ha : largeLengthA 4 3 2 = 4 := by rw [largeLengthA_def, ht]
    have hz : largeLengthShift 4 3 2 = 0 :=
      (largeLengthShift_eq_zero_iff (by omega)).mpr (by rw [ht, ha]; decide)
    ext i
    rw [largeLengthTuple_of_ge (by omega) i, ht, ha, hz]
    fin_cases i <;> simp [psiPartition_apply]
  have hcode : C = largeLengthCode lam (by decide : 3 < 4) (by decide : 2 ≤ 4)
      (by decide : 4 ≤ 2 * 3) := by
    rw [show C = blockPowerCode lam ![2, 2] (by decide) from
      generatedBy_dualCounterexampleGen_eq_blockPowerCode lam, largeLengthCode_def]
    congr 1; exact htup.symm
  have hparam : largeLengthParam 4 3 2 = 2 := by
    rw [largeLengthParam_def, largeLengthA_def, largeLengthT_def]; decide
  have hspec : rankWeightSpectrum F C = {2, 3} := by
    rw [hcode, rankWeightSpectrum_largeLengthCode F _ _ _ hm hlam, hparam]
    ext w; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hopt : IsLRkOptimal F C := by
    rw [hcode]; exact isLRkOptimal_largeLengthCode F _ _ _ hm hlam
  exact ⟨finrank_generatedBy_dualCounterexampleGen lam, hdual, hspec,
    hequiv.rankWeightSpectrum_eq.symm.trans hspec, hopt, hequiv.isLRkOptimal_iff.mp hopt⟩

/-- Concrete `[4, 2]_{2^3/2}` benchmark witnessing a code and its Euclidean dual in the large-length
regime (`m = 3 < 4 = n`) that are both $L_{\mathrm{rk}}$-optimal with rank-weight spectrum
`{2, 3}`. -/
theorem dualCounterexample_four_three_benchmark :
    ∃ C : TauCeti.LinearCode (GaloisField 2 3) (Fin 4),
      Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
      Module.finrank (GaloisField 2 3) C = 2 ∧
      rankWeightSpectrum (ZMod 2) C = {2, 3} ∧
      rankWeightSpectrum (ZMod 2) C.euclideanDual = {2, 3} ∧
      IsLRkOptimal (ZMod 2) C ∧
      IsLRkOptimal (ZMod 2) C.euclideanDual := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  obtain ⟨lam, hlam⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 3)
  obtain ⟨hk, -, hspec, hspec_dual, hopt, hopt_dual⟩ :=
    isLRkOptimal_dualCounterexampleGen_of_finrank_eq_three (ZMod 2) hm hlam
  exact ⟨(dualCounterexampleGen lam).generatedBy, hm, hk, hspec, hspec_dual, hopt, hopt_dual⟩

end Papers.arxiv_2512_13162
