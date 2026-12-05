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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2512_13162.BlockPower

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rank-Metric Systems, Trace Duality, and Simplex Parameters

This module formalizes under standard Lean axioms the simplex rank-metric codes, the large-length
parameters $\mu, t, a, h$ and their sharp modular/residual bounds, the geometry of $[n, k]_{q^m/q}$
rank systems and their equivalence correspondence with linear rank-metric codes, and the standard
and trace-orthogonal dual characterizations of codeword rank weights from Castello, Santonastaso,
and Scotti, *The maximum number of nonzero weights of linear rank-metric codes*
(`arXiv:2512.13162v1`).

## Main declarations

* `Papers.arxiv_2512_13162.IsSimplexRankCode`,
  `Papers.arxiv_2512_13162.IsSimplexRankCode.rankWeight_eq`,
  `Papers.arxiv_2512_13162.IsSimplexRankCode.rankWeightSpectrum_eq`,
  `Papers.arxiv_2512_13162.IsSimplexRankCode.minRankDist_eq`,
  `Papers.arxiv_2512_13162.isSimplexRankCode_blockPowerCode`,
  `Papers.arxiv_2512_13162.maxCodeWeightSpectrumSize_mul_finrank`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_mul_self`:
  simplex rank-metric codes ($n = km$), constant-weight spectrum $\{m\}$, explicit block-power
  construction, and $L_{\mathrm{rk}}(km, m, k, q) = 1$.
* `Papers.arxiv_2512_13162.simplexDefect`, `Papers.arxiv_2512_13162.largeLengthT`,
  `Papers.arxiv_2512_13162.largeLengthA`, `Papers.arxiv_2512_13162.largeLengthParam`,
  `Papers.arxiv_2512_13162.largeLengthA_eq_two_mul_sub_mod`,
  `Papers.arxiv_2512_13162.add_one_le_largeLengthA_and_le_two_mul`:
  the parameters $\mu, t, a, h$ for $n > m$, rational floor/ceiling bridges, and the residual
  identity $a = 2m - ((km - n) \bmod m)$ implying $m + 1 \le a \le 2m$.
* `Papers.arxiv_2512_13162.IsRankSystem`, `Papers.arxiv_2512_13162.AreEquivalentRankSystems`,
  `Papers.arxiv_2512_13162.isRankSystem_colSpanSubmodule`,
  `Papers.arxiv_2512_13162.exists_code_of_isRankSystem`,
  `Papers.arxiv_2512_13162.areEquivalentRankCodes_iff_areEquivalentRankSystems`:
  $[n, k]$ rank systems, $\mathrm{GL}_k(E)$-equivalence, and bidirectional correspondence with
  linear rank-metric codes up to $\mathrm{GL}_n(F)$-equivalence.
* `Papers.arxiv_2512_13162.orthVec`, `Papers.arxiv_2512_13162.orthSubmodule`,
  `Papers.arxiv_2512_13162.rankWeight_vecMul_eq_sub_finrank_inf_orth`,
  `Papers.arxiv_2512_13162.systemMinDist`,
  `Papers.arxiv_2512_13162.minRankDist_eq_systemMinDist`,
  `Papers.arxiv_2512_13162.traceDualSubmodule`,
  `Papers.arxiv_2512_13162.finrank_traceDualSubmodule_inf_orthSubmodule`,
  `Papers.arxiv_2512_13162.finrank_traceDualSubmodule_inf_span_eq_sub_rankWeight`,
  `Papers.arxiv_2512_13162.prop_4_5_counterexample_at_zero`,
  `Papers.arxiv_2512_13162.not_prop_4_5_unrestricted`,
  `Papers.arxiv_2512_13162.prop_4_5_nonzero_witness`:
  standard and trace-orthogonal duals, hyperplane weight and minimum-distance formulas, dual
  intersection dimension identities, repaired nonzero-vector dual weight characterization, a
  concrete `[3, 2]_{2^2/2}` counterexample at `x = 0`, universal disproof of the unrestricted
  statement, and a nonzero-vector standing-hypothesis witness.

## Source correspondence

* `main.tex`, Section 4 (`lines 943–960`): `IsSimplexRankCode`,
  `maxNumRankWeights_mul_self`, `simplexDefect`, `largeLengthT`, `largeLengthA`,
  `largeLengthParam`, `largeLengthT_le_sub_two`, `le_sub_two_mul_add_largeLengthA`.
* `main.tex`, Section 4.1 (`lines 979–1060`), Theorem 4.3, Proposition 4.4, and Proposition 4.5:
  `IsRankSystem`, `AreEquivalentRankSystems`,
  `systemMinDist`, `areEquivalentRankCodes_iff_areEquivalentRankSystems`, `orthVec`,
  `orthSubmodule`, `rankWeight_vecMul_eq_sub_finrank_inf_orth`, `traceDualSubmodule`,
  `finrank_traceDualSubmodule_inf_orthSubmodule`,
  `rankWeight_vecMul_eq_iff_finrank_traceDualSubmodule_inf_span_eq_sub`,
  `finrank_traceDualSubmodule_inf_span_eq_sub_rankWeight`.
* `main.tex`, Section 4.2, Proposition 4.6
  (`\label{prop:m<a leq 2m}`, `lines 1075–1087`): `largeLengthA_eq_two_mul_sub_mod`,
  `add_one_le_largeLengthA_and_le_two_mul`.

## Formalization notes

* In `arXiv:2512.13162v1`, Section 4.1, Proposition 4.5 (`\label{prop:characweightgeometricdual}`,
  `lines 1052–1059`), the equivalence with item (3)
  $\dim_{\mathbb{F}_q}(U^{\perp'} \cap \langle \mathbf{x} \rangle_{\mathbb{F}_{q^m}}) = m - i$
  is stated for every $\mathbf{x} \in \mathbb{F}_{q^m}^k$ without excluding
  $\mathbf{x} = \mathbf{0}$. At $\mathbf{x} = \mathbf{0}$ and $i = 0$, items (1) and (2) hold since
  $\mathrm{w}(\mathbf{0}) = 0$ and $\dim_{\mathbb{F}_q}(U \cap \mathbf{0}^\perp) = n$, whereas
  $\langle \mathbf{0} \rangle_{\mathbb{F}_{q^m}} = \{\mathbf{0}\}$ gives
  $\dim_{\mathbb{F}_q}(U^{\perp'} \cap \langle \mathbf{0} \rangle_{\mathbb{F}_{q^m}}) = 0 \ne m$.
  `prop_4_5_counterexample_at_zero` exhibits a nondegenerate $[3, 2]_{2^2/2}$ code witnessing this
  at $\mathbf{x} = \mathbf{0}$, `not_prop_4_5_unrestricted` records the universal disproof of the
  unrestricted statement, and `prop_4_5_nonzero_witness` witnesses joint satisfiability of the
  standing hypotheses and repaired equivalence for $\mathbf{x} \ne \mathbf{0}$ (which is proved
  for all $\mathbf{x} \ne \mathbf{0}$).
-/

public section

noncomputable section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2512_13162

private lemma gl_mul_inv' {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι R) : A.1 * (A⁻¹).1 = 1 := A.val_inv

private lemma gl_inv_mul' {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι R) : (A⁻¹).1 * A.1 = 1 := A.inv_val

private lemma nondeg_finrank {F E : Type*} [Field F] [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C) :
    Module.finrank F (colSpanSubmodule F G) = n :=
  (isNondegenerateRankCode_def F C).mp hC k G hk hG

private def dotLeftLinearMap (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (x : Fin k → E) : (Fin k → E) →ₗ[F] E where
  toFun u := x ⬝ᵥ u
  map_add' u v := dotProduct_add x u v
  map_smul' r u := by
    simp only [RingHom.id_apply, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma map_dotLeftLinearMap_colSpanSubmodule (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) (x : Fin k → E) :
    Submodule.map (dotLeftLinearMap F x) (colSpanSubmodule F G) = entrySpan F (x ᵥ* G) := by
  rw [colSpanSubmodule_def, entrySpan_def, LinearMap.map_span]; congr 1; ext e
  simp only [Set.mem_image, Set.mem_range, dotLeftLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨G.col j, ⟨j, rfl⟩, h⟩⟩

/-! ### 1. Simplex Rank-Metric Codes -/

section SimplexCodes

/-- An `E`-linear code `C ≤ (Fin n → E)` is a simplex rank-metric code over `F` if it is
nondegenerate over `F` and its length attains `n = dim_E C * [E : F]`. -/
def IsSimplexRankCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  IsNondegenerateRankCode F C ∧ n = Module.finrank E C * Module.finrank F E

/-- Unfolding characterization of `IsSimplexRankCode`. -/
theorem isSimplexRankCode_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) :
    IsSimplexRankCode F C ↔
      IsNondegenerateRankCode F C ∧ n = Module.finrank E C * Module.finrank F E := by rfl

/-- Code equivalence preserves `IsSimplexRankCode`. -/
theorem AreEquivalentRankCodes.isSimplexRankCode_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)}
    (h : AreEquivalentRankCodes F C C') :
    IsSimplexRankCode F C ↔ IsSimplexRankCode F C' := by
  rw [isSimplexRankCode_def, isSimplexRankCode_def, h.isNondegenerateRankCode_iff, h.finrank_eq]

section SimplexProps

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] {k n : ℕ}
  {C : TauCeti.LinearCode E (Fin n)}

/-- Any `k × n` generator matrix of a `k`-dimensional simplex rank-metric code has full `F`-column
span `⊤`. -/
theorem IsSimplexRankCode.colSpanSubmodule_eq_top (hC : IsSimplexRankCode F C)
    {G : Matrix (Fin k) (Fin n) E} (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) :
    colSpanSubmodule F G = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [nondeg_finrank hk hG hC.1, hC.2, hk, Module.finrank_pi_fintype F]; simp

/-- Every nonzero codeword of a simplex rank-metric code over `E / F` spans all of `E` over `F`. -/
theorem IsSimplexRankCode.entrySpan_eq_top (hC : IsSimplexRankCode F C) {c : Fin n → E}
    (hc : c ∈ C) (hne : c ≠ 0) : entrySpan F c = ⊤ := by
  obtain ⟨G, hG, -⟩ := C.exists_isGeneratorMatrix
  have hG_eq : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [← hG_eq, Matrix.mem_generatedBy_iff] at hc; obtain ⟨x, rfl⟩ := hc
  have ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hall; exact hne (by simp [show x = 0 from funext hall])
  rw [← map_dotLeftLinearMap_colSpanSubmodule F G x, hC.colSpanSubmodule_eq_top rfl hG]
  refine top_unique fun e _ ↦ ⟨Pi.single i₀ ((x i₀)⁻¹ * e), trivial, ?_⟩
  change x ⬝ᵥ Pi.single i₀ ((x i₀)⁻¹ * e) = e
  rw [dotProduct_single, mul_inv_cancel_left₀ hi₀]

/-- Every nonzero codeword of a simplex rank-metric code over `E / F` has rank weight `[E : F]`. -/
theorem IsSimplexRankCode.rankWeight_eq (hC : IsSimplexRankCode F C) {c : Fin n → E} (hc : c ∈ C)
    (hne : c ≠ 0) : rankWeight F c = Module.finrank F E := by
  rw [rankWeight_def, hC.entrySpan_eq_top hc hne, finrank_top]

/-- A simplex rank-metric code of dimension `≥ 1` has rank-weight spectrum `{[E : F]}`. -/
theorem IsSimplexRankCode.rankWeightSpectrum_eq (hC : IsSimplexRankCode F C)
    (hk : 1 ≤ Module.finrank E C) : rankWeightSpectrum F C = {Module.finrank F E} := by
  obtain ⟨w₀, hw₀⟩ := (rankWeightSpectrum_nonempty_iff_one_le_finrank F C).mpr hk
  obtain ⟨c₀, hc₀, hne₀, rfl⟩ := (mem_rankWeightSpectrum_iff F).mp hw₀
  ext w; simp only [mem_rankWeightSpectrum_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨c, hc, hne, hw⟩ ↦ hw.symm.trans (hC.rankWeight_eq hc hne),
    fun hw ↦ ⟨c₀, hc₀, hne₀, (hC.rankWeight_eq hc₀ hne₀).trans hw.symm⟩⟩

/-- A simplex rank-metric code of dimension `≥ 1` has rank-weight spectrum cardinality `1`. -/
theorem IsSimplexRankCode.ncard_rankWeightSpectrum (hC : IsSimplexRankCode F C)
    (hk : 1 ≤ Module.finrank E C) : (rankWeightSpectrum F C).ncard = 1 := by
  rw [hC.rankWeightSpectrum_eq hk, Set.ncard_singleton]

/-- A simplex rank-metric code of dimension `≥ 1` has minimum rank distance `[E : F]`. -/
theorem IsSimplexRankCode.minRankDist_eq (hC : IsSimplexRankCode F C)
    (hk : 1 ≤ Module.finrank E C) : minRankDist F C = Module.finrank F E := by
  rw [minRankDist_def, hC.rankWeightSpectrum_eq hk, csInf_singleton]

end SimplexProps

/-- For a primitive element `x` of `E / F`, `blockPowerCode x (fun _ : Fin k ↦ [E : F])` is a
`k`-dimensional simplex rank-metric code of length `k * [E : F]`. -/
theorem isSimplexRankCode_blockPowerCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {x : E} (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) (k : ℕ)
    (hn : (∑ _ : Fin k, Module.finrank F E) = k * Module.finrank F E) :
    IsSimplexRankCode F (blockPowerCode x (fun _ : Fin k ↦ Module.finrank F E) hn) := by
  have hm : ∀ _ : Fin k, 1 ≤ Module.finrank F E := fun _ ↦ Module.finrank_pos
  exact ⟨isNondegenerateRankCode_blockPowerCode F hx hm (fun _ ↦ le_rfl) hn,
    by rw [finrank_blockPowerCode x hm hn]⟩

/-- Over any finite field `E` extending `F` and any `k : ℕ`, there exists a `k`-dimensional
simplex rank-metric code of length `k * [E : F]`. -/
theorem exists_isSimplexRankCode (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (k : ℕ) :
    ∃ C : TauCeti.LinearCode E (Fin (k * Module.finrank F E)),
      Module.finrank E C = k ∧ IsSimplexRankCode F C := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
  have hn : (∑ _ : Fin k, Module.finrank F E) = k * Module.finrank F E := by simp
  exact ⟨blockPowerCode x (fun _ : Fin k ↦ Module.finrank F E) hn,
    finrank_blockPowerCode x (fun _ ↦ Module.finrank_pos) hn,
    isSimplexRankCode_blockPowerCode F hx k hn⟩

/-- At `n = k * [E : F]` with `1 ≤ k` and `E` finite,
`maxCodeWeightSpectrumSize F E (k * [E : F]) k = 1`. -/
theorem maxCodeWeightSpectrumSize_mul_finrank (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] {k : ℕ} (hk : 1 ≤ k) :
    maxCodeWeightSpectrumSize F E (k * Module.finrank F E) k = 1 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨C₀, hk₀, hS₀⟩ := exists_isSimplexRankCode F E k
  have hmem : 1 ∈ achievableCodeSpectrumSizes F E (k * Module.finrank F E) k := by
    rw [achievableCodeSpectrumSizes_def]
    exact ⟨C₀, hk₀, hS₀.1, (hS₀.ncard_rankWeightSpectrum (hk₀.symm ▸ hk)).symm⟩
  rw [maxCodeWeightSpectrumSize_def]
  refine le_antisymm (csSup_le ⟨1, hmem⟩ ?_)
    (le_csSup (bddAbove_achievableCodeSpectrumSizes F E _ k) hmem)
  intro s hs; rw [achievableCodeSpectrumSizes_def] at hs
  rcases hs with ⟨C, hkC, hndC, rfl⟩
  exact (IsSimplexRankCode.ncard_rankWeightSpectrum ⟨hndC, by rw [hkC]⟩ (hkC.symm ▸ hk)).le

/-- At `n = k * m` with `IsPrimePow q`, `1 ≤ k`, and `1 ≤ m`, $L_{\mathrm{rk}}(km, m, k, q) = 1$. -/
theorem maxNumRankWeights_mul_self {m k q : ℕ} (hq : IsPrimePow q) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    maxNumRankWeights (k * m) m k q = 1 := by
  obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ := exists_finiteField_extension hq hm
  rw [maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E hcard hdeg, ← hdeg]
  exact maxCodeWeightSpectrumSize_mul_finrank F E hk

end SimplexCodes

/-! ### 2. Simplex Defect, Large-Length Parameters, and Residual Bounds -/

section LargeLengthParams

/-- The simplex defect $\mu = km - n$. -/
def simplexDefect (n m k : ℕ) : ℕ := k * m - n

/-- The large-length quotient parameter $t = \lfloor (km - n) / m \rfloor$. -/
def largeLengthT (n m k : ℕ) : ℕ := (k * m - n) / m

/-- The large-length residual parameter $a = n - (k - t - 2)m$. -/
def largeLengthA (n m k : ℕ) : ℕ := n - (k - largeLengthT n m k - 2) * m

/-- The large-length threshold parameter $h = \max(\lfloor a / 2^{t + 1} \rfloor, 1)$. -/
def largeLengthParam (n m k : ℕ) : ℕ :=
  max (largeLengthA n m k / 2 ^ (largeLengthT n m k + 1)) 1

/-- Unfolding characterization of `simplexDefect`. -/
theorem simplexDefect_def (n m k : ℕ) : simplexDefect n m k = k * m - n := by rfl

/-- Unfolding characterization of `largeLengthT`. -/
theorem largeLengthT_def (n m k : ℕ) : largeLengthT n m k = (k * m - n) / m := by rfl

/-- `largeLengthT n m k` equals `simplexDefect n m k / m`. -/
theorem largeLengthT_eq_simplexDefect_div (n m k : ℕ) :
    largeLengthT n m k = simplexDefect n m k / m := by rfl

/-- Unfolding characterization of `largeLengthA`. -/
theorem largeLengthA_def (n m k : ℕ) :
    largeLengthA n m k = n - (k - largeLengthT n m k - 2) * m := by rfl

/-- Unfolding characterization of `largeLengthParam`. -/
theorem largeLengthParam_def (n m k : ℕ) :
    largeLengthParam n m k = max (largeLengthA n m k / 2 ^ (largeLengthT n m k + 1)) 1 := by rfl

/-- `largeLengthParam n m k` is always at least `1`. -/
theorem one_le_largeLengthParam (n m k : ℕ) : 1 ≤ largeLengthParam n m k := le_max_right _ _

private lemma floor_nat_div_eq (a p : ℕ) (hp : 0 < p) : ⌊(a : ℚ) / (p : ℚ)⌋ = (a / p : ℕ) := by
  have hpos : (0 : ℚ) < (p : ℚ) := by positivity
  rw [Int.floor_eq_iff]
  have hlo : ((a / p * p : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr (Nat.div_mul_le_self a p)
  have hhi_nat : a < (a / p + 1) * p := by
    have hmod : a % p < p := Nat.mod_lt a hp
    have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
    have hmul : (a / p + 1) * p = p * (a / p) + p := by ring
    omega
  have hhi : (a : ℚ) < (((a / p + 1) * p : ℕ) : ℚ) := Nat.cast_lt.mpr hhi_nat
  push_cast at hlo hhi ⊢
  exact ⟨(le_div_iff₀ hpos).mpr hlo, (div_lt_iff₀ hpos).mpr hhi⟩

/-- Rational floor characterization of `largeLengthParam`. -/
theorem coe_largeLengthParam_eq_max_floor (n m k : ℕ) :
    (largeLengthParam n m k : ℤ) =
      max ⌊(largeLengthA n m k : ℚ) / (2 : ℚ) ^ (largeLengthT n m k + 1)⌋ 1 := by
  have hp : ((2 ^ (largeLengthT n m k + 1) : ℕ) : ℚ) = (2 : ℚ) ^ (largeLengthT n m k + 1) := by
    push_cast; rfl
  rw [largeLengthParam_def, Nat.cast_max, Nat.cast_one, ← hp,
    floor_nat_div_eq _ _ (pow_pos two_pos _)]

/-- For `1 ≤ m` and `n ≤ k * m`, `(largeLengthT n m k : ℤ) = ⌊(k - n / m : ℚ)⌋`. -/
theorem coe_largeLengthT_eq_floor_sub {n m k : ℕ} (hm : 1 ≤ m) (hn : n ≤ k * m) :
    (largeLengthT n m k : ℤ) = ⌊(k : ℚ) - (n : ℚ) / (m : ℚ)⌋ := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  have hrat : (k : ℚ) - (n : ℚ) / (m : ℚ) = ((k * m - n : ℕ) : ℚ) / (m : ℚ) := by
    have h1 : ((k * m - n : ℕ) : ℚ) + (n : ℚ) = (k : ℚ) * (m : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hn
    field_simp [hm_pos.ne']; linarith
  rw [hrat, floor_nat_div_eq _ _ hm, largeLengthT_def]

/-- For `1 ≤ m` and `n ≤ k * m`, `(largeLengthT n m k : ℤ) = k - ⌈(n / m : ℚ)⌉`. -/
theorem coe_largeLengthT_eq_sub_ceil {n m k : ℕ} (hm : 1 ≤ m) (hn : n ≤ k * m) :
    (largeLengthT n m k : ℤ) = (k : ℤ) - ⌈(n : ℚ) / (m : ℚ)⌉ := by
  have hfl := (coe_largeLengthT_eq_floor_sub hm hn).symm
  rw [Int.floor_eq_iff] at hfl; rcases hfl with ⟨h1, h2⟩
  have hcl : ⌈(n : ℚ) / (m : ℚ)⌉ = (k : ℤ) - (largeLengthT n m k : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast at h1 h2 ⊢; constructor <;> linarith
  omega

/-- Whenever `m < n` and `n ≤ k * m`, both `1 ≤ m` and `2 ≤ k` hold. -/
theorem one_le_and_two_le_of_lt_of_le_mul {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    1 ≤ m ∧ 2 ≤ k := by
  refine ⟨?_, ?_⟩
  · rcases m with _ | m <;> (try simp at hn) <;> omega
  · rcases k with _ | _ | k <;> (try simp at hn) <;> omega

/-- Whenever `m < n` and `n ≤ k * m`, `largeLengthT n m k ≤ k - 2`. -/
theorem largeLengthT_le_sub_two {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    largeLengthT n m k ≤ k - 2 := by
  obtain ⟨hm, hk⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  rw [largeLengthT_def, Nat.div_le_iff_le_mul_add_pred hm]
  have hkm : m * (k - 2) + 2 * m = k * m := by have : k - 2 + 2 = k := (by omega); nlinarith
  omega

private lemma eq_sub_largeLengthT_sub_two_mul_add {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    n = (k - largeLengthT n m k - 2) * m + (2 * m - (k * m - n) % m) := by
  obtain ⟨hm, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have ht : largeLengthT n m k ≤ k - 2 := largeLengthT_le_sub_two hmn hn
  set μ := k * m - n
  have hmod : μ % m < m := Nat.mod_lt μ hm
  have hdiv : m * (μ / m) + μ % m = μ := Nat.div_add_mod μ m
  have hμ : n + μ = k * m := Nat.add_sub_of_le hn
  have hkt : (k - largeLengthT n m k - 2 + largeLengthT n m k + 2) * m = k * m := by
    congr 1; omega
  change n = (k - μ / m - 2) * m + (2 * m - μ % m)
  change μ / m ≤ k - 2 at ht
  change (k - μ / m - 2 + μ / m + 2) * m = k * m at hkt
  have hring : (k - μ / m - 2 + μ / m + 2) * m = (k - μ / m - 2) * m + m * (μ / m) + 2 * m := by
    ring
  omega

/-- Whenever `m < n` and `n ≤ k * m`, `(k - largeLengthT n m k - 2) * m ≤ n`. -/
theorem sub_largeLengthT_sub_two_mul_le {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    (k - largeLengthT n m k - 2) * m ≤ n := by
  have heq := eq_sub_largeLengthT_sub_two_mul_add hmn hn; omega

/-- When `m < n ≤ k * m`, `(k - largeLengthT n m k - 2) * m + largeLengthA n m k = n`. -/
theorem sub_largeLengthT_sub_two_mul_add_largeLengthA {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    (k - largeLengthT n m k - 2) * m + largeLengthA n m k = n := by
  rw [largeLengthA_def, Nat.add_sub_of_le (sub_largeLengthT_sub_two_mul_le hmn hn)]

/-- Exact integer-cast formula for `largeLengthA` without `ℕ`-subtraction truncation when
`m < n ≤ k * m`. -/
theorem coe_largeLengthA_eq {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    (largeLengthA n m k : ℤ) =
      (n : ℤ) - ((k : ℤ) - ⌊(k : ℚ) - (n : ℚ) / (m : ℚ)⌋ - 2) * (m : ℤ) := by
  obtain ⟨hm, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have ht : largeLengthT n m k ≤ k - 2 := largeLengthT_le_sub_two hmn hn
  have hle : (k - largeLengthT n m k - 2) * m ≤ n := sub_largeLengthT_sub_two_mul_le hmn hn
  rw [← coe_largeLengthT_eq_floor_sub hm hn, largeLengthA_def, Nat.cast_sub hle, Nat.cast_mul]
  have hsub : ((k - largeLengthT n m k - 2 : ℕ) : ℤ) =
      (k : ℤ) - (largeLengthT n m k : ℤ) - 2 := by omega
  rw [hsub]

/-- `largeLengthA n m k` never exceeds `n`. -/
theorem largeLengthA_le_length (n m k : ℕ) : largeLengthA n m k ≤ n := Nat.sub_le _ _

/-- Lower bound `n - (k - 2) * m ≤ largeLengthA n m k`. -/
theorem sub_two_mul_le_largeLengthA (n m k : ℕ) : n - (k - 2) * m ≤ largeLengthA n m k := by
  rw [largeLengthA_def]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_right m (by omega)) n

/-- No-truncation additive lower bound `n ≤ (k - 2) * m + largeLengthA n m k` when
`m < n ≤ k * m`. -/
theorem le_sub_two_mul_add_largeLengthA {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    n ≤ (k - 2) * m + largeLengthA n m k := by
  conv_lhs => rw [← sub_largeLengthT_sub_two_mul_add_largeLengthA hmn hn]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right m (by omega)) _

/-- Integer-cast lower bound `(n : ℤ) - ((k : ℤ) - 2) * (m : ℤ) ≤ (largeLengthA n m k : ℤ)` when
`m < n ≤ k * m`. -/
theorem coe_sub_two_mul_le_largeLengthA {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    (n : ℤ) - ((k : ℤ) - 2) * (m : ℤ) ≤ (largeLengthA n m k : ℤ) := by
  obtain ⟨_, hk⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have hcast : (n : ℤ) ≤ ((k - 2 : ℕ) : ℤ) * (m : ℤ) + (largeLengthA n m k : ℤ) := by
    exact_mod_cast le_sub_two_mul_add_largeLengthA hmn hn
  rw [hk2] at hcast; linarith

/-- **Residual modular identity for `largeLengthA`**: when `m < n ≤ k * m`,
`largeLengthA n m k = 2 * m - (k * m - n) % m`. -/
theorem largeLengthA_eq_two_mul_sub_mod {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    largeLengthA n m k = 2 * m - (k * m - n) % m := by
  have heq := eq_sub_largeLengthT_sub_two_mul_add hmn hn; rw [largeLengthA_def]; omega

/-- **Sharp interval bounds for `largeLengthA`**: when `m < n ≤ k * m`,
`m + 1 ≤ largeLengthA n m k ∧ largeLengthA n m k ≤ 2 * m`. -/
theorem add_one_le_largeLengthA_and_le_two_mul {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    m + 1 ≤ largeLengthA n m k ∧ largeLengthA n m k ≤ 2 * m := by
  obtain ⟨hm, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have hmod : (k * m - n) % m < m := Nat.mod_lt _ hm
  rw [largeLengthA_eq_two_mul_sub_mod hmn hn]; omega

/-- When `m < n ≤ k * m`, `m + 1 ≤ largeLengthA n m k`. -/
theorem add_one_le_largeLengthA {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    m + 1 ≤ largeLengthA n m k := (add_one_le_largeLengthA_and_le_two_mul hmn hn).1

/-- When `m < n ≤ k * m`, `largeLengthA n m k ≤ 2 * m`. -/
theorem largeLengthA_le_two_mul {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    largeLengthA n m k ≤ 2 * m := (add_one_le_largeLengthA_and_le_two_mul hmn hn).2

end LargeLengthParams

/-! ### 3. Rank Systems and the Code-System Equivalence Correspondence -/

section RankSystems

/-- An `F`-subspace `U ≤ (Fin k → E)` is an `[n, k]` rank system over `E / F` if `dim_F U = n`
and `span_E U = ⊤`. -/
def IsRankSystem (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ} (n : ℕ)
    (U : Submodule F (Fin k → E)) : Prop :=
  Module.finrank F U = n ∧ Submodule.span E (U : Set (Fin k → E)) = ⊤

/-- Unfolding characterization of `IsRankSystem`. -/
theorem isRankSystem_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ} (n : ℕ)
    (U : Submodule F (Fin k → E)) :
    IsRankSystem F n U ↔
      Module.finrank F U = n ∧ Submodule.span E (U : Set (Fin k → E)) = ⊤ := by rfl

section SystemEquiv

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}

/-- Two `F`-subspaces `U, U' ≤ (Fin k → E)` are equivalent as rank systems if `U' = U · B` for
some `B ∈ GL(k, E)`. -/
def AreEquivalentRankSystems (U U' : Submodule F (Fin k → E)) : Prop :=
  ∃ B : Matrix.GeneralLinearGroup (Fin k) E,
    U' = U.map ((Matrix.vecMulLinear B.1).restrictScalars F)

/-- Unfolding characterization of `AreEquivalentRankSystems`. -/
theorem areEquivalentRankSystems_def (U U' : Submodule F (Fin k → E)) :
    AreEquivalentRankSystems U U' ↔
      ∃ B : Matrix.GeneralLinearGroup (Fin k) E,
        U' = U.map ((Matrix.vecMulLinear B.1).restrictScalars F) := by rfl

private def glTranspose {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (B : Matrix.GeneralLinearGroup ι R) : Matrix.GeneralLinearGroup ι R where
  val := B.1ᵀ
  inv := (B⁻¹).1ᵀ
  val_inv := by rw [← transpose_mul, gl_inv_mul', transpose_one]
  inv_val := by rw [← transpose_mul, gl_mul_inv', transpose_one]

private def vecMulGLEquiv (B : Matrix.GeneralLinearGroup (Fin k) E) :
    (Fin k → E) ≃ₗ[F] (Fin k → E) where
  toLinearMap := (Matrix.vecMulLinear B.1).restrictScalars F
  invFun := (Matrix.vecMulLinear (B⁻¹).1).restrictScalars F
  left_inv x := by change (x ᵥ* B.1) ᵥ* (B⁻¹).1 = x; rw [vecMul_vecMul, gl_mul_inv', vecMul_one]
  right_inv x := by change (x ᵥ* (B⁻¹).1) ᵥ* B.1 = x; rw [vecMul_vecMul, gl_inv_mul', vecMul_one]

/-- Reflexivity of `AreEquivalentRankSystems`. -/
@[refl] theorem AreEquivalentRankSystems.refl (U : Submodule F (Fin k → E)) :
    AreEquivalentRankSystems U U := by
  refine ⟨1, ?_⟩
  have h1 : (Matrix.vecMulLinear ((1 : Matrix.GeneralLinearGroup (Fin k) E).1)).restrictScalars F =
      LinearMap.id := LinearMap.ext fun x ↦ by simp
  rw [h1, Submodule.map_id]

/-- Symmetry of `AreEquivalentRankSystems`. -/
@[symm] theorem AreEquivalentRankSystems.symm {U U' : Submodule F (Fin k → E)}
    (h : AreEquivalentRankSystems U U') : AreEquivalentRankSystems U' U := by
  obtain ⟨B, rfl⟩ := h; refine ⟨B⁻¹, ?_⟩; rw [← Submodule.map_comp]
  have hcomp : ((Matrix.vecMulLinear (B⁻¹).1).restrictScalars F).comp
      ((Matrix.vecMulLinear B.1).restrictScalars F) = LinearMap.id :=
    LinearMap.ext fun x ↦ by
      change (x ᵥ* B.1) ᵥ* (B⁻¹).1 = x; rw [vecMul_vecMul, gl_mul_inv', vecMul_one]
  rw [hcomp, Submodule.map_id]

/-- Transitivity of `AreEquivalentRankSystems`. -/
@[trans] theorem AreEquivalentRankSystems.trans {U₁ U₂ U₃ : Submodule F (Fin k → E)}
    (h₁₂ : AreEquivalentRankSystems U₁ U₂) (h₂₃ : AreEquivalentRankSystems U₂ U₃) :
    AreEquivalentRankSystems U₁ U₃ := by
  obtain ⟨B₁, rfl⟩ := h₁₂; obtain ⟨B₂, rfl⟩ := h₂₃
  refine ⟨B₁ * B₂, ?_⟩; rw [← Submodule.map_comp]; congr 1
  exact LinearMap.ext fun x ↦ vecMul_vecMul x B₁.1 B₂.1

/-- Characterization of `AreEquivalentRankSystems` via left multiplication `Matrix.mulVecLin`. -/
theorem areEquivalentRankSystems_iff_mulVecLin (U U' : Submodule F (Fin k → E)) :
    AreEquivalentRankSystems U U' ↔
      ∃ B : Matrix.GeneralLinearGroup (Fin k) E,
        U' = U.map ((Matrix.mulVecLin B.1).restrictScalars F) := by
  constructor
  · rintro ⟨B, rfl⟩; refine ⟨glTranspose B, ?_⟩; congr 1
    exact LinearMap.ext fun x ↦ (mulVec_transpose B.1 x).symm
  · rintro ⟨B, rfl⟩; refine ⟨glTranspose B, ?_⟩; congr 1
    exact LinearMap.ext fun x ↦ by
      change B.1 *ᵥ x = x ᵥ* B.1ᵀ; rw [← mulVec_transpose, transpose_transpose]

/-- Equivalent rank systems have equal `F`-dimension. -/
theorem AreEquivalentRankSystems.finrank_eq {U U' : Submodule F (Fin k → E)}
    (h : AreEquivalentRankSystems U U') : Module.finrank F U = Module.finrank F U' := by
  obtain ⟨B, rfl⟩ := h; exact (LinearEquiv.finrank_map_eq (vecMulGLEquiv B) U).symm

/-- System equivalence preserves `IsRankSystem`. -/
theorem AreEquivalentRankSystems.isRankSystem_iff {n : ℕ} {U U' : Submodule F (Fin k → E)}
    (h : AreEquivalentRankSystems U U') : IsRankSystem F n U ↔ IsRankSystem F n U' := by
  have hspan : ∀ {V₁ V₂ : Submodule F (Fin k → E)}, AreEquivalentRankSystems V₁ V₂ →
      Submodule.span E (V₁ : Set (Fin k → E)) = ⊤ →
        Submodule.span E (V₂ : Set (Fin k → E)) = ⊤ := by
    rintro V₁ _ ⟨B, rfl⟩ htop
    have hset : ((V₁.map ((Matrix.vecMulLinear B.1).restrictScalars F) :
        Submodule F (Fin k → E)) : Set (Fin k → E)) =
        (Matrix.vecMulLinear B.1) '' (V₁ : Set (Fin k → E)) := rfl
    rw [hset, ← LinearMap.map_span, htop, eq_top_iff]; rintro x -
    exact ⟨x ᵥ* (B⁻¹).1, trivial, by
      change (x ᵥ* (B⁻¹).1) ᵥ* B.1 = x; rw [vecMul_vecMul, gl_inv_mul', vecMul_one]⟩
  exact ⟨fun ⟨hd, hs⟩ ↦ ⟨h.finrank_eq.symm.trans hd, hspan h hs⟩,
    fun ⟨hd, hs⟩ ↦ ⟨h.finrank_eq.trans hd, hspan h.symm hs⟩⟩

end SystemEquiv

/-- For any `k × n` generator matrix `G` of a `k`-dimensional code `C`, the columns of `G` span
`Fin k → E` over `E`. -/
theorem span_colSpanSubmodule_eq_top (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) :
    Submodule.span E (colSpanSubmodule F G : Set (Fin k → E)) = ⊤ := by
  have hli := linearIndependent_row_of_finrank_eq_of_isGeneratorMatrix hk hG
  by_contra hne
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let x : Fin k → E := fun i ↦ f (Pi.single i 1)
  have hfx : ∀ v : Fin k → E, f v = x ⬝ᵥ v := fun v ↦ by
    have hv : ∑ i : Fin k, v i • Pi.single i (1 : E) = v := by ext r; simp [Pi.single_apply]
    conv_lhs => rw [← hv]; rw [map_sum]
    simp [x, dotProduct, mul_comm]
  have hxG : x ᵥ* G = 0 := by
    ext j
    have h0 : f (G.col j) = 0 := hker (by
      rw [colSpanSubmodule_def]
      exact Submodule.subset_span (Submodule.subset_span (Set.mem_range_self j)))
    rwa [hfx] at h0
  have hx0 : x = 0 := by
    rw [Fintype.linearIndependent_iff] at hli
    funext i; exact hli x (by simpa [Matrix.vecMul_eq_sum, Matrix.row_def] using hxG) i
  exact hf0 (LinearMap.ext fun v ↦ by rw [hfx, hx0, zero_dotProduct, LinearMap.zero_apply])

/-- The `F`-column span of any `k × n` generator matrix of a nondegenerate `[n, k]` code `C` is an
`[n, k]` rank system. -/
theorem isRankSystem_colSpanSubmodule (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C) :
    IsRankSystem F n (colSpanSubmodule F G) :=
  ⟨nondeg_finrank hk hG hC, span_colSpanSubmodule_eq_top F hk hG⟩

/-- Every `[n, k]` rank system `U ≤ (Fin k → E)` over `[FiniteDimensional F E]` arises as the
`F`-column span of a `k × n` generator matrix `G` of a nondegenerate `[n, k]` rank-metric code. -/
theorem exists_code_of_isRankSystem (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {k n : ℕ} {U : Submodule F (Fin k → E)} (hU : IsRankSystem F n U) :
    ∃ G : Matrix (Fin k) (Fin n) E,
      colSpanSubmodule F G = U ∧ Module.finrank E G.generatedBy = k ∧
        IsNondegenerateRankCode F G.generatedBy := by
  let b : Module.Basis (Fin n) F U := (Module.finBasis F U).reindex (finCongr hU.1)
  let G : Matrix (Fin k) (Fin n) E := Matrix.of fun i j ↦ (b j : Fin k → E) i
  have hcol : ∀ j : Fin n, G.col j = (b j : Fin k → E) := fun _ ↦ rfl
  have hU_eq : colSpanSubmodule F G = U := by
    refine le_antisymm ?_ ?_
    · rw [colSpanSubmodule_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (b j).2
    · intro u hu; rw [colSpanSubmodule_def]
      have hrep := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hrep; rw [← hrep]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hli_col : LinearIndependent F G.col := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    exact Fintype.linearIndependent_iff.mp b.linearIndependent a
      (Subtype.ext (by simpa [hcol] using ha))
  have hli_row : LinearIndependent E G.row := by
    rw [Fintype.linearIndependent_iff]; intro x hx i
    have hxG : x ᵥ* G = 0 := by simpa [Matrix.vecMul_eq_sum, Matrix.row_def] using hx
    have hU_orth : ∀ u ∈ U, x ⬝ᵥ u = 0 := by
      rw [← hU_eq, colSpanSubmodule_def]; intro u hu
      refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ congrFun hxG j) (dotProduct_zero x)
        (fun v w _ _ hv hw ↦ by rw [dotProduct_add, hv, hw, add_zero])
        (fun r v _ hv ↦ ?_) hu
      change (dotLeftLinearMap F x) (r • v) = 0
      rw [LinearMap.map_smul, show dotLeftLinearMap F x v = 0 from hv, smul_zero]
    have htop_orth : ∀ v : Fin k → E, x ⬝ᵥ v = 0 := fun v ↦
      Submodule.span_induction (fun u hu ↦ hU_orth u hu) (dotProduct_zero x)
        (fun v w _ _ hv hw ↦ by rw [dotProduct_add, hv, hw, add_zero])
        (fun c v _ hv ↦ by rw [dotProduct_smul, hv, smul_eq_mul, mul_zero])
        (hU.2 ▸ trivial : v ∈ Submodule.span E (U : Set (Fin k → E)))
    simpa using htop_orth (Pi.single i 1)
  have hfin : Module.finrank E G.generatedBy = k := by
    have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli_row
    rw [← h, Fintype.card_fin]
  exact ⟨G, hU_eq, hfin,
    (isNondegenerateRankCode_iff_linearIndependent_col_of_isGeneratorMatrix F hfin
      (Matrix.isGeneratorMatrix_generatedBy G)).mpr hli_col⟩

/-- Right multiplication by `M : Matrix (Fin n) (Fin n') F` (mapped into `E`) stays inside
`colSpanSubmodule F G`. -/
theorem colSpanSubmodule_mul_map_le (F : Type*) {E ρ : Type*} [Field F] [Field E] [Algebra F E]
    {n n' : ℕ} (G : Matrix ρ (Fin n) E) (M : Matrix (Fin n) (Fin n') F) :
    colSpanSubmodule F (G * M.map (algebraMap F E)) ≤ colSpanSubmodule F G := by
  rw [colSpanSubmodule_def, colSpanSubmodule_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  have hcol : (G * M.map (algebraMap F E)).col j = ∑ r : Fin n, M r j • G.col r := by
    ext i; simp [Matrix.mul_apply, Algebra.smul_def, mul_comm]
  rw [hcol]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))

/-- Right multiplication by `A ∈ GL(n, F)` (mapped into `E`) preserves `colSpanSubmodule F G`. -/
@[simp, grind =]
theorem colSpanSubmodule_mul_map_gl (F : Type*) {E ρ : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (G : Matrix ρ (Fin n) E) (A : Matrix.GeneralLinearGroup (Fin n) F) :
    colSpanSubmodule F (G * A.1.map (algebraMap F E)) = colSpanSubmodule F G := by
  refine le_antisymm (colSpanSubmodule_mul_map_le F G A.1) ?_
  have hinv : (G * A.1.map (algebraMap F E)) * (A⁻¹).1.map (algebraMap F E) = G := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, gl_mul_inv',
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have hle := colSpanSubmodule_mul_map_le F (G * A.1.map (algebraMap F E)) (A⁻¹).1
  rwa [hinv] at hle

private lemma colLinearCombination_mul_map (F : Type*) {E ρ : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (H : Matrix ρ (Fin n) E) (M : Matrix (Fin n) (Fin n) F)
    (a : Fin n → F) :
    Fintype.linearCombination F H.col (M *ᵥ a) =
      Fintype.linearCombination F (H * M.map (algebraMap F E)).col a := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]; ext i
  have hmul : ∀ r : Fin n, (H * M.map (algebraMap F E)) i r =
      ∑ x : Fin n, H i x * algebraMap F E (M x r) := fun r ↦ by rw [Matrix.mul_apply]; rfl
  simp only [Finset.sum_apply, Pi.smul_apply, col_apply, hmul, mulVec, dotProduct]
  simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private def complRangeEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (L : (Fin n → F) →ₗ[F] V) {W : Submodule F (Fin n → F)} (hW : IsCompl (LinearMap.ker L) W) :
    W ≃ₗ[F] LinearMap.range L := by
  let f : W →ₗ[F] LinearMap.range L := L.rangeRestrict.comp W.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨w, hw⟩ h0
    have hmem : w ∈ LinearMap.ker L ⊓ W := ⟨by simpa [f, Subtype.ext_iff] using h0, hw⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  have hdim : Module.finrank F W = Module.finrank F (LinearMap.range L) := by
    have hc := Submodule.finrank_add_eq_of_isCompl hW
    have hr := L.finrank_range_add_finrank_ker; omega
  exact LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

private lemma of_single_mulVec {F : Type*} [Field F] {n : ℕ} (f : (Fin n → F) →ₗ[F] (Fin n → F))
    (a : Fin n → F) : (Matrix.of fun r j ↦ f (Pi.single j 1) r) *ᵥ a = f a := by
  ext r
  have ha : ∑ j : Fin n, a j • Pi.single j (1 : F) = a := by ext s; simp [Pi.single_apply]
  conv_rhs => rw [← ha]; rw [map_sum]
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Two matrices `H, G : Matrix ρ (Fin n) E` have the same `F`-column span if and only if they
differ on the right by some `A ∈ GL(n, F)`. -/
theorem colSpanSubmodule_eq_iff_exists_mul_gl (F : Type*) {E ρ : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (H G : Matrix ρ (Fin n) E) :
    colSpanSubmodule F H = colSpanSubmodule F G ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin n) F, H * A.1.map (algebraMap F E) = G := by
  refine ⟨fun hspan ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ (colSpanSubmodule_mul_map_gl F H A).symm⟩
  let L₁ : (Fin n → F) →ₗ[F] (ρ → E) := Fintype.linearCombination F H.col
  let L₂ : (Fin n → F) →ₗ[F] (ρ → E) := Fintype.linearCombination F G.col
  have hrange : LinearMap.range L₁ = LinearMap.range L₂ := by
    rw [Fintype.range_linearCombination, Fintype.range_linearCombination, ← colSpanSubmodule_def,
      ← colSpanSubmodule_def, hspan]
  obtain ⟨W₁, hW₁⟩ := (LinearMap.ker L₁).exists_isCompl
  obtain ⟨W₂, hW₂⟩ := (LinearMap.ker L₂).exists_isCompl
  let e₁ := complRangeEquiv L₁ hW₁
  let e₂ := complRangeEquiv L₂ hW₂
  have hker_dim : Module.finrank F (LinearMap.ker L₁) = Module.finrank F (LinearMap.ker L₂) := by
    have hd₁ := L₁.finrank_range_add_finrank_ker
    have hd₂ := L₂.finrank_range_add_finrank_ker
    rw [hrange] at hd₁; omega
  let eK : LinearMap.ker L₁ ≃ₗ[F] LinearMap.ker L₂ := LinearEquiv.ofFinrankEq _ _ hker_dim
  let eR : LinearMap.range L₂ ≃ₗ[F] LinearMap.range L₁ := LinearEquiv.ofEq _ _ hrange.symm
  let eW : W₂ ≃ₗ[F] W₁ := e₂.trans (eR.trans e₁.symm)
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (Submodule.prodEquivOfIsCompl _ W₂ hW₂).symm.trans
      ((eK.symm.prodCongr eW).trans (Submodule.prodEquivOfIsCompl _ W₁ hW₁))
  have hL₁e : ∀ a, L₁ (e a) = L₂ a := fun a ↦ by
    obtain ⟨⟨k₂, w₂⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ W₂ hW₂).surjective a
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply]
    have hw : L₁ (eW w₂).1 = L₂ w₂.1 :=
      congrArg Subtype.val (e₁.apply_symm_apply (eR (e₂ w₂)))
    change L₁ ((eK.symm k₂).1 + (eW w₂).1) = L₂ (k₂.1 + w₂.1)
    rw [map_add, map_add, (eK.symm k₂).2, k₂.2, zero_add, zero_add, hw]
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun r j ↦ e (Pi.single j 1) r
  let M' : Matrix (Fin n) (Fin n) F := Matrix.of fun r j ↦ e.symm (Pi.single j 1) r
  have hM : ∀ a, M *ᵥ a = e a := of_single_mulVec e.toLinearMap
  have hM' : ∀ a, M' *ᵥ a = e.symm a := of_single_mulVec e.symm.toLinearMap
  have hcol_single : ∀ (K : Matrix (Fin n) (Fin n) F) (r j : Fin n),
      (K *ᵥ Pi.single j 1) r = K r j := fun K r j ↦ by simp [mulVec, dotProduct, Pi.single_apply]
  let A : Matrix.GeneralLinearGroup (Fin n) F :=
    { val := M
      inv := M'
      val_inv := Matrix.ext fun r j ↦ by
        rw [← hcol_single (M * M'), ← mulVec_mulVec, hM', hM, e.apply_symm_apply]
        simp [Pi.single_apply, Matrix.one_apply]
      inv_val := Matrix.ext fun r j ↦ by
        rw [← hcol_single (M' * M), ← mulVec_mulVec, hM, hM', e.symm_apply_apply]
        simp [Pi.single_apply, Matrix.one_apply] }
  refine ⟨A, Matrix.ext fun i j ↦ ?_⟩
  have hj := congrFun (hL₁e (Pi.single j 1)) i
  rw [← hM, colLinearCombination_mul_map] at hj
  simpa [L₂, Fintype.linearCombination_apply] using hj

/-- **Code-system equivalence correspondence**: for `C₁, C₂ ≤ (Fin n → E)` with `dim_E C₁ = k`
and `k × n` generator matrices `G₁, G₂`, `AreEquivalentRankCodes F C₁ C₂` holds if and only if
`AreEquivalentRankSystems (colSpanSubmodule F G₁) (colSpanSubmodule F G₂)`. -/
theorem areEquivalentRankCodes_iff_areEquivalentRankSystems (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {k n : ℕ} {C₁ C₂ : TauCeti.LinearCode E (Fin n)}
    {G₁ G₂ : Matrix (Fin k) (Fin n) E} (hk₁ : Module.finrank E C₁ = k)
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hG₂ : C₂.IsGeneratorMatrix G₂) :
    AreEquivalentRankCodes F C₁ C₂ ↔
      AreEquivalentRankSystems (colSpanSubmodule F G₁) (colSpanSubmodule F G₂) := by
  have hgen₁ : G₁.generatedBy = C₁ := (TauCeti.LinearCode.isGeneratorMatrix_def C₁ G₁).mp hG₁
  have hgen₂ : G₂.generatedBy = C₂ := (TauCeti.LinearCode.isGeneratorMatrix_def C₂ G₂).mp hG₂
  have hmap_gen : ∀ A : Matrix.GeneralLinearGroup (Fin n) F,
      (G₁ * A.1.map (algebraMap F E)).generatedBy =
        C₁.map (Matrix.vecMulLinear (A.1.map (algebraMap F E))) := fun A ↦ by
    rw [← hgen₁]; ext w
    simp only [Matrix.mem_generatedBy_iff, Submodule.mem_map, Matrix.vecMulLinear_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x ᵥ* G₁, ⟨x, rfl⟩, by rwa [vecMul_vecMul]⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, by rwa [← vecMul_vecMul]⟩⟩
  constructor
  · intro hC
    have hk₂ : Module.finrank E C₂ = k := hC.finrank_eq.symm.trans hk₁
    rw [areEquivalentRankCodes_def] at hC; rcases hC with ⟨A, hC₂⟩
    have hGA : C₂.IsGeneratorMatrix (G₁ * A.1.map (algebraMap F E)) := by
      rw [TauCeti.LinearCode.isGeneratorMatrix_def, hmap_gen, hC₂]
    obtain ⟨B, hB⟩ := exists_gl_mul_eq_of_isGeneratorMatrix hk₂ hGA hG₂
    rw [areEquivalentRankSystems_iff_mulVecLin]
    exact ⟨B, by rw [← hB, colSpanSubmodule_gl_mul, colSpanSubmodule_mul_map_gl]⟩
  · rw [areEquivalentRankCodes_def, areEquivalentRankSystems_iff_mulVecLin]
    rintro ⟨B, hU⟩; rw [← colSpanSubmodule_gl_mul] at hU
    obtain ⟨A, hA⟩ := (colSpanSubmodule_eq_iff_exists_mul_gl F (B.1 * G₁) G₂).mp hU.symm
    refine ⟨A, ?_⟩
    rw [← hgen₂, ← hA, Matrix.mul_assoc, ← hmap_gen]
    ext w; simp only [Matrix.mem_generatedBy_iff]; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x ᵥ* B.1, by rw [vecMul_vecMul]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y ᵥ* (B⁻¹).1, by
        rw [← vecMul_vecMul, vecMul_vecMul y (B⁻¹).1 B.1, gl_inv_mul', vecMul_one]⟩

end RankSystems

/-! ### 4. Orthogonal Complements, Trace Duality, and Codeword Weight Geometry -/

section OrthAndTraceDual

section OrthDefs

variable {E : Type*} [Field E] {k : ℕ}

/-- Standard dot-product orthogonal complement $x^\perp = \{ y \in E^k \mid x \cdot y = 0 \}$ of a
vector `x : Fin k → E`. -/
def orthVec (x : Fin k → E) : Submodule E (Fin k → E) where
  carrier := { y : Fin k → E | x ⬝ᵥ y = 0 }
  add_mem' {a b} ha hb := by change x ⬝ᵥ (a + b) = 0; rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := dotProduct_zero x
  smul_mem' c y hy := by
    change x ⬝ᵥ (c • y) = 0; rw [dotProduct_smul, hy, smul_eq_mul, mul_zero]

/-- Unfolding characterization of `orthVec`. -/
theorem orthVec_def (x : Fin k → E) :
    (orthVec x : Set (Fin k → E)) = { y : Fin k → E | x ⬝ᵥ y = 0 } := by rfl

/-- Membership characterization for `orthVec`. -/
@[simp, grind =] theorem mem_orthVec_iff {x y : Fin k → E} : y ∈ orthVec x ↔ x ⬝ᵥ y = 0 := by rfl

/-- The orthogonal complement of the zero vector is `⊤`. -/
@[simp, grind =] theorem orthVec_zero : orthVec (0 : Fin k → E) = ⊤ := by ext; simp

/-- For `x ≠ 0`, `orthVec x` has `E`-dimension `k - 1`. -/
theorem finrank_orthVec_of_ne_zero {x : Fin k → E} (hx : x ≠ 0) :
    Module.finrank E (orthVec x) = k - 1 := by
  have ⟨i₀, hi₀⟩ : ∃ i : Fin k, x i ≠ 0 := by by_contra! hall; exact hx (funext hall)
  let L : (Fin k → E) →ₗ[E] E := dotLeftLinearMap E x
  have hker : LinearMap.ker L = orthVec x := by ext y; rfl
  have hsurj : Function.Surjective L := fun c ↦ ⟨Pi.single i₀ ((x i₀)⁻¹ * c), by
    change x ⬝ᵥ Pi.single i₀ ((x i₀)⁻¹ * c) = c; rw [dotProduct_single, mul_inv_cancel_left₀ hi₀]⟩
  have hdim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker,
    Module.finrank_fin_fun] at hdim
  omega

/-- Standard dot-product orthogonal complement
$W^\perp = \{ y \in E^k \mid \forall w \in W,\ w \cdot y = 0 \}$ of `W ≤ (Fin k → E)`. -/
def orthSubmodule (W : Submodule E (Fin k → E)) : Submodule E (Fin k → E) where
  carrier := { y : Fin k → E | ∀ w ∈ W, w ⬝ᵥ y = 0 }
  add_mem' {a b} ha hb w hw := by rw [dotProduct_add, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := dotProduct_zero w
  smul_mem' c y hy w hw := by rw [dotProduct_smul, hy w hw, smul_eq_mul, mul_zero]

/-- Unfolding characterization of `orthSubmodule`. -/
theorem orthSubmodule_def (W : Submodule E (Fin k → E)) :
    (orthSubmodule W : Set (Fin k → E)) = { y : Fin k → E | ∀ w ∈ W, w ⬝ᵥ y = 0 } := by rfl

/-- Membership characterization for `orthSubmodule`. -/
@[simp, grind =] theorem mem_orthSubmodule_iff {W : Submodule E (Fin k → E)} {y : Fin k → E} :
    y ∈ orthSubmodule W ↔ ∀ w ∈ W, w ⬝ᵥ y = 0 := by rfl

/-- `orthSubmodule ⊥ = ⊤`. -/
@[simp, grind =] theorem orthSubmodule_bot : orthSubmodule (⊥ : Submodule E (Fin k → E)) = ⊤ := by
  ext; simp

/-- `orthSubmodule ⊤ = ⊥`. -/
@[simp, grind =] theorem orthSubmodule_top : orthSubmodule (⊤ : Submodule E (Fin k → E)) = ⊥ := by
  ext y; simp only [mem_orthSubmodule_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using h (Pi.single i 1), fun h ↦ by simp [h]⟩

/-- The orthogonal complement of the `E`-line spanned by `x` equals `orthVec x`. -/
@[simp, grind =] theorem orthSubmodule_span_singleton (x : Fin k → E) :
    orthSubmodule (Submodule.span E ({x} : Set (Fin k → E))) = orthVec x := by
  ext y; simp only [mem_orthSubmodule_iff, Submodule.mem_span_singleton, mem_orthVec_iff]
  refine ⟨fun h ↦ h x ⟨1, one_smul E x⟩, ?_⟩
  rintro h _ ⟨c, rfl⟩; rw [smul_dotProduct, h, smul_eq_mul, mul_zero]

/-- Dimension complementarity `dim_E W + dim_E W^\perp = k` for `W ≤ (Fin k → E)`. -/
theorem finrank_add_finrank_orthSubmodule (W : Submodule E (Fin k → E)) :
    Module.finrank E W + Module.finrank E (orthSubmodule W) = k := by
  let b := Module.finBasis E W
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let p : (Fin k → E) →ₗ[E] W := W.projectionOnto W' hW'
  let Φ : (Fin k → E) →ₗ[E] (Fin (Module.finrank E W) → E) :=
    { toFun := fun y r ↦ (b r : Fin k → E) ⬝ᵥ y
      map_add' := fun y₁ y₂ ↦ funext fun r ↦ dotProduct_add _ y₁ y₂
      map_smul' := fun c y ↦ funext fun r ↦ dotProduct_smul c _ y }
  have hker : LinearMap.ker Φ = orthSubmodule W := by
    ext y; simp only [LinearMap.mem_ker, mem_orthSubmodule_iff]
    refine ⟨fun hy w hw ↦ ?_, fun hy ↦ funext fun r ↦ hy (b r) (b r).2⟩
    have hrep := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrep; rw [← hrep, sum_dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hyr : (b r : Fin k → E) ⬝ᵥ y = 0 := congrFun hy r
    rw [smul_dotProduct, hyr, smul_eq_mul, mul_zero]
  have hsurj : Function.Surjective Φ := fun c ↦ by
    let f : (Fin k → E) →ₗ[E] E := (b.constr E c).comp p
    refine ⟨fun i ↦ f (Pi.single i 1), funext fun r ↦ ?_⟩
    have hv : ∑ i : Fin k, (b r : Fin k → E) i • Pi.single i (1 : E) = (b r : Fin k → E) := by
      ext i; simp [Pi.single_apply]
    have hf : (b r : Fin k → E) ⬝ᵥ (fun i ↦ f (Pi.single i 1)) = f (b r : Fin k → E) := by
      conv_rhs => rw [← hv]; rw [map_sum]
      simp [dotProduct]
    change (b r : Fin k → E) ⬝ᵥ (fun i ↦ f (Pi.single i 1)) = c r
    rw [hf]; change b.constr E c (W.projectionOnto W' hW' (b r : Fin k → E)) = c r
    rw [Submodule.projectionOnto_apply_left hW', Module.Basis.constr_basis]
  have hdim := Φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker,
    Module.finrank_fin_fun] at hdim
  exact hdim

/-- Dimension formula `dim_E W^\perp = k - dim_E W`. -/
theorem finrank_orthSubmodule (W : Submodule E (Fin k → E)) :
    Module.finrank E (orthSubmodule W) = k - Module.finrank E W := by
  have h := finrank_add_finrank_orthSubmodule W; omega

/-- Double orthogonal complement involution `(W^\perp)^\perp = W` on `Fin k → E`. -/
@[simp, grind =] theorem orthSubmodule_orthSubmodule (W : Submodule E (Fin k → E)) :
    orthSubmodule (orthSubmodule W) = W := by
  symm; apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw y hy; rw [dotProduct_comm]; exact hy w hw
  · have h₁ := finrank_add_finrank_orthSubmodule W
    have h₂ := finrank_add_finrank_orthSubmodule (orthSubmodule W); omega

/-- When `1 ≤ k`, an `E`-submodule `H ≤ (Fin k → E)` has `dim_E H = k - 1` if and only if
`H = orthVec x` for some nonzero `x : Fin k → E`. -/
theorem finrank_eq_sub_one_iff_exists_orthVec (hk : 1 ≤ k) (H : Submodule E (Fin k → E)) :
    Module.finrank E H = k - 1 ↔ ∃ x : Fin k → E, x ≠ 0 ∧ H = orthVec x := by
  refine ⟨fun hH ↦ ?_, fun ⟨x, hx, hHx⟩ ↦ hHx ▸ finrank_orthVec_of_ne_zero hx⟩
  have horth : Module.finrank E (orthSubmodule H) = 1 := by rw [finrank_orthSubmodule, hH]; omega
  have hne : orthSubmodule H ≠ ⊥ := by rw [ne_eq, ← Submodule.finrank_eq_zero, horth]; omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan_eq : Submodule.span E ({x} : Set (Fin k → E)) = orthSubmodule H := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hx_mem
    · rw [horth, finrank_span_singleton hx_ne]
  exact ⟨x, hx_ne, by rw [← orthSubmodule_span_singleton, hspan_eq, orthSubmodule_orthSubmodule]⟩

end OrthDefs

/-- **Geometric rank-weight identity (additive form)**: for a nondegenerate `[n, k]` code `C` with
generator matrix `G` and any `x : Fin k → E`,
`rankWeight F (x ᵥ* G) + dim_F (colSpanSubmodule F G ⊓ x^\perp) = n`. -/
theorem rankWeight_vecMul_add_finrank_inf_orthVec (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C)
    (x : Fin k → E) :
    rankWeight F (x ᵥ* G) +
      Module.finrank F ↥(colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F) = n := by
  let L : colSpanSubmodule F G →ₗ[F] E := (dotLeftLinearMap F x).domRestrict (colSpanSubmodule F G)
  have hrange : LinearMap.range L = entrySpan F (x ᵥ* G) := by
    rw [← map_dotLeftLinearMap_colSpanSubmodule F G x]; ext e; simp [L]
  have hker_map : Submodule.map (colSpanSubmodule F G).subtype (LinearMap.ker L) =
      colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F := by
    ext v
    change (∃ u : colSpanSubmodule F G, x ⬝ᵥ u.1 = 0 ∧ u.1 = v) ↔
      v ∈ colSpanSubmodule F G ∧ x ⬝ᵥ v = 0
    exact ⟨fun ⟨⟨u, hu⟩, h0, hvu⟩ ↦ hvu ▸ ⟨hu, h0⟩, fun ⟨hv, h0⟩ ↦ ⟨⟨v, hv⟩, h0, rfl⟩⟩
  have hker_dim : Module.finrank F (LinearMap.ker L) =
      Module.finrank F ↥(colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F) := by
    rw [← hker_map, Submodule.finrank_map_subtype_eq]
  have hdim := L.finrank_range_add_finrank_ker
  rw [hrange, ← rankWeight_def, hker_dim, nondeg_finrank hk hG hC] at hdim; exact hdim

/-- **Geometric rank-weight formula**: for a nondegenerate `[n, k]` code `C` with generator matrix
`G` and any `x : Fin k → E`,
`rankWeight F (x ᵥ* G) = n - dim_F (colSpanSubmodule F G ⊓ x^\perp)`. -/
theorem rankWeight_vecMul_eq_sub_finrank_inf_orth (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C)
    (x : Fin k → E) :
    rankWeight F (x ᵥ* G) =
      n - Module.finrank F ↥(colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F) := by
  have h := rankWeight_vecMul_add_finrank_inf_orthVec F hk hG hC x; omega

/-- Geometric minimum distance parameter
$d(U) = n - \sup \{ \dim_F (U \cap H) \mid H \le E^k,\ \dim_E H = k - 1 \}$ of `U ≤ (Fin k → E)`. -/
def systemMinDist (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ} (n : ℕ)
    (U : Submodule F (Fin k → E)) : ℕ :=
  n - sSup { r : ℕ | ∃ H : Submodule E (Fin k → E),
    Module.finrank E H = k - 1 ∧ r = Module.finrank F ↥(U ⊓ H.restrictScalars F) }

/-- Unfolding characterization of `systemMinDist`. -/
theorem systemMinDist_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (n : ℕ) (U : Submodule F (Fin k → E)) :
    systemMinDist F n U =
      n - sSup { r : ℕ | ∃ H : Submodule E (Fin k → E),
        Module.finrank E H = k - 1 ∧ r = Module.finrank F ↥(U ⊓ H.restrictScalars F) } := by rfl

/-- **Hyperplane minimum-distance formula**: for any nondegenerate `[n, k]` rank-metric code `C`
with `1 ≤ k` and generator matrix `G`,
`minRankDist F C = systemMinDist F n (colSpanSubmodule F G)`. -/
theorem minRankDist_eq_systemMinDist (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hk1 : 1 ≤ k) (hG : C.IsGeneratorMatrix G)
    (hC : IsNondegenerateRankCode F C) :
    minRankDist F C = systemMinDist F n (colSpanSubmodule F G) := by
  have hG_eq : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hli := linearIndependent_row_of_finrank_eq_of_isGeneratorMatrix hk hG
  have hxG_ne : ∀ x : Fin k → E, x ᵥ* G ≠ 0 ↔ x ≠ 0 := fun x ↦ by
    refine ⟨fun h h0 ↦ h (by simp [h0]), fun hx h0 ↦ hx ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    exact funext (hli x (by simpa [Matrix.vecMul_eq_sum, Matrix.row_def] using h0))
  set R : Set ℕ := { r : ℕ | ∃ H : Submodule E (Fin k → E),
    Module.finrank E H = k - 1 ∧
      r = Module.finrank F ↥(colSpanSubmodule F G ⊓ H.restrictScalars F) }
  have hR_eq : R = { r : ℕ | ∃ x : Fin k → E, x ≠ 0 ∧
      r = Module.finrank F ↥(colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F) } := by
    ext r; simp only [R, Set.mem_ofPred_eq, finrank_eq_sub_one_iff_exists_orthVec hk1]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, hr⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨orthVec x, ⟨x, hx, rfl⟩, hr⟩⟩
  have hR_nonempty : R.Nonempty := by
    rw [hR_eq]; refine ⟨_, Pi.single ⟨0, by omega⟩ (1 : E), ?_, rfl⟩
    intro h0; exact (one_ne_zero (α := E)) (by simpa using congrFun h0 ⟨0, by omega⟩)
  have hR_le : ∀ r ∈ R, r ≤ n := by
    rw [hR_eq]; rintro r ⟨x, -, rfl⟩
    have h := rankWeight_vecMul_add_finrank_inf_orthVec F hk hG hC x; omega
  have hR_bdd : BddAbove R := ⟨n, hR_le⟩
  have hWS : rankWeightSpectrum F C = (fun r ↦ n - r) '' R := by
    rw [hR_eq]; ext w
    simp only [mem_rankWeightSpectrum_iff, ← hG_eq, Matrix.mem_generatedBy_iff,
      Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hne, hw⟩ ↦ ⟨_, ⟨x, (hxG_ne x).mp hne, rfl⟩,
        (rankWeight_vecMul_eq_sub_finrank_inf_orth F hk hG hC x).symm.trans hw⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨x ᵥ* G, ⟨x, rfl⟩, (hxG_ne x).mpr hx,
        (rankWeight_vecMul_eq_sub_finrank_inf_orth F hk hG hC x).trans hw⟩⟩
  rw [minRankDist_def, systemMinDist_def, hWS]
  change sInf ((fun r ↦ n - r) '' R) = n - sSup R
  refine le_antisymm (Nat.sInf_le ⟨sSup R, Nat.sSup_mem hR_nonempty hR_bdd, rfl⟩)
    (le_csInf (hR_nonempty.image _) ?_)
  rintro _ ⟨r, hr, rfl⟩; exact Nat.sub_le_sub_left (le_csSup hR_bdd hr) n

/-- For any `[n, k]` rank system `U` with `1 ≤ k` over `[FiniteDimensional F E]`,
`1 ≤ systemMinDist F n U`. -/
theorem one_le_systemMinDist_of_isRankSystem (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {k n : ℕ} {U : Submodule F (Fin k → E)}
    (hk1 : 1 ≤ k) (hU : IsRankSystem F n U) : 1 ≤ systemMinDist F n U := by
  obtain ⟨G, hGU, hfin, hnd⟩ := exists_code_of_isRankSystem F hU
  have hne : G.generatedBy ≠ ⊥ := by rw [ne_eq, ← Submodule.finrank_eq_zero, hfin]; omega
  rw [← hGU, ← minRankDist_eq_systemMinDist F hfin hk1 (Matrix.isGeneratorMatrix_generatedBy G) hnd]
  exact one_le_minRankDist F hne

section TraceDual

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}

/-- The trace-orthogonal dual `F`-subspace
$U^{\perp'} = \{ v \in E^k \mid \forall u \in U,\ \mathrm{Tr}_{E/F}(u \cdot v) = 0 \}$. -/
def traceDualSubmodule (U : Submodule F (Fin k → E)) : Submodule F (Fin k → E) where
  carrier := { v : Fin k → E | ∀ u ∈ U, Algebra.trace F E (u ⬝ᵥ v) = 0 }
  add_mem' {a b} ha hb u hu := by
    change Algebra.trace F E (u ⬝ᵥ (a + b)) = 0
    rw [dotProduct_add, map_add, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := by rw [dotProduct_zero, map_zero]
  smul_mem' c v hv u hu := by
    have hdot : u ⬝ᵥ (c • v) = c • (u ⬝ᵥ v) := by
      simp only [dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change Algebra.trace F E (u ⬝ᵥ (c • v)) = 0
    rw [hdot, LinearMap.map_smul, hv u hu, smul_zero]

/-- Unfolding characterization of `traceDualSubmodule`. -/
theorem traceDualSubmodule_def (U : Submodule F (Fin k → E)) :
    (traceDualSubmodule F U : Set (Fin k → E)) =
      { v : Fin k → E | ∀ u ∈ U, Algebra.trace F E (u ⬝ᵥ v) = 0 } := by rfl

/-- Membership characterization for `traceDualSubmodule`. -/
@[simp, grind =] theorem mem_traceDualSubmodule_iff {U : Submodule F (Fin k → E)} {v : Fin k → E} :
    v ∈ traceDualSubmodule F U ↔ ∀ u ∈ U, Algebra.trace F E (u ⬝ᵥ v) = 0 := by rfl

/-- `traceDualSubmodule` sends suprema to infima:
`(U₁ ⊔ U₂)^{\perp'} = U₁^{\perp'} ⊓ U₂^{\perp'}`. -/
@[simp, grind =] theorem traceDualSubmodule_sup (U₁ U₂ : Submodule F (Fin k → E)) :
    traceDualSubmodule F (U₁ ⊔ U₂) = traceDualSubmodule F U₁ ⊓ traceDualSubmodule F U₂ := by
  refine le_antisymm
    (le_inf (fun v hv u hu ↦ hv u (Submodule.mem_sup_left hu))
      (fun v hv u hu ↦ hv u (Submodule.mem_sup_right hu))) ?_
  rintro v ⟨hv₁, hv₂⟩
  have hle : U₁ ⊔ U₂ ≤ LinearMap.ker ((Algebra.trace F E).comp (dotLeftLinearMap F v)) := by
    refine sup_le (fun u hu ↦ ?_) (fun u hu ↦ ?_) <;>
      { rw [LinearMap.mem_ker, LinearMap.comp_apply]
        change Algebra.trace F E (v ⬝ᵥ u) = 0; rw [dotProduct_comm]; solve_by_elim }
  intro u hu; have h0 := LinearMap.mem_ker.mp (hle hu)
  change Algebra.trace F E (v ⬝ᵥ u) = 0 at h0; rwa [dotProduct_comm] at h0

private lemma finrank_restrictScalars_eq (W : Submodule E (Fin k → E)) :
    Module.finrank F ↥(W.restrictScalars F) = Module.finrank F W :=
  LinearEquiv.finrank_eq
    { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Grassmann bound ensuring no `ℕ`-subtraction underflow:
`dim_F U + dim_F W ≤ dim_F (U ⊓ W) + k * [E : F]`. -/
theorem finrank_add_finrank_le_inf_add_mul [FiniteDimensional F E] (U : Submodule F (Fin k → E))
    (W : Submodule E (Fin k → E)) :
    Module.finrank F U + Module.finrank F W ≤
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + k * Module.finrank F E := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (W.restrictScalars F)
  have hsup : Module.finrank F ↥(U ⊔ W.restrictScalars F) ≤ k * Module.finrank F E := by
    have hle := Submodule.finrank_le (U ⊔ W.restrictScalars F)
    rw [Module.finrank_pi_fintype F] at hle; simpa using hle
  rw [finrank_restrictScalars_eq] at hgrass; omega

section FiniteTraceDual

variable [Finite E]

private lemma eq_zero_of_forall_trace_mul_eq_zero {a : E}
    (h : ∀ b : E, Algebra.trace F E (a * b) = 0) : a = 0 := by
  by_contra ha
  obtain ⟨z, hz⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
  have h1 := h (a⁻¹ * z); rw [mul_inv_cancel_left₀ ha, hz] at h1; exact one_ne_zero h1

/-- Over `[Finite E]`, the trace dual of `W.restrictScalars F` coincides with
`(orthSubmodule W).restrictScalars F`. -/
@[simp, grind =] theorem traceDualSubmodule_restrictScalars (W : Submodule E (Fin k → E)) :
    traceDualSubmodule F (W.restrictScalars F) = (orthSubmodule W).restrictScalars F := by
  ext v; change (∀ u ∈ W, Algebra.trace F E (u ⬝ᵥ v) = 0) ↔ ∀ w ∈ W, w ⬝ᵥ v = 0
  refine ⟨fun hv w hw ↦ eq_zero_of_forall_trace_mul_eq_zero F fun b ↦ ?_,
    fun hv w hw ↦ by rw [hv w hw, map_zero]⟩
  have hdot : (b • w) ⬝ᵥ v = (w ⬝ᵥ v) * b := by rw [smul_dotProduct, smul_eq_mul, mul_comm]
  rw [← hdot]; exact hv (b • w) (W.smul_mem b hw)

/-- Additive dimension complementarity `dim_F (traceDualSubmodule F U) + dim_F U = k * [E : F]`
over `[Finite E]`. -/
theorem finrank_traceDualSubmodule_add_finrank (U : Submodule F (Fin k → E)) :
    Module.finrank F (traceDualSubmodule F U) + Module.finrank F U =
      k * Module.finrank F E := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let Ψ : (Fin k → E) →ₗ[F] Module.Dual F (Fin k → E) :=
    { toFun := fun v ↦ (Algebra.trace F E).comp (dotLeftLinearMap F v)
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun u ↦ by
        change Algebra.trace F E ((v₁ + v₂) ⬝ᵥ u) =
          Algebra.trace F E (v₁ ⬝ᵥ u) + Algebra.trace F E (v₂ ⬝ᵥ u)
        rw [add_dotProduct, map_add]
      map_smul' := fun r v ↦ LinearMap.ext fun u ↦ by
        have hdot : (r • v) ⬝ᵥ u = r • (v ⬝ᵥ u) := by
          simp only [dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        change Algebra.trace F E ((r • v) ⬝ᵥ u) = r • Algebra.trace F E (v ⬝ᵥ u)
        rw [hdot, LinearMap.map_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; ext i
    exact eq_zero_of_forall_trace_mul_eq_zero F fun b ↦ by
      have h0 := LinearMap.congr_fun hv (Pi.single i b)
      change Algebra.trace F E (v ⬝ᵥ Pi.single i b) = 0 at h0; rwa [dotProduct_single] at h0
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      hΨ_inj
  let b := Module.finBasis F U
  obtain ⟨U', hU'⟩ := U.exists_isCompl
  let p : (Fin k → E) →ₗ[F] U := U.projectionOnto U' hU'
  let Φ : (Fin k → E) →ₗ[F] (Fin (Module.finrank F U) → F) :=
    { toFun := fun v r ↦ Algebra.trace F E ((b r : Fin k → E) ⬝ᵥ v)
      map_add' := fun v₁ v₂ ↦ funext fun r ↦ by rw [dotProduct_add, map_add]; rfl
      map_smul' := fun c v ↦ funext fun r ↦ by
        have hdot : (b r : Fin k → E) ⬝ᵥ (c • v) = c • ((b r : Fin k → E) ⬝ᵥ v) := by
          simp only [dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hdot, LinearMap.map_smul]; rfl }
  have hker : LinearMap.ker Φ = traceDualSubmodule F U := by
    ext v; simp only [LinearMap.mem_ker, mem_traceDualSubmodule_iff]
    refine ⟨fun hv u hu ↦ ?_, fun hv ↦ funext fun r ↦ hv (b r) (b r).2⟩
    have hrep := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrep
    rw [← hrep, sum_dotProduct, map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hdot : (b.repr ⟨u, hu⟩ r • (b r : Fin k → E)) ⬝ᵥ v =
        b.repr ⟨u, hu⟩ r • ((b r : Fin k → E) ⬝ᵥ v) := by
      simp only [dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hvr : Algebra.trace F E ((b r : Fin k → E) ⬝ᵥ v) = 0 := congrFun hv r
    rw [hdot, LinearMap.map_smul, hvr, smul_zero]
  have hsurj : Function.Surjective Φ := fun c ↦ by
    obtain ⟨v, hv⟩ := hΨ_surj ((b.constr F c).comp p)
    refine ⟨v, funext fun r ↦ ?_⟩
    have hvr := LinearMap.congr_fun hv (b r : Fin k → E)
    change Algebra.trace F E (v ⬝ᵥ (b r : Fin k → E)) =
      b.constr F c (U.projectionOnto U' hU' (b r : Fin k → E)) at hvr
    rwa [dotProduct_comm, Submodule.projectionOnto_apply_left hU', Module.Basis.constr_basis]
      at hvr
  have hdim := Φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker,
    Module.finrank_pi_fintype F] at hdim
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdim; omega

/-- Dimension formula `dim_F (traceDualSubmodule F U) = k * [E : F] - dim_F U` over `[Finite E]`. -/
theorem finrank_traceDualSubmodule (U : Submodule F (Fin k → E)) :
    Module.finrank F (traceDualSubmodule F U) = k * Module.finrank F E - Module.finrank F U := by
  have h := finrank_traceDualSubmodule_add_finrank F U; omega

/-- Double trace-dual involution `(U^{\perp'})^{\perp'} = U` over `[Finite E]`. -/
@[simp, grind =] theorem traceDualSubmodule_traceDualSubmodule (U : Submodule F (Fin k → E)) :
    traceDualSubmodule F (traceDualSubmodule F U) = U := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  symm; apply Submodule.eq_of_le_of_finrank_eq
  · intro u hu v hv; rw [dotProduct_comm]; exact hv u hu
  · have h₁ := finrank_traceDualSubmodule_add_finrank F U
    have h₂ := finrank_traceDualSubmodule_add_finrank F (traceDualSubmodule F U); omega

/-- Over `[Finite E]`,
`traceDualSubmodule F (U₁ ⊓ U₂) = traceDualSubmodule F U₁ ⊔ traceDualSubmodule F U₂`. -/
theorem traceDualSubmodule_inf (U₁ U₂ : Submodule F (Fin k → E)) :
    traceDualSubmodule F (U₁ ⊓ U₂) = traceDualSubmodule F U₁ ⊔ traceDualSubmodule F U₂ := by
  have h := congrArg (traceDualSubmodule F)
    (traceDualSubmodule_sup F (traceDualSubmodule F U₁) (traceDualSubmodule F U₂))
  rw [traceDualSubmodule_traceDualSubmodule, traceDualSubmodule_traceDualSubmodule,
    traceDualSubmodule_traceDualSubmodule] at h
  exact h.symm

/-- **Dual intersection dimension identity (additive form)**: over `[Finite E]`,
`dim_F (U^{\perp'} ⊓ W^\perp) + dim_F U + dim_F W = dim_F (U ⊓ W) + k * [E : F]`. -/
theorem finrank_traceDualSubmodule_inf_orthSubmodule_add (U : Submodule F (Fin k → E))
    (W : Submodule E (Fin k → E)) :
    Module.finrank F ↥(traceDualSubmodule F U ⊓ (orthSubmodule W).restrictScalars F) +
      Module.finrank F U + Module.finrank F W =
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + k * Module.finrank F E := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [← traceDualSubmodule_restrictScalars F W, ← traceDualSubmodule_sup]
  have hdual := finrank_traceDualSubmodule_add_finrank F (U ⊔ W.restrictScalars F)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (W.restrictScalars F)
  rw [finrank_restrictScalars_eq] at hgrass; omega

/-- **Dual intersection dimension identity (`ℤ` form)**: over `[Finite E]`,
`dim_F (U^{\perp'} ⊓ W^\perp) = dim_F (U ⊓ W) + k * [E : F] - dim_F U - dim_F W` in `ℤ`. -/
theorem coe_finrank_traceDualSubmodule_inf_orthSubmodule (U : Submodule F (Fin k → E))
    (W : Submodule E (Fin k → E)) :
    (Module.finrank F ↥(traceDualSubmodule F U ⊓ (orthSubmodule W).restrictScalars F) : ℤ) =
      (Module.finrank F ↥(U ⊓ W.restrictScalars F) : ℤ) +
        (k : ℤ) * (Module.finrank F E : ℤ) - (Module.finrank F U : ℤ) -
          (Module.finrank F W : ℤ) := by
  have h := finrank_traceDualSubmodule_inf_orthSubmodule_add F U W; omega

/-- **Dual intersection dimension identity (`ℕ` form)**: over `[Finite E]`,
`dim_F (U^{\perp'} ⊓ W^\perp) = dim_F (U ⊓ W) + k * [E : F] - dim_F U - dim_F W`. -/
theorem finrank_traceDualSubmodule_inf_orthSubmodule (U : Submodule F (Fin k → E))
    (W : Submodule E (Fin k → E)) :
    Module.finrank F ↥(traceDualSubmodule F U ⊓ (orthSubmodule W).restrictScalars F) =
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + k * Module.finrank F E -
        Module.finrank F U - Module.finrank F W := by
  have h := finrank_traceDualSubmodule_inf_orthSubmodule_add F U W; omega

end FiniteTraceDual

end TraceDual

/-- **Unconditional `(1) ↔ (2)` weight-hyperplane characterization over `ℤ`**: for all
`x : Fin k → E` and `i : ℕ`, `(rankWeight F (x ᵥ* G) : ℤ) = i` iff
`(dim_F (colSpanSubmodule F G ⊓ x^\perp) : ℤ) = n - i`. -/
theorem rankWeight_vecMul_eq_iff_finrank_inf_orthVec_eq_sub (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G : Matrix (Fin k) (Fin n) E} (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G)
    (hC : IsNondegenerateRankCode F C) (x : Fin k → E) (i : ℕ) :
    (rankWeight F (x ᵥ* G) : ℤ) = (i : ℤ) ↔
      (Module.finrank F ↥(colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F) : ℤ) =
        (n : ℤ) - (i : ℤ) := by
  have h := rankWeight_vecMul_add_finrank_inf_orthVec F hk hG hC x; omega

/-- Natural-number corollary of `(1) ↔ (2)` when `i ≤ n`. -/
theorem rankWeight_vecMul_eq_iff_finrank_inf_orthVec_eq_sub_nat (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G : Matrix (Fin k) (Fin n) E} (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G)
    (hC : IsNondegenerateRankCode F C) (x : Fin k → E) {i : ℕ} (hi : i ≤ n) :
    rankWeight F (x ᵥ* G) = i ↔
      Module.finrank F ↥(colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F) = n - i := by
  have h := rankWeight_vecMul_add_finrank_inf_orthVec F hk hG hC x; omega

section DualWeightChar

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {k n : ℕ}
  {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}

/-- **Additive trace-dual line characterization for `x ≠ 0`**: over `[Finite E]`, for a
nondegenerate `[n, k]` code `C` with generator matrix `G` and any `x ≠ 0`,
`dim_F (U^{\perp'} ⊓ ⟨x⟩_E) + rankWeight F (x ᵥ* G) = [E : F]`. -/
theorem finrank_traceDualSubmodule_inf_span_add_rankWeight (hk : Module.finrank E C = k)
    (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C) {x : Fin k → E} (hx : x ≠ 0) :
    Module.finrank F
        ↥(traceDualSubmodule F (colSpanSubmodule F G) ⊓
          (Submodule.span E ({x} : Set (Fin k → E))).restrictScalars F) +
      rankWeight F (x ᵥ* G) = Module.finrank F E := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hk1 : 1 ≤ k := by by_contra! hk0; interval_cases k; exact hx (Subsingleton.elim x 0)
  have horth : orthSubmodule (orthVec x) = Submodule.span E ({x} : Set (Fin k → E)) := by
    rw [← orthSubmodule_span_singleton, orthSubmodule_orthSubmodule]
  have hdual := finrank_traceDualSubmodule_inf_orthSubmodule_add F (colSpanSubmodule F G)
    (orthVec x)
  rw [horth, nondeg_finrank hk hG hC, ← Module.finrank_mul_finrank F E (orthVec x),
    finrank_orthVec_of_ne_zero hx] at hdual
  have hkm : Module.finrank F E * (k - 1) + Module.finrank F E = k * Module.finrank F E := by
    have : (k - 1) + 1 = k := (by omega); nlinarith
  have hwt := rankWeight_vecMul_add_finrank_inf_orthVec F hk hG hC x; omega

/-- **Trace-dual line dimension formula for `x ≠ 0`**: over `[Finite E]`, for a nondegenerate
`[n, k]` code `C` with generator matrix `G` and any `x ≠ 0`,
`dim_F (U^{\perp'} ⊓ ⟨x⟩_E) = [E : F] - rankWeight F (x ᵥ* G)`. -/
theorem finrank_traceDualSubmodule_inf_span_eq_sub_rankWeight (hk : Module.finrank E C = k)
    (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C) {x : Fin k → E} (hx : x ≠ 0) :
    Module.finrank F
        ↥(traceDualSubmodule F (colSpanSubmodule F G) ⊓
          (Submodule.span E ({x} : Set (Fin k → E))).restrictScalars F) =
      Module.finrank F E - rankWeight F (x ᵥ* G) := by
  have h := finrank_traceDualSubmodule_inf_span_add_rankWeight F hk hG hC hx; omega

/-- **Repaired `(1) ↔ (3)` dual weight characterization over `ℤ` for `x ≠ 0`**: over `[Finite E]`,
for any `x ≠ 0` and `i : ℕ`, `(rankWeight F (x ᵥ* G) : ℤ) = i` iff
`(dim_F (U^{\perp'} ⊓ ⟨x⟩_E) : ℤ) = [E : F] - i`. -/
theorem rankWeight_vecMul_eq_iff_finrank_traceDualSubmodule_inf_span_eq_sub
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C)
    {x : Fin k → E} (hx : x ≠ 0) (i : ℕ) :
    (rankWeight F (x ᵥ* G) : ℤ) = (i : ℤ) ↔
      (Module.finrank F
        ↥(traceDualSubmodule F (colSpanSubmodule F G) ⊓
          (Submodule.span E ({x} : Set (Fin k → E))).restrictScalars F) : ℤ) =
        (Module.finrank F E : ℤ) - (i : ℤ) := by
  have h := finrank_traceDualSubmodule_inf_span_add_rankWeight F hk hG hC hx; omega

/-- **Repaired `(2) ↔ (3)` dual weight characterization over `ℤ` for `x ≠ 0`**: over `[Finite E]`,
for any `x ≠ 0` and `i : ℕ`, `(dim_F (U ⊓ x^\perp) : ℤ) = n - i` iff
`(dim_F (U^{\perp'} ⊓ ⟨x⟩_E) : ℤ) = [E : F] - i`. -/
theorem finrank_inf_orthVec_eq_sub_iff_finrank_traceDualSubmodule_inf_span_eq_sub
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C)
    {x : Fin k → E} (hx : x ≠ 0) (i : ℕ) :
    (Module.finrank F ↥(colSpanSubmodule F G ⊓ (orthVec x).restrictScalars F) : ℤ) =
        (n : ℤ) - (i : ℤ) ↔
      (Module.finrank F
        ↥(traceDualSubmodule F (colSpanSubmodule F G) ⊓
          (Submodule.span E ({x} : Set (Fin k → E))).restrictScalars F) : ℤ) =
        (Module.finrank F E : ℤ) - (i : ℤ) :=
  (rankWeight_vecMul_eq_iff_finrank_inf_orthVec_eq_sub F hk hG hC x i).symm.trans
    (rankWeight_vecMul_eq_iff_finrank_traceDualSubmodule_inf_span_eq_sub F hk hG hC hx i)

/-- Natural-number corollary of `(1) ↔ (3)` for `x ≠ 0` when `i ≤ [E : F]`. -/
theorem rankWeight_vecMul_eq_iff_finrank_traceDualSubmodule_inf_span_eq_sub_nat
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hC : IsNondegenerateRankCode F C)
    {x : Fin k → E} (hx : x ≠ 0) {i : ℕ} (hi : i ≤ Module.finrank F E) :
    rankWeight F (x ᵥ* G) = i ↔
      Module.finrank F
        ↥(traceDualSubmodule F (colSpanSubmodule F G) ⊓
          (Submodule.span E ({x} : Set (Fin k → E))).restrictScalars F) =
        Module.finrank F E - i := by
  have h := finrank_traceDualSubmodule_inf_span_add_rankWeight F hk hG hC hx; omega

end DualWeightChar

/-- **Concrete `[3, 2]_{2^2/2}` counterexample at `x = 0`**: over `F = ZMod 2` and
`E = GaloisField 2 2` (`m = 2`, `k = 2`, `n = 3`, satisfying `1 < k < n ≤ k * m` and `m < n`),
there exists a nondegenerate `[3, 2]_{2^2/2}` code `C` with generator matrix `G` such that at
`x = 0` and `i = 0`, `rankWeight F (0 ᵥ* G) = 0` and
`dim_F (colSpanSubmodule F G ⊓ (orthVec 0)) = 3 - 0`, whereas
`dim_F (traceDualSubmodule F (colSpanSubmodule F G) ⊓ ⟨0⟩_E) ≠ [E : F] - 0`. -/
theorem prop_4_5_counterexample_at_zero :
    ∃ (C : TauCeti.LinearCode (GaloisField 2 2) (Fin 3))
      (G : Matrix (Fin 2) (Fin 3) (GaloisField 2 2)),
      Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ∧
      Module.finrank (GaloisField 2 2) C = 2 ∧
      C.IsGeneratorMatrix G ∧
      IsNondegenerateRankCode (ZMod 2) C ∧
      rankWeight (ZMod 2) ((0 : Fin 2 → GaloisField 2 2) ᵥ* G) = 0 ∧
      Module.finrank (ZMod 2)
        ↥(colSpanSubmodule (ZMod 2) G ⊓
          (orthVec (0 : Fin 2 → GaloisField 2 2)).restrictScalars (ZMod 2)) = 3 - 0 ∧
      Module.finrank (ZMod 2)
        ↥(traceDualSubmodule (ZMod 2) (colSpanSubmodule (ZMod 2) G) ⊓
          (Submodule.span (GaloisField 2 2)
            ({(0 : Fin 2 → GaloisField 2 2)} : Set (Fin 2 → GaloisField 2 2))).restrictScalars
            (ZMod 2)) ≠
        Module.finrank (ZMod 2) (GaloisField 2 2) - 0 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  obtain ⟨α, hα⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 2)
  let ns : Fin 2 → ℕ := ![2, 1]
  have hns_pos : ∀ r : Fin 2, 1 ≤ ns r := by intro r; fin_cases r <;> decide
  have hns_le : ∀ r : Fin 2, ns r ≤ Module.finrank (ZMod 2) (GaloisField 2 2) := by
    rw [hm]; intro r; fin_cases r <;> decide
  have hn : ∑ r : Fin 2, ns r = 3 := by decide
  let G := blockPowerMatrix α ns hn
  let C := blockPowerCode α ns hn
  have hk : Module.finrank (GaloisField 2 2) C = 2 := finrank_blockPowerCode α hns_pos hn
  have hG : C.IsGeneratorMatrix G := by
    change (blockPowerCode α ns hn).IsGeneratorMatrix G
    rw [blockPowerCode_def]; exact Matrix.isGeneratorMatrix_generatedBy G
  have hnd : IsNondegenerateRankCode (ZMod 2) C :=
    isNondegenerateRankCode_blockPowerCode (ZMod 2) hα hns_pos hns_le hn
  refine ⟨C, G, hm, hk, hG, hnd, ?_, ?_, ?_⟩
  · rw [zero_vecMul, rankWeight_zero]
  · rw [orthVec_zero, Submodule.restrictScalars_top, inf_top_eq]
    exact nondeg_finrank hk hG hnd
  · have hbot : Submodule.span (GaloisField 2 2)
        ({(0 : Fin 2 → GaloisField 2 2)} : Set (Fin 2 → GaloisField 2 2)) = ⊥ :=
      Submodule.span_singleton_eq_bot.mpr rfl
    rw [hbot, Submodule.restrictScalars_bot, inf_bot_eq, finrank_bot, hm]; omega

/-- Universal disproof of the unrestricted `∀ x : Fin k → E` formulation of Proposition 4.5(3)
(`main.tex` lines 1052–1059) when `1 ≤ [E : F]` and a nondegenerate `[n, k]` code exists:
at `x = 0` and `i = 0`, `rankWeight F (0 ᵥ* G) = 0`, whereas
`dim_F (traceDualSubmodule F (colSpanSubmodule F G) ⊓ ⟨0⟩_E) = 0 ≠ [E : F] - 0`. -/
theorem not_prop_4_5_unrestricted :
    ¬ ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Finite E] {k n : ℕ}
        (C : TauCeti.LinearCode E (Fin n)) (G : Matrix (Fin k) (Fin n) E),
        Module.finrank E C = k → C.IsGeneratorMatrix G → IsNondegenerateRankCode F C →
        ∀ (x : Fin k → E) (i : ℕ),
          rankWeight F (x ᵥ* G) = i →
          Module.finrank F
            ↥(traceDualSubmodule F (colSpanSubmodule F G) ⊓
              (Submodule.span E ({x} : Set (Fin k → E))).restrictScalars F) =
            Module.finrank F E - i := by
  intro h
  obtain ⟨C, G, _, hk, hG, hnd, hwt, _, hne⟩ := prop_4_5_counterexample_at_zero
  exact hne (h (ZMod 2) (GaloisField 2 2) C G hk hG hnd 0 0 hwt)

/-- Non-vacuity witness for the repaired Proposition 4.5 (`x ≠ 0`): for the same
`[3, 2]_{2^2/2}` code `C` and generator matrix `G` as in `prop_4_5_counterexample_at_zero`,
taking the nonzero vector `x = ![1, 0]` (`i = 2 = [GaloisField 2 2 : ZMod 2]`) satisfies all
standing hypotheses and both sides of the repaired equivalence. -/
theorem prop_4_5_nonzero_witness :
    ∃ (C : TauCeti.LinearCode (GaloisField 2 2) (Fin 3))
      (G : Matrix (Fin 2) (Fin 3) (GaloisField 2 2))
      (x : Fin 2 → GaloisField 2 2),
      Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ∧
      Module.finrank (GaloisField 2 2) C = 2 ∧
      C.IsGeneratorMatrix G ∧
      IsNondegenerateRankCode (ZMod 2) C ∧
      x ≠ 0 ∧
      rankWeight (ZMod 2) (x ᵥ* G) = 2 ∧
      Module.finrank (ZMod 2)
        ↥(traceDualSubmodule (ZMod 2) (colSpanSubmodule (ZMod 2) G) ⊓
          (Submodule.span (GaloisField 2 2)
            ({x} : Set (Fin 2 → GaloisField 2 2))).restrictScalars (ZMod 2)) =
        Module.finrank (ZMod 2) (GaloisField 2 2) - 2 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  obtain ⟨α, hα⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 2)
  let ns : Fin 2 → ℕ := ![2, 1]
  have hns_pos : ∀ r : Fin 2, 1 ≤ ns r := by intro r; fin_cases r <;> decide
  have hns_le : ∀ r : Fin 2, ns r ≤ Module.finrank (ZMod 2) (GaloisField 2 2) := by
    rw [hm]; intro r; fin_cases r <;> decide
  have hn : ∑ r : Fin 2, ns r = 3 := by decide
  let G := blockPowerMatrix α ns hn
  let C := blockPowerCode α ns hn
  let x : Fin 2 → GaloisField 2 2 := ![1, 0]
  have hk : Module.finrank (GaloisField 2 2) C = 2 := finrank_blockPowerCode α hns_pos hn
  have hG : C.IsGeneratorMatrix G := by
    change (blockPowerCode α ns hn).IsGeneratorMatrix G
    rw [blockPowerCode_def]; exact Matrix.isGeneratorMatrix_generatedBy G
  have hnd : IsNondegenerateRankCode (ZMod 2) C :=
    isNondegenerateRankCode_blockPowerCode (ZMod 2) hα hns_pos hns_le hn
  have hx : x ≠ 0 :=
    fun h0 ↦ (one_ne_zero (α := GaloisField 2 2)) (by simpa [x] using congrFun h0 0)
  have hspan : entrySpan (ZMod 2) (x ᵥ* G) = powerSpan (ZMod 2) α 2 := by
    rw [entrySpan_vecMul_blockPowerMatrix]
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · rintro _ ⟨a, ha, rfl⟩; simpa [x, ns] using ha
      · rintro _ ⟨a, -, rfl⟩; simp [x]
    · refine le_trans ?_ (le_iSup (fun i : Fin 2 ↦
        Submodule.map (LinearMap.mulLeft (ZMod 2) (x i)) (powerSpan (ZMod 2) α (ns i))) 0)
      intro y hy
      exact Submodule.mem_map.mpr ⟨y, by simpa [ns] using hy, by simp [x]⟩
  have hwt : rankWeight (ZMod 2) (x ᵥ* G) = 2 := by
    rw [rankWeight_def, hspan]
    exact finrank_powerSpan hα (le_of_eq hm.symm)
  have hdual : Module.finrank (ZMod 2)
      ↥(traceDualSubmodule (ZMod 2) (colSpanSubmodule (ZMod 2) G) ⊓
        (Submodule.span (GaloisField 2 2)
          ({x} : Set (Fin 2 → GaloisField 2 2))).restrictScalars (ZMod 2)) =
      Module.finrank (ZMod 2) (GaloisField 2 2) - 2 :=
    (rankWeight_vecMul_eq_iff_finrank_traceDualSubmodule_inf_span_eq_sub_nat
      (ZMod 2) hk hG hnd hx (le_of_eq hm.symm)).mp hwt
  exact ⟨C, G, x, hm, hk, hG, hnd, hx, hwt, hdual⟩

end OrthAndTraceDual

end Papers.arxiv_2512_13162
