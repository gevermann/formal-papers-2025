module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2508_05910.LaurentMahlerMeasure

/-!
# Extending Issa and Lalín's Boyd--Lawton Theorem to Laurent Polynomials and Signed Exponents

This file formalizes Section 4.4 of Aitken, Ayers, and Smith (*General
Boyd--Lawton Theorems with Multivariable Limits*, `arXiv:2508.05910v1`). Following the paper's
exact chain of reasoning, we establish:

1. **Theorem 4.5**: Issa and Lalín's positive-orthant Boyd--Lawton theorem for
   ordinary complex polynomials $P_1, \dots, P_k \in \mathbb{C}[Z_1, \dots, Z_n]$ along
   `MvPolynomial.boydHeightPosFilter (Fin n)`.
2. **Lemma 4.7**: extension of positive-orthant convergence to
   nonzero Laurent polynomials via Lemma 4.6 (`laurentToMvPolynomial`).
3. **Lemma 4.8** and **Lemma 4.9**: coordinate
   nonvanishing when $\mu(\mathbf{r}) > 1$ and invariance $\mu(\mathbf{r}) = \mu(\mathbf{r}^+)$
   under taking absolute values $\mathbf{r}^+ = (\lvert r_1 \rvert, \dots, \lvert r_n \rvert)$.
4. **Sign diagonal matrices $\mathcal{D}(\pm)$** and **Theorem 4.11**:
   factorization $\mathbf{r} = D \mathbf{r}^+$ over the $2^n$ diagonal $\pm 1$ matrices
   `signDiagMatrix ε` (`ε : Fin n → Bool`) and unrestricted Boyd--Lawton convergence along
   `MvPolynomial.boydHeightFilter (Fin n)` for generalized, multiple higher, and classical Laurent
   Mahler measures.

## Main declarations

* `tendsto_mvGenLog_boydHeightPosFilter`, `tendsto_mvProdLog_boydHeightPosFilter`: Theorem 4.5 for
  polynomial families along `MvPolynomial.boydHeightPosFilter (Fin n)`.
* `tendsto_laurentGenLog_boydHeightPosFilter`, `tendsto_laurentSupLog_boydHeightPosFilter`,
  `tendsto_laurentProdLog_boydHeightPosFilter`: Lemma 4.7 for Laurent polynomial families along
  `MvPolynomial.boydHeightPosFilter (Fin n)`.
* `boydHeight_torusCochar_eq_one_of_eq_zero`, `coord_ne_zero_of_one_lt_boydHeight`,
  `intVecAbs`, `boydHeight_intVecAbs`, `boydHeight_torusCochar_intVecAbs`: Lemmas 4.8 and 4.9.
* `signDiagMatrix`, `isUnit_signDiagMatrix`, `signChoice`, `signDiagMatrix_mulVec_intVecAbs`,
  `torusCochar_eq_torusHom_signDiagMatrix_comp`,
  `tendsto_boydHeightFilter_of_signDiagMatrix_boydHeightPosFilter`: $\mathcal{D}(\pm)$ sign-matrix
  machinery and general positive-orthant-to-full-lattice transfer.
* `tendsto_laurentGenLog_boydHeightFilter`, `tendsto_laurentSupLog_boydHeightFilter`,
  `tendsto_laurentProdLog_boydHeightFilter`,
  `tendsto_univariateLaurentGenLogMahlerMeasure_boydHeightFilter`,
  `tendsto_univariateLaurentProdLogMahlerMeasure_boydHeightFilter`,
  `tendsto_univariateLaurentLogMahlerMeasure_boydHeightFilter`: Theorem 4.11 in integral and
  Mahler-measure forms, plus the $k = 1$ classical Laurent Boyd--Lawton consequence.

## Source correspondence

* Theorem 4.5 (`\label{IssaThm}`, lines 1169--1192): `tendsto_mvGenLog_boydHeightPosFilter`,
  `tendsto_mvProdLog_boydHeightPosFilter`,
  `tendsto_mvGenLogMahlerMeasure_boydHeightPosFilter`,
  `tendsto_mvProdLogMahlerMeasure_boydHeightPosFilter`.
* Lemma 4.7 (`\label{lem: PolyLaurSwap2}`, lines 1228--1256):
  `tendsto_laurentGenLog_boydHeightPosFilter`, `tendsto_laurentSupLog_boydHeightPosFilter`,
  `tendsto_laurentProdLog_boydHeightPosFilter`.
* Lemma 4.8 (`\label{one_lemma}`, lines 1263--1271): `boydHeight_torusCochar_eq_one_of_eq_zero`,
  `coord_ne_zero_of_one_lt_boydHeight`, `coord_ne_zero_of_one_lt_boydHeight_torusCochar`.
* Lemma 4.9 (`\label{same_mu}`, lines 1275--1288): `intVecAbs`, `boydHeight_intVecAbs`,
  `boydHeight_torusCochar_intVecAbs`.
* Theorem 4.11 (`\label{extendedIssa}`, lines 1361--1428) & Section 1 ($k = 1$, lines 365--383,
  452--453): `signDiagMatrix`, `isUnit_signDiagMatrix`, `signChoice`,
  `signDiagMatrix_mulVec_intVecAbs`, `torusCochar_eq_torusHom_signDiagMatrix_comp`,
  `tendsto_boydHeightFilter_of_signDiagMatrix_boydHeightPosFilter`,
  `tendsto_laurentGenLog_boydHeightFilter`, `tendsto_laurentSupLog_boydHeightFilter`,
  `tendsto_laurentProdLog_boydHeightFilter`,
  `tendsto_univariateLaurentGenLogMahlerMeasure_boydHeightFilter`,
  `tendsto_univariateLaurentProdLogMahlerMeasure_boydHeightFilter`,
  `tendsto_univariateLaurentLogMahlerMeasure_boydHeightFilter`.

## Implementation notes

* In the displayed Mahler-measure equations of Theorem 4.5 (lines 1171 and 1176) and Theorem 4.11
  (lines 1375 and 1381), the univariate power-substitution Mahler measures on the left-hand side are
  printed with subscript $n$ (`m_{n, \max}(P_1^{(\mathbf{r})}, \dots)` and
  `m_{n, \mathrm{prod}}(P_1^{(\mathbf{r})}, \dots)`) instead of $1$ (`m_{1, \max}` and
  `m_{1, \mathrm{prod}}`), whereas Section 1 (lines 441 and 446) and the integral forms in
  Theorem 4.5 (line 1189) and Theorem 4.11 (line 1371) write the single-variable circle integral
  $\int_{\mathbb{T}} g \circ q_{\mathbf{r}} \, d\tau = m_{1, *}(P_1^{(\mathbf{r})}, \dots)$. Both
  forms are formalized on `univariateLaurentGenLogMahlerMeasure` /
  `univariateLaurentProdLogMahlerMeasure` and on `TauCeti.haarProb Circle`; see `README.md`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### High-Height Cocharacter Agreement of `sup` and `sup'` Integrals on `Circle` -/

/-- For a nonempty finite family of nonzero Laurent polynomials `P`, once `boydHeight r` exceeds
`max_j (laurentExpDiameter (P j) + 1)`, `laurentGenLogIntegrand P ∘ torusCochar r` and
`laurentSupLogIntegrand P ∘ torusCochar r` agree `haarProb`-almost everywhere on `Circle`. -/
theorem ae_eq_laurentSupLogIntegrand_torusCochar {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) {r : Fin n → ℤ}
    (hr : ((Finset.univ.sup fun j : ι ↦ laurentExpDiameter (P j) + 1 : ℕ) : ℕ∞) ≤
      MvPolynomial.boydHeight r) :
    ∀ᵐ z : Circle ∂TauCeti.haarProb Circle,
      laurentGenLogIntegrand P (torusCochar r z) =
        laurentSupLogIntegrand P (torusCochar r z) := by
  let R : Matrix (Fin n) (Fin 1) ℤ := Matrix.of fun i _ ↦ r i
  have hR_boyd : ((Finset.univ.sup fun j : ι ↦ laurentExpDiameter (P j) + 1 : ℕ) : ℕ∞) ≤
      matrixBoydHeight R := by
    rwa [matrixBoydHeight_col]
  have hPR_ne : ∀ j : ι, laurentMatrixSubst R (P j) ≠ 0 := fun j ↦ by
    refine laurentMatrixSubst_ne_zero_of_boydHeight ?_ (hP j)
    exact (Nat.cast_le.mpr
      (Finset.le_sup (f := fun k : ι ↦ laurentExpDiameter (P k) + 1) (Finset.mem_univ j))).trans
      hR_boyd
  have hae := ae_eq_laurentSupLogIntegrand hPR_ne
  let e : Circle ≃ᵐ (Fin 1 → Circle) := equivFinOne.toHomeomorph.toMeasurableEquiv
  have hmp := measurePreserving_equivFinOne
  have hae_circle : ∀ᵐ z : Circle ∂TauCeti.haarProb Circle,
      laurentGenLogIntegrand (fun j ↦ laurentMatrixSubst R (P j)) (equivFinOne z) =
        laurentSupLogIntegrand (fun j ↦ laurentMatrixSubst R (P j)) (equivFinOne z) := by
    rw [← hmp.map_eq] at hae
    exact e.measurableEmbedding.ae_map_iff.mp hae
  filter_upwards [hae_circle] with z hz
  have hRz : torusHom R (equivFinOne z) = torusCochar r z :=
    DFunLike.congr_fun (torusHom_comp_equivFinOne r) z
  rw [laurentGenLogIntegrand_laurentMatrixSubst, laurentSupLogIntegrand_laurentMatrixSubst,
    Function.comp_apply, Function.comp_apply, hRz] at hz
  exact hz

/-- Integral equality on `Circle` between `laurentGenLogIntegrand` and `laurentSupLogIntegrand`
for large Boyd height. -/
theorem integral_laurentGenLogIntegrand_torusCochar_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) {r : Fin n → ℤ}
    (hr : ((Finset.univ.sup fun j : ι ↦ laurentExpDiameter (P j) + 1 : ℕ) : ℕ∞) ≤
      MvPolynomial.boydHeight r) :
    ∫ z : Circle, laurentGenLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle =
      ∫ z : Circle, laurentSupLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle :=
  integral_congr_ae (ae_eq_laurentSupLogIntegrand_torusCochar hP hr)

/-! ### Theorem 4.5: Positive-Orthant Convergence for Polynomials -/

private lemma tendsto_toNat_boydHeightNatPosFilter (n : ℕ) :
    Filter.Tendsto (fun (r : Fin n → ℤ) (i : Fin n) ↦ (r i).toNat)
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (MvPolynomial.boydHeightNatPosFilter (Fin n)) := by
  rw [(MvPolynomial.hasAntitoneBasis_boydHeightPosFilter (Fin n)).toHasBasis.tendsto_iff
    (MvPolynomial.hasAntitoneBasis_boydHeightNatPosFilter (Fin n)).toHasBasis]
  refine fun N _ ↦ ⟨N, trivial, fun r hr ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · dsimp only
    have hpos := hr.1 i
    omega
  · have heq : (fun i : Fin n ↦ (((r i).toNat : ℕ) : ℤ)) = r :=
      funext fun i ↦ Int.toNat_of_nonneg (hr.1 i).le
    simpa only [heq] using hr.2

private lemma eventually_pos_mem_boydHeightPosFilter (n : ℕ) :
    (∀ᶠ r : Fin n → ℤ in MvPolynomial.boydHeightPosFilter (Fin n), ∀ i, 0 < r i) := by
  rw [(MvPolynomial.hasAntitoneBasis_boydHeightPosFilter (Fin n)).toHasBasis.eventually_iff]
  exact ⟨0, trivial, fun _ hr ↦ hr.1⟩

/-- Positive-orthant generalized Mahler-measure convergence for ordinary polynomials: for
`Q : ι → MvPolynomial (Fin n) ℂ` with `∃ j₀, Q j₀ ≠ 0`, `univariateLaurentGenLogMahlerMeasure`
of `P_j^{(\mathbf{r})}` converges to `MvPolynomial.genLogMahlerMeasure Q` along
`MvPolynomial.boydHeightPosFilter (Fin n)`. -/
theorem tendsto_mvGenLogMahlerMeasure_boydHeightPosFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {Q : ι → MvPolynomial (Fin n) ℂ} (hQ : ∃ j₀, Q j₀ ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦ univariateLaurentGenLogMahlerMeasure
        (fun j ↦ laurentCocharSubst r (mvPolynomialToLaurent (Q j))))
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (MvPolynomial.genLogMahlerMeasure Q)) := by
  have hnat := (MvPolynomial.tendsto_genLogMahlerMeasure_kroneckerSubst hQ).comp
    (tendsto_toNat_boydHeightNatPosFilter n)
  refine hnat.congr' ?_
  filter_upwards [eventually_pos_mem_boydHeightPosFilter n] with r hr
  have heq : r = fun i : Fin n ↦ (((r i).toNat : ℕ) : ℤ) :=
    funext fun i ↦ (Int.toNat_of_nonneg (hr i).le).symm
  dsimp only [Function.comp_def]
  conv_rhs => rw [heq]
  simp_rw [laurentCocharSubst_mvPolynomialToLaurent, univariateLaurentGenLogMahlerMeasure_toLaurent]

/-- Positive-orthant multiple higher Mahler-measure convergence for nonzero ordinary polynomials
`Q : ι → MvPolynomial (Fin n) ℂ` along `MvPolynomial.boydHeightPosFilter (Fin n)`. -/
theorem tendsto_mvProdLogMahlerMeasure_boydHeightPosFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {Q : ι → MvPolynomial (Fin n) ℂ} (hQ : ∀ j, Q j ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦ univariateLaurentProdLogMahlerMeasure
        (fun j ↦ laurentCocharSubst r (mvPolynomialToLaurent (Q j))))
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (MvPolynomial.prodLogMahlerMeasure Q)) := by
  have hnat := (MvPolynomial.tendsto_prodLogMahlerMeasure_kroneckerSubst hQ).comp
    (tendsto_toNat_boydHeightNatPosFilter n)
  refine hnat.congr' ?_
  filter_upwards [eventually_pos_mem_boydHeightPosFilter n] with r hr
  have heq : r = fun i : Fin n ↦ (((r i).toNat : ℕ) : ℤ) :=
    funext fun i ↦ (Int.toNat_of_nonneg (hr i).le).symm
  dsimp only [Function.comp_def]
  conv_rhs => rw [heq]
  simp_rw [laurentCocharSubst_mvPolynomialToLaurent,
    univariateLaurentProdLogMahlerMeasure_toLaurent]

/-- Positive-orthant cocharacter integral convergence of $g_{\max}$ on `Fin n → Circle` for
ordinary polynomials `Q : ι → MvPolynomial (Fin n) ℂ` with at least one `Q j₀ ≠ 0`. -/
theorem tendsto_mvGenLog_boydHeightPosFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {Q : ι → MvPolynomial (Fin n) ℂ} (hQ : ∃ j₀, Q j₀ ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦ ∫ z : Circle,
        laurentGenLogIntegrand (fun j ↦ mvPolynomialToLaurent (Q j)) (torusCochar r z)
          ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (∫ w, laurentGenLogIntegrand (fun j ↦ mvPolynomialToLaurent (Q j)) w
        ∂TauCeti.haarProb (Fin n → Circle))) := by
  simpa only [← univariateLaurentGenLogMahlerMeasure_laurentCocharSubst,
    ← laurentGenLogMahlerMeasure_def, laurentGenLogMahlerMeasure_mvPolynomialToLaurent] using
    tendsto_mvGenLogMahlerMeasure_boydHeightPosFilter hQ

/-- Positive-orthant cocharacter integral convergence of $g_{\mathrm{prod}}$ on `Fin n → Circle`
for nonzero ordinary polynomials `Q : ι → MvPolynomial (Fin n) ℂ`. -/
theorem tendsto_mvProdLog_boydHeightPosFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {Q : ι → MvPolynomial (Fin n) ℂ} (hQ : ∀ j, Q j ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦ ∫ z : Circle,
        laurentProdLogIntegrand (fun j ↦ mvPolynomialToLaurent (Q j)) (torusCochar r z)
          ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (∫ w, laurentProdLogIntegrand (fun j ↦ mvPolynomialToLaurent (Q j)) w
        ∂TauCeti.haarProb (Fin n → Circle))) := by
  simpa only [← univariateLaurentProdLogMahlerMeasure_laurentCocharSubst,
    ← laurentProdLogMahlerMeasure_def, laurentProdLogMahlerMeasure_mvPolynomialToLaurent] using
    tendsto_mvProdLogMahlerMeasure_boydHeightPosFilter hQ

/-! ### Lemma 4.7: Positive-Orthant Laurent Convergence -/

private lemma laurentGenLogIntegrand_mvPolynomialToLaurent_laurentToMvPolynomial {ι : Type*}
    [Fintype ι] {n : ℕ} (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) :
    laurentGenLogIntegrand (fun j ↦ mvPolynomialToLaurent (laurentToMvPolynomial (P j))) z =
      laurentGenLogIntegrand P z := by
  rw [laurentGenLogIntegrand_def, laurentGenLogIntegrand_def]
  have hsup : (Finset.univ.sup (fun j : ι ↦
      ‖laurentEvalTorus (mvPolynomialToLaurent (laurentToMvPolynomial (P j))) z‖₊) : ℝ≥0) =
        (Finset.univ.sup (fun j : ι ↦ ‖laurentEvalTorus (P j) z‖₊) : ℝ≥0) := by
    refine Finset.sup_congr rfl fun j _ ↦ Subtype.ext ?_
    change ‖laurentEvalTorus _ z‖ = ‖laurentEvalTorus (P j) z‖
    rw [laurentEvalTorus_mvPolynomialToLaurent, norm_eval_laurentToMvPolynomial]
  rw [hsup]

private lemma laurentProdLogIntegrand_mvPolynomialToLaurent_laurentToMvPolynomial {ι : Type*}
    [Fintype ι] {n : ℕ} (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) :
    laurentProdLogIntegrand (fun j ↦ mvPolynomialToLaurent (laurentToMvPolynomial (P j))) z =
      laurentProdLogIntegrand P z := by
  rw [laurentProdLogIntegrand_def, laurentProdLogIntegrand_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [laurentEvalTorus_mvPolynomialToLaurent, norm_eval_laurentToMvPolynomial]

/-- Positive-orthant cocharacter convergence of `laurentGenLogIntegrand P` for Laurent polynomials
`P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)` with at least one `P j₀ ≠ 0`. -/
theorem tendsto_laurentGenLog_boydHeightPosFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∃ j₀, P j₀ ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, laurentGenLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (∫ w, laurentGenLogIntegrand P w ∂TauCeti.haarProb (Fin n → Circle))) := by
  obtain ⟨j₀, hj₀⟩ := hP
  have hQ : ∃ j₀, laurentToMvPolynomial (P j₀) ≠ 0 := ⟨j₀, laurentToMvPolynomial_ne_zero hj₀⟩
  simpa only [laurentGenLogIntegrand_mvPolynomialToLaurent_laurentToMvPolynomial] using
    tendsto_mvGenLog_boydHeightPosFilter (Q := fun j ↦ laurentToMvPolynomial (P j)) hQ

/-- Positive-orthant cocharacter convergence of `laurentSupLogIntegrand P`
($\max_j \log \lvert P_j \rvert$) when `[Nonempty ι]` and every `P j` is nonzero. -/
theorem tendsto_laurentSupLog_boydHeightPosFilter {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, laurentSupLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (∫ w, laurentSupLogIntegrand P w ∂TauCeti.haarProb (Fin n → Circle))) := by
  have hgen := tendsto_laurentGenLog_boydHeightPosFilter ⟨Classical.arbitrary ι, hP _⟩
  rw [← laurentGenLogMahlerMeasure_def, laurentGenLogMahlerMeasure_eq_integral_sup'_log hP]
    at hgen
  refine hgen.congr' ?_
  rw [Filter.EventuallyEq,
    (MvPolynomial.hasAntitoneBasis_boydHeightPosFilter (Fin n)).toHasBasis.eventually_iff]
  exact ⟨Finset.univ.sup fun j : ι ↦ laurentExpDiameter (P j) + 1, trivial,
    fun r hr ↦ integral_laurentGenLogIntegrand_torusCochar_eq_sup' hP hr.2⟩

/-- Positive-orthant cocharacter convergence of `laurentProdLogIntegrand P`
($\prod_j \log \lvert P_j \rvert$) when every `P j` is nonzero. -/
theorem tendsto_laurentProdLog_boydHeightPosFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, laurentProdLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (∫ w, laurentProdLogIntegrand P w ∂TauCeti.haarProb (Fin n → Circle))) := by
  have hQ : ∀ j, laurentToMvPolynomial (P j) ≠ 0 := fun j ↦ laurentToMvPolynomial_ne_zero (hP j)
  simpa only [laurentProdLogIntegrand_mvPolynomialToLaurent_laurentToMvPolynomial] using
    tendsto_mvProdLog_boydHeightPosFilter (Q := fun j ↦ laurentToMvPolynomial (P j)) hQ

/-! ### Lemmas 4.8 & 4.9 and Sign Diagonal Matrices $\mathcal{D}(\pm)$ -/

/-- If `r i = 0` for some coordinate `i`, then `boydHeight (torusCochar r) = 1`. -/
theorem boydHeight_torusCochar_eq_one_of_eq_zero {n : ℕ} {r : Fin n → ℤ} {i : Fin n}
    (hi : r i = 0) : boydHeight (torusCochar r) = 1 := by
  rw [boydHeight_torusCochar, MvPolynomial.boydHeight_eq_one_of_eq_zero hi]

/-- If `1 < MvPolynomial.boydHeight r`, then every coordinate `r i` is nonzero. -/
theorem coord_ne_zero_of_one_lt_boydHeight {n : ℕ} {r : Fin n → ℤ}
    (hr : 1 < MvPolynomial.boydHeight r) (i : Fin n) : r i ≠ 0 := by
  intro hi
  rw [MvPolynomial.boydHeight_eq_one_of_eq_zero hi] at hr
  exact lt_irrefl 1 hr

/-- If `1 < boydHeight (torusCochar r)`, then every coordinate `r i` is nonzero. -/
theorem coord_ne_zero_of_one_lt_boydHeight_torusCochar {n : ℕ} {r : Fin n → ℤ}
    (hr : 1 < boydHeight (torusCochar r)) (i : Fin n) : r i ≠ 0 := by
  rw [boydHeight_torusCochar] at hr
  exact coord_ne_zero_of_one_lt_boydHeight hr i

/-- Coordinatewise absolute-value vector $\mathbf{r}^+ = (\lvert r_1 \rvert, \dots, \lvert r_n
\rvert) \in \mathbb{Z}_{\ge 0}^n$. -/
def intVecAbs {n : ℕ} (r : Fin n → ℤ) : Fin n → ℤ := fun i ↦ |r i|

/-- Defining formula for `intVecAbs`. -/
theorem intVecAbs_def {n : ℕ} (r : Fin n → ℤ) : intVecAbs r = fun i ↦ |r i| := rfl

@[simp, grind =]
theorem intVecAbs_apply {n : ℕ} (r : Fin n → ℤ) (i : Fin n) : intVecAbs r i = |r i| := rfl

/-- Lattice Boyd height is invariant under coordinatewise absolute values
($\mu(\mathbf{r}^+) = \mu(\mathbf{r})$). -/
@[simp, grind =]
theorem boydHeight_intVecAbs {n : ℕ} (r : Fin n → ℤ) :
    MvPolynomial.boydHeight (intVecAbs r) = MvPolynomial.boydHeight r :=
  MvPolynomial.boydHeight_abs r

/-- Cocharacter Boyd height is invariant under replacing `r` by `intVecAbs r`
($\mu(q_{\mathbf{r}^+}) = \mu(q_{\mathbf{r}})$). -/
@[grind =]
theorem boydHeight_torusCochar_intVecAbs {n : ℕ} (r : Fin n → ℤ) :
    boydHeight (torusCochar (intVecAbs r)) = boydHeight (torusCochar r) := by
  rw [boydHeight_torusCochar, boydHeight_torusCochar, boydHeight_intVecAbs]

/-- Diagonal $n \times n$ integer matrix $D_\varepsilon \in \mathcal{D}(\pm)$ with diagonal entries
$\pm 1$ indexed by `ε : Fin n → Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signDiagMatrix {n : ℕ} (ε : Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal fun i ↦ if ε i then 1 else -1

/-- Defining formula for `signDiagMatrix`. -/
theorem signDiagMatrix_def {n : ℕ} (ε : Fin n → Bool) :
    signDiagMatrix ε = Matrix.diagonal fun i ↦ if ε i then 1 else -1 := rfl

/-- Every sign diagonal matrix $D_\varepsilon \in \mathcal{D}(\pm)$ is an involution
($D_\varepsilon^2 = I_n$). -/
@[simp, grind =]
theorem signDiagMatrix_mul_self {n : ℕ} (ε : Fin n → Bool) :
    signDiagMatrix ε * signDiagMatrix ε = 1 := by
  rw [signDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    cases hε : ε i <;> simp [hε]
  · simp [hij]

/-- Every sign diagonal matrix $D_\varepsilon \in \mathcal{D}(\pm)$ is invertible over `ℤ`. -/
theorem isUnit_signDiagMatrix {n : ℕ} (ε : Fin n → Bool) : IsUnit (signDiagMatrix ε) :=
  isUnit_iff_exists_inv.mpr ⟨signDiagMatrix ε, signDiagMatrix_mul_self ε⟩

/-- `laurentMatrixSubst (signDiagMatrix ε)` preserves nonvanishing of Laurent polynomials. -/
theorem laurentMatrixSubst_signDiagMatrix_ne_zero {n : ℕ} (ε : Fin n → Bool)
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) :
    laurentMatrixSubst (signDiagMatrix ε) P ≠ 0 := by
  intro hzero
  apply hP
  calc
    P = laurentMatrixSubst (1 : Matrix (Fin n) (Fin n) ℤ) P := (laurentMatrixSubst_one P).symm
    _ = laurentMatrixSubst (signDiagMatrix ε * signDiagMatrix ε) P := by
        rw [signDiagMatrix_mul_self]
    _ = laurentMatrixSubst (signDiagMatrix ε) (laurentMatrixSubst (signDiagMatrix ε) P) := by
        rw [laurentMatrixSubst_comp]
    _ = 0 := by rw [hzero, map_zero]

/-- Sign vector `ε_i = decide (0 ≤ r_i)` factoring `r = signDiagMatrix (signChoice r) *ᵥ r⁺`. -/
def signChoice {n : ℕ} (r : Fin n → ℤ) : Fin n → Bool := fun i ↦ decide (0 ≤ r i)

/-- Factorization $\mathbf{r} = D_{\mathrm{sign}(\mathbf{r})} \cdot \mathbf{r}^+$ for every
$\mathbf{r} \in \mathbb{Z}^n$. -/
@[simp, grind =]
theorem signDiagMatrix_mulVec_intVecAbs {n : ℕ} (r : Fin n → ℤ) :
    Matrix.mulVec (signDiagMatrix (signChoice r)) (intVecAbs r) = r := by
  funext i
  rw [signDiagMatrix_def, Matrix.mulVec_diagonal, intVecAbs_apply, signChoice]
  by_cases h : 0 ≤ r i
  · simp [h, abs_of_nonneg h]
  · have hneg : r i < 0 := not_le.mp h
    simp [h, abs_of_neg hneg]

/-- Cocharacter factorization $q_{\mathbf{r}} = q_{D_{\mathrm{sign}(\mathbf{r})}} \circ
q_{\mathbf{r}^+}$. -/
theorem torusCochar_eq_torusHom_signDiagMatrix_comp {n : ℕ} (r : Fin n → ℤ) :
    torusCochar r =
      (torusHom (signDiagMatrix (signChoice r))).comp (torusCochar (intVecAbs r)) := by
  rw [torusHom_comp_torusCochar, signDiagMatrix_mulVec_intVecAbs]

/-- Haar integral invariance $\int_{\mathbb{T}^n} g \circ q_D \, d\tau_n = \int_{\mathbb{T}^n} g \,
d\tau_n$ for every sign diagonal matrix $D = \mathrm{signDiagMatrix}\;\varepsilon \in
\mathcal{D}(\pm)$. -/
theorem integral_comp_torusHom_signDiagMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ε : Fin n → Bool) {g : (Fin n → Circle) → E}
    (hg : Integrable g (TauCeti.haarProb (Fin n → Circle))) :
    ∫ z, g (torusHom (signDiagMatrix ε) z) ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ z, g z ∂TauCeti.haarProb (Fin n → Circle) :=
  integral_comp_torusHom_of_isUnit (isUnit_signDiagMatrix ε) hg

/-! ### Theorem 4.11: Unrestricted Signed-Lattice Convergence -/

/-- General sign-matrix reduction: if a Haar-integrable function `g` on `Fin n → Circle` satisfies
positive-orthant cocharacter convergence for every $g \circ q_D$ with $D \in \mathcal{D}(\pm)$, then
`g` satisfies unrestricted cocharacter convergence along `MvPolynomial.boydHeightFilter (Fin n)`. -/
theorem tendsto_boydHeightFilter_of_signDiagMatrix_boydHeightPosFilter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {g : (Fin n → Circle) → E}
    (hg : Integrable g (TauCeti.haarProb (Fin n → Circle)))
    (hpos : ∀ ε : Fin n → Bool, Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, g (torusHom (signDiagMatrix ε) (torusCochar r z)) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightPosFilter (Fin n))
      (𝓝 (∫ w, g (torusHom (signDiagMatrix ε) w) ∂TauCeti.haarProb (Fin n → Circle)))) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦ ∫ z : Circle, g (torusCochar r z) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) := by
  rw [MvPolynomial.tendsto_boydHeightFilter_iff]
  intro δ hδ
  have hex (ε : Fin n → Bool) : ∃ N : ℕ, ∀ r : Fin n → ℤ, (∀ i, 0 < r i) →
      (N : ℕ∞) ≤ MvPolynomial.boydHeight r →
      dist (∫ z : Circle, g (torusHom (signDiagMatrix ε) (torusCochar r z))
          ∂TauCeti.haarProb Circle)
        (∫ w, g (torusHom (signDiagMatrix ε) w) ∂TauCeti.haarProb (Fin n → Circle)) < δ :=
    (MvPolynomial.tendsto_boydHeightPosFilter_iff.mp (hpos ε)) δ hδ
  choose N_sign hN_sign using hex
  let N : ℕ := max 2 (Finset.univ.sup N_sign)
  refine ⟨N, fun r hr ↦ ?_⟩
  have h1_lt : (1 : ℕ∞) < MvPolynomial.boydHeight r := by
    have h2 : (2 : ℕ∞) ≤ (N : ℕ∞) := Nat.cast_le.mpr (le_max_left 2 _)
    exact lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (h2.trans hr)
  have hr_pos : ∀ i : Fin n, 0 < intVecAbs r i := fun i ↦
    abs_pos.mpr (coord_ne_zero_of_one_lt_boydHeight h1_lt i)
  let ε : Fin n → Bool := signChoice r
  have hNε_le : (N_sign ε : ℕ∞) ≤ MvPolynomial.boydHeight (intVecAbs r) := by
    rw [boydHeight_intVecAbs]
    exact (Nat.cast_le.mpr ((Finset.le_sup (Finset.mem_univ ε)).trans (le_max_right 2 _))).trans hr
  have hcochar : ∀ z : Circle,
      g (torusCochar r z) = g (torusHom (signDiagMatrix ε) (torusCochar (intVecAbs r) z)) :=
    fun z ↦ congrArg g (DFunLike.congr_fun (torusCochar_eq_torusHom_signDiagMatrix_comp r) z)
  simp_rw [hcochar]
  rw [← integral_comp_torusHom_signDiagMatrix ε hg]
  exact hN_sign ε (intVecAbs r) hr_pos hNε_le

/-- Unrestricted signed-lattice Boyd--Lawton convergence along
`MvPolynomial.boydHeightFilter (Fin n)` for `laurentGenLogIntegrand P` whenever at least one
`P j₀` is nonzero. -/
theorem tendsto_laurentGenLog_boydHeightFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∃ j₀, P j₀ ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, laurentGenLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (∫ w, laurentGenLogIntegrand P w ∂TauCeti.haarProb (Fin n → Circle))) := by
  obtain ⟨j₀, hj₀⟩ := hP
  refine tendsto_boydHeightFilter_of_signDiagMatrix_boydHeightPosFilter
    (integrable_laurentGenLogIntegrand ⟨j₀, hj₀⟩) fun ε ↦ ?_
  have hε : ∃ j₀, laurentMatrixSubst (signDiagMatrix ε) (P j₀) ≠ 0 :=
    ⟨j₀, laurentMatrixSubst_signDiagMatrix_ne_zero ε hj₀⟩
  simpa only [laurentGenLogIntegrand_laurentMatrixSubst, Function.comp_apply] using
    tendsto_laurentGenLog_boydHeightPosFilter (P := fun j ↦ laurentMatrixSubst (signDiagMatrix ε)
      (P j)) hε

/-- Unrestricted signed-lattice Boyd--Lawton convergence along
`MvPolynomial.boydHeightFilter (Fin n)` for `laurentSupLogIntegrand P` whenever `[Nonempty ι]` and
every `P j` is nonzero. -/
theorem tendsto_laurentSupLog_boydHeightFilter {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, laurentSupLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (∫ w, laurentSupLogIntegrand P w ∂TauCeti.haarProb (Fin n → Circle))) := by
  refine tendsto_boydHeightFilter_of_signDiagMatrix_boydHeightPosFilter
    (integrable_laurentSupLogIntegrand hP) fun ε ↦ ?_
  have hε : ∀ j, laurentMatrixSubst (signDiagMatrix ε) (P j) ≠ 0 :=
    fun j ↦ laurentMatrixSubst_signDiagMatrix_ne_zero ε (hP j)
  simpa only [laurentSupLogIntegrand_laurentMatrixSubst, Function.comp_apply] using
    tendsto_laurentSupLog_boydHeightPosFilter (P := fun j ↦ laurentMatrixSubst (signDiagMatrix ε)
      (P j)) hε

/-- Unrestricted signed-lattice Boyd--Lawton convergence along
`MvPolynomial.boydHeightFilter (Fin n)` for `laurentProdLogIntegrand P` whenever every `P j` is
nonzero. -/
theorem tendsto_laurentProdLog_boydHeightFilter {ι : Type*} [Fintype ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, laurentProdLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (∫ w, laurentProdLogIntegrand P w ∂TauCeti.haarProb (Fin n → Circle))) := by
  refine tendsto_boydHeightFilter_of_signDiagMatrix_boydHeightPosFilter
    (integrable_laurentProdLogIntegrand hP) fun ε ↦ ?_
  have hε : ∀ j, laurentMatrixSubst (signDiagMatrix ε) (P j) ≠ 0 :=
    fun j ↦ laurentMatrixSubst_signDiagMatrix_ne_zero ε (hP j)
  simpa only [laurentProdLogIntegrand_laurentMatrixSubst, Function.comp_apply] using
    tendsto_laurentProdLog_boydHeightPosFilter (P := fun j ↦ laurentMatrixSubst (signDiagMatrix ε)
      (P j)) hε

/-- Unrestricted signed-lattice generalized Mahler-measure convergence:
$\lim_{\mu(\mathbf{r}) \to \infty} m_{1, \max}(P_1^{(\mathbf{r})}, \dots, P_k^{(\mathbf{r})}) =
m_{n, \max}(P_1, \dots, P_k)$ along `MvPolynomial.boydHeightFilter (Fin n)` when
`∃ j₀, P j₀ ≠ 0`. -/
theorem tendsto_univariateLaurentGenLogMahlerMeasure_boydHeightFilter {ι : Type*} [Fintype ι]
    {n : ℕ} {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∃ j₀, P j₀ ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        univariateLaurentGenLogMahlerMeasure (fun j ↦ laurentCocharSubst r (P j)))
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (laurentGenLogMahlerMeasure P)) := by
  simpa only [univariateLaurentGenLogMahlerMeasure_laurentCocharSubst,
    laurentGenLogMahlerMeasure_def] using tendsto_laurentGenLog_boydHeightFilter hP

/-- Unrestricted signed-lattice multiple higher Mahler-measure convergence:
$\lim_{\mu(\mathbf{r}) \to \infty} m_{1, \mathrm{prod}}(P_1^{(\mathbf{r})}, \dots,
P_k^{(\mathbf{r})}) = m_{n, \mathrm{prod}}(P_1, \dots, P_k)$ along
`MvPolynomial.boydHeightFilter (Fin n)` when `∀ j, P j ≠ 0`. -/
theorem tendsto_univariateLaurentProdLogMahlerMeasure_boydHeightFilter {ι : Type*} [Fintype ι]
    {n : ℕ} {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        univariateLaurentProdLogMahlerMeasure (fun j ↦ laurentCocharSubst r (P j)))
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (laurentProdLogMahlerMeasure P)) := by
  simpa only [univariateLaurentProdLogMahlerMeasure_laurentCocharSubst,
    laurentProdLogMahlerMeasure_def] using tendsto_laurentProdLog_boydHeightFilter hP

/-- Single-variable Laurent Boyd--Lawton convergence: for any nonzero Laurent polynomial
$P \in \mathbb{C}[Z_1^{\pm 1}, \dots, Z_n^{\pm 1}]$,
$\lim_{\mu(\mathbf{r}) \to \infty} m_1(P^{(\mathbf{r})}) = m_n(P)$ along
`MvPolynomial.boydHeightFilter (Fin n)`. -/
theorem tendsto_univariateLaurentLogMahlerMeasure_boydHeightFilter {n : ℕ}
    {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦ univariateLaurentLogMahlerMeasure (laurentCocharSubst r P))
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (laurentLogMahlerMeasure P)) := by
  simpa only [univariateLaurentProdLogMahlerMeasure_def, laurentProdLogMahlerMeasure_def,
    laurentProdLogIntegrand_def, Finset.univ_unique, Finset.prod_singleton,
    ← univariateLaurentLogMahlerMeasure_def, ← laurentLogMahlerMeasure_def] using
    tendsto_univariateLaurentProdLogMahlerMeasure_boydHeightFilter (ι := Unit) (P := fun _ ↦ P)
      (fun _ ↦ hP)

/-- Torus-integral form of single-variable Laurent Boyd--Lawton convergence on `Fin n → Circle`. -/
theorem tendsto_laurentLog_boydHeightFilter {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : P ≠ 0) :
    Filter.Tendsto
      (fun r : Fin n → ℤ ↦
        ∫ z : Circle, Real.log ‖laurentEvalTorus P (torusCochar r z)‖ ∂TauCeti.haarProb Circle)
      (MvPolynomial.boydHeightFilter (Fin n))
      (𝓝 (∫ w, Real.log ‖laurentEvalTorus P w‖ ∂TauCeti.haarProb (Fin n → Circle))) := by
  simpa only [← univariateLaurentLogMahlerMeasure_laurentCocharSubst,
    ← laurentLogMahlerMeasure_def] using
    tendsto_univariateLaurentLogMahlerMeasure_boydHeightFilter hP

end Papers.arxiv_2508_05910
