module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi,
  "The Coverage Depth Problem in DNA Storage Over Small Alphabets",
  arXiv:2507.20639 (v1), https://arxiv.org/abs/2507.20639.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2507.20639/README.md.
-/

public import Papers.arxiv_2507_20639.HammingAsymptotics
public import Papers.arxiv_2507_20639.SimplexHamming

/-!
# Code-Level Asymptotic Theorems for MDS, Simplex, and Hamming Codes

This module combines the code-level closed forms from `Papers.«arxiv-2507.20639».CoverageDepth` and
`Papers.«arxiv-2507.20639».SimplexHamming` with the asymptotic estimates in
`Papers.«arxiv-2507.20639».Asymptotics` and `Papers.«arxiv-2507.20639».HammingAsymptotics` to state
Section II Theorem 2 and Section VI Propositions 3–6 of Bertuzzo, Ravagnani, and Yaakobi,
*"The Coverage Depth Problem in DNA Storage Over Small Alphabets"* (`arXiv:2507.20639v1`), directly
on the canonical linear-code carriers `TauCeti.LinearCode`, `TauCeti.simplexCode`,
`TauCeti.projectiveHammingCode`, and `TauCeti.binaryHammingCode`.

## Main declarations

All declarations below live in `Papers.«arxiv-2507.20639»`:

* `tendsto_expectedReadsCode_div_floor_rate_of_isMDS`,
  `tendsto_expectedReadsCode_div_of_isMDS_of_tendsto_zero`: code-level Section II Theorem 2.
* `expectedReadsCode_simplexCode_div_mdsLowerBound`,
  `isBigO_expectedReadsCode_simplexCode_sub_mdsLowerBound`,
  `tendsto_expectedReadsCode_simplexCode_sub_mdsLowerBound`,
  `tendsto_expectedReadsCode_simplexCode_div_mdsLowerBound`: code-level Section VI Proposition 3.
* `exists_isBigO_expectedReadsCode_projectiveHammingCode_sub_mdsLowerBound_le`,
  `tendsto_expectedReadsCode_projectiveHammingCode_div_mdsLowerBound`: code-level Section VI
  Proposition 4.
* `tendsto_expectedReadsCode_simplexCode_sub_mdsLowerBound_atTop_dim`,
  `tendsto_expectedReadsCode_simplexCode_div_mdsLowerBound_atTop_dim`: code-level Section VI
  Proposition 5.
* `exists_isBigO_expectedReadsCode_binaryHammingCode_sub_mdsLowerBound_le`,
  `tendsto_expectedReadsCode_binaryHammingCode_div_mdsLowerBound`,
  `expectedReadsCode_binaryHammingCode_three_erratum`: code-level Section VI Proposition 6 and
  $[7, 4]_2$ binary Hamming erratum witness.

## Source correspondence

* `final_version_isit.tex`:
  * Section II, Theorem 2 (`\label{thm_asintotic_MDS}`, lines 146–155).
  * Section VI, Proposition 3 (`\label{prop3}`, lines 376–433).
  * Section VI, Proposition 4 (lines 620–649).
  * Section VI, Proposition 5 (lines 655–665).
  * Section VI, Proposition 6 (lines 669–678; see `README.md#formalization-notes` for the
    free-variable $r$ and $r = 3$ note).
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2507_20639

/-! ### Section II, Theorem 2: Code-level MDS asymptotics -/

/-- For $0 < R < 1$ and any sequence of MDS codes $\mathcal{C}_n \subseteq F_n^{\iota_n}$ of length
$|\iota_n| = n$ and dimension $\dim(\mathcal{C}_n) = \lfloor n R \rfloor$,
$\lim_{n \to \infty} \mathbb{E}[\mathcal{C}_n] / \lfloor n R \rfloor =
  (1 / R) \log(1 / (1 - R))$. -/
theorem tendsto_expectedReadsCode_div_floor_rate_of_isMDS
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {F ι : ℕ → Type*} [∀ n, Field (F n)] [∀ n, DecidableEq (F n)] [∀ n, Fintype (ι n)]
    (C : (n : ℕ) → TauCeti.LinearCode (F n) (ι n))
    (hlen : ∀ᶠ n in atTop, Fintype.card (ι n) = n)
    (hdim : ∀ᶠ n in atTop, Module.finrank (F n) (C n) = ⌊(n : ℝ) * R⌋₊)
    (hmds : ∀ᶠ n in atTop, TauCeti.IsMDS (C n)) :
    Tendsto (fun n : ℕ ↦ expectedReadsCode (C n) / (Module.finrank (F n) (C n) : ℝ))
      atTop (𝓝 ((1 / R) * Real.log (1 / (1 - R)))) := by
  refine (tendsto_mdsLowerBound_div_floor_rate hR0 hR1).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hlen, hdim, hmds] with n hn hlen_n hdim_n hmds_n
  have _ : Nonempty (ι n) := Fintype.card_pos_iff.mp (by omega)
  rw [expectedReadsCode_eq_of_isMDS hmds_n, hlen_n, hdim_n, mdsLowerBound_def]

/-- For any sequence of MDS codes $\mathcal{C}_i \subseteq F_i^{\iota_i}$ with
$1 \le \dim(\mathcal{C}_i) \le |\iota_i|$ eventually and $\dim(\mathcal{C}_i) / |\iota_i| \to 0$,
$\lim_{i \to \infty} \mathbb{E}[\mathcal{C}_i] / \dim(\mathcal{C}_i) = 1$. -/
theorem tendsto_expectedReadsCode_div_of_isMDS_of_tendsto_zero
    {F ι : ℕ → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (ι i)]
    (C : (i : ℕ) → TauCeti.LinearCode (F i) (ι i))
    (hdim_pos : ∀ᶠ i in atTop, 1 ≤ Module.finrank (F i) (C i))
    (hmds : ∀ᶠ i in atTop, TauCeti.IsMDS (C i))
    (hratio : Tendsto
      (fun i : ℕ ↦ (Module.finrank (F i) (C i) : ℝ) / (Fintype.card (ι i) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ expectedReadsCode (C i) / (Module.finrank (F i) (C i) : ℝ))
      atTop (𝓝 1) := by
  have hkn : ∀ᶠ i in atTop,
      1 ≤ Module.finrank (F i) (C i) ∧ Module.finrank (F i) (C i) ≤ Fintype.card (ι i) := by
    filter_upwards [hdim_pos] with i hi
    exact ⟨hi, by simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (C i)⟩
  refine (tendsto_mdsLowerBound_div_of_tendsto_zero hkn hratio).congr' ?_
  filter_upwards [hkn, hmds] with i ⟨hi1, hile⟩ hmds_i
  have _ : Nonempty (ι i) := Fintype.card_pos_iff.mp (lt_of_lt_of_le hi1 hile)
  rw [expectedReadsCode_eq_of_isMDS hmds_i, mdsLowerBound_def]

/-! ### Section VI, Propositions 3 and 5: Code-level simplex asymptotics -/

/-- For the projective simplex code $\mathcal{S}(F, V)$ of dimension $k = \dim_F(V)$ over a finite
field $F$ of size $q = |F|$ and length $n = |\mathbb{P}(V)| = (q^k - 1)/(q - 1)$,
$$\frac{\mathbb{E}[\mathcal{S}(F, V)]}{\widehat{\mathbb{E}}[n, k]_q} =
  \frac{k + \sum_{i=1}^k \frac{1}{q^i - 1} - \sum_{i=1}^k \frac{1}{q^k - q^{i-1}}}{k +
    \sum_{i=0}^{k-1} \frac{i}{n - i}}.$$ -/
theorem expectedReadsCode_simplexCode_div_mdsLowerBound
    (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype (Projectivization F V)] :
    expectedReadsCode (TauCeti.simplexCode F V) /
        mdsLowerBound (Fintype.card (Projectivization F V)) (Module.finrank F V) =
      ((Module.finrank F V : ℝ) +
          (∑ i ∈ Finset.Icc 1 (Module.finrank F V), 1 / ((Fintype.card F : ℝ) ^ i - 1)) -
          ∑ i ∈ Finset.Icc 1 (Module.finrank F V),
            1 / ((Fintype.card F : ℝ) ^ (Module.finrank F V) - (Fintype.card F : ℝ) ^ (i - 1))) /
        ((Module.finrank F V : ℝ) +
          ∑ i ∈ Finset.range (Module.finrank F V),
            (i : ℝ) / ((Fintype.card (Projectivization F V) : ℝ) - (i : ℝ))) := by
  rw [expectedReadsCode_simplexCode F V, card_projectivization_eq_projectiveLength F V,
    simplexExpectedReadsFormula_div_mdsLowerBound Fintype.one_lt_card]

/-- Code-level Section VI Proposition 3 Big-O expansion: for fixed dimension $k \ge 3$ and any
sequence of finite fields $F_i$ with $|F_i| \to \infty$,
$\mathbb{E}[\mathcal{S}(F_i, F_i^k)] - \widehat{\mathbb{E}}[|\mathbb{P}(F_i^k)|, k]_{|F_i|}
  = \frac{1}{|F_i| - 1} + O(1 / |F_i|^2)$. -/
theorem isBigO_expectedReadsCode_simplexCode_sub_mdsLowerBound
    {k : ℕ} (hk : 3 ≤ k) {F : ℕ → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, Fintype (Projectivization (F i) (Fin k → F i))]
    (hq : Tendsto (fun i : ℕ ↦ Fintype.card (F i)) atTop atTop) :
    (fun i : ℕ ↦
      (expectedReadsCode (TauCeti.simplexCode (F i) (Fin k → F i)) -
        mdsLowerBound (Fintype.card (Projectivization (F i) (Fin k → F i))) k) -
        1 / ((Fintype.card (F i) : ℝ) - 1)) =O[atTop]
      (fun i : ℕ ↦ 1 / ((Fintype.card (F i) : ℝ) ^ 2)) := by
  have h := (isBigO_simplexExpectedReadsFormula_sub_mdsLowerBound hk).comp_tendsto hq
  refine h.congr' (Eventually.of_forall fun i ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Function.comp_apply]
  rw [expectedReadsCode_simplexCode (F i) (Fin k → F i),
    card_projectivization_eq_projectiveLength (F i) (Fin k → F i),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For fixed dimension $k \ge 3$ and any sequence of finite fields $F_i$ with $|F_i| \to \infty$,
$\lim_{i \to \infty} (\mathbb{E}[\mathcal{S}(F_i, F_i^k)] -
  \widehat{\mathbb{E}}[|\mathbb{P}(F_i^k)|, k]_{|F_i|}) = 0$. -/
theorem tendsto_expectedReadsCode_simplexCode_sub_mdsLowerBound
    {k : ℕ} (hk : 3 ≤ k) {F : ℕ → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, Fintype (Projectivization (F i) (Fin k → F i))]
    (hq : Tendsto (fun i : ℕ ↦ Fintype.card (F i)) atTop atTop) :
    Tendsto (fun i : ℕ ↦ expectedReadsCode (TauCeti.simplexCode (F i) (Fin k → F i)) -
        mdsLowerBound (Fintype.card (Projectivization (F i) (Fin k → F i))) k)
      atTop (𝓝 0) := by
  refine ((tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound hk).comp hq).congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [expectedReadsCode_simplexCode (F i) (Fin k → F i),
    card_projectivization_eq_projectiveLength (F i) (Fin k → F i),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For fixed dimension $k \ge 3$ and any sequence of finite fields $F_i$ with $|F_i| \to \infty$,
$\lim_{i \to \infty} \mathbb{E}[\mathcal{S}(F_i, F_i^k)] /
  \widehat{\mathbb{E}}[|\mathbb{P}(F_i^k)|, k]_{|F_i|} = 1$. -/
theorem tendsto_expectedReadsCode_simplexCode_div_mdsLowerBound
    {k : ℕ} (hk : 3 ≤ k) {F : ℕ → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, Fintype (Projectivization (F i) (Fin k → F i))]
    (hq : Tendsto (fun i : ℕ ↦ Fintype.card (F i)) atTop atTop) :
    Tendsto (fun i : ℕ ↦ expectedReadsCode (TauCeti.simplexCode (F i) (Fin k → F i)) /
        mdsLowerBound (Fintype.card (Projectivization (F i) (Fin k → F i))) k)
      atTop (𝓝 1) := by
  refine ((tendsto_simplexExpectedReadsFormula_div_mdsLowerBound hk).comp hq).congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [expectedReadsCode_simplexCode (F i) (Fin k → F i),
    card_projectivization_eq_projectiveLength (F i) (Fin k → F i),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For any fixed finite field $F$ of size $q = |F|$, the difference between the expected coverage
depth of the $k$-dimensional simplex code $\mathcal{S}(F, F^k)$ and the MDS lower bound converges
to $\sum_{n=0}^\infty \frac{1}{q^{n+1} - 1}$ as $k \to \infty$. -/
theorem tendsto_expectedReadsCode_simplexCode_sub_mdsLowerBound_atTop_dim
    (F : Type*) [Field F] [Fintype F]
    [∀ k : ℕ, Fintype (Projectivization F (Fin k → F))] :
    Tendsto (fun k : ℕ ↦ expectedReadsCode (TauCeti.simplexCode F (Fin k → F)) -
        mdsLowerBound (Fintype.card (Projectivization F (Fin k → F))) k)
      atTop (𝓝 (∑' n : ℕ, 1 / ((Fintype.card F : ℝ) ^ (n + 1) - 1))) := by
  refine (tendsto_simplexExpectedReadsFormula_sub_mdsLowerBound_atTop_dim
    (q := Fintype.card F) Fintype.one_lt_card).congr fun k ↦ ?_
  rw [expectedReadsCode_simplexCode F (Fin k → F),
    card_projectivization_eq_projectiveLength F (Fin k → F),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For any fixed finite field $F$, the ratio of the expected coverage depth of the $k$-dimensional
simplex code $\mathcal{S}(F, F^k)$ to the MDS lower bound converges to $1$ as $k \to \infty$. -/
theorem tendsto_expectedReadsCode_simplexCode_div_mdsLowerBound_atTop_dim
    (F : Type*) [Field F] [Finite F]
    [∀ k : ℕ, Fintype (Projectivization F (Fin k → F))] :
    Tendsto (fun k : ℕ ↦ expectedReadsCode (TauCeti.simplexCode F (Fin k → F)) /
        mdsLowerBound (Fintype.card (Projectivization F (Fin k → F))) k)
      atTop (𝓝 1) := by
  let _ : Fintype F := Fintype.ofFinite F
  refine (tendsto_simplexExpectedReadsFormula_div_mdsLowerBound_atTop_dim
    (q := Fintype.card F) Fintype.one_lt_card).congr fun k ↦ ?_
  rw [expectedReadsCode_simplexCode F (Fin k → F),
    card_projectivization_eq_projectiveLength F (Fin k → F),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-! ### Section VI, Propositions 4 and 6: Code-level Hamming asymptotics and erratum -/

/-- Code-level Section VI Proposition 4 upper bound: for fixed redundancy $r \ge 2$ and any
sequence of finite fields $F_i$ with $|F_i| \to \infty$, there exists $E(i) = O(|F_i|^{r - 3})$
such that for all $i$,
$\mathbb{E}[\mathcal{H}(F_i, F_i^r)] - \widehat{\mathbb{E}}[n_i, n_i - r]_{|F_i|}
  \le \left(H_r - \frac{r - 1}{r}\right) |F_i|^{r - 2} + E(i)$. -/
theorem exists_isBigO_expectedReadsCode_projectiveHammingCode_sub_mdsLowerBound_le
    {r : ℕ} (hr : 2 ≤ r) {F : ℕ → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, Fintype (Projectivization (F i) (Fin r → F i))]
    (hq : Tendsto (fun i : ℕ ↦ Fintype.card (F i)) atTop atTop) :
    ∃ E : ℕ → ℝ,
      (E =O[atTop] (fun i : ℕ ↦ ((Fintype.card (F i) : ℝ) ^ r) / ((Fintype.card (F i) : ℝ) ^ 3))) ∧
      ∀ i : ℕ,
        expectedReadsCode (TauCeti.projectiveHammingCode (F i) (Fin r → F i)) -
          mdsLowerBound (Fintype.card (Projectivization (F i) (Fin r → F i)))
            (Module.finrank (F i) (TauCeti.projectiveHammingCode (F i) (Fin r → F i))) ≤
        ((harmonic r : ℝ) - ((r : ℝ) - 1) / (r : ℝ)) *
          (((Fintype.card (F i) : ℝ) ^ r) / ((Fintype.card (F i) : ℝ) ^ 2)) + E i := by
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  rcases exists_isBigO_hammingExpectedReadsFormula_sub_mdsLowerBound_le hr with ⟨E, hE, hle⟩
  refine ⟨fun i ↦ E (Fintype.card (F i)), hE.comp_tendsto hq, fun i ↦ ?_⟩
  rw [expectedReadsCode_projectiveHammingCode (F i) (Fin r → F i),
    TauCeti.finrank_projectiveHammingCode,
    card_projectivization_eq_projectiveLength (F i) (Fin r → F i),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact hle Fintype.one_lt_card

/-- Code-level ratio limit as $q \to \infty$: for fixed redundancy $r \ge 2$ and any sequence of
finite fields $F_i$ with $|F_i| \to \infty$, the ratio of the expected coverage depth of the
projective Hamming code $\mathcal{H}(F_i, F_i^r)$ to the MDS lower bound converges to $1$. -/
theorem tendsto_expectedReadsCode_projectiveHammingCode_div_mdsLowerBound
    {r : ℕ} (hr : 2 ≤ r) {F : ℕ → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, Fintype (Projectivization (F i) (Fin r → F i))]
    (hq : Tendsto (fun i : ℕ ↦ Fintype.card (F i)) atTop atTop) :
    Tendsto
      (fun i : ℕ ↦
        expectedReadsCode (TauCeti.projectiveHammingCode (F i) (Fin r → F i)) /
          mdsLowerBound (Fintype.card (Projectivization (F i) (Fin r → F i)))
            (Module.finrank (F i) (TauCeti.projectiveHammingCode (F i) (Fin r → F i))))
      atTop (𝓝 1) := by
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  refine ((tendsto_hammingExpectedReadsFormula_div_mdsLowerBound hr).comp hq).congr fun i ↦ ?_
  dsimp only [Function.comp_apply]
  rw [expectedReadsCode_projectiveHammingCode (F i) (Fin r → F i),
    TauCeti.finrank_projectiveHammingCode,
    card_projectivization_eq_projectiveLength (F i) (Fin r → F i),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Code-level Section VI Proposition 6 upper bound: there exists $E(r) = O(2^{r - 1})$ such that
for all $r \ge 1$, the binary Hamming code $\mathcal{H}_r$ satisfies
$\mathbb{E}[\mathcal{H}_r] - \widehat{\mathbb{E}}[2^r - 1, 2^r - 1 - r]_2 \le
  (H_{2^r - 1} - H_r - 1) 2^r + E(r)$. -/
theorem exists_isBigO_expectedReadsCode_binaryHammingCode_sub_mdsLowerBound_le :
    ∃ E : ℕ → ℝ,
      (E =O[atTop] (fun r : ℕ ↦ (2 : ℝ) ^ (r - 1))) ∧
      ∀ ⦃r : ℕ⦄, 1 ≤ r →
        expectedReadsCode (TauCeti.binaryHammingCode r) -
          mdsLowerBound (Fintype.card (TauCeti.NonzeroBitVec r))
            (Module.finrank (ZMod 2) (TauCeti.binaryHammingCode r)) ≤
        ((harmonic (2 ^ r - 1) : ℝ) - (harmonic r : ℝ) - 1) * (2 : ℝ) ^ r + E r := by
  rcases exists_isBigO_hammingExpectedReadsFormula_two_sub_mdsLowerBound_le with ⟨E, hE, hle⟩
  refine ⟨E, hE, fun r hr ↦ ?_⟩
  rw [expectedReadsCode_binaryHammingCode hr, TauCeti.finrank_binaryHammingCode,
    TauCeti.card_nonzeroBitVec]
  simpa [projectiveLength_two] using hle hr

/-- Code-level binary Hamming ratio limit: the ratio of the expected coverage depth of the binary
Hamming code $\mathcal{H}_r$ of redundancy $r$ to the MDS lower bound converges to $1$ as
$r \to \infty$. -/
theorem tendsto_expectedReadsCode_binaryHammingCode_div_mdsLowerBound :
    Tendsto
      (fun r : ℕ ↦
        expectedReadsCode (TauCeti.binaryHammingCode r) /
          mdsLowerBound (Fintype.card (TauCeti.NonzeroBitVec r))
            (Module.finrank (ZMod 2) (TauCeti.binaryHammingCode r)))
      atTop (𝓝 1) := by
  refine tendsto_hammingExpectedReadsFormula_two_div_mdsLowerBound.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [expectedReadsCode_binaryHammingCode hr, TauCeti.finrank_binaryHammingCode,
    TauCeti.card_nonzeroBitVec, projectiveLength_two]

/-- Code-level erratum verification on the $[7, 4]_2$ binary Hamming code
`TauCeti.binaryHammingCode 3`: the coordinate length is $7$, the code dimension is $4 \ge 2$
(satisfying the paper's standing hypothesis $2 \le k \le n$), and
$H_{2^3 - 1} - H_3 = 319 / 420 < 1 < \mathbb{E}[\mathcal{H}_3] /
\widehat{\mathbb{E}}[7, 4]_2$. -/
theorem expectedReadsCode_binaryHammingCode_three_erratum :
    Fintype.card (TauCeti.NonzeroBitVec 3) = 7 ∧
      Module.finrank (ZMod 2) (TauCeti.binaryHammingCode 3) = 4 ∧
      (harmonic (2 ^ 3 - 1) : ℝ) - (harmonic 3 : ℝ) = 319 / 420 ∧
      (harmonic (2 ^ 3 - 1) : ℝ) - (harmonic 3 : ℝ) < 1 ∧
      (1 : ℝ) < expectedReadsCode (TauCeti.binaryHammingCode 3) /
        mdsLowerBound (Fintype.card (TauCeti.NonzeroBitVec 3))
          (Module.finrank (ZMod 2) (TauCeti.binaryHammingCode 3)) := by
  have hlen : Fintype.card (TauCeti.NonzeroBitVec 3) = 7 := by
    rw [TauCeti.card_nonzeroBitVec]; norm_num
  have hdim : Module.finrank (ZMod 2) (TauCeti.binaryHammingCode 3) = 4 := by
    rw [TauCeti.finrank_binaryHammingCode]; norm_num
  have h1 : (harmonic (2 ^ 3 - 1) : ℝ) - (harmonic 3 : ℝ) = 319 / 420 :=
    harmonic_two_pow_three_sub_one_sub_harmonic_three_lt_one.1
  have hlt1 : (harmonic (2 ^ 3 - 1) : ℝ) - (harmonic 3 : ℝ) < 1 := by
    rw [h1]; exact harmonic_two_pow_three_sub_one_sub_harmonic_three_lt_one.2.1
  refine ⟨hlen, hdim, h1, hlt1, ?_⟩
  rw [expectedReadsCode_binaryHammingCode (by omega), hlen, hdim,
    hammingExpectedReadsFormula_def, mdsLowerBound_def, projectiveLength_def]
  norm_num [harmonic, Finset.sum_range_succ, Finset.sum_Icc_succ_top,
    Finset.prod_range_succ, Nat.factorial, Nat.choose]

end Papers.arxiv_2507_20639
