module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import «Papers».arxiv_2508_02432.EulerianAndUniformCLT

/-!
# Convergence of Random Variables and Signed Permutation Statistics on $B_n$

This module formalizes Section 2.2 (`\label{sec:background2}`, lines 225–260) of Kevin Liu,
*Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`), under standard Lean
axioms:

1. **Definition 2.6 (`\label{eq:converge}`)**:
   - Equivalence between `MeasureTheory.TendstoInDistribution` and pointwise convergence of
     cumulative distribution functions $F_n(x) = P(X_n \le x) \to F(x) = P(X \le x)$ at continuity
     points of `ProbabilityTheory.cdf (P'.map Z)`.
   - Tail-probability convergence in probability `TendstoInProb`
     ($\lim_{n \to \infty} P(|X_n - X| > \varepsilon) = 0$), its equivalence with
     `MeasureTheory.TendstoInMeasure` on a shared probability space, and the implication from
     convergence in probability to convergence in distribution.
2. **Theorem 2.7 (`\label{thm:Slutsky}`, Slutsky's Theorem)**:
   - Additive and multiplicative Slutsky theorems $X_n + Y_n \xrightarrow{d} X + c$ and
     $X_n Y_n \xrightarrow{d} X \cdot c$ when $X_n \xrightarrow{d} X$ and $Y_n \xrightarrow{p} c$,
     together with a 3-term affine Slutsky transfer lemma for `\eqref{eq:Xn_sum2}`.
3. **Theorem 2.8 (`\label{thm:CM}`, Chow–Mansour Theorems 3.1 & 3.4 at $r = 2$)**:
   - Signed insertion bijection `insertSignedEquiv` from $B_n \times \mathrm{Bool} \times
     \mathrm{Fin}(n + 1)$ onto $B_{n + 1}$, proving that the Type-$B$ Eulerian generating
     polynomial $\sum_{\sigma \in B_n} X^{\mathrm{des}(\sigma)}$ equals `coloredEulerianPoly 2 n`.
   - Exact mean $\mu_n = n / 2$ ($n \ge 1$), exact variance $\sigma_n^2 = (n + 1) / 12$ ($n \ge 2$,
     with a verified counterexample at $n = 1$ where $\mathrm{Var}_{B_1}(\mathrm{des}) = 1 / 4 \ne
     1 / 6$), and standardized Gaussian central limit theorem on $B_n$.
4. **Theorem 2.9 (`\label{thm:CM2}`, Chow–Mansour Theorems 4.1 & 4.3 at $r = 2$)**:
   - Elementary signed Carlitz bijection `signedCarlitzEquiv` between `SignedPerm n` and
     $\prod_{k < n} \mathrm{Fin}(2(k + 1))$ transporting `fmajStat` to $\sum_{k < n} u_k$.
   - Exact mean $\mu_n = n^2 / 2$ (repairing the $n^2 / 4$ misprint in `main.tex:251`, with
     verified counterexamples at $n = 1$ and $n = 2$), exact variance
     $\sigma_n^2 = (4n^3 + 6n^2 - n) / 36$, and standardized Gaussian central limit theorem on
     $B_n$.

## Main declarations

- `Papers.«arxiv-2508.02432».tendstoInDistribution_iff_forall_continuousAt_cdf_prob_le`,
  `Papers.«arxiv-2508.02432».TendstoInProb`,
  `Papers.«arxiv-2508.02432».tendstoInProb_const_space_iff_tendstoInMeasure`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_of_tendstoInProb`: Definition 2.6.
- `Papers.«arxiv-2508.02432».slutsky_add`, `Papers.«arxiv-2508.02432».slutsky_mul`,
  `Papers.«arxiv-2508.02432».slutsky_theorem`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_affine_slutsky`: Theorem 2.7 and affine transfer.
- `Papers.«arxiv-2508.02432».sum_X_pow_desStat_signedPerm`,
  `Papers.«arxiv-2508.02432».mean_desStat_signedPerm`,
  `Papers.«arxiv-2508.02432».variance_desStat_signedPerm`,
  `Papers.«arxiv-2508.02432».variance_desStat_signedPerm_one_ne`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_desStat_signedPerm`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_desStat_signedPerm_standardized`: Theorem 2.8.
- `Papers.«arxiv-2508.02432».signedCarlitzEquiv`,
  `Papers.«arxiv-2508.02432».fmajStat_eq_sum_signedCarlitzEquiv`,
  `Papers.«arxiv-2508.02432».mean_fmajStat_signedPerm`,
  `Papers.«arxiv-2508.02432».mean_fmajStat_signedPerm_ne_quarter`,
  `Papers.«arxiv-2508.02432».variance_fmajStat_signedPerm`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_fmajStat_signedPerm`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_fmajStat_signedPerm_standardized`: Theorem 2.9.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 2.2 (`\label{sec:background2}`), lines 225–260: Definition 2.6 (`\label{eq:converge}`),
    Theorem 2.7 (`\label{thm:Slutsky}`), Theorem 2.8 (`\label{thm:CM}`), and Theorem 2.9
    (`\label{thm:CM2}`).
  - Section 5 (`\label{sec:normal}`), lines 1114–1124 (`\label{eq:Xn_sum}`, `\label{eq:Xn_sum2}`).
  - See `README.md#formalization-notes` for formalization notes on Theorems 2.8 and 2.9.
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Definition 2.6: Convergence in Distribution via CDFs and Convergence in Probability -/

section ConvergenceDefinitions

/-- A sequence of real-valued random variables `X n` converges in distribution to `Z`
(`TendstoInDistribution X atTop Z P P'`) iff the cumulative distribution functions
$F_n(x) = P_n(X_n \le x)$ converge pointwise to $F(x) = P'(Z \le x)$ at every continuity point `x`
of the limiting cumulative distribution function `cdf (P'.map Z)`. -/
theorem tendstoInDistribution_iff_forall_continuousAt_cdf_prob_le
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      ∀ x : ℝ, ContinuousAt (cdf (P'.map Z)) x →
        Tendsto (fun n ↦ (P n).real {ω | X n ω ≤ x}) atTop (𝓝 (P'.real {ω' | Z ω' ≤ x})) := by
  rw [MeasureTheory.tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hX hZ]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  have hfn : (fun n ↦ cdf ((P n).map (X n)) x) = fun n ↦ (P n).real {ω | X n ω ≤ x} :=
    funext fun n ↦ (P n).cdf_map (X n) (hX n) x
  rw [hfn, P'.cdf_map Z hZ x]
  rfl

/-- Tail-probability convergence in probability of real-valued random variables:
$\lim_{n \to \infty} P_n(|X_n - Y_n| > \varepsilon) = 0$ for every $\varepsilon > 0$. Taking
`P = fun _ ↦ μ` and `Y = fun _ ↦ Z` recovers shared-space convergence $X_n \xrightarrow{p} Z$,
while taking `Y = fun _ _ ↦ c` recovers convergence $X_n \xrightarrow{p} c$ to a deterministic
constant across varying probability spaces `(Ω n, P n)`. -/
def TendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X Y : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε < |X n ω - Y n ω|}) atTop (𝓝 0)

lemma tendstoInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X Y : (n : ℕ) → Ω n → ℝ) :
    TendstoInProb P X Y =
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε < |X n ω - Y n ω|}) atTop (𝓝 0)) := by
  rfl

@[simp, grind =] lemma tendstoInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X Y : (n : ℕ) → Ω n → ℝ) :
    TendstoInProb P X Y ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε < |X n ω - Y n ω|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Strict-inequality tail convergence `|X_n - Y_n| > ε` is equivalent to closed-tail convergence
`|X_n - Y_n| ≥ ε` on any sequence of finite measure spaces. -/
theorem tendstoInProb_iff_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → ℝ} :
    TendstoInProb P X Y ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - Y n ω|}) atTop (𝓝 0) := by
  constructor
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (h (ε / 2) (half_pos hε))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (h ε hε)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω

/-- On a shared finite/probability space `(Ω, P)`, `TendstoInProb (fun _ ↦ P) X (fun _ ↦ Z)` is
equivalent to Mathlib's `MeasureTheory.TendstoInMeasure P X atTop Z`. -/
theorem tendstoInProb_const_space_iff_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) :
    TendstoInProb (fun _ ↦ P) X (fun _ ↦ Z) ↔ TendstoInMeasure P X atTop Z := by
  rw [tendstoInProb_iff_le, tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]

/-- Symmetry of `TendstoInProb`. -/
theorem TendstoInProb.symm {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {X Y : (n : ℕ) → Ω n → ℝ}
    (h : TendstoInProb P X Y) : TendstoInProb P Y X := fun ε hε ↦ by
  simpa only [abs_sub_comm] using h ε hε

/-- Perturbation in probability preserves convergence in distribution across varying probability
spaces. -/
theorem tendstoInDistribution_of_tendstoInProb_varying
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hYX : TendstoInProb P Y X) :
    TendstoInDistribution Y atTop Z P P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using (tendstoInProb_iff_le.mp hYX) ε hε

/-- On a shared probability space `(Ω, P)`, convergence in probability $X_n \xrightarrow{p} Z$
implies convergence in distribution $X_n \xrightarrow{d} Z$. -/
theorem tendstoInDistribution_of_tendstoInProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P)
    (hprob : TendstoInProb (fun _ ↦ P) X (fun _ ↦ Z)) :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P := by
  have hconst : TendstoInDistribution (fun _ : ℕ ↦ Z) atTop Z (fun _ ↦ P) P :=
    ⟨fun _ ↦ hZ, hZ, tendsto_const_nhds⟩
  exact tendstoInDistribution_of_tendstoInProb_varying hconst hX hprob

/-- Convergence in probability to a constant $c \in \mathbb{R}$ implies convergence in distribution
to the constant random variable $c$. -/
theorem tendstoInDistribution_const_of_tendstoInProb
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : (n : ℕ) → Ω n → ℝ} {c : ℝ}
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hYc : TendstoInProb P Y (fun _ _ ↦ c)) :
    TendstoInDistribution Y atTop (fun _ : Ω' ↦ c) P P' := by
  have hconst : TendstoInDistribution (fun (_ : ℕ) (_ : Ω _) ↦ c) atTop (fun _ : Ω' ↦ c) P P' := by
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds.congr fun n ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    simp [Measure.map_const]
  exact tendstoInDistribution_of_tendstoInProb_varying hconst hY hYc

/-- Any deterministic sequence `a n → c` converges in probability (`TendstoInProb`) as constant
random variables on `(Ω n, P n)`. -/
theorem tendstoInProb_const_of_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
    {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInProb P (fun n _ ↦ a n) (fun _ _ ↦ c) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp ha).eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq] at hn
  have hempty : {ω : Ω n | ε < |a n - c|} = ∅ := by
    ext ω; simp [not_lt_of_ge hn.le]
  simp [hempty]

/-- Uniform bound squeeze for `TendstoInProb`: if `|Y n ω| ≤ b n` eventually for all `ω` and
`b n → 0`, then `Y n → 0` in probability (`TendstoInProb P Y (fun _ _ ↦ 0)`). -/
theorem tendstoInProb_zero_of_eventually_abs_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
    {Y : (n : ℕ) → Ω n → ℝ} {b : ℕ → ℝ}
    (hb_le : ∀ᶠ n in atTop, ∀ ω, |Y n ω| ≤ b n) (hb_zero : Tendsto b atTop (𝓝 0)) :
    TendstoInProb P Y (fun _ _ ↦ 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hb_le, hb_zero.eventually (gt_mem_nhds hε)] with n hle hlt
  have hempty : {ω : Ω n | ε < |Y n ω|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hle ω).trans hlt.le
  simp [sub_zero, hempty]

end ConvergenceDefinitions

/-! ### Theorem 2.7: Slutsky's Theorem and 3-Term Affine Slutsky Transfer -/

section SlutskyTheorem

/-- Additive Slutsky theorem: if $X_n \xrightarrow{d} Z$ and $Y_n \xrightarrow{p} c$, then
$X_n + Y_n \xrightarrow{d} Z + c$. -/
theorem slutsky_add
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hYc : TendstoInProb P Y (fun _ _ ↦ c)) :
    TendstoInDistribution (fun n ω ↦ X n ω + Y n ω) atTop (fun ω' ↦ Z ω' + c) P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge (g := fun p : ℝ × ℝ ↦ p.1 + p.2)
    continuous_add hY fun ε hε ↦ by
      simpa only [Real.dist_eq] using (tendstoInProb_iff_le.mp hYc) ε hε

/-- Multiplicative Slutsky theorem: if $X_n \xrightarrow{d} Z$ and $Y_n \xrightarrow{p} c$, then
$X_n Y_n \xrightarrow{d} Z \cdot c$. -/
theorem slutsky_mul
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hYc : TendstoInProb P Y (fun _ _ ↦ c)) :
    TendstoInDistribution (fun n ω ↦ X n ω * Y n ω) atTop (fun ω' ↦ Z ω' * c) P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    continuous_mul hY fun ε hε ↦ by
      simpa only [Real.dist_eq] using (tendstoInProb_iff_le.mp hYc) ε hε

/-- Combined Slutsky theorem: if $X_n \xrightarrow{d} Z$ and $Y_n \xrightarrow{p} c \in \mathbb{R}$,
then both $X_n + Y_n \xrightarrow{d} Z + c$ and $X_n Y_n \xrightarrow{d} Z \cdot c$. -/
theorem slutsky_theorem
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hYc : TendstoInProb P Y (fun _ _ ↦ c)) :
    TendstoInDistribution (fun n ω ↦ X n ω + Y n ω) atTop (fun ω' ↦ Z ω' + c) P P' ∧
      TendstoInDistribution (fun n ω ↦ X n ω * Y n ω) atTop (fun ω' ↦ Z ω' * c) P P' :=
  ⟨slutsky_add hXZ hY hYc, slutsky_mul hXZ hY hYc⟩

/-- Eventual pointwise congruence for `TendstoInDistribution` along `atTop`. -/
theorem tendstoInDistribution_of_eventually_eq
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (heq : ∀ᶠ n in atTop, ∀ ω, Y n ω = X n ω) :
    TendstoInDistribution Y atTop Z P P' := by
  refine ⟨hY, hXZ.aemeasurable_limit, hXZ.tendsto.congr' ?_⟩
  filter_upwards [heq] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  rw [show Y n = X n from funext hn]

/-- Reindexing `TendstoInDistribution` along any sequence `φ : ℕ → ℕ` tending to `atTop`
(such as `n ↦ n - 1`). -/
theorem tendstoInDistribution_comp_atTop
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {φ : ℕ → ℕ}
    (hXZ : TendstoInDistribution X atTop Z P P') (hφ : Tendsto φ atTop atTop) :
    TendstoInDistribution (fun n ↦ X (φ n)) atTop Z (fun n ↦ P (φ n)) P' :=
  ⟨fun n ↦ hXZ.forall_aemeasurable (φ n), hXZ.aemeasurable_limit, hXZ.tendsto.comp hφ⟩

/-- Three-term affine Slutsky transfer: if $A_n \xrightarrow{p} 0$, $B_n \xrightarrow{d} Z$,
$s_n \to 1$, and $c_n \to 0$, then $A_n + B_n \cdot s_n + c_n \xrightarrow{d} Z$. -/
theorem tendstoInDistribution_affine_slutsky
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A B : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {s c : ℕ → ℝ}
    (hA_meas : ∀ n, AEMeasurable (A n) (P n))
    (hA : TendstoInProb P A (fun _ _ ↦ 0))
    (hB : TendstoInDistribution B atTop Z P P')
    (hs : Tendsto s atTop (𝓝 1))
    (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ A n ω + B n ω * s n + c n) atTop Z P P' := by
  have hBs : TendstoInDistribution (fun n ω ↦ B n ω * s n) atTop Z P P' := by
    simpa only [mul_one] using
      slutsky_mul hB (fun _ ↦ aemeasurable_const) (tendstoInProb_const_of_tendsto P hs)
  have hBsA : TendstoInDistribution (fun n ω ↦ B n ω * s n + A n ω) atTop Z P P' := by
    simpa only [add_zero] using slutsky_add hBs hA_meas hA
  have hABs : TendstoInDistribution (fun n ω ↦ A n ω + B n ω * s n) atTop Z P P' :=
    tendstoInDistribution_of_eventually_eq hBsA
      (fun n ↦ (hA_meas n).add (hBs.forall_aemeasurable n))
      (Eventually.of_forall fun _ _ ↦ add_comm _ _)
  simpa only [add_zero] using
    slutsky_add hABs (fun _ ↦ aemeasurable_const) (tendstoInProb_const_of_tendsto P hc)

/-- Eventual three-term affine Slutsky transfer: if `W n ω = A n ω + B n ω * s n + c n` holds for
all sufficiently large `n` where $A_n \xrightarrow{p} 0$, $B_n \xrightarrow{d} Z$, $s_n \to 1$,
and $c_n \to 0$, then $W_n \xrightarrow{d} Z$. -/
theorem tendstoInDistribution_of_eventually_affine_slutsky
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W A B : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {s c : ℕ → ℝ}
    (hW_meas : ∀ n, AEMeasurable (W n) (P n))
    (hA_meas : ∀ n, AEMeasurable (A n) (P n))
    (hW_eq : ∀ᶠ n in atTop, ∀ ω, W n ω = A n ω + B n ω * s n + c n)
    (hA : TendstoInProb P A (fun _ _ ↦ 0))
    (hB : TendstoInDistribution B atTop Z P P')
    (hs : Tendsto s atTop (𝓝 1))
    (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInDistribution W atTop Z P P' :=
  tendstoInDistribution_of_eventually_eq
    (tendstoInDistribution_affine_slutsky hA_meas hA hB hs hc) hW_meas hW_eq

end SlutskyTheorem

/-! ### Signed Insertion on `SignedPerm n` and Exact Statistic Increments -/

section SignedInsertion

private def insertPermFun {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) :=
  @Fin.insertNth n (fun _ ↦ Fin (n + 1)) p (Fin.last n) (fun j ↦ (ω j).castSucc)

private lemma insertPermFun_same {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    insertPermFun ω p p = Fin.last n :=
  @Fin.insertNth_apply_same n (fun _ ↦ Fin (n + 1)) p (Fin.last n) _

private lemma insertPermFun_succAbove {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : Fin (n + 1))
    (j : Fin n) :
    insertPermFun ω p (p.succAbove j) = (ω j).castSucc :=
  @Fin.insertNth_apply_succAbove n (fun _ ↦ Fin (n + 1)) p (Fin.last n) _ j

private lemma insertPermFun_injective {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    Function.Injective (insertPermFun ω p) := by
  intro x y hxy
  by_cases hxp : x = p
  · subst x
    by_cases hyp : y = p
    · exact hyp.symm
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyp
      rw [insertPermFun_same, insertPermFun_succAbove] at hxy
      exact absurd hxy.symm (Fin.castSucc_ne_last (ω j))
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
    by_cases hyp : y = p
    · subst y
      rw [insertPermFun_succAbove, insertPermFun_same] at hxy
      exact absurd hxy (Fin.castSucc_ne_last (ω i))
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyp
      rw [insertPermFun_succAbove, insertPermFun_succAbove, Fin.castSucc_inj] at hxy
      rw [ω.injective hxy]

/-- Insert $\pm(n + 1)$ (with sign bit `neg : Bool`, where `false` means $+(n + 1)$ and `true` means
$-(n + 1)$) into $\sigma \in B_n$ at 0-based coordinate `p : Fin (n + 1)` (1-based slot
`p.val + 1`). -/
noncomputable def insertSigned {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    SignedPerm (n + 1) :=
  ⟨Equiv.ofBijective (insertPermFun σ.perm p)
      (Finite.injective_iff_bijective.mp (insertPermFun_injective σ.perm p)),
    @Fin.insertNth n (fun _ ↦ Bool) p neg σ.sign⟩

@[simp] lemma insertSigned_perm_same {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    (insertSigned σ neg p).perm p = Fin.last n :=
  insertPermFun_same σ.perm p

@[simp] lemma insertSigned_perm_succAbove {n : ℕ} (σ : SignedPerm n) (neg : Bool)
    (p : Fin (n + 1)) (j : Fin n) :
    (insertSigned σ neg p).perm (p.succAbove j) = (σ.perm j).castSucc :=
  insertPermFun_succAbove σ.perm p j

@[simp] lemma insertSigned_sign_same {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    (insertSigned σ neg p).sign p = neg :=
  @Fin.insertNth_apply_same n (fun _ ↦ Bool) p neg σ.sign

@[simp] lemma insertSigned_sign_succAbove {n : ℕ} (σ : SignedPerm n) (neg : Bool)
    (p : Fin (n + 1)) (j : Fin n) :
    (insertSigned σ neg p).sign (p.succAbove j) = σ.sign j :=
  @Fin.insertNth_apply_succAbove n (fun _ ↦ Bool) p neg σ.sign j

@[simp] lemma signedVal_insertSigned_same {n : ℕ} (σ : SignedPerm n) (neg : Bool)
    (p : Fin (n + 1)) :
    (insertSigned σ neg p).signedVal p = if neg then -((n : ℤ) + 1) else ((n : ℤ) + 1) := by
  rw [SignedPerm.signedVal_def, insertSigned_perm_same, insertSigned_sign_same, Fin.val_last]
  cases neg <;> simp

@[simp] lemma signedVal_insertSigned_succAbove {n : ℕ} (σ : SignedPerm n) (neg : Bool)
    (p : Fin (n + 1)) (j : Fin n) :
    (insertSigned σ neg p).signedVal (p.succAbove j) = σ.signedVal j := by
  rw [SignedPerm.signedVal_def, SignedPerm.signedVal_def, insertSigned_perm_succAbove,
    insertSigned_sign_succAbove, Fin.val_castSucc]

/-- Bijection `B_n × Bool × Fin (n + 1) ≃ B_{n + 1}` given by `insertSigned`. -/
noncomputable def insertSignedEquiv (n : ℕ) :
    SignedPerm n × Bool × Fin (n + 1) ≃ SignedPerm (n + 1) := by
  refine Equiv.ofBijective (fun q ↦ insertSigned q.1 q.2.1 q.2.2)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨?_, ?_⟩)
  · rintro ⟨σ₁, neg₁, p₁⟩ ⟨σ₂, neg₂, p₂⟩ heq
    have hp : p₁ = p₂ := by
      have hperm := congrArg (fun τ : SignedPerm (n + 1) ↦ τ.perm p₁) heq
      rw [insertSigned_perm_same] at hperm
      exact (insertSigned σ₂ neg₂ p₂).perm.injective
        (hperm.symm.trans (insertSigned_perm_same σ₂ neg₂ p₂).symm)
    subst hp
    have hneg : neg₁ = neg₂ := by
      have hsign := congrArg (fun τ : SignedPerm (n + 1) ↦ τ.sign p₁) heq
      simpa using hsign
    subst hneg
    have hσ : σ₁ = σ₂ := by
      refine SignedPerm.eq_of_forall_signedVal fun j ↦ ?_
      have hval := congrArg (fun τ : SignedPerm (n + 1) ↦ τ.signedVal (p₁.succAbove j)) heq
      simpa using hval
    subst hσ
    rfl
  · simp only [Fintype.card_prod, SignedPerm.card_eq, Fintype.card_bool, Fintype.card_fin,
      Nat.factorial_succ, pow_succ]
    ring

@[simp] lemma insertSignedEquiv_apply {n : ℕ} (q : SignedPerm n × Bool × Fin (n + 1)) :
    insertSignedEquiv n q = insertSigned q.1 q.2.1 q.2.2 := by rfl

private lemma evalSigned_insertSigned_le {n : ℕ} (σ : SignedPerm n) (neg : Bool)
    (p : Fin (n + 1)) {i : ℕ} (hi : i ≤ p.val) :
    evalSigned (insertSigned σ neg p) i = evalSigned σ i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hin : i ≤ n := hi.trans (Nat.le_of_lt_succ p.isLt)
    rw [evalSigned_of_mem hi1 (by omega), evalSigned_of_mem hi1 hin]
    let j : Fin n := ⟨i - 1, by omega⟩
    have hj_lt : j.castSucc < p := Fin.lt_def.mpr (by dsimp [j]; omega)
    have hsucc : p.succAbove j = ⟨i - 1, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt p j hj_lt]; rfl
    rw [← hsucc, signedVal_insertSigned_succAbove]

private lemma evalSigned_insertSigned_eq {n : ℕ} (σ : SignedPerm n) (neg : Bool)
    (p : Fin (n + 1)) :
    evalSigned (insertSigned σ neg p) (p.val + 1) =
      if neg then -((n : ℤ) + 1) else ((n : ℤ) + 1) := by
  rw [evalSigned_succ (insertSigned σ neg p) p, signedVal_insertSigned_same]

private lemma evalSigned_insertSigned_gt {n : ℕ} (σ : SignedPerm n) (neg : Bool)
    (p : Fin (n + 1)) {k : ℕ} (hpk : p.val + 1 ≤ k) (hkn : k ≤ n) :
    evalSigned (insertSigned σ neg p) (k + 1) = evalSigned σ k := by
  rw [evalSigned_of_mem (by omega) (by omega), evalSigned_of_mem (by omega) hkn]
  let j : Fin n := ⟨k - 1, by omega⟩
  have hp_le : p ≤ j.castSucc := Fin.le_def.mpr (by dsimp [j]; omega)
  have hsucc : (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = p.succAbove j := by
    rw [Fin.succAbove_of_le_castSucc p j hp_le]
    exact Fin.ext (by dsimp [j]; omega)
  rw [hsucc, signedVal_insertSigned_succAbove]

private lemma evalSigned_bounds {n : ℕ} (σ : SignedPerm n) (i : ℕ) :
    -((n : ℤ) + 1) < evalSigned σ i ∧ evalSigned σ i < (n : ℤ) + 1 := by
  by_cases h : 1 ≤ i ∧ i ≤ n
  · rw [evalSigned_of_mem h.1 h.2]
    have habs : (σ.signedVal ⟨i - 1, by omega⟩).natAbs ≤ n := by
      rw [SignedPerm.natAbs_signedVal]; omega
    omega
  · rw [evalSigned_def, dite_eq_right h]; omega

/-- Negative-count increment under `insertSigned`: inserting $\pm(n + 1)$ adds $1$ to `negStat` when
`neg = true` and $0$ when `neg = false`. -/
theorem negStat_insertSigned {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    negStat (insertSigned σ neg p) = negStat σ + if neg then 1 else 0 := by
  rw [negStat_eq_negCount, negStat_eq_negCount, SignedPerm.negCount_def, SignedPerm.negCount_def]
  have hsum : ∀ {m : ℕ} (τ : SignedPerm m),
      (Finset.univ.filter τ.IsNegative).card = ∑ k : Fin m, if τ.sign k then 1 else 0 := by
    intro m τ
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [SignedPerm.isNegative_iff]
  rw [hsum, hsum, Fin.sum_univ_succAbove _ p, insertSigned_sign_same]
  simp only [insertSigned_sign_succAbove]
  omega

private def shiftAddOneEmb : ℕ ↪ ℕ :=
  ⟨fun i ↦ i + 1, fun _ _ h ↦ Nat.add_right_cancel h⟩

@[simp] private lemma shiftAddOneEmb_apply (i : ℕ) : shiftAddOneEmb i = i + 1 := rfl

private lemma descentSet_insertSigned_true {n : ℕ} (σ : SignedPerm n) (p : Fin (n + 1)) :
    descentSet (insertSigned σ true p) =
      insert p.val (((descentSet σ).filter (· < p.val)) ∪
        (((descentSet σ).filter (p.val < ·)).map shiftAddOneEmb)) := by
  ext k
  simp only [mem_descentSet_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
    Finset.mem_map, shiftAddOneEmb_apply]
  rcases lt_trichotomy k p.val with hlt | rfl | hgt
  · have hkn : k < n := lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)
    have hk1 : k < n + 1 := by omega
    rw [evalSigned_insertSigned_le σ true p hlt.le,
      evalSigned_insertSigned_le σ true p (by omega : k + 1 ≤ p.val)]
    constructor
    · rintro ⟨_, hd⟩; exact Or.inr (Or.inl ⟨⟨hkn, hd⟩, hlt⟩)
    · rintro (rfl | ⟨⟨_, hd⟩, _⟩ | ⟨i, ⟨_, hp_lt⟩, rfl⟩)
      · omega
      · exact ⟨hk1, hd⟩
      · omega
  · simp only [true_or, iff_true, p.isLt, true_and]
    rw [evalSigned_insertSigned_eq, evalSigned_insertSigned_le σ true p le_rfl]
    simpa using (evalSigned_bounds σ p.val).1
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt2
    · have hk : k = p.val + 1 := heq.symm
      subst hk
      have hrhs : ¬ (p.val + 1 = p.val ∨
          ((p.val + 1 < n ∧ evalSigned σ (p.val + 2) < evalSigned σ (p.val + 1)) ∧
            p.val + 1 < p.val) ∨
          ∃ a, ((a < n ∧ evalSigned σ (a + 1) < evalSigned σ a) ∧ p.val < a) ∧ a + 1 = p.val + 1) :=
        by rintro (h | ⟨_, h⟩ | ⟨a, ⟨_, hpa⟩, ha⟩) <;> omega
      rw [iff_false_right hrhs]
      rintro ⟨hk1, hd⟩
      have hp1 : p.val + 1 ≤ n := by omega
      rw [evalSigned_insertSigned_eq,
        evalSigned_insertSigned_gt σ true p le_rfl hp1] at hd
      have hb := (evalSigned_bounds σ (p.val + 1)).1
      simp at hd; omega
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have hpi : p.val < i := by omega
      constructor
      · rintro ⟨hi1, hd⟩
        have hin : i < n := by omega
        rw [evalSigned_insertSigned_gt σ true p (by omega) hin.le,
          evalSigned_insertSigned_gt σ true p (by omega) hin] at hd
        exact Or.inr (Or.inr ⟨i, ⟨⟨hin, hd⟩, hpi⟩, rfl⟩)
      · rintro (h1 | ⟨_, h2⟩ | ⟨a, ⟨⟨han, hd⟩, _⟩, ha⟩)
        · omega
        · omega
        · have hai : a = i := by omega
          subst hai
          refine ⟨by omega, ?_⟩
          rw [evalSigned_insertSigned_gt σ true p (by omega) han.le,
            evalSigned_insertSigned_gt σ true p (by omega) han]
          exact hd

private lemma descentSet_insertSigned_false_last {n : ℕ} (σ : SignedPerm n) :
    descentSet (insertSigned σ false (Fin.last n)) = descentSet σ := by
  ext k
  rw [mem_descentSet_iff, mem_descentSet_iff]
  rcases lt_trichotomy k n with hlt | hkn | hgt
  · simp only [hlt, Nat.lt_succ_of_lt hlt, true_and]
    rw [evalSigned_insertSigned_le σ false (Fin.last n) (by simp; omega),
      evalSigned_insertSigned_le σ false (Fin.last n) (by simp; omega)]
  · subst k
    simp only [lt_irrefl, false_and, iff_false, not_and]
    intro _
    have heq1 := evalSigned_insertSigned_eq σ false (Fin.last n)
    simp only [Fin.val_last, Bool.false_eq_true, ↓reduceIte] at heq1
    rw [heq1, evalSigned_insertSigned_le σ false (Fin.last n) (by simp)]
    have hb := (evalSigned_bounds σ n).2
    omega
  · have h1 : ¬ k < n + 1 := by omega
    have h2 : ¬ k < n := by omega
    simp [h1, h2]

private lemma descentSet_insertSigned_false_of_lt {n : ℕ} (σ : SignedPerm n) {p : Fin (n + 1)}
    (hp : p.val < n) :
    descentSet (insertSigned σ false p) =
      insert (p.val + 1) (((descentSet σ).filter (· < p.val)) ∪
        (((descentSet σ).filter (p.val < ·)).map shiftAddOneEmb)) := by
  ext k
  simp only [mem_descentSet_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
    Finset.mem_map, shiftAddOneEmb_apply]
  rcases lt_trichotomy k p.val with hlt | rfl | hgt
  · have hkn : k < n := lt_trans hlt hp
    rw [evalSigned_insertSigned_le σ false p hlt.le,
      evalSigned_insertSigned_le σ false p (by omega : k + 1 ≤ p.val)]
    constructor
    · rintro ⟨_, hd⟩; exact Or.inr (Or.inl ⟨⟨hkn, hd⟩, hlt⟩)
    · rintro (h1 | ⟨⟨_, hd⟩, _⟩ | ⟨a, ⟨_, hpa⟩, rfl⟩)
      · omega
      · exact ⟨by omega, hd⟩
      · omega
  · have hrhs : ¬ (p.val = p.val + 1 ∨
        ((p.val < n ∧ evalSigned σ (p.val + 1) < evalSigned σ p.val) ∧ p.val < p.val) ∨
        ∃ a, ((a < n ∧ evalSigned σ (a + 1) < evalSigned σ a) ∧ p.val < a) ∧ a + 1 = p.val) := by
      rintro (h | ⟨_, h⟩ | ⟨a, ⟨_, hpa⟩, ha⟩) <;> omega
    rw [iff_false_right hrhs]
    rintro ⟨_, hd⟩
    rw [evalSigned_insertSigned_eq, evalSigned_insertSigned_le σ false p le_rfl] at hd
    have hb := (evalSigned_bounds σ p.val).2
    simp at hd; omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt2
    · have hk : k = p.val + 1 := heq.symm
      subst hk
      simp only [true_or, iff_true]
      refine ⟨by omega, ?_⟩
      rw [evalSigned_insertSigned_eq, evalSigned_insertSigned_gt σ false p le_rfl hp]
      simpa using (evalSigned_bounds σ (p.val + 1)).2
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have hpi : p.val < i := by omega
      constructor
      · rintro ⟨hi1, hd⟩
        have hin : i < n := by omega
        rw [evalSigned_insertSigned_gt σ false p (by omega) hin.le,
          evalSigned_insertSigned_gt σ false p (by omega) hin] at hd
        exact Or.inr (Or.inr ⟨i, ⟨⟨hin, hd⟩, hpi⟩, rfl⟩)
      · rintro (h1 | ⟨_, h2⟩ | ⟨a, ⟨⟨han, hd⟩, _⟩, ha⟩)
        · omega
        · omega
        · have hai : a = i := by omega
          subst hai
          refine ⟨by omega, ?_⟩
          rw [evalSigned_insertSigned_gt σ false p (by omega) han.le,
            evalSigned_insertSigned_gt σ false p (by omega) han]
          exact hd

private lemma descentSet_partition_at {n : ℕ} (σ : SignedPerm n) (m : ℕ) :
    desStat σ = (if m ∈ descentSet σ then 1 else 0) +
        ((descentSet σ).filter (· < m)).card + ((descentSet σ).filter (m < ·)).card ∧
      majStat σ = (if m ∈ descentSet σ then m else 0) +
        (∑ i ∈ (descentSet σ).filter (· < m), i) +
        (∑ i ∈ (descentSet σ).filter (m < ·), i) := by
  let D_lt := (descentSet σ).filter (· < m)
  let D_gt := (descentSet σ).filter (m < ·)
  have hdisj : Disjoint D_lt D_gt := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  by_cases hm : m ∈ descentSet σ
  · have hnot : m ∉ D_lt ∪ D_gt := by
      simp only [Finset.mem_union, Finset.mem_filter, D_lt, D_gt]; omega
    have hpart : descentSet σ = insert m (D_lt ∪ D_gt) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, D_lt, D_gt]
      constructor
      · intro hi
        rcases lt_trichotomy i m with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hi, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hi, hgt⟩)
      · rintro (rfl | ⟨hi, _⟩ | ⟨hi, _⟩)
        · exact hm
        · exact hi
        · exact hi
    rw [ite_eq_left hm, ite_eq_left hm]
    refine ⟨?_, ?_⟩
    · conv_lhs =>
        rw [desStat_def, hpart, Finset.card_insert_of_notMem hnot,
          Finset.card_union_of_disjoint hdisj]
      dsimp only [D_lt, D_gt]; omega
    · conv_lhs =>
        rw [majStat_def, hpart, Finset.sum_insert hnot, Finset.sum_union hdisj]
      dsimp only [D_lt, D_gt]; omega
  · have hpart : descentSet σ = D_lt ∪ D_gt := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, D_lt, D_gt]
      constructor
      · intro hi
        have hne : i ≠ m := fun h ↦ hm (h ▸ hi)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr ⟨hi, hgt⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    rw [ite_eq_right hm, ite_eq_right hm]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [desStat_def, hpart, Finset.card_union_of_disjoint hdisj]
      dsimp only [D_lt, D_gt]; omega
    · conv_lhs => rw [majStat_def, hpart, Finset.sum_union hdisj]
      dsimp only [D_lt, D_gt]; omega

private lemma card_and_sum_lo_hi {n : ℕ} (σ : SignedPerm n) (p : Fin (n + 1)) {c : ℕ}
    (hc : c = p.val ∨ c = p.val + 1) :
    let U := insert c (((descentSet σ).filter (· < p.val)) ∪
      (((descentSet σ).filter (p.val < ·)).map shiftAddOneEmb))
    U.card = 1 + ((descentSet σ).filter (· < p.val)).card +
        ((descentSet σ).filter (p.val < ·)).card ∧
      (∑ k ∈ U, k) = c + (∑ i ∈ (descentSet σ).filter (· < p.val), i) +
        (∑ i ∈ (descentSet σ).filter (p.val < ·), i) +
        ((descentSet σ).filter (p.val < ·)).card := by
  let D_lt := (descentSet σ).filter (· < p.val)
  let D_gt := (descentSet σ).filter (p.val < ·)
  let D_sh := D_gt.map shiftAddOneEmb
  have hdisj : Disjoint D_lt D_sh := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    have h1 := (Finset.mem_filter.mp hk1).2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk2
    have h2 := (Finset.mem_filter.mp ha).2
    change a + 1 < p.val at h1
    omega
  have hc_not : c ∉ D_lt ∪ D_sh := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_map, D_lt, D_sh, D_gt,
      shiftAddOneEmb_apply]
    rintro (⟨_, hlt⟩ | ⟨a, ⟨_, hpa⟩, ha⟩) <;> rcases hc with rfl | rfl <;> omega
  intro U
  dsimp only [U]
  rw [Finset.card_insert_of_notMem hc_not, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.sum_insert hc_not, Finset.sum_union hdisj, Finset.sum_map]
  have hsum_sh : (∑ i ∈ D_gt, shiftAddOneEmb i) = (∑ i ∈ D_gt, i) + D_gt.card := by
    change (∑ i ∈ D_gt, (i + 1)) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_sh]
  dsimp only [D_lt, D_gt]
  exact ⟨by omega, by omega⟩

/-- Exact descent-count formula for `insertSigned`. -/
theorem desStat_insertSigned {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    desStat (insertSigned σ neg p) =
      if neg then
        (if p.val ∈ descentSet σ then desStat σ else desStat σ + 1)
      else
        (if p.val = n ∨ p.val ∈ descentSet σ then desStat σ else desStat σ + 1) := by
  obtain ⟨hdes_part, _⟩ := descentSet_partition_at σ p.val
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ p.isLt) with hpn | hplt
    · have hp_last : p = Fin.last n := Fin.ext hpn
      rw [hp_last, desStat_def, descentSet_insertSigned_false_last, ← desStat_def]
      simp
    · rw [desStat_def, descentSet_insertSigned_false_of_lt σ hplt,
        (card_and_sum_lo_hi σ p (Or.inr rfl)).1]
      by_cases hp_mem : p.val ∈ descentSet σ <;> simp [hplt.ne, hp_mem] at hdes_part ⊢ <;> omega
  · simp only [↓reduceIte]
    rw [desStat_def, descentSet_insertSigned_true σ p, (card_and_sum_lo_hi σ p (Or.inl rfl)).1]
    by_cases hp_mem : p.val ∈ descentSet σ <;> simp [hp_mem] at hdes_part ⊢ <;> omega

/-- Nonnegative major-index increment $\Delta\mathrm{maj}(\sigma, \mathrm{neg}, p)$ produced by
`insertSigned σ neg p`. -/
def deltaMaj {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) : ℕ :=
  if neg then
    if p.val ∈ descentSet σ then
      ((descentSet σ).filter (p.val < ·)).card
    else
      p.val + ((descentSet σ).filter (p.val < ·)).card
  else
    if p.val = n then 0
    else 1 + (if p.val ∈ descentSet σ then
        ((descentSet σ).filter (p.val < ·)).card
      else
        p.val + ((descentSet σ).filter (p.val < ·)).card)

/-- Exact major-index increment identity `majStat (insertSigned σ neg p) = majStat σ + deltaMaj`. -/
theorem majStat_insertSigned {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    majStat (insertSigned σ neg p) = majStat σ + deltaMaj σ neg p := by
  obtain ⟨_, hmaj_part⟩ := descentSet_partition_at σ p.val
  cases neg
  · dsimp only [deltaMaj, Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ p.isLt) with hpn | hplt
    · have hp_last : p = Fin.last n := Fin.ext hpn
      rw [hp_last, majStat_def, descentSet_insertSigned_false_last, ← majStat_def]
      simp
    · rw [ite_eq_right hplt.ne, majStat_def, descentSet_insertSigned_false_of_lt σ hplt,
        (card_and_sum_lo_hi σ p (Or.inr rfl)).2]
      by_cases hp_mem : p.val ∈ descentSet σ <;> simp [hp_mem] at hmaj_part ⊢ <;> omega
  · dsimp only [deltaMaj, ↓reduceIte]
    rw [majStat_def, descentSet_insertSigned_true σ p, (card_and_sum_lo_hi σ p (Or.inl rfl)).2]
    by_cases hp_mem : p.val ∈ descentSet σ <;> simp [hp_mem] at hmaj_part ⊢ <;> omega

/-- Exact flag-major-index increment identity:
`fmajStat (insertSigned σ neg p) = fmajStat σ + (2 * deltaMaj σ neg p + if neg then 1 else 0)`. -/
theorem fmajStat_insertSigned {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    fmajStat (insertSigned σ neg p) =
      fmajStat σ + (2 * deltaMaj σ neg p + if neg then 1 else 0) := by
  rw [fmajStat_def, fmajStat_def, majStat_insertSigned, negStat_insertSigned]
  ring

end SignedInsertion

/-! ### Theorem 2.8 (`\label{thm:CM}`): Descent Statistic on $B_n$ -/

section TheoremCM

private lemma signedPerm_zero_eq_one (σ : SignedPerm 0) : σ = 1 :=
  SignedPerm.eq_one_of_forall_signedVal fun k ↦ k.elim0

/-- Every signed permutation in $B_n$ has at most $n$ descents (`desStat σ ≤ n`). -/
theorem desStat_le {n : ℕ} (σ : SignedPerm n) : desStat σ ≤ n := by
  have hsub : descentSet σ ⊆ Finset.range n :=
    fun i hi ↦ Finset.mem_range.mpr ((mem_descentSet_iff σ i).mp hi).1
  simpa [desStat_def] using Finset.card_le_card hsub

private lemma sum_insertSigned_X_pow_desStat {n : ℕ} (σ : SignedPerm n) :
    (∑ q : Bool × Fin (n + 1), (X : ℝ[X]) ^ desStat (insertSigned σ q.1 q.2)) =
      C ((1 + 2 * desStat σ : ℕ) : ℝ) * X ^ desStat σ +
        C ((2 * n + 1 - 2 * desStat σ : ℕ) : ℝ) * X ^ (desStat σ + 1) := by
  let k := desStat σ
  have hk_le : k ≤ n := desStat_le σ
  have hsub_n : descentSet σ ⊆ Finset.range n :=
    fun i hi ↦ Finset.mem_range.mpr ((mem_descentSet_iff σ i).mp hi).1
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Fintype.sum_bool]
  have htrue : (∑ p : Fin (n + 1), (X : ℝ[X]) ^ desStat (insertSigned σ true p)) =
      C (k : ℝ) * X ^ k + C ((n + 1 - k : ℕ) : ℝ) * X ^ (k + 1) := by
    simp only [desStat_insertSigned, ↓reduceIte, apply_ite ((X : ℝ[X]) ^ ·)]
    change (∑ p : Fin (n + 1), if p.val ∈ descentSet σ then (X : ℝ[X]) ^ k else X ^ (k + 1)) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ if m ∈ descentSet σ then (X : ℝ[X]) ^ k else X ^ (k + 1)),
      Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hfilt_in : ((Finset.range (n + 1)).filter (· ∈ descentSet σ)).card = k := by
      have heq : (Finset.range (n + 1)).filter (· ∈ descentSet σ) = descentSet σ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun hi ↦ ⟨Nat.lt_succ_of_lt (Finset.mem_range.mp (hsub_n hi)), hi⟩⟩
      rw [heq]; exact (desStat_def σ).symm
    have hfilt_out : ((Finset.range (n + 1)).filter (· ∉ descentSet σ)).card = n + 1 - k := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
        (p := fun m ↦ m ∈ descentSet σ)
      rw [hfilt_in, Finset.card_range] at htot
      omega
    rw [hfilt_in, hfilt_out, nsmul_eq_mul, nsmul_eq_mul, ← C_eq_natCast, ← C_eq_natCast]
  have hfalse : (∑ p : Fin (n + 1), (X : ℝ[X]) ^ desStat (insertSigned σ false p)) =
      C ((1 + k : ℕ) : ℝ) * X ^ k + C ((n - k : ℕ) : ℝ) * X ^ (k + 1) := by
    simp only [desStat_insertSigned, Bool.false_eq_true, ↓reduceIte, apply_ite ((X : ℝ[X]) ^ ·)]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, true_or, ↓reduceIte]
    have hsum_cast : (∑ j : Fin n, if j.val = n ∨ j.val ∈ descentSet σ then
          (X : ℝ[X]) ^ desStat σ else X ^ (desStat σ + 1)) =
        ∑ j : Fin n, if j.val ∈ descentSet σ then (X : ℝ[X]) ^ k else X ^ (k + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : j.val ≠ n := j.isLt.ne
      simp [hne, k]
    rw [hsum_cast, Fin.sum_univ_eq_sum_range
      (fun m ↦ if m ∈ descentSet σ then (X : ℝ[X]) ^ k else X ^ (k + 1)),
      Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hfilt_in : ((Finset.range n).filter (· ∈ descentSet σ)).card = k := by
      have heq : (Finset.range n).filter (· ∈ descentSet σ) = descentSet σ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun hi ↦ ⟨Finset.mem_range.mp (hsub_n hi), hi⟩⟩
      rw [heq]; exact (desStat_def σ).symm
    have hfilt_out : ((Finset.range n).filter (· ∉ descentSet σ)).card = n - k := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.range n)
        (p := fun m ↦ m ∈ descentSet σ)
      rw [hfilt_in, Finset.card_range] at htot
      omega
    rw [hfilt_in, hfilt_out, nsmul_eq_mul, nsmul_eq_mul, ← C_eq_natCast, ← C_eq_natCast]
    dsimp only [k]; push_cast; simp only [map_add, map_one]; ring
  rw [htrue, hfalse, Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_sub hk_le]
  dsimp only [k]
  rw [Nat.cast_sub (by omega : 2 * desStat σ ≤ 2 * n + 1)]
  push_cast
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, pow_succ]
  ring

/-- The Type-$B$ Eulerian generating polynomial $\sum_{\sigma \in B_n} X^{\mathrm{des}(\sigma)}$
equals `coloredEulerianPoly 2 n` for all $n$. -/
theorem sum_X_pow_desStat_signedPerm (n : ℕ) :
    (∑ σ : SignedPerm n, (X : ℝ[X]) ^ desStat σ) = coloredEulerianPoly 2 n := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (SignedPerm 0)) = {1} := by
      ext σ; simp [signedPerm_zero_eq_one σ]
    rw [coloredEulerianPoly_zero, huniv, Finset.sum_singleton, desStat_one, pow_zero]
  | succ n ih =>
    rw [← Equiv.sum_comp (insertSignedEquiv n)]
    simp only [insertSignedEquiv_apply]
    have hpair : (∑ q : SignedPerm n × Bool × Fin (n + 1),
        (X : ℝ[X]) ^ desStat (insertSigned q.1 q.2.1 q.2.2)) =
        ∑ σ : SignedPerm n, ∑ r : Bool × Fin (n + 1),
          (X : ℝ[X]) ^ desStat (insertSigned σ r.1 r.2) :=
      Fintype.sum_prod_type _
    rw [hpair]
    simp_rw [sum_insertSigned_X_pow_desStat]
    have hr2 : 1 ≤ 2 := by omega
    rw [coloredEulerianPoly_succ, ← ih, Finset.mul_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hstep := coloredEulerianPoly_step_monomial hr2 (desStat_le σ)
    have hsub : 2 * n + 2 - 1 - 2 * desStat σ = 2 * n + 1 - 2 * desStat σ := by omega
    rw [hstep, hsub]

/-- For all $n \ge 1$, the descent statistic on $B_n$ has expectation $n / 2$ under the uniform
probability measure. -/
theorem mean_desStat_signedPerm {n : ℕ} (hn : 1 ≤ n) :
    ∫ σ : SignedPerm n, (desStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) = (n : ℝ) / 2 := by
  rw [uniformTypeMeasure_def,
    integral_uniformFinsetMeasure_eq_polyMean Finset.univ (sum_X_pow_desStat_signedPerm n),
    polyMean_coloredEulerianPoly (by omega : 1 ≤ 2) hn, Nat.cast_sub hn]
  norm_num; ring

/-- For all $n \ge 2$, the descent statistic on $B_n$ has variance $(n + 1) / 12$ under the uniform
probability measure. -/
theorem variance_desStat_signedPerm {n : ℕ} (hn : 2 ≤ n) :
    variance (fun σ : SignedPerm n ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) =
      ((n : ℝ) + 1) / 12 := by
  rw [uniformTypeMeasure_def,
    variance_uniformFinsetMeasure_eq_polyVariance Finset.univ_nonempty
      (sum_X_pow_desStat_signedPerm n),
    polyVariance_coloredEulerianPoly (by omega : 1 ≤ 2) hn]

/-- On $B_1$, the descent statistic has exact variance $1 / 4$, which differs from the $n \ge 2$
formula $(n + 1) / 12$ evaluated at $n = 1$ ($1 / 6$). -/
theorem variance_desStat_signedPerm_one_ne :
    variance (fun σ : SignedPerm 1 ↦ (desStat σ : ℝ)) (uniformTypeMeasure (SignedPerm 1)) =
        1 / 4 ∧
      (1 / 4 : ℝ) ≠ ((1 : ℝ) + 1) / 12 := by
  refine ⟨?_, by norm_num⟩
  rw [uniformTypeMeasure_def,
    variance_uniformFinsetMeasure_eq_polyVariance Finset.univ_nonempty
      (sum_X_pow_desStat_signedPerm 1),
    polyVariance_coloredEulerianPoly_one (by omega : 1 ≤ 2)]
  norm_num

/-- On $B_n$ equipped with the uniform probability measure,
$(\mathrm{des}(\sigma) - n / 2) / \sqrt{(n + 1) / 12}$ converges in distribution to
$\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_desStat_signedPerm :
    TendstoInDistribution
      (fun (n : ℕ) (σ : SignedPerm n) ↦
        ((desStat σ : ℝ) - (n : ℝ) / 2) / √(((n : ℝ) + 1) / 12))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (SignedPerm n)) (gaussianReal 0 1) := by
  have hclt := tendstoInDistribution_of_sum_pow_eq_coloredEulerianPoly (r := 2) (by omega)
    (Ω := SignedPerm) (S := fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
    (g := fun _ ↦ desStat) (Eventually.of_forall sum_X_pow_desStat_signedPerm)
    (μ := fun n ↦ (n : ℝ) / 2)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ by rw [Nat.cast_sub hn]; norm_num; ring)
    (σ := fun n ↦ √(((n : ℝ) + 1) / 12))
    (Eventually.of_forall fun _ ↦ rfl)
  simpa only [← uniformTypeMeasure_def] using hclt

/-- Standardized central limit theorem for `desStat` on $B_n$ normalized by its exact mean and
standard deviation under `uniformTypeMeasure (SignedPerm n)`. -/
theorem tendstoInDistribution_desStat_signedPerm_standardized :
    TendstoInDistribution
      (fun (n : ℕ) (σ : SignedPerm n) ↦
        ((desStat σ : ℝ) -
          ∫ τ : SignedPerm n, (desStat τ : ℝ) ∂(uniformTypeMeasure (SignedPerm n))) /
          √(variance (fun τ : SignedPerm n ↦ (desStat τ : ℝ))
            (uniformTypeMeasure (SignedPerm n))))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (SignedPerm n)) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_eventually_eq tendstoInDistribution_desStat_signedPerm
    (fun _ ↦ Measurable.of_discrete.aemeasurable) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn σ
  rw [mean_desStat_signedPerm (by omega : 1 ≤ n), variance_desStat_signedPerm hn]

end TheoremCM

/-! ### Theorem 2.9 (`\label{thm:CM2}`): Signed Carlitz Bijection and Flag Major Index on $B_n$ -/

section TheoremCM2

private lemma deltaMaj_true_notMem_eq {n : ℕ} (σ : SignedPerm n) {p : Fin (n + 1)}
    (hp : p.val ∉ descentSet σ) :
    p.val + ((descentSet σ).filter (p.val < ·)).card =
      desStat σ + ((Finset.range p.val).filter (· ∉ descentSet σ)).card := by
  obtain ⟨hdes_part, _⟩ := descentSet_partition_at σ p.val
  rw [ite_eq_right hp, zero_add] at hdes_part
  have hlt_eq : ((Finset.range p.val).filter (· ∈ descentSet σ)) =
      (descentSet σ).filter (· < p.val) := by
    ext i; simp [and_comm]
  have hrange := Finset.card_filter_add_card_filter_not (s := Finset.range p.val)
    (p := fun j ↦ j ∈ descentSet σ)
  rw [hlt_eq, Finset.card_range] at hrange
  omega

private lemma deltaMaj_true_lt_of_lt {n : ℕ} (σ : SignedPerm n) {p : Fin (n + 1)}
    (hpn : p.val < n) : deltaMaj σ true p < n := by
  simp only [deltaMaj, ↓reduceIte]
  have hsub_n : descentSet σ ⊆ Finset.range n :=
    fun i hi ↦ Finset.mem_range.mpr ((mem_descentSet_iff σ i).mp hi).1
  by_cases hp : p.val ∈ descentSet σ
  · rw [ite_eq_left hp]
    have hssub : (descentSet σ).filter (p.val < ·) ⊂ descentSet σ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hmem : p.val ∈ (descentSet σ).filter (p.val < ·) := heq.symm ▸ hp
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hlt_c := Finset.card_lt_card hssub
    rw [← desStat_def] at hlt_c
    exact lt_of_lt_of_le hlt_c (desStat_le σ)
  · rw [ite_eq_right hp, deltaMaj_true_notMem_eq σ hp]
    have hssub : (Finset.range p.val).filter (· ∉ descentSet σ) ⊂
        (Finset.range n).filter (· ∉ descentSet σ) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hilt, hinot⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hilt) hpn), hinot⟩
      · have hmem : p.val ∈ (Finset.range p.val).filter (· ∉ descentSet σ) :=
          heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp⟩
        exact lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (p := fun j ↦ j ∈ descentSet σ)
    have hin : (Finset.range n).filter (· ∈ descentSet σ) = descentSet σ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun hi ↦ ⟨Finset.mem_range.mp (hsub_n hi), hi⟩⟩
    rw [hin, ← desStat_def, Finset.card_range] at htot
    have hlt_card := Finset.card_lt_card hssub
    omega

private lemma deltaMaj_le {n : ℕ} (σ : SignedPerm n) (neg : Bool) (p : Fin (n + 1)) :
    deltaMaj σ neg p ≤ n := by
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ p.isLt) with hpn | hplt
  · cases neg
    · simp [deltaMaj, hpn]
    · have hnot : n ∉ descentSet σ := fun h ↦ lt_irrefl n ((mem_descentSet_iff σ n).mp h).1
      have hempty : (descentSet σ).filter (n < ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hi_des, hni⟩ := Finset.mem_filter.mp hi
        have := ((mem_descentSet_iff σ i).mp hi_des).1
        omega
      simp [deltaMaj, hpn, hnot, hempty]
  · have hlt := deltaMaj_true_lt_of_lt σ hplt
    cases neg
    · have heq : deltaMaj σ false p = 1 + deltaMaj σ true p := by
        simp [deltaMaj, hplt.ne]
      omega
    · omega

private lemma deltaMaj_true_ne_of_lt {n : ℕ} (σ : SignedPerm n) {p₁ p₂ : Fin (n + 1)}
    (hlt : p₁ < p₂) : deltaMaj σ true p₁ ≠ deltaMaj σ true p₂ := by
  have hp_lt : p₁.val < p₂.val := hlt
  simp only [deltaMaj, ↓reduceIte]
  have hmem_lt_des : ∀ {q : Fin (n + 1)}, q.val ∈ descentSet σ →
      ((descentSet σ).filter (q.val < ·)).card < desStat σ := fun {q} hq ↦ by
    rw [desStat_def]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset (q.val < ·) (descentSet σ), fun heq ↦ ?_⟩)
    have hm : q.val ∈ (descentSet σ).filter (q.val < ·) := heq.symm ▸ hq
    exact lt_irrefl _ (Finset.mem_filter.mp hm).2
  by_cases h1 : p₁.val ∈ descentSet σ <;> by_cases h2 : p₂.val ∈ descentSet σ
  · rw [ite_eq_left h1, ite_eq_left h2]
    have hssub : (descentSet σ).filter (p₂.val < ·) ⊂ (descentSet σ).filter (p₁.val < ·) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hid, hpi⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hid, lt_trans hp_lt hpi⟩
      · have hm : p₂.val ∈ (descentSet σ).filter (p₂.val < ·) :=
          heq ▸ Finset.mem_filter.mpr ⟨h2, hp_lt⟩
        exact lt_irrefl _ (Finset.mem_filter.mp hm).2
    exact (Finset.card_lt_card hssub).ne'
  · rw [ite_eq_left h1, ite_eq_right h2, deltaMaj_true_notMem_eq σ h2]
    have := hmem_lt_des h1
    omega
  · rw [ite_eq_right h1, ite_eq_left h2, deltaMaj_true_notMem_eq σ h1]
    have := hmem_lt_des h2
    omega
  · rw [ite_eq_right h1, ite_eq_right h2, deltaMaj_true_notMem_eq σ h1,
      deltaMaj_true_notMem_eq σ h2]
    have hssub : (Finset.range p₁.val).filter (· ∉ descentSet σ) ⊂
        (Finset.range p₂.val).filter (· ∉ descentSet σ) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hir, hin⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hir) hp_lt), hin⟩
      · have hm : p₁.val ∈ (Finset.range p₁.val).filter (· ∉ descentSet σ) :=
          heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, h1⟩
        exact lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    have hcard := Finset.card_lt_card hssub
    omega

private lemma deltaMaj_injective {n : ℕ} (σ : SignedPerm n) (neg : Bool) :
    Function.Injective (deltaMaj σ neg) := by
  have hlt_ne : ∀ {p₁ p₂ : Fin (n + 1)}, p₁ < p₂ → deltaMaj σ neg p₁ ≠ deltaMaj σ neg p₂ := by
    intro p₁ p₂ hlt
    cases neg
    · have hp1_lt : p₁.val < n := lt_of_lt_of_le hlt (Nat.le_of_lt_succ p₂.isLt)
      have heq1 : deltaMaj σ false p₁ = 1 + deltaMaj σ true p₁ := by
        simp [deltaMaj, hp1_lt.ne]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ p₂.isLt) with hp2n | hp2_lt
      · have heq2 : deltaMaj σ false p₂ = 0 := by simp [deltaMaj, hp2n]
        omega
      · have heq2 : deltaMaj σ false p₂ = 1 + deltaMaj σ true p₂ := by
          simp [deltaMaj, hp2_lt.ne]
        have hne := deltaMaj_true_ne_of_lt σ hlt
        omega
    · exact deltaMaj_true_ne_of_lt σ hlt
  intro p₁ p₂ heq
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_ne hlt)
  · rfl
  · exact absurd heq.symm (hlt_ne hgt)

/-- Fiberwise signed Carlitz code on `Bool × Fin (n + 1)` for fixed $\sigma \in B_n$, recording
the flag-major-index increment
$2 \Delta\mathrm{maj}(\sigma, \mathrm{neg}, p) + \mathbf{1}_{\mathrm{neg}} \in
\{0, \dots, 2n + 1\}$. -/
noncomputable def signedCarlitzStepEquiv {n : ℕ} (σ : SignedPerm n) :
    Bool × Fin (n + 1) ≃ Fin (2 * (n + 1)) := by
  refine Equiv.ofBijective
    (fun q ↦ ⟨2 * deltaMaj σ q.1 q.2 + if q.1 then 1 else 0, by
      have hle := deltaMaj_le σ q.1 q.2
      cases hq : q.1 <;> simp [hq] at hle ⊢ <;> omega⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨?_, ?_⟩)
  · rintro ⟨neg₁, p₁⟩ ⟨neg₂, p₂⟩ heq
    have hv : 2 * deltaMaj σ neg₁ p₁ + (if neg₁ then 1 else 0) =
        2 * deltaMaj σ neg₂ p₂ + (if neg₂ then 1 else 0) := congrArg Fin.val heq
    have hneg : neg₁ = neg₂ := by
      cases neg₁ <;> cases neg₂ <;> simp at hv ⊢ <;> omega
    subst hneg
    have hdm : deltaMaj σ neg₁ p₁ = deltaMaj σ neg₁ p₂ := by omega
    exact Prod.ext rfl (deltaMaj_injective σ neg₁ hdm)
  · simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

@[simp] lemma val_signedCarlitzStepEquiv {n : ℕ} (σ : SignedPerm n) (q : Bool × Fin (n + 1)) :
    (signedCarlitzStepEquiv σ q).val = 2 * deltaMaj σ q.1 q.2 + if q.1 then 1 else 0 := by rfl

/-- Recursive step equivalence `B_{n + 1} ≃ B_n × Fin (2 * (n + 1))` transporting `fmajStat` to
`fmajStat σ + u.val`. -/
private noncomputable def signedCarlitzRecStep (n : ℕ) :
    SignedPerm (n + 1) ≃ SignedPerm n × Fin (2 * (n + 1)) :=
  (insertSignedEquiv n).symm.trans
    { toFun := fun q ↦ (q.1, signedCarlitzStepEquiv q.1 q.2)
      invFun := fun r ↦ (r.1, (signedCarlitzStepEquiv r.1).symm r.2)
      left_inv := fun q ↦ Prod.ext rfl ((signedCarlitzStepEquiv q.1).symm_apply_apply q.2)
      right_inv := fun r ↦ Prod.ext rfl ((signedCarlitzStepEquiv r.1).apply_symm_apply r.2) }

private lemma fmajStat_signedCarlitzRecStep_symm {n : ℕ}
    (r : SignedPerm n × Fin (2 * (n + 1))) :
    fmajStat ((signedCarlitzRecStep n).symm r) = fmajStat r.1 + r.2.val := by
  let q := (signedCarlitzStepEquiv r.1).symm r.2
  have hsymm : (signedCarlitzRecStep n).symm r = insertSigned r.1 q.1 q.2 := rfl
  have hv : (signedCarlitzStepEquiv r.1 q).val = 2 * deltaMaj r.1 q.1 q.2 + if q.1 then 1 else 0 :=
    val_signedCarlitzStepEquiv r.1 q
  rw [(signedCarlitzStepEquiv r.1).apply_symm_apply r.2] at hv
  rw [hsymm, fmajStat_insertSigned, ← hv]

/-- Elementary signed Carlitz bijection `SignedPerm n ≃ ∀ k : Fin n, Fin (2 * (k.val + 1))`
transporting the flag major index `fmajStat` to $\sum_{k < n} u_k$. -/
noncomputable def signedCarlitzEquiv :
    (n : ℕ) → SignedPerm n ≃ (∀ k : Fin n, Fin (2 * (k.val + 1)))
  | 0 =>
    { toFun := fun _ k ↦ k.elim0
      invFun := fun _ ↦ 1
      left_inv := fun σ ↦ (signedPerm_zero_eq_one σ).symm
      right_inv := fun _ ↦ funext fun k ↦ k.elim0 }
  | n + 1 =>
    (signedCarlitzRecStep n).trans
      ((Equiv.prodCongr (signedCarlitzEquiv n) (Equiv.refl _)).trans
        ((Equiv.prodComm _ _).trans
          (Fin.snocEquiv (fun k : Fin (n + 1) ↦ Fin (2 * (k.val + 1))))))

/-- Exact statistic transport under `signedCarlitzEquiv`: for every $\sigma \in B_n$,
$\mathrm{fmaj}(\sigma) = \sum_{k < n} u_k(\sigma)$. -/
theorem fmajStat_eq_sum_signedCarlitzEquiv {n : ℕ} (σ : SignedPerm n) :
    fmajStat σ = ∑ k : Fin n, ((signedCarlitzEquiv n σ) k).val := by
  induction n with
  | zero =>
    rw [signedPerm_zero_eq_one σ]; simp
  | succ n ih =>
    obtain ⟨⟨σ₀, u_last⟩, rfl⟩ := (signedCarlitzRecStep n).symm.surjective σ
    rw [fmajStat_signedCarlitzRecStep_symm, ih σ₀, Fin.sum_univ_castSucc]
    dsimp only [signedCarlitzEquiv, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    simp only [Equiv.prodCongr_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
      Fin.snoc_castSucc, Fin.snoc_last]
    rfl

/-- Exact factorization of the flag-major-index generating polynomial on $B_n$:
$\sum_{\sigma \in B_n} X^{\mathrm{fmaj}(\sigma)} = \prod_{k = 1}^n (1 + X + \dots +
X^{2k - 1})$. -/
theorem sum_X_pow_fmajStat_signedPerm (n : ℕ) :
    (∑ σ : SignedPerm n, (X : ℝ[X]) ^ fmajStat σ) =
      ∏ k : Fin n, ∑ j : Fin (2 * (k.val + 1)), (X : ℝ[X]) ^ j.val := by
  simp_rw [fmajStat_eq_sum_signedCarlitzEquiv]
  rw [Equiv.sum_comp (signedCarlitzEquiv n) (fun u ↦ (X : ℝ[X]) ^ ∑ k : Fin n, (u k).val),
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.prod_pow_eq_pow_sum]

/-- For all $n$, the flag major index statistic on $B_n$ has exact expectation $n^2 / 2$ under the
uniform probability measure. -/
theorem mean_fmajStat_signedPerm (n : ℕ) :
    ∫ σ : SignedPerm n, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm n)) =
      (n : ℝ) ^ 2 / 2 := by
  let g : (∀ k : Fin n, Fin (2 * (k.val + 1))) → ℝ := fun u ↦ ∑ k : Fin n, ((u k).val : ℝ)
  have hrew : ∀ σ : SignedPerm n, (fmajStat σ : ℝ) = g (signedCarlitzEquiv n σ) := fun σ ↦ by
    simp [g, fmajStat_eq_sum_signedCarlitzEquiv]
  simp_rw [hrew]
  rw [← integral_map (φ := signedCarlitzEquiv n) (f := g) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable,
    map_uniformTypeMeasure_equiv (signedCarlitzEquiv n),
    mean_sum_uniformBlock (r := 2) (by omega) n]
  push_cast; ring

/-- On $B_1$ and $B_2$, the flag major index has exact expectations $1 / 2 \ne 1^2 / 4$ and
$2 \ne 2^2 / 4$, respectively. -/
theorem mean_fmajStat_signedPerm_ne_quarter :
    (∫ σ : SignedPerm 1, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm 1)) = 1 / 2 ∧
      (1 / 2 : ℝ) ≠ (1 : ℝ) ^ 2 / 4) ∧
    (∫ σ : SignedPerm 2, (fmajStat σ : ℝ) ∂(uniformTypeMeasure (SignedPerm 2)) = 2 ∧
      (2 : ℝ) ≠ (2 : ℝ) ^ 2 / 4) := by
  rw [mean_fmajStat_signedPerm 1, mean_fmajStat_signedPerm 2]
  norm_num

/-- For all $n$, the flag major index statistic on $B_n$ has exact variance
$(4n^3 + 6n^2 - n) / 36$ under the uniform probability measure. -/
theorem variance_fmajStat_signedPerm (n : ℕ) :
    variance (fun σ : SignedPerm n ↦ (fmajStat σ : ℝ)) (uniformTypeMeasure (SignedPerm n)) =
      (4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 - (n : ℝ)) / 36 := by
  let g : (∀ k : Fin n, Fin (2 * (k.val + 1))) → ℝ := fun u ↦ ∑ k : Fin n, ((u k).val : ℝ)
  let ν := (uniformTypeMeasure (∀ k : Fin n, Fin (2 * (k.val + 1)))).map g
  have hlaw₁ : HasLaw (fun σ : SignedPerm n ↦ (fmajStat σ : ℝ)) ν
      (uniformTypeMeasure (SignedPerm n)) := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    dsimp only [ν]
    rw [← map_uniformTypeMeasure_equiv (signedCarlitzEquiv n),
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1; ext σ
    simp [g, fmajStat_eq_sum_signedCarlitzEquiv]
  have hlaw₂ : HasLaw g ν (uniformTypeMeasure (∀ k : Fin n, Fin (2 * (k.val + 1)))) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [hlaw₁.variance_eq, ← hlaw₂.variance_eq, variance_sum_uniformBlock (r := 2) (by omega) n]
  push_cast; ring

/-- On $B_n$ equipped with the uniform probability measure,
$(\mathrm{fmaj}(\sigma) - n^2 / 2) / \sqrt{(4n^3 + 6n^2 - n) / 36}$ converges in distribution to
$\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_fmajStat_signedPerm :
    TendstoInDistribution
      (fun (n : ℕ) (σ : SignedPerm n) ↦
        ((fmajStat σ : ℝ) - (n : ℝ) ^ 2 / 2) /
          √((4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 - (n : ℝ)) / 36))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (SignedPerm n)) (gaussianReal 0 1) := by
  have : ∀ n (k : Fin n), Nonempty (Fin (2 * (k.val + 1))) :=
    fun _ k ↦ ⟨⟨0, by omega⟩⟩
  have hbase := tendstoInDistribution_sum_uniformBlock (r := 2) (by omega)
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, ?_⟩
  refine hbase.tendsto.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  rw [← map_uniformTypeMeasure_equiv (signedCarlitzEquiv n),
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext σ
  simp only [Function.comp_apply, fmajStat_eq_sum_signedCarlitzEquiv, Nat.cast_sum]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

/-- Standardized central limit theorem for `fmajStat` on $B_n$ normalized by its exact mean and
standard deviation under `uniformTypeMeasure (SignedPerm n)`. -/
theorem tendstoInDistribution_fmajStat_signedPerm_standardized :
    TendstoInDistribution
      (fun (n : ℕ) (σ : SignedPerm n) ↦
        ((fmajStat σ : ℝ) -
          ∫ τ : SignedPerm n, (fmajStat τ : ℝ) ∂(uniformTypeMeasure (SignedPerm n))) /
          √(variance (fun τ : SignedPerm n ↦ (fmajStat τ : ℝ))
            (uniformTypeMeasure (SignedPerm n))))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (SignedPerm n)) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_eventually_eq tendstoInDistribution_fmajStat_signedPerm
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (Eventually.of_forall fun n σ ↦ ?_)
  rw [mean_fmajStat_signedPerm n, variance_fmajStat_signedPerm n]

end TheoremCM2

end Papers.arxiv_2508_02432
