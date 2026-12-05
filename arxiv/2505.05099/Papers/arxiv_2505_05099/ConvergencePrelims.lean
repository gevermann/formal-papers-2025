module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/


public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2505_05099.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Preliminaries, Comparative Statics, and Federated Trajectory

Objective inheritance, local-global objective gap bounds, selection-skew upper bounds,
incompatibility of global bounded stochastic gradients with global strong convexity, scalar
recurrence bounds, comparative-statics remarks, and the multi-round federated averaging trajectory
for arXiv:2505.05099v1 (*Balancing Client Participation in Federated Learning Using AoI*, Alireza
Javani and Zhiying Wang), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_05099.local_sub_nonneg_of_isMin`,
  `Papers.arxiv_2505_05099.localGlobalGap_le_sub`,
  `Papers.arxiv_2505_05099.selectionSkew_denom_pos`,
  `Papers.arxiv_2505_05099.localGlobalGap_nonneg`,
  `Papers.arxiv_2505_05099.selectionSkew_nonneg`,
  `Papers.arxiv_2505_05099.trajectorySelectionSkew`: nonnegativity, denominator positivity, and
  trajectory-level selection skew for `localGlobalGap` and `selectionSkew`.
- `Papers.arxiv_2505_05099.globalLoss_hasLipschitzGrad`,
  `Papers.arxiv_2505_05099.globalLoss_strongConvexOn`: inheritance of `L`-smoothness and
  `μ`-strong convexity by `globalLoss`.
- `Papers.arxiv_2505_05099.selectionSkew_le_L_div_mu`: upper bound `ρ_min ≤ L / μ` on any
  nontrivial real inner product space.
- `Papers.arxiv_2505_05099.no_global_bounded_grad_of_strongConvex`: incompatibility of global
  uniform stochastic gradient norm bounds with global `μ`-strong convexity.
- `Papers.arxiv_2505_05099.scalar_recurrence_le`,
  `Papers.arxiv_2505_05099.remark1_convergeBound_mono_sigma`,
  `Papers.arxiv_2505_05099.remark2_convergeBound_antitone_rhoMin`,
  `Papers.arxiv_2505_05099.remark3_bias_term_nonneg`: inductive scalar recurrence and
  Remarks 1–3 on `convergeBound`.
- `Papers.arxiv_2505_05099.fedAvgLocal`, `Papers.arxiv_2505_05099.fedAvgGlobal`: local
  `K`-epoch SGD and multi-round federated averaging global model trajectories.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- Standing Assumptions 1–4 (`main.tex:471-497`) and Definition 1 (`\label{def1}`, `518-544`).
- Federated averaging updates (`\label{eq:global}`,
  `main.tex:445-468`).
- Remarks 1–3 (`main.tex:677-681`).

## Formalization Notes

A globally uniform bound `E[‖g_i(θ)‖^2] ≤ G^2` contradicts global `μ`-strong convexity on any
nontrivial real inner product space (`no_global_bounded_grad_of_strongConvex`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset TauCeti Filter Topology
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Local-Global Objective Gap and Denominator Positivity -/
section GapAndSkewDenom
variable {E : Type*} {n : ℕ} {F : Fin n → E → ℝ} {q : Fin n → ℝ} {θStar : E}
  {θLocalStar : Fin n → E}

/-- Every local excess `F_k θ' - F_k θLocalStar_k` is nonnegative at a minimizer of `F_k`. -/
theorem local_sub_nonneg_of_isMin {F_k : E → ℝ} {θLocalStar_k : E}
    (hMin : IsMinOn F_k Set.univ θLocalStar_k) (θ' : E) : 0 ≤ F_k θ' - F_k θLocalStar_k :=
  sub_nonneg.mpr (hMin (Set.mem_univ θ'))

/-- Lower bound on `globalLoss F q θ' - ∑ k, q k * F k (θLocalStar k)` by `localGlobalGap`. -/
theorem localGlobalGap_le_sub (hGlobalMin : IsMinOn (globalLoss F q) Set.univ θStar) (θ' : E) :
    localGlobalGap F q θStar θLocalStar ≤
      globalLoss F q θ' - ∑ k : Fin n, q k * F k (θLocalStar k) := by
  have hmin : globalLoss F q θStar ≤ globalLoss F q θ' := hGlobalMin (Set.mem_univ θ')
  rw [localGlobalGap_def]; linarith

/-- Strict positivity of the `selectionSkew` denominator when `0 < localGlobalGap`. -/
theorem selectionSkew_denom_pos (hGlobalMin : IsMinOn (globalLoss F q) Set.univ θStar)
    (hΓ_pos : 0 < localGlobalGap F q θStar θLocalStar) (θ' : E) :
    0 < globalLoss F q θ' - ∑ k : Fin n, q k * F k (θLocalStar k) :=
  hΓ_pos.trans_le (localGlobalGap_le_sub hGlobalMin θ')

/-- Nonnegativity of `localGlobalGap` when `q` is a probability distribution and each
`θLocalStar k` minimizes `F k`. -/
theorem localGlobalGap_nonneg (hq : IsProbDist q) (θStar : E)
    (hLocalMin : ∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i)) :
    0 ≤ localGlobalGap F q θStar θLocalStar := by
  rw [localGlobalGap_def, globalLoss_def, ← sum_sub_distrib]
  exact sum_nonneg fun i _ ↦ mul_sub (q i) (F i θStar) (F i (θLocalStar i)) ▸
    mul_nonneg (hq.nonneg i) (local_sub_nonneg_of_isMin (hLocalMin i) θStar)

/-- Nonnegativity of `selectionSkew` when weights are nonnegative on `S` and each `θLocalStar k`
minimizes `F k`, provided `0 < localGlobalGap F q θStar θLocalStar` (`main.tex:543`). -/
theorem selectionSkew_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Finset (Fin n)} {w : Ω → Fin n → ℝ}
    (hGlobalMin : IsMinOn (globalLoss F q) Set.univ θStar)
    (hLocalMin : ∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i))
    (hΓ_pos : 0 < localGlobalGap F q θStar θLocalStar)
    (hw_nonneg : ∀ᵐ ω ∂P, ∀ i ∈ S ω, 0 ≤ w ω i) (θ' : E) :
    0 ≤ selectionSkew F q θLocalStar P S w θ' := by
  rw [selectionSkew_def]
  exact div_nonneg (integral_nonneg_of_ae (hw_nonneg.mono fun ω hnn ↦
    sum_nonneg fun k hk ↦ mul_nonneg (hnn k hk) (local_sub_nonneg_of_isMin (hLocalMin k) θ')))
    (selectionSkew_denom_pos hGlobalMin hΓ_pos θ').le

/-- Expected trajectory selection skew ratio
`E[∑_{k ∈ S} ω_k (F_k(θ) - F_k(θ_k^*))] / E[F(θ) - ∑_k q_k F_k(θ_k^*)]`
at a possibly state-dependent random iterate `θ : Ω → E` (`main.tex:531, 687, 1548`). -/
noncomputable def trajectorySelectionSkew {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (F : Fin n → E → ℝ) (q : Fin n → ℝ) (θLocalStar : Fin n → E) (P : Measure Ω)
    (S : Ω → Finset (Fin n)) (w : Ω → Fin n → ℝ) (θ : Ω → E) : ℝ :=
  (∫ ω, ∑ k ∈ S ω, w ω k * (F k (θ ω) - F k (θLocalStar k)) ∂P) /
    (∫ ω, (globalLoss F q (θ ω) - ∑ k : Fin n, q k * F k (θLocalStar k)) ∂P)

/-- Definitional equality for `trajectorySelectionSkew`. -/
theorem trajectorySelectionSkew_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (F : Fin n → E → ℝ) (q : Fin n → ℝ) (θLocalStar : Fin n → E) (P : Measure Ω)
    (S : Ω → Finset (Fin n)) (w : Ω → Fin n → ℝ) (θ : Ω → E) :
    trajectorySelectionSkew F q θLocalStar P S w θ =
      (∫ ω, ∑ k ∈ S ω, w ω k * (F k (θ ω) - F k (θLocalStar k)) ∂P) /
        (∫ ω, (globalLoss F q (θ ω) - ∑ k : Fin n, q k * F k (θLocalStar k)) ∂P) := by rfl

/-- At a deterministic model `θ'`, `trajectorySelectionSkew` equals `selectionSkew`. -/
theorem trajectorySelectionSkew_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Ω → Finset (Fin n)) (w : Ω → Fin n → ℝ) (θ' : E) :
    trajectorySelectionSkew F q θLocalStar P S w (fun _ ↦ θ') =
      selectionSkew F q θLocalStar P S w θ' := by
  simp [trajectorySelectionSkew_def, selectionSkew_def]

/-- Nonnegativity of `trajectorySelectionSkew` when weights are nonnegative on `S` and each
`θLocalStar k` minimizes `F k`. -/
theorem trajectorySelectionSkew_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Finset (Fin n)} {w : Ω → Fin n → ℝ} (hq : IsProbDist q)
    (hLocalMin : ∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i))
    (hw_nonneg : ∀ᵐ ω ∂P, ∀ i ∈ S ω, 0 ≤ w ω i) (θ : Ω → E) :
    0 ≤ trajectorySelectionSkew F q θLocalStar P S w θ := by
  rw [trajectorySelectionSkew_def]
  refine div_nonneg (integral_nonneg_of_ae (hw_nonneg.mono fun ω hnn ↦
    sum_nonneg fun k hk ↦ mul_nonneg (hnn k hk) (local_sub_nonneg_of_isMin (hLocalMin k) (θ ω))))
    (integral_nonneg fun ω ↦ ?_)
  rw [globalLoss_def, ← sum_sub_distrib]
  exact sum_nonneg fun i _ ↦ mul_sub (q i) (F i (θ ω)) (F i (θLocalStar i)) ▸
    mul_nonneg (hq.nonneg i) (local_sub_nonneg_of_isMin (hLocalMin i) (θ ω))
end GapAndSkewDenom

/-! ### Global Objective Properties, Selection Skew Bounds, and Unbounded Gradient Growth -/
section ObjectiveAndSkew
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inheritance of `L`-Lipschitz gradients for `globalLoss F q` when `IsProbDist q`. -/
theorem globalLoss_hasLipschitzGrad {n : ℕ} {L : ℝ} {F : Fin n → E → ℝ} {gradF : Fin n → E → E}
    {q : Fin n → ℝ} (hq : IsProbDist q)
    (hSmooth : ∀ i : Fin n, HasLipschitzGrad L (F i) (gradF i)) :
    HasLipschitzGrad L (globalLoss F q) (globalGrad gradF q) := by
  obtain ⟨i₀⟩ := hq.nonempty; refine ⟨(hSmooth i₀).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hs := HasFDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
      ((hSmooth i).hasFDerivAt x).const_mul (q i)
    have hl : (∑ i : Fin n, q i • innerSL ℝ (gradF i x)) = innerSL ℝ (globalGrad gradF q x) :=
      by ext v; simp [globalGrad_def]
    rwa [hl, ← globalLoss_eq] at hs
  · rw [globalGrad_def, globalGrad_def, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← sum_mul, hq.sum_eq_one, one_mul]))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hq.nonneg i)]
    exact mul_le_mul_of_nonneg_left ((hSmooth i).lipschitz x y) (hq.nonneg i)

/-- Inheritance of `μ`-strong convexity on `Set.univ` for `globalLoss F q`. -/
theorem globalLoss_strongConvexOn {n : ℕ} {μ : ℝ} {F : Fin n → E → ℝ} {q : Fin n → ℝ}
    (hq : IsProbDist q) (hConv : ∀ i : Fin n, StrongConvexOn Set.univ μ (F i)) :
    StrongConvexOn Set.univ μ (globalLoss F q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [globalLoss_def, smul_eq_mul]
  refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
    simpa [smul_eq_mul] using (hConv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
    (hq.nonneg i)).trans_eq ?_
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hq.sum_eq_one,
    one_mul, mul_sum]; congr 1; congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring

/-- On any nontrivial real inner product space, any uniform lower bound `rhoMin` on
`selectionSkew` (or its variational form) satisfies `rhoMin ≤ L / μ`. -/
theorem selectionSkew_le_L_div_mu [Nontrivial E] {n : ℕ} {μ L rhoMin : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) {F : Fin n → E → ℝ} {gradF : Fin n → E → E} {q : Fin n → ℝ}
    {θLocalStar : Fin n → E} (hq : IsProbDist q)
    (hSmooth : ∀ i : Fin n, HasLipschitzGrad L (F i) (gradF i))
    (hConv : ∀ i : Fin n, StrongConvexOn Set.univ μ (F i))
    (hLocalMin : ∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Finset (Fin n)}
    {w : Ω → Fin n → ℝ} (hw_nonneg : ∀ᵐ ω ∂P, ∀ i ∈ S ω, 0 ≤ w ω i)
    (hw_sum : ∀ᵐ ω ∂P, ∑ i ∈ S ω, w ω i = 1)
    (hSkewMin : ∀ θ' : E, rhoMin * (globalLoss F q θ' - ∑ k : Fin n, q k * F k (θLocalStar k)) ≤
        ∫ ω, ∑ k ∈ S ω, w ω k * (F k θ' - F k (θLocalStar k)) ∂P) : rhoMin ≤ L / μ := by
  have hL := hμ.trans_le hμL; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv; let R := ∑ k : Fin n, ‖θLocalStar k‖
  have hkR := fun k ↦ single_le_sum (f := fun j ↦ ‖θLocalStar j‖) (fun _ _ ↦ norm_nonneg _)
    (mem_univ k)
  have hkey : ∀ t : ℝ, 0 ≤ t → R < t * ‖v‖ →
      rhoMin * (μ / 2 * (t * ‖v‖ - R) ^ 2) ≤ (L / 2) * (t * ‖v‖ + R) ^ 2 := fun t ht0 ht ↦ by
    set θ' := t • v; have hθ' : ‖θ'‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
    have hup : ∀ k, F k θ' - F k (θLocalStar k) ≤ (L / 2) * (t * ‖v‖ + R) ^ 2 := fun k ↦
      ((hSmooth k).sub_le_half_mul_norm_sub_sq_of_isMin (hLocalMin k) θ').trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (by linarith [norm_sub_le θ' (θLocalStar k), hkR k]) 2) (by positivity))
    have hiu : ∫ ω, ∑ k ∈ S ω, w ω k * (F k θ' - F k (θLocalStar k)) ∂P ≤
        (L / 2) * (t * ‖v‖ + R) ^ 2 := by
      have hae := (hw_nonneg.and hw_sum).mono fun ω ⟨hnn, hs⟩ ↦ (sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (hup k) (hnn k hk)).trans_eq (by rw [← sum_mul, hs, one_mul])
      by_cases hi : Integrable (fun ω ↦ ∑ k ∈ S ω, w ω k * (F k θ' - F k (θLocalStar k))) P
      · exact (integral_mono_ae hi (integrable_const _) hae).trans_eq (by simp)
      · rw [integral_undef hi]; positivity
    have hden : μ / 2 * (t * ‖v‖ - R) ^ 2 ≤
        globalLoss F q θ' - ∑ k : Fin n, q k * F k (θLocalStar k) := by
      rw [globalLoss_def, ← sum_sub_distrib, show μ / 2 * (t * ‖v‖ - R) ^ 2 =
        ∑ k : Fin n, q k * (μ / 2 * (t * ‖v‖ - R) ^ 2) by rw [← sum_mul, hq.sum_eq_one, one_mul]]
      exact sum_le_sum fun k _ ↦ by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (by
            linarith [norm_sub_norm_le θ' (θLocalStar k), hkR k]) 2) (by positivity)).trans
          ((hConv k).half_mul_norm_sub_sq_le_of_isMin (hLocalMin k) θ')) (hq.nonneg k)
    by_cases hr : 0 ≤ rhoMin
    · exact (mul_le_mul_of_nonneg_left hden hr).trans ((hSkewMin θ').trans hiu)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (by positivity)).trans
        (by positivity)
  by_contra! hgt; set δ := rhoMin * μ - L; have hδ : 0 < δ := by linarith [(div_lt_iff₀ hμ).mp hgt]
  have hR : 0 ≤ R := sum_nonneg fun _ _ ↦ norm_nonneg _
  set s := 2 * R + 1 + (8 * L * (R + 1)) / δ
  have hδs : 8 * L * (R + 1) < δ * s := by
    have := mul_div_cancel₀ (8 * L * (R + 1)) hδ.ne'
    nlinarith [mul_lt_mul_of_pos_left (show (8 * L * (R + 1)) / δ < s by linarith) hδ]
  have hs0 : 0 ≤ (8 * L * (R + 1)) / δ := by positivity
  have hk := hkey ((R + s) / ‖v‖) (by positivity) (by rw [div_mul_cancel₀ _ hvp.ne']; linarith)
  rw [div_mul_cancel₀ _ hvp.ne', show R + s - R = s by ring,
    show R + s + R = s + 2 * R by ring] at hk
  have hmL := mul_le_mul_of_nonneg_left (show (s + 2 * R) ^ 2 ≤ s ^ 2 + 6 * (R + 1) * s by
    nlinarith [show 2 * R < s by linarith]) hL.le
  nlinarith [mul_lt_mul_of_pos_right hδs (by positivity : 0 < s)]

/-- On any nontrivial real inner product space, no `μ`-strongly convex (`0 < μ`), `L`-smooth
objective `F_i` admits an unbiased `L^2` stochastic gradient oracle `g` with expected squared norm
globally bounded by `G ^ 2` across all `θ : E`. -/
theorem no_global_bounded_grad_of_strongConvex [Nontrivial E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ L G : ℝ} (hμ : 0 < μ) {F_i : E → ℝ}
    {gradF_i : E → E} {g : E → Ω → E} (hSmooth : HasLipschitzGrad L F_i gradF_i)
    (hConv : StrongConvexOn Set.univ μ F_i) (hMem : ∀ θ : E, MemLp (g θ) 2 P)
    (hUnbiased : ∀ θ : E, ∫ ω, g θ ω ∂P = gradF_i θ)
    (hBounded : ∀ θ : E, ∫ ω, ‖g θ ω‖ ^ 2 ∂P ≤ G ^ 2) : False := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hden : 0 < μ * ‖v‖ := mul_pos hμ (norm_pos_iff.mpr hv)
  set t := (|G| + ‖gradF_i 0‖ + 1) / (μ * ‖v‖); set θ := t • v
  have hμθ : μ * ‖θ‖ = |G| + ‖gradF_i 0‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos (by positivity) hden).le,
      show μ * (t * ‖v‖) = t * (μ * ‖v‖) by ring, div_mul_cancel₀ _ hden.ne']
  have hc := mul_norm_le_norm_grad_sub_of_strongConvexOn hConv (fun z ↦ hSmooth.hasFDerivAt z) θ 0
  rw [sub_zero] at hc
  have hg1 : |G| + 1 ≤ ‖gradF_i θ‖ := by linarith [norm_sub_le (gradF_i θ) (gradF_i 0)]
  have hnl : ‖gradF_i θ‖ ≤ ∫ ω, ‖g θ ω‖ ∂P := hUnbiased θ ▸ norm_integral_le_integral_norm _
  have hv := variance_nonneg (fun ω ↦ ‖g θ ω‖) P
  rw [ProbabilityTheory.variance_eq_sub (hMem θ).norm] at hv; simp only [Pi.pow_apply] at hv
  have hgs : ‖gradF_i θ‖ ^ 2 ≤ G ^ 2 :=
    ((pow_le_pow_left₀ (norm_nonneg _) hnl 2).trans (by linarith)).trans (hBounded θ)
  nlinarith [abs_nonneg G, sq_abs G]
end ObjectiveAndSkew

section RecurrenceAndRemarks
/-- Finite-horizon inductive bound for `Δ (t + 1) ≤ (1 - b / (t + γ)) * Δ t + cQuad / (t + γ)^2
+ dLin / (t + γ)`. -/
theorem scalar_recurrence_le {T : ℕ} {γ b b' cQuad dLin A₀ E₀ : ℝ} (hγ : 0 < γ) (hb_le : b ≤ γ)
    (hbb' : 1 + b' ≤ b) (hA₀ : 0 ≤ A₀) (hc : cQuad ≤ b' * A₀) (hd : dLin ≤ b * E₀)
    {Δ : ℕ → ℝ} (hΔ₀ : Δ 0 ≤ A₀ / γ + E₀)
    (hstep : ∀ t < T, Δ (t + 1) ≤
      (1 - b / ((t : ℝ) + γ)) * Δ t + cQuad / ((t : ℝ) + γ) ^ 2 + dLin / ((t : ℝ) + γ)) :
    ∀ t ≤ T, Δ t ≤ A₀ / ((t : ℝ) + γ) + E₀ := fun t ht ↦ by
  induction t with | zero => simpa using hΔ₀ | succ t ih =>
    have htl := Nat.lt_of_succ_le ht; set u := (t : ℝ) + γ
    have hu : 0 < u := by positivity
    have hu1 : 0 < u + 1 := by linarith
    have hcn : 0 ≤ 1 - b / u := by
      rw [sub_nonneg, div_le_one hu]; linarith [show (0 : ℝ) ≤ t by positivity]
    have h1 := (hstep t htl).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih htl.le) hcn) le_rfl) le_rfl)
    have hbias : (1 - b / u) * E₀ + dLin / u ≤ E₀ := by
      have := div_le_div_of_nonneg_right hd hu.le
      linarith [show (1 - b / u) * E₀ + (b * E₀) / u = E₀ by
        rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_add_cancel]]
    have hmain : (1 - b / u) * (A₀ / u) + cQuad / u ^ 2 ≤ A₀ / (u + 1) := by
      have hc' := div_le_div_of_nonneg_right hc (sq_nonneg u)
      have hd1 := div_le_div_of_nonneg_right (show A₀ ≤ (b - b') * A₀ by nlinarith) (sq_nonneg u)
      have hd2 := div_le_div_of_nonneg_left hA₀ (sq_pos_of_pos hu)
        (by nlinarith : u ^ 2 ≤ u * (u + 1))
      linarith [show (1 - b / u) * (A₀ / u) + (b' * A₀) / u ^ 2 =
        A₀ / u - (b - b') * A₀ / u ^ 2 by field_simp [hu.ne']; ring,
        show A₀ / u - A₀ / (u * (u + 1)) = A₀ / (u + 1) by field_simp [hu.ne', hu1.ne']; ring]
    rw [show ((t + 1 : ℕ) : ℝ) + γ = u + 1 by push_cast; ring]; linarith

/-- Monotonicity of `convergeBound` with respect to total weight variance `Sigma`. -/
theorem remark1_convergeBound_mono_sigma {L μ : ℝ} {K m T : ℕ}
    {G σ Γ Sigma₁ Sigma₂ rhoMin rhoMax distSq0 : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hK : 1 < K)
    (hrho : 0 < rhoMin) (hSigma : Sigma₁ ≤ Sigma₂) :
    convergeBound L μ K m T G σ Γ Sigma₁ rhoMin rhoMax distSq0 ≤
      convergeBound L μ K m T G σ Γ Sigma₂ rhoMin rhoMax distSq0 := by
  rw [convergeBound_def, convergeBound_def]
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K from Nat.cast_le.mpr hK]
  have hγ : 0 ≤ gammaConst μ L K := by rw [gammaConst_def]; positivity
  gcongr

/-- Antitonicity of `convergeBound` with respect to minimum selection skew `rhoMin`. -/
theorem remark2_convergeBound_antitone_rhoMin {L μ : ℝ} {K m T : ℕ}
    {G σ Γ Sigma rhoMin rhoMin' rhoMax distSq0 : ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hK : 1 < K)
    (hΓ : 0 ≤ Γ) (hSigma : 0 ≤ Sigma) (hrho : 0 < rhoMin) (hrho_le : rhoMin ≤ rhoMin')
    (hrhoMax : 0 ≤ rhoMax) : convergeBound L μ K m T G σ Γ Sigma rhoMin' rhoMax distSq0 ≤
      convergeBound L μ K m T G σ Γ Sigma rhoMin rhoMax distSq0 := by
  rw [convergeBound_def, convergeBound_def]
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K from Nat.cast_le.mpr hK]
  have hr' : 0 < rhoMin' := hrho.trans_le hrho_le
  have hγ : 0 ≤ gammaConst μ L K := by rw [gammaConst_def]; positivity
  have h1 : 1 / (rhoMin' * ((K : ℝ) - 1) * μ ^ 2) ≤ 1 / (rhoMin * ((K : ℝ) - 1) * μ ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h2 : rhoMax / rhoMin' - 1 ≤ rhoMax / rhoMin - 1 := by
    linarith [div_le_div_of_nonneg_left hrhoMax hrho hrho_le]
  have hnn : 0 ≤ 16 * G ^ 2 * (K : ℝ) * (m : ℝ) ^ 2 * ((K : ℝ) + 1) * (Sigma + 1) +
      (m : ℝ) * (K : ℝ) * σ ^ 2 := by positivity
  gcongr

/-- Nonnegativity of the asymptotic selection-bias floor
`(K * L / ((K - 1) * μ)) * Γ * (rhoMax / rhoMin - 1)`. -/
theorem remark3_bias_term_nonneg {L μ Γ rhoMin rhoMax : ℝ} {K : ℕ} (hL : 0 ≤ L) (hμ : 0 < μ)
    (hK : 1 < K) (hΓ : 0 ≤ Γ) (hrho : 0 < rhoMin) (hrho_le : rhoMin ≤ rhoMax) :
    0 ≤ (K : ℝ) * L / (((K : ℝ) - 1) * μ) * Γ * (rhoMax / rhoMin - 1) := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K from Nat.cast_le.mpr hK]
  have hsub : 0 ≤ rhoMax / rhoMin - 1 := sub_nonneg.mpr ((one_le_div hrho).mpr hrho_le)
  positivity
end RecurrenceAndRemarks

/-! ### Multi-Round Federated Averaging Trajectory -/
section Trajectory
variable {E Ω Ξ : Type*} [AddCommGroup E] [Module ℝ E] {n K : ℕ}

/-- Sequential `K`-epoch local stochastic gradient descent trajectory from `θ_curr` with
stepsize `η` and mini-batch realizations `ξ_t : Fin K → Ξ`. -/
def fedAvgLocal (gradStoch : Fin n → E → Ξ → E) (θ_curr : E) (η : ℝ) (ξ_t : Fin K → Ξ)
    (i : Fin n) : ℕ → E
  | 0 => θ_curr
  | k + 1 => if hk : k < K then fedAvgLocal gradStoch θ_curr η ξ_t i k -
        η • gradStoch i (fedAvgLocal gradStoch θ_curr η ξ_t i k) (ξ_t ⟨k, hk⟩)
      else fedAvgLocal gradStoch θ_curr η ξ_t i k

@[simp] theorem fedAvgLocal_zero (gradStoch : Fin n → E → Ξ → E) (θ_curr : E) (η : ℝ)
    (ξ_t : Fin K → Ξ) (i : Fin n) : fedAvgLocal gradStoch θ_curr η ξ_t i 0 = θ_curr := by rfl

/-- Step equation of `fedAvgLocal` for local epoch `k < K`. -/
theorem fedAvgLocal_succ_of_lt (gradStoch : Fin n → E → Ξ → E) (θ_curr : E) (η : ℝ)
    (ξ_t : Fin K → Ξ) (i : Fin n) {k : ℕ} (hk : k < K) :
    fedAvgLocal gradStoch θ_curr η ξ_t i (k + 1) = fedAvgLocal gradStoch θ_curr η ξ_t i k -
      η • gradStoch i (fedAvgLocal gradStoch θ_curr η ξ_t i k) (ξ_t ⟨k, hk⟩) := by
  simp [fedAvgLocal, hk]

/-- Stability of `fedAvgLocal` for local epoch indices `¬ k < K`. -/
theorem fedAvgLocal_succ_of_not_lt (gradStoch : Fin n → E → Ξ → E) (θ_curr : E) (η : ℝ)
    (ξ_t : Fin K → Ξ) (i : Fin n) {k : ℕ} (hk : ¬ k < K) :
    fedAvgLocal gradStoch θ_curr η ξ_t i (k + 1) = fedAvgLocal gradStoch θ_curr η ξ_t i k := by
  simp [fedAvgLocal, hk]

/-- Equivalence of `fedAvgLocal` with `localSgdStep` for `k ≤ K`. -/
theorem fedAvgLocal_eq_localSgdStep (gradStoch : Fin n → E → Ξ → E) (θ_curr : E) (η : ℝ)
    (ξ_t : Fin K → Ξ) (i : Fin n) {k : ℕ} (hk : k ≤ K) :
    fedAvgLocal gradStoch θ_curr η ξ_t i k = localSgdStep θ_curr η
      (fun r : Fin K ↦ gradStoch i (fedAvgLocal gradStoch θ_curr η ξ_t i r.val) (ξ_t r)) k := by
  induction k with | zero => simp | succ k ih =>
    have hkl := Nat.lt_of_succ_le hk
    rw [fedAvgLocal_succ_of_lt _ _ _ _ _ hkl, localSgdStep_succ_of_lt _ _ _ hkl, ← ih hkl.le]

/-- Terminal `K`-epoch local iterate as a `localModelUpdate` with `localAvgGrad`. -/
theorem fedAvgLocal_last_eq_localModelUpdate (hK : 0 < K) (gradStoch : Fin n → E → Ξ → E)
    (θ_curr : E) (η : ℝ) (ξ_t : Fin K → Ξ) (i : Fin n) : fedAvgLocal gradStoch θ_curr η ξ_t i K =
      localModelUpdate θ_curr η K (localAvgGrad fun r : Fin K ↦
        gradStoch i (fedAvgLocal gradStoch θ_curr η ξ_t i r.val) (ξ_t r)) := by
  rw [fedAvgLocal_eq_localSgdStep _ _ _ _ _ le_rfl, localSgdStep_last_eq_localModelUpdate hK]

/-- Multi-round federated averaging global model sequence initialized at `θ₀` and updated at
each round `t` via `globalAggregate` of `K`-epoch `fedAvgLocal` client updates. -/
noncomputable def fedAvgGlobal (μ L : ℝ) (gradStoch : Fin n → E → Ξ → E)
    (S : ℕ → Ω → Finset (Fin n)) (w : ℕ → Ω → Fin n → ℝ) (ξ : ℕ → Fin K → Ω → Ξ) (θ₀ : E) :
    ℕ → Ω → E
  | 0 => fun _ ↦ θ₀
  | t + 1 => fun ω ↦ globalAggregate (S t ω) (w t ω) fun i ↦ fedAvgLocal gradStoch
      (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω) (decayStepsize μ L K t) (fun r ↦ ξ t r ω) i K

@[simp] theorem fedAvgGlobal_zero (μ L : ℝ) (gradStoch : Fin n → E → Ξ → E)
    (S : ℕ → Ω → Finset (Fin n)) (w : ℕ → Ω → Fin n → ℝ) (ξ : ℕ → Fin K → Ω → Ξ) (θ₀ : E)
    (ω : Ω) : fedAvgGlobal μ L gradStoch S w ξ θ₀ 0 ω = θ₀ := by rfl

/-- Round-step equation for `fedAvgGlobal`. -/
theorem fedAvgGlobal_succ (μ L : ℝ) (gradStoch : Fin n → E → Ξ → E)
    (S : ℕ → Ω → Finset (Fin n)) (w : ℕ → Ω → Fin n → ℝ) (ξ : ℕ → Fin K → Ω → Ξ) (θ₀ : E)
    (t : ℕ) (ω : Ω) : fedAvgGlobal μ L gradStoch S w ξ θ₀ (t + 1) ω =
      globalAggregate (S t ω) (w t ω) fun i ↦ fedAvgLocal gradStoch
        (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω) (decayStepsize μ L K t)
        (fun r ↦ ξ t r ω) i K := by rfl
end Trajectory

end Papers.arxiv_2505_05099
