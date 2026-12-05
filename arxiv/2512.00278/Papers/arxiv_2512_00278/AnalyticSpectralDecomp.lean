module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import PaperLib.Analysis.SeveralComplexVariablesDbar.PuiseuxBranch
import PaperLib.Analysis.Spectral.HolomorphicProjection
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Global Analytic Spectral Decomposition for Real-Analytic Hermitian Matrix Families

This module constructs a globally real-analytic spectral decomposition (eigenprojectors and
eigenvalues) on $\mathbb{R}$ for an arbitrary one-parameter real-analytic family $H : \mathbb{R} \to
M_d(\mathbb{C})$ of Hermitian matrices, using local complexification, Puiseux branches,
root-of-unity invariant holomorphic descent, and analytic continuation along $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2512_00278.SpectralDecomp`: globally analytic spectral decomposition data for a
  real-analytic Hermitian matrix family on a subset of $\mathbb{R}$.
- `Papers.arxiv_2512_00278.exists_global_spectralDecomp`: existence of a global real-analytic
  spectral decomposition on `Set.univ` for any real-analytic Hermitian matrix family $H(t)$
  (`1 ≤ d`).
- `Papers.arxiv_2512_00278.exists_complex_extension_real_analytic`,
  `Papers.arxiv_2512_00278.exists_ball_of_eventually_finite`,
  `Papers.arxiv_2512_00278.exists_global_unitIoo_of_local_glue`,
  `Papers.arxiv_2512_00278.analyticOnNhd_glue_unitIoo`,
  `Papers.arxiv_2512_00278.analyticOnNhd_if_lt_mid`,
  `Papers.arxiv_2512_00278.analyticOnNhd_ball_mat_eq_of_Ioo`,
  `Papers.arxiv_2512_00278.analyticOnNhd_mat_mul`,
  `Papers.arxiv_2512_00278.isConst_of_deriv_eq_zero_Ioo`: complexification, gluing, and analytic
  continuation utilities reused by `KatoIntertwiner`.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 2.1, Lemma 2.1: analytic spectral decomposition stage.

## Formalization Notes

None.
-/

noncomputable section

open Complex Filter Function Metric Polynomial Real Set Topology
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2512_00278

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

public section

/-- A real number `x` with `|x| < r` embeds into `Metric.ball (0 : ℂ) r`. -/
lemma ofReal_mem_ball_zero {x r : ℝ} (hx : |x| < r) : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

/-- Composing a complex-analytic function `g` at `(t : ℂ)` with `ℝ → ℂ` yields a real-analytic
function at `t`. -/
lemma analyticAt_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {t : ℝ} (hg : AnalyticAt ℂ g (t : ℂ)) :
    AnalyticAt ℝ (fun s : ℝ ↦ g (s : ℂ)) t :=
  hg.restrictScalars.comp (Complex.ofRealCLM.analyticAt t)

/-- Any real point `t ∈ Set.Ioo (t₀ - r) (t₀ + r)` embeds into `Metric.ball (t₀ : ℂ) r`. -/
lemma ofReal_mem_ball_Ioo {t t₀ r : ℝ} (ht : t ∈ Set.Ioo (t₀ - r) (t₀ + r)) :
    (t : ℂ) ∈ Metric.ball (t₀ : ℂ) r := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_lt_iff]
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Every real-analytic function `f : ℝ → ℂ` at `t₀` extends to a complex-analytic function on a
neighborhood of `(t₀ : ℂ)` agreeing with `f` near `t₀` on `ℝ`. -/
lemma exists_complex_extension_real_analytic {f : ℝ → ℂ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (t₀ : ℂ) ∧ ∀ᶠ t : ℝ in 𝓝 t₀, g (t : ℂ) = f t := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let q := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ p.coeff n)
  have hq_rad : (r₀ : ENNReal) ≤ q.radius := q.le_radius_of_tendsto <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (p.summable_norm_mul_pow (hr₀_lt.trans_le hp.r_le)).tendsto_atTop_zero (fun _ ↦ by positivity)
      fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.coeff]
        exact mul_le_mul_of_nonneg_right (by simp) (pow_nonneg r₀.coe_nonneg n)
  have hq_pos : 0 < q.radius := lt_of_lt_of_le hr₀_pos hq_rad
  refine ⟨fun z ↦ q.sum (z - (t₀ : ℂ)), ((q.hasFPowerSeriesOnBall hq_pos).analyticAt).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self _), ?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₀_pos))] with t
    ht
  have hebR : ∀ {ρ : ENNReal}, (r₀ : ENNReal) ≤ ρ → ENNReal.ofReal |t - t₀| < ρ := fun hρ ↦ by
    exact lt_of_lt_of_le (by simpa [ENNReal.ofReal_coe_nnreal, Real.dist_eq] using
      (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₀_pos))).mpr ht) hρ
  have hsum_q : q.sum ((t : ℂ) - (t₀ : ℂ)) = ∑' n : ℕ, q.coeff n * ((t - t₀ : ℝ) : ℂ) ^ n := by
    rw [← Complex.ofReal_sub, ← zero_add ((t - t₀ : ℝ) : ℂ), (q.hasFPowerSeriesOnBall hq_pos).sum]
    · exact tsum_congr fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.coeff_ofScalars]
        simp
    · rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real]
      simpa [Real.eNorm_eq_ofReal_abs] using hebR hq_rad
  have hsum_p : f t = ∑' n : ℕ, ((t - t₀) ^ n • p.coeff n) := by
    have hp_sum : f (t₀ + (t - t₀)) = p.sum (t - t₀) := hp.sum (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      simpa [Real.eNorm_eq_ofReal_abs] using hebR hr₀_lt.le : t - t₀ ∈ Metric.eball 0 r)
    rw [add_sub_cancel] at hp_sum
    rw [hp_sum]
    exact tsum_congr fun n ↦ by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  rw [hsum_q, hsum_p]
  exact tsum_congr fun n ↦ by
    rw [FormalMultilinearSeries.coeff_ofScalars]
    simp [Complex.real_smul, mul_comm]

/-- A finite family of properties holding eventually near `c` holds simultaneously on some positive
metric ball `Metric.ball c r`. -/
lemma exists_ball_of_eventually_finite {α E : Type*} [Finite α] [PseudoMetricSpace E]
    {c : E} {P : α → E → Prop} (h : ∀ a, ∀ᶠ z in 𝓝 c, P a z) :
    ∃ r > 0, ∀ z ∈ Metric.ball c r, ∀ a, P a z :=
  Metric.mem_nhds_iff.mp ((Filter.eventually_all.mpr h).mono fun _ hz a ↦ hz a)

/-- Split `t ∈ Set.Ioo a₁ b₂` around the midpoint `(a₂ + b₁) / 2` of an overlap `a₂ < b₁`. -/
lemma mem_Ioo_left_or_right {a₁ a₂ b₁ b₂ t : ℝ} (hov : a₂ < b₁) (ht : t ∈ Set.Ioo a₁ b₂) :
    (t < (a₂ + b₁) / 2 ∧ t ∈ Set.Ioo a₁ b₁) ∨ (¬ t < (a₂ + b₁) / 2 ∧ t ∈ Set.Ioo a₂ b₂) := by
  rcases lt_or_ge t ((a₂ + b₁) / 2) with htm | htm
  · exact Or.inl ⟨htm, ht.1, by linarith⟩
  · exact Or.inr ⟨not_lt.mpr htm, by linarith, ht.2⟩

/-- Entrywise `𝕜`-analyticity on `U` is preserved under matrix multiplication. -/
lemma analyticOnNhd_mat_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : ℕ} {U : Set 𝕜}
    {A B : 𝕜 → Matrix (Fin d) (Fin d) ℂ} [NormedAlgebra 𝕜 ℂ]
    (hA : ∀ a b, AnalyticOnNhd 𝕜 (fun z ↦ A z a b) U)
    (hB : ∀ a b, AnalyticOnNhd 𝕜 (fun z ↦ B z a b) U) :
    ∀ a b, AnalyticOnNhd 𝕜 (fun z ↦ (A z * B z) a b) U := fun a b z hz ↦ by
  simpa only [Matrix.mul_apply] using
    Finset.analyticAt_fun_sum _ fun u _ ↦ (hA a u z hz).fun_mul (hB u b z hz)

/-- A map `f : ℝ → E` with `HasDerivAt f 0 t` on `(a, b)` is constant on `Set.Ioo a b`. -/
lemma isConst_of_deriv_eq_zero_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo a b → y ∈ Set.Ioo a b → f x = f y :=
  fun _ _ hx hy ↦ (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [(hf t ht).differentiableAt.fderivWithin (uniqueDiffWithinAt_Ioo ht),
        (hf t ht).hasFDerivAt.fderiv]
      simp) hx hy

/-- Piecewise gluing of two real-analytic maps `f₁` on `(a₁, b₁)` and `f₂` on `(a₂, b₂)` agreeing
on the overlap `(a₂, b₁)` is real-analytic on `(a₁, b₂)`. -/
lemma analyticOnNhd_if_lt_mid {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {a₁ a₂ b₁ b₂ : ℝ} (hov : a₂ < b₁)
    {f₁ f₂ : ℝ → 𝕜} (hf₁ : AnalyticOnNhd ℝ f₁ (Set.Ioo a₁ b₁))
    (hf₂ : AnalyticOnNhd ℝ f₂ (Set.Ioo a₂ b₂)) (heq : ∀ t ∈ Set.Ioo a₂ b₁, f₁ t = f₂ t) :
    AnalyticOnNhd ℝ (fun t ↦ if t < (a₂ + b₁) / 2 then f₁ t else f₂ t) (Set.Ioo a₁ b₂) := by
  set mid : ℝ := (a₂ + b₁) / 2
  have hmid : mid ∈ Set.Ioo a₂ b₁ := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  intro t ht
  rcases lt_or_ge t mid with htm | htm
  · exact (hf₁ t ⟨ht.1, htm.trans hmid.2⟩).congr
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds htm) fun s hs ↦ by simp [show s < mid from hs])
  · refine (hf₂ t ⟨hmid.1.trans_le htm, ht.2⟩).congr
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hmid.1.trans_le htm, ht.2⟩) fun s hs ↦ ?_)
    dsimp only
    split_ifs with hsm
    · exact (heq s ⟨hs.1, hsm.trans hmid.2⟩).symm
    · rfl

/-- The symmetric open interval `(-(N + 1 : ℝ), (N + 1 : ℝ))` covering `[-N, N]`. -/
abbrev unitIoo (N : ℕ) : Set ℝ := Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1)

/-- Monotonicity of `unitIoo` in `N`. -/
lemma unitIoo_mono {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) : unitIoo N₁ ⊆ unitIoo N₂ := fun _ hs ↦
  have : (N₁ : ℝ) ≤ N₂ := Nat.cast_le.mpr hle
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Every real number `t` lies in `unitIoo (Nat.floor |t|)`. -/
lemma mem_unitIoo_floor (t : ℝ) : t ∈ unitIoo (Nat.floor |t|) :=
  abs_lt.mp (Nat.lt_floor_add_one |t|)

/-- A compatible family on `unitIoo N` agrees with its diagonal gluing `f (Nat.floor |t|) t`. -/
lemma glue_unitIoo_eq {α : Type*} {f : ℕ → ℝ → α}
    (hcompat : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → ∀ t ∈ unitIoo N₁, f N₁ t = f N₂ t)
    (N : ℕ) {t : ℝ} (ht : t ∈ unitIoo N) : f (Nat.floor |t|) t = f N t :=
  (hcompat (le_max_right N _) t (mem_unitIoo_floor t)).trans (hcompat (le_max_left N _) t ht).symm

/-- Compatible analytic families on `unitIoo N` glue to a globally real-analytic function on `ℝ`. -/
lemma analyticOnNhd_glue_unitIoo {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {f : ℕ → ℝ → 𝕜}
    (hcompat : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → ∀ t ∈ unitIoo N₁, f N₁ t = f N₂ t)
    (han : ∀ N, AnalyticOnNhd ℝ (f N) (unitIoo N)) :
    AnalyticOnNhd ℝ (fun t ↦ f (Nat.floor |t|) t) Set.univ := fun t _ ↦
  (han _ t (mem_unitIoo_floor t)).congr (Filter.eventually_of_mem
    (isOpen_Ioo.mem_nhds (mem_unitIoo_floor t)) fun _ hs ↦ (glue_unitIoo_eq hcompat _ hs).symm)

/-- Interval gluing principle on `ℝ`: local, restriction-monotone, overlap-gluable interval
predicates hold on `(-((N : ℝ) + 1), (N : ℝ) + 1)` for every `N : ℕ`. -/
lemma exists_global_unitIoo_of_local_glue {Q : ℝ → ℝ → Prop}
    (hmono : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₂ ≤ a₁ → b₁ ≤ b₂ → a₁ < b₁ → Q a₂ b₂ → Q a₁ b₁)
    (hloc : ∀ t₀ : ℝ, ∃ ρ > 0, Q (t₀ - ρ) (t₀ + ρ))
    (hglue : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ < a₂ → a₂ < b₁ → b₁ < b₂ → Q a₁ b₁ → Q a₂ b₂ → Q a₁ b₂) :
    ∀ N : ℕ, Q (-((N : ℝ) + 1)) ((N : ℝ) + 1) := by
  let S : Set ℝ := { R : ℝ | 0 < R ∧ Q (-R) R }
  obtain ⟨ρ₀, hρ₀, hQ₀⟩ := hloc 0
  have hR₀ : ρ₀ ∈ S := ⟨hρ₀, by simpa using hQ₀⟩
  have hnot_bdd : ¬ BddAbove S := fun hbdd ↦ by
    set Rs : ℝ := sSup S
    have hRs : 0 < Rs := lt_of_lt_of_le hR₀.1 (le_csSup hbdd hR₀)
    obtain ⟨ρ₁, hρ₁, hQ₁⟩ := hloc (-Rs)
    obtain ⟨ρ₂, hρ₂, hQ₂⟩ := hloc Rs
    set δ : ℝ := min (min ρ₁ ρ₂) (Rs / 2)
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ Rs / 2 := min_le_right _ _
    obtain ⟨R', hR'S, hrR'⟩ := exists_lt_of_lt_csSup ⟨ρ₀, hR₀⟩ (show Rs - δ / 2 < Rs by linarith)
    have hR'pos : 0 < R' := hR'S.1
    have hR'le : R' ≤ Rs := le_csSup hbdd hR'S
    have hleft : Q (-Rs - δ) R' :=
      hglue (a₁ := -Rs - δ) (a₂ := -R') (b₁ := -Rs + δ) (b₂ := R')
        (by linarith) (by linarith) (by linarith)
        (hmono (by linarith) (by linarith) (by linarith) hQ₁) hR'S.2
    have hright : Q (-Rs - δ) (Rs + δ) :=
      hglue (a₁ := -Rs - δ) (a₂ := Rs - δ) (b₁ := R') (b₂ := Rs + δ)
        (by linarith) (by linarith) (by linarith) hleft
        (hmono (by linarith) (by linarith) (by linarith) hQ₂)
    have hRs_le : Rs + δ ≤ Rs := le_csSup hbdd ⟨by linarith, by
      rw [show -(Rs + δ) = -Rs - δ by ring]
      exact hright⟩
    linarith
  intro N
  obtain ⟨R, hRS, hgt⟩ := not_bddAbove_iff.mp hnot_bdd ((N : ℝ) + 1)
  exact hmono (by linarith) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N]) hRS.2

end

section AnalyticHelpers
private lemma analyticAt_comp_ofReal_sub {f : ℂ → ℂ} {t₀ t : ℝ}
    (hf : AnalyticAt ℂ f ((t - t₀ : ℝ) : ℂ)) : AnalyticAt ℝ (fun s : ℝ ↦ f ((s - t₀ : ℝ) : ℂ)) t :=
  hf.restrictScalars.comp_of_eq ((Complex.ofRealCLM.analyticAt (t - t₀)).comp_of_eq
    (analyticAt_id.sub analyticAt_const) rfl) rfl
private lemma Ioo_pos_mem_ball_compl_zero {s r : ℝ} (hs : s ∈ Set.Ioo 0 r) :
    (s : ℂ) ∈ Metric.ball (0 : ℂ) r \ {(0 : ℂ)} :=
  ⟨ofReal_mem_ball_zero (by rw [abs_of_pos hs.1]; exact hs.2), Complex.ofReal_ne_zero.mpr hs.1.ne'⟩
private lemma sub_mem_Ioo_iff {t t₀ r : ℝ} :
    t - t₀ ∈ Set.Ioo (-r) r ↔ t ∈ Set.Ioo (t₀ - r) (t₀ + r) :=
  ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩, fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
private lemma tendsto_add_div_nat_add_two (c δ : ℝ) :
    Tendsto (fun n : ℕ ↦ c + δ / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 c) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))
private lemma div_nat_add_two_lt {d : ℝ} (hd : 0 < d) (n : ℕ) : d / ((n + 2 : ℕ) : ℝ) < d :=
  div_lt_self hd (by exact_mod_cast (by omega : 1 < n + 2))
private lemma analyticOnNhd_eq_zero_of_seq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {U : Set 𝕜} {g : 𝕜 → E} {c : 𝕜}
    (hU : IsPreconnected U) (hc : c ∈ U) (hg : AnalyticOnNhd 𝕜 g U) {u : ℕ → 𝕜}
    (huc : ∀ n, u n ≠ c) (hutend : Tendsto u atTop (𝓝 c))
    (hzero : ∀ N : ℕ, ∃ n ≥ N, g (u n) = 0) : ∀ z ∈ U, g z = 0 := fun z hz ↦
  hg.eqOn_zero_of_preconnected_of_mem_closure hU hc (Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hutend ε hε
    obtain ⟨n, hnN, hgn⟩ := hzero N
    exact ⟨u n, ⟨hgn, huc n⟩, by simpa [dist_comm] using hN n hnN⟩) hz
private lemma analyticOnNhd_Ioo_eq_of_subseq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g₁ g₂ : ℝ → F} {a b c δ : ℝ}
    (hg₁ : AnalyticOnNhd ℝ g₁ (Set.Ioo a b)) (hg₂ : AnalyticOnNhd ℝ g₂ (Set.Ioo a b))
    (hc : c ∈ Set.Ioo a b) (hδ : 0 < δ) {P : ℕ → Prop} (hP : ∀ N : ℕ, ∃ n ≥ N, P n)
    (heq : ∀ n : ℕ, P n → g₁ (c + min (b - c) δ / ((n + 2 : ℕ) : ℝ)) =
      g₂ (c + min (b - c) δ / ((n + 2 : ℕ) : ℝ))) : ∀ t ∈ Set.Ioo a b, g₁ t = g₂ t := fun t ht ↦
  sub_eq_zero.mp <| analyticOnNhd_eq_zero_of_seq (convex_Ioo a b).isPreconnected hc (hg₁.sub hg₂)
    (fun _ ↦ ne_of_gt (lt_add_of_pos_right c (div_pos (lt_min (sub_pos.mpr hc.2) hδ)
      (by positivity)))) (tendsto_add_div_nat_add_two c _)
    (fun N ↦ let ⟨n, hn, hPn⟩ := hP N; ⟨n, hn, sub_eq_zero.mpr (heq n hPn)⟩) t ht
private lemma analyticOnNhd_Ioo_eq_zero_of_right_Ioo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {a b c δ : ℝ}
    (hg : AnalyticOnNhd ℝ g (Set.Ioo a b)) (hc : c ∈ Set.Ioo a b) (hδ : 0 < δ)
    (hzero : ∀ t : ℝ, c < t → t < c + δ → t < b → g t = 0) : ∀ t ∈ Set.Ioo a b, g t = 0 :=
  analyticOnNhd_Ioo_eq_of_subseq hg analyticOnNhd_const hc hδ (fun N ↦ ⟨N, le_rfl, trivial⟩)
    fun n _ ↦ have := div_nat_add_two_lt (lt_min (sub_pos.mpr hc.2) hδ) n; hzero _
      (lt_add_of_pos_right c (div_pos (lt_min (sub_pos.mpr hc.2) hδ) (by positivity)))
      (by linarith [min_le_right (b - c) δ]) (by linarith [min_le_left (b - c) δ])
private lemma analyticOnNhd_ball_im_eq_zero_of_Ioo {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (hzero : ∀ y : ℝ, 0 < y → y < r → (f (y : ℂ)).im = 0) :
    ∀ x ∈ Set.Ioo (-r) r, (f (x : ℂ)).im = 0 :=
  analyticOnNhd_Ioo_eq_zero_of_right_Ioo (c := 0) (δ := r) (fun y hy ↦ (Complex.imCLM.analyticAt
    _).comp (analyticAt_ofReal_comp (hf (y : ℂ) (ofReal_mem_ball_zero (abs_lt.mpr hy)))))
    ⟨neg_lt_zero.mpr hr, hr⟩ hr fun y hy0 hyr _ ↦ hzero y hy0 (by linarith)
private lemma analyticOnNhd_finset_prod_poly_coeff {ι : Type*} (S : Finset ι) {U : Set ℂ}
    {F : ι → ℂ → ℂ[X]} (hF : ∀ i ∈ S, ∀ k : ℕ, AnalyticOnNhd ℂ (fun z ↦ (F i z).coeff k) U) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (fun z ↦ (∏ i ∈ S, F i z).coeff k) U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro k z _; simp only [Finset.prod_empty, coeff_one]; split_ifs <;> exact analyticAt_const
  | insert a s ha ih =>
      intro k z hz; simpa only [Finset.prod_insert ha, coeff_mul] using
        Finset.analyticAt_fun_sum _ fun ab _ ↦
          (hF a (Finset.mem_insert_self a s) ab.1 z hz).fun_mul
            (ih (fun i hi m ↦ hF i (Finset.mem_insert_of_mem hi) m) ab.2 z hz)
private lemma analyticOnNhd_charpoly_coeff {d : ℕ} {U : Set ℂ} {M : ℂ → Mat d}
    (hM : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ M z i j) U) (k : ℕ) :
    AnalyticOnNhd ℂ (fun z ↦ (M z).charpoly.coeff k) U := by
  classical
  have hsum : ∀ (S : Finset (Equiv.Perm (Fin d))) (g : Equiv.Perm (Fin d) → ℂ[X]),
      (∑ σ ∈ S, g σ).coeff k = ∑ σ ∈ S, (g σ).coeff k := fun S g ↦ by
    induction S using Finset.induction_on with | empty => simp | insert _ _ hσ _ => simp [hσ]
  intro z hz
  simp only [Matrix.charpoly, Matrix.det_apply, hsum, Units.smul_def]
  refine Finset.analyticAt_fun_sum _ fun (σ : Equiv.Perm (Fin d)) _ ↦ ?_
  have hprod := analyticOnNhd_finset_prod_poly_coeff Finset.univ (fun j _ m w hw ↦ by
    have hc : (fun u ↦ (Matrix.charmatrix (M u) (σ j) j).coeff m) = fun u ↦
        (if σ j = j ∧ m = 1 then (1 : ℂ) else 0) - if m = 0 then M u (σ j) j else 0 := by
      funext u; simp only [Matrix.charmatrix_apply, coeff_sub, coeff_C, Matrix.diagonal_apply]
      by_cases hdj : σ j = j
      · simp only [hdj, ↓reduceIte, true_and]; rcases m with _ | _ | m' <;> simp [coeff_X]
      · simp only [hdj, ↓reduceIte, false_and]; split_ifs <;> rfl
    rw [hc]; refine analyticAt_const.sub ?_; rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hM (σ j) j w hw
    · simp [hm0, analyticAt_const]) k z hz
  have hrew : (fun u ↦ (((Equiv.Perm.sign σ : ℤ) •
      ∏ j : Fin d, Matrix.charmatrix (M u) (σ j) j).coeff k)) =
      fun u ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ j : Fin d, Matrix.charmatrix (M u) (σ j) j).coeff k := by
    funext u; simp [zsmul_eq_mul]
  rw [hrew]
  exact analyticAt_const.fun_mul hprod
private lemma exists_analyticAt_of_meromorphicAt_of_bdd_Ioo {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    {r C : ℝ} (hr : 0 < r) (hbdd : ∀ s : ℝ, 0 < s → s < r → ‖f (s : ℂ)‖ ≤ C) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝[≠] 0] g := by
  refine hf.meromorphicOrderAt_nonneg_iff.mp ?_; by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg hlt)).eventually (Filter.eventually_gt_atTop C)))
  set s : ℝ := min r δ / 2; have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_lt : s < min r δ := div_lt_self (lt_min hr hδ) one_lt_two
  exact not_lt_of_ge (hbdd s hs_pos (hs_lt.trans_le (min_le_left r δ)))
    (hδ_sub (ofReal_mem_ball_zero (lt_of_lt_of_le (by rw [abs_of_pos hs_pos]; exact hs_lt)
      (min_le_right r δ))) (Complex.ofReal_ne_zero.mpr hs_pos.ne'))
public section
/-- Two entrywise complex-analytic matrix maps on `Metric.ball c r` that agree on the real
segment `(c, c + r)` agree on the entire disk `Metric.ball c r`. -/
lemma analyticOnNhd_ball_mat_eq_of_Ioo {d : ℕ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {F G : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hF : ∀ a b, AnalyticOnNhd ℂ (fun z ↦ F z a b) (Metric.ball c r))
    (hG : ∀ a b, AnalyticOnNhd ℂ (fun z ↦ G z a b) (Metric.ball c r))
    (heq : ∀ s : ℝ, 0 < s → s < r → F (c + (s : ℂ)) = G (c + (s : ℂ))) :
    ∀ z ∈ Metric.ball c r, F z = G z := fun z hz ↦ Matrix.ext fun a b ↦
  sub_eq_zero.mp (analyticOnNhd_eq_zero_of_seq (convex_ball c r).isPreconnected
    (Metric.mem_ball_self hr) (fun w hw ↦ (hF a b w hw).sub (hG a b w hw))
    (u := fun n : ℕ ↦ c + ((r / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ))
    (fun n h0 ↦ absurd (Complex.ofReal_eq_zero.mp (add_eq_left.mp h0))
      (div_ne_zero hr.ne' (by positivity))) (by simpa using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_add_div_nat_add_two (0 : ℝ) r)).const_add c)
    (fun N ↦ ⟨N, le_rfl, sub_eq_zero.mpr (congrFun (congrFun
      (heq _ (by positivity) (div_nat_add_two_lt hr N)) a) b)⟩) z hz)
end
private lemma exists_inf_fiber_gt {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ l : α, ∀ N : ℕ, ∃ n : ℕ, f n = l ∧ N ≤ n := by
  obtain ⟨l, hl⟩ := Finite.exists_infinite_fiber f; exact ⟨l, fun N ↦ by_contra fun hn ↦
    hl.not_finite ((Set.finite_lt_nat N).subset fun n h ↦ by push Not at hn; exact hn n h)⟩
private lemma eventually_pairwise_ne_of_analyticOnNhd
    {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Finite ι]
    {U : Set 𝕜} (hU : IsPreconnected U) {c : 𝕜} (hc : c ∈ U) {f : ι → 𝕜 → E}
    (hf : ∀ i, AnalyticOnNhd 𝕜 (f i) U) (hne : ∀ i j, i ≠ j → ¬ ∀ z ∈ U, f i z = f j z) :
    ∀ᶠ z in 𝓝[≠] c, ∀ i j, i ≠ j → f i z ≠ f j z := by
  classical
  refine (Filter.eventually_all.mpr fun p : ι × ι ↦
    show ∀ᶠ z in 𝓝[≠] c, p.1 ≠ p.2 → f p.1 z ≠ f p.2 z from ?_).mono fun z hz i j hij ↦
      hz (i, j) hij
  by_cases hij : p.1 = p.2; · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
  · have han := (hf p.1).sub (hf p.2); exact ((han c hc).eventually_eq_zero_or_eventually_ne_zero
      |>.resolve_left fun h0 ↦ hne p.1 p.2 hij fun z hz ↦ sub_eq_zero.mp
        (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hc h0 hz)).mono
      fun z hz _ ↦ sub_ne_zero.mp hz
end AnalyticHelpers

/-! ### Root-of-Unity Invariant Holomorphic Descent -/

section ZetaDescent
private def rootOfUnityZeta (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
private lemma norm_rootOfUnityZeta (M : ℕ) : ‖rootOfUnityZeta M‖ = 1 := by
  rw [rootOfUnityZeta, show 2 * (Real.pi : ℂ) * Complex.I / (M : ℂ) =
    ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma rootOfUnityZeta_pow_eq_one {M : ℕ} (hM : 1 ≤ M) : rootOfUnityZeta M ^ M = 1 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [rootOfUnityZeta,
    ← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) =
      2 * Real.pi * Complex.I by field_simp [hM0], Complex.exp_two_pi_mul_I]
private lemma rpow_one_div_nat_lt {x r : ℝ} (hx0 : 0 ≤ x) (hr0 : 0 ≤ r) {M : ℕ} (hM : 1 ≤ M)
    (hx : x < r ^ M) : x ^ (1 / (M : ℝ)) < r := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  calc x ^ (1 / (M : ℝ)) < (r ^ M) ^ (1 / (M : ℝ)) := Real.rpow_lt_rpow hx0 hx (one_div_pos.mpr
    hM_pos)
    _ = r := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]; simp [hM_pos.ne']
private lemma rootOfUnityZeta_zpow_mul_eq {f : ℂ → ℂ} {r : ℝ} {M : ℕ}
    (hf : ∀ s ∈ Metric.ball (0 : ℂ) r, f (rootOfUnityZeta M * s) = f s) :
    ∀ (n : ℤ) {s : ℂ}, s ∈ Metric.ball (0 : ℂ) r → f (rootOfUnityZeta M ^ n * s) = f s := by
  have hζ_norm := norm_rootOfUnityZeta M
  have hζ_ne : rootOfUnityZeta M ≠ 0 := by simp [rootOfUnityZeta, Complex.exp_ne_zero]
  intro n; induction n using Int.induction_on with
  | zero => intro s _; simp
  | succ m ih =>
      intro s hs; rw [zpow_add_one₀ hζ_ne, mul_comm _ (rootOfUnityZeta M), mul_assoc]
      refine hf _ ?_ |>.trans (ih hs)
      rw [mem_ball_zero_iff, norm_mul, norm_zpow, hζ_norm, one_zpow, one_mul]
      exact mem_ball_zero_iff.mp hs
  | pred m ih =>
      intro s hs; rw [sub_eq_add_neg, zpow_add₀ hζ_ne, zpow_neg_one,
        mul_comm _ (rootOfUnityZeta M)⁻¹, mul_assoc]
      have h1 := hf ((rootOfUnityZeta M)⁻¹ * (rootOfUnityZeta M ^ (-(m : ℤ)) * s)) (by
        rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_mul, norm_zpow, hζ_norm, inv_one,
          one_zpow, one_mul, one_mul]
        exact mem_ball_zero_iff.mp hs)
      rw [mul_inv_cancel_left₀ hζ_ne] at h1; exact h1.symm.trans (ih hs)
private lemma norm_exp_log_div_nat {z : ℂ} (hz : z ≠ 0) (M : ℕ) :
    ‖Complex.exp (Complex.log z / (M : ℂ))‖ = ‖z‖ ^ (1 / (M : ℝ)) := by
  rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]; ring_nf
private lemma exp_log_div_nat_pow {z : ℂ} (hz : z ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    (Complex.exp (Complex.log z / (M : ℂ))) ^ M = z := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (Complex.log z / (M : ℂ)) = Complex.log z by
    field_simp [hM0], Complex.exp_log hz]
private lemma exp_log_div_nat_eq_zpow_mul {M : ℕ} (hM : 1 ≤ M) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hwz : w ^ M = z) :
    ∃ n : ℤ, Complex.exp (Complex.log z / (M : ℂ)) = rootOfUnityZeta M ^ n * w := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (by
    rw [Complex.exp_nat_mul, exp_log_div_nat_pow hz hM, Complex.exp_nat_mul, Complex.exp_log hw,
      hwz] :
    Complex.exp ((M : ℂ) * (Complex.log z / (M : ℂ))) = Complex.exp ((M : ℂ) * Complex.log w))
  refine ⟨n, ?_⟩; rw [show Complex.log z / (M : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) + Complex.log w by
      apply mul_left_cancel₀ hM0; linear_combination hn + (by field_simp [hM0]; ring :
        (M : ℂ) * Complex.log w + (n : ℂ) * (2 * Real.pi * Complex.I) =
          (M : ℂ) * ((n : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) + Complex.log w)),
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_log hw, rootOfUnityZeta]
private def descendZeta (f : ℂ → ℂ) (M : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then f 0 else f (Complex.exp (Complex.log z / (M : ℂ)))
private lemma descendZeta_pow {f : ℂ → ℂ} {r : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hf : ∀ s ∈ Metric.ball (0 : ℂ) r, f (rootOfUnityZeta M * s) = f s)
    {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) r) : descendZeta f M (s ^ M) = f s := by
  rcases eq_or_ne s 0 with rfl | hs0; · simp [descendZeta, zero_pow (by omega : M ≠ 0)]
  · obtain ⟨n, hn⟩ := exp_log_div_nat_eq_zpow_mul hM (pow_ne_zero M hs0) hs0 rfl
    simp only [descendZeta, pow_ne_zero M hs0, ↓reduceIte, hn]; exact rootOfUnityZeta_zpow_mul_eq
      hf n hs
private lemma analyticOnNhd_descendZeta {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {M : ℕ} (hM : 1 ≤ M)
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (hf_inv : ∀ s ∈ Metric.ball (0 : ℂ) r, f (rootOfUnityZeta M * s) = f s) :
    AnalyticOnNhd ℂ (descendZeta f M) (Metric.ball 0 (r ^ M)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfrom_root : ∀ {z₀ : ℂ} {w : ℂ → ℂ}, z₀ ≠ 0 → AnalyticAt ℂ w z₀ →
      w z₀ ∈ Metric.ball (0 : ℂ) r → (∀ z : ℂ, z ≠ 0 → (w z) ^ M = z) →
      DifferentiableWithinAt ℂ (descendZeta f M) (Metric.ball 0 (r ^ M) \ {0}) z₀ :=
    fun {z₀ w} hz₀_ne hw_an hw_mem hw_pow ↦
      ((hf_an (w z₀) hw_mem).comp hw_an |>.differentiableAt.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hz₀_ne,
          hw_an.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hw_mem)] with z hz hwz
        simp only [descendZeta, hz, ↓reduceIte]; by_cases hwz0 : w z = 0
        · exact absurd ((hw_pow z hz).symm.trans (by rw [hwz0, zero_pow (by omega : M ≠ 0)])) hz
        · obtain ⟨n, hn⟩ := exp_log_div_nat_eq_zpow_mul hM hz hwz0 (hw_pow z hz)
          exact (congrArg f hn).trans (rootOfUnityZeta_zpow_mul_eq hf_inv n
            hwz))).differentiableWithinAt
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.ball_mem_nhds 0 (pow_pos hr M))]
  refine ⟨fun z₀ hz₀ ↦ ?_, ?_⟩
  · have hrad : ‖z₀‖ ^ (1 / (M : ℝ)) < r :=
      rpow_one_div_nat_lt (norm_nonneg _) hr.le hM (mem_ball_zero_iff.mp hz₀.1)
    by_cases hslit : z₀ ∈ Complex.slitPlane
    · exact hfrom_root hz₀.2 (((analyticAt_clog hslit).div analyticAt_const hM0).cexp)
        (by dsimp only [Function.comp_apply, Pi.div_apply]
            rwa [mem_ball_zero_iff, norm_exp_log_div_nat hz₀.2 M])
        (fun z hz ↦ exp_log_div_nat_pow hz hM)
    · have hneg_slit : -z₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢; push Not at hslit
        exact Or.inl (neg_pos.mpr (lt_of_le_of_ne hslit.1 fun h0 ↦ hz₀.2 (Complex.ext h0 hslit.2)))
      refine @hfrom_root z₀ (fun z ↦ Complex.exp ((Real.pi : ℂ) * Complex.I / (M : ℂ) +
          Complex.log (-z) / (M : ℂ))) hz₀.2 ((analyticAt_const.add (((analyticAt_clog
            hneg_slit).comp analyticAt_id.neg).div analyticAt_const hM0)).cexp) ?_ (fun z hz ↦ ?_)
      · rw [mem_ball_zero_iff, Complex.exp_add, norm_mul,
          show (Real.pi : ℂ) * Complex.I / (M : ℂ) = ((Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_exp_log_div_nat (neg_ne_zero.mpr hz₀.2) M, norm_neg]; exact hrad
      · rw [← Complex.exp_nat_mul, show (M : ℂ) * (Real.pi * Complex.I / (M : ℂ) +
            Complex.log (-z) / (M : ℂ)) = Real.pi * Complex.I + Complex.log (-z) by
            field_simp [hM0], Complex.exp_add, Complex.exp_pi_mul_I,
          Complex.exp_log (neg_ne_zero.mpr hz)]; ring
  · rw [Metric.continuousAt_iff]; intro ε hε; obtain ⟨δ, hδ, hδ_f⟩ := Metric.continuousAt_iff.mp
      (hf_an 0 (Metric.mem_ball_self hr)).continuousAt ε hε
    set δ' : ℝ := min δ (r / 2); have hδ' : 0 < δ' := lt_min hδ (half_pos hr)
    refine ⟨δ' ^ M, pow_pos hδ' M, fun z hz ↦ ?_⟩
    simp only [descendZeta, ↓reduceIte]; split_ifs with hz0; · simpa [hz0] using hε
    · refine hδ_f ?_; rw [dist_zero_right] at hz ⊢; rw [norm_exp_log_div_nat hz0 M]
      exact (rpow_one_div_nat_lt (norm_nonneg _) hδ'.le hM hz).trans_le (min_le_left _ _)
end ZetaDescent

/-! ### Local Spectral Decomposition via Puiseux Parameterization and Lagrange Projectors -/

section LocalSpectralDecomp

public section
/-- Real-analytic spectral decomposition data for a real-analytic Hermitian matrix family
`H : ℝ → Matrix (Fin d) (Fin d) ℂ` on a subset `S : Set ℝ`. -/
structure SpectralDecomp {d : ℕ} (H : ℝ → Matrix (Fin d) (Fin d) ℂ) (S : Set ℝ) where
  /-- Number of distinct analytic eigenvalue branches. -/
  k : ℕ
  /-- At least one eigenvalue branch exists when `1 ≤ d`. -/
  hk : 1 ≤ k
  /-- Analytic orthogonal eigenprojectors onto each branch eigenspace. -/
  P : Fin k → ℝ → Matrix (Fin d) (Fin d) ℂ
  /-- Analytic real eigenvalue functions along `S`. -/
  lam : Fin k → ℝ → ℝ
  /-- Entrywise real-analyticity of the eigenprojectors on `S`. -/
  P_an : ∀ j a b, AnalyticOnNhd ℝ (fun t ↦ P j t a b) S
  /-- Real-analyticity of each eigenvalue branch on `S`. -/
  lam_an : ∀ j, AnalyticOnNhd ℝ (lam j) S
  /-- Idempotence of each eigenprojector on `S`. -/
  idem : ∀ j, ∀ t ∈ S, P j t * P j t = P j t
  /-- Self-adjointness of each eigenprojector on `S`. -/
  herm : ∀ j, ∀ t ∈ S, (P j t).IsHermitian
  /-- Mutual orthogonality of distinct eigenprojectors on `S`. -/
  orth : ∀ j l, j ≠ l → ∀ t ∈ S, P j t * P l t = 0
  /-- Resolution of the identity across all branches on `S`. -/
  sum_one : ∀ t ∈ S, ∑ j : Fin k, P j t = 1
  /-- Eigenvalue relation `H t * P j t = lam j t • P j t` on `S`. -/
  eig : ∀ j, ∀ t ∈ S, H t * P j t = (lam j t : ℂ) • P j t
  /-- Non-vanishing of each eigenprojector on `S`. -/
  ne_zero : ∀ j, ∀ t ∈ S, P j t ≠ 0
  /-- Distinct branches take distinct values somewhere on `S`. -/
  distinct : ∀ j l, j ≠ l → ∃ t ∈ S, lam j t ≠ lam l t
  /-- Preservation of real-valued entries when `H t` has real entries on `S`. -/
  real_entries : (∀ t ∈ S, ∀ a b, (H t a b).im = 0) →
    ∀ j, ∀ t ∈ S, ∀ a b, (P j t a b).im = 0
end

private lemma list_prod_matrix_im_zero {d : ℕ} (L : List (Mat d))
    (hL : ∀ M ∈ L, ∀ p q, (M p q).im = 0) : ∀ p q, (L.prod p q).im = 0 := by
  induction L with
  | nil => intro p q; simp [List.prod_nil, Matrix.one_apply, apply_ite]
  | cons M L ih =>
      intro p q; simp only [List.prod_cons, Matrix.mul_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun u _ ↦ by rw [Complex.mul_im, hL M List.mem_cons_self p u,
        ih (fun N hN ↦ hL N (List.mem_cons_of_mem _ hN)) u q]; ring
private lemma exists_distinct_puiseux_branches {d : ℕ} (hd : 1 ≤ d)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (H : ℂ → Mat d)
    (hH_an : ∀ a b, AnalyticOnNhd ℂ (fun z ↦ H z a b) (Metric.ball 0 ρ₀)) :
    ∃ (k M : ℕ) (r₁ : ℝ) (μ : Fin k → ℂ → ℂ),
      1 ≤ k ∧ 1 ≤ M ∧ 0 < r₁ ∧ r₁ ^ M ≤ ρ₀ ∧
      (∀ j, AnalyticOnNhd ℂ (μ j) (Metric.ball 0 r₁)) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r₁, ∀ w : ℂ,
        (H (s ^ M)).charpoly.eval w = 0 ↔ ∃ j : Fin k, w = μ j s) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r₁ \ {(0 : ℂ)}, ∀ j l : Fin k, j ≠ l → μ j s ≠ μ l s) := by
  classical
  obtain ⟨m, r, η, _, _, hr, hr_pow, hη_an, hη_roots⟩ := Complex.exists_puiseux_branches hd hρ₀
    (fun i ↦ analyticOnNhd_charpoly_coeff hH_an i.1)
  let sameBr : Fin m → Fin m → Prop := fun i j ↦ ∀ s ∈ Metric.ball (0 : ℂ) r, η i s = η j s
  let rep : Fin m → Fin m := fun i ↦ Finset.min' (Finset.univ.filter (sameBr i))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun _ _ ↦ rfl⟩⟩
  have hrep_same : ∀ i, sameBr i (rep i) :=
    fun i ↦ (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (sameBr i)) _)).2
  have hrep_eq : ∀ {i j}, sameBr i j → rep i = rep j := fun {i j} hij ↦ by
    have hfilt : Finset.univ.filter (sameBr i) = Finset.univ.filter (sameBr j) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hil s hs ↦ (hij s hs).symm.trans (hil s hs),
        fun hjl s hs ↦ (hij s hs).trans (hjl s hs)⟩
    simp only [rep, hfilt]
  let S : Finset (Fin m) := Finset.univ.image rep
  let eS : Fin S.card ≃ S := S.equivFin.symm; let μ : Fin S.card → ℂ → ℂ := fun j s ↦ η (eS j).1 s
  obtain ⟨r₁', hr₁', hr₁_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr))
      (eventually_pairwise_ne_of_analyticOnNhd (convex_ball 0 r).isPreconnected
        (Metric.mem_ball_self hr) (fun j ↦ hη_an (eS j).1) fun j l hjl heq ↦ hjl <| by
          obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (eS j).2
          obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (eS l).2; refine eS.injective (Subtype.ext ?_)
          exact (hi₁ ▸ hrep_eq (hrep_same i₁)).trans
            ((hrep_eq heq).trans (hi₂ ▸ hrep_eq (hrep_same i₂)).symm))))
  set r₁ : ℝ := min r₁' r; have hr₁ : 0 < r₁ := lt_min hr₁' hr
  have hr₁_ball : ∀ {s : ℂ}, s ∈ Metric.ball (0 : ℂ) r₁ → s ∈ Metric.ball (0 : ℂ) r :=
    fun {s} hs ↦ Metric.ball_subset_ball (min_le_right _ _) hs
  refine ⟨S.card, m.factorial, r₁, μ,
    Finset.card_pos.mpr ⟨rep ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    Nat.factorial_pos m, hr₁,
    (pow_le_pow_left₀ hr₁.le (min_le_right _ _) m.factorial).trans hr_pow,
    fun j s hs ↦ hη_an (eS j).1 s (hr₁_ball hs), fun s hs w ↦ ?_,
    fun s hs j l hjl ↦ (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hs.1) hs.2).2 j l hjl⟩
  rw [← TauCeti.Polynomial.monicOfCoeff_coeff (Matrix.charpoly_monic (H (s ^ m.factorial)))
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]), hη_roots s (hr₁_ball hs) w]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨eS.symm ⟨rep i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, by
      dsimp only [μ]; rw [Equiv.apply_symm_apply]; exact hi.trans (hrep_same i s (hr₁_ball hs))⟩,
    fun ⟨j, hj⟩ ↦ ⟨(eS j).1, hj⟩⟩
private lemma exists_local_spectralDecomp {d : ℕ} (hd : 1 ≤ d)
    {H : ℝ → Mat d} (hH_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H t a b) Set.univ)
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian) (t₀ : ℝ) :
    ∃ ρ > 0, Nonempty (SpectralDecomp H (Set.Ioo (t₀ - ρ) (t₀ + ρ))) := by
  classical
  choose Ge hGe_an hGe_ev using
    fun a b ↦ exists_complex_extension_real_analytic (hH_an a b t₀ trivial)
  obtain ⟨r₁', hr₁', hr₁'_an⟩ := exists_ball_of_eventually_finite (c := (t₀ : ℂ))
    fun p : Fin d × Fin d ↦ (hGe_an p.1 p.2).eventually_analyticAt
  obtain ⟨r₂', hr₂', hr₂'_eq⟩ := exists_ball_of_eventually_finite (c := t₀)
    fun p : Fin d × Fin d ↦ hGe_ev p.1 p.2
  set ρ₀ : ℝ := min r₁' r₂'; have hρ₀ : 0 < ρ₀ := lt_min hr₁' hr₂'
  let H_C : ℂ → Mat d := fun z a b ↦ Ge a b ((t₀ : ℂ) + z)
  have hH_C_an : ∀ a b, AnalyticOnNhd ℂ (fun z ↦ H_C z a b) (Metric.ball 0 ρ₀) :=
    fun a b z hz ↦ (hr₁'_an (z := (t₀ : ℂ) + z) (by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)) (a, b)).comp_of_eq
      (analyticAt_const.add analyticAt_id) rfl
  have hH_C_eq : ∀ x ∈ Set.Ioo (-ρ₀) ρ₀, H_C (x : ℂ) = H (t₀ + x) := fun x hx ↦ Matrix.ext
    fun a b ↦ by
      have hx' : t₀ + x ∈ Metric.ball t₀ r₂' := Metric.mem_ball.mpr (by
        rw [Real.dist_eq, add_sub_cancel_left]; exact (abs_lt.mpr hx).trans_le (min_le_right _ _))
      simpa [H_C, ← Complex.ofReal_add] using hr₂'_eq (z := t₀ + x) hx' (a, b)
  obtain ⟨k, M, r₁, μ, hk, hM, hr₁, hr₁_pow, hμ_an, hμ_roots, hμ_distinct⟩ :=
    exists_distinct_puiseux_branches hd hρ₀ H_C hH_C_an
  have hpow_ball : ∀ {s : ℂ}, s ∈ Metric.ball (0 : ℂ) r₁ → s ^ M ∈ Metric.ball (0 : ℂ) ρ₀ :=
    fun hs ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      exact (pow_lt_pow_left₀ (mem_ball_zero_iff.mp hs) (norm_nonneg _)
        (by omega : M ≠ 0)).trans_le hr₁_pow
  have hpow_Ioo : ∀ {s : ℝ}, s ∈ Set.Ioo 0 r₁ → s ^ M ∈ Set.Ioo (-ρ₀) ρ₀ := fun hs ↦
    ⟨by linarith [pow_pos hs.1 M],
      (pow_lt_pow_left₀ hs.2 hs.1.le (by omega : M ≠ 0)).trans_le hr₁_pow⟩
  let others : Fin k → List (Fin k) := fun j ↦ (List.finRange k).filter (· ≠ j)
  let P_lag : Fin k → ℂ → Mat d := fun j s ↦
    ((others j).map fun l ↦ (μ j s - μ l s)⁻¹ • (H_C (s ^ M) - μ l s • 1)).prod
  have hP_lag_real_spec : ∀ {s : ℝ}, s ∈ Set.Ioo 0 r₁ →
      (∀ j, P_lag j (s : ℂ) * P_lag j (s : ℂ) = P_lag j (s : ℂ)) ∧
      (∀ j, (P_lag j (s : ℂ)).IsHermitian) ∧
      (∀ j l, j ≠ l → P_lag j (s : ℂ) * P_lag l (s : ℂ) = 0) ∧ (∑ j : Fin k, P_lag j (s : ℂ) = 1) ∧
      (∀ j, H_C ((s : ℂ) ^ M) * P_lag j (s : ℂ) = μ j (s : ℂ) • P_lag j (s : ℂ)) ∧
      (∀ j a b, ‖P_lag j (s : ℂ) a b‖ ≤ 1) ∧ (∀ j, 1 ≤ (Matrix.trace (P_lag j (s : ℂ))).re) := by
    intro s hs
    have hAs : (H_C ((s : ℂ) ^ M)).IsHermitian := by
      rw [← Complex.ofReal_pow, hH_C_eq _ (hpow_Ioo hs)]; exact hH_herm (t₀ + s ^ M)
    set α := Matrix.IsHermitian.eigenvalues hAs
    let φ := Unitary.conjStarAlgAut ℂ (Mat d) (Matrix.IsHermitian.eigenvectorUnitary hAs)
    have hH_diag : H_C ((s : ℂ) ^ M) = φ (Matrix.diagonal fun a ↦ (α a : ℂ)) :=
      Matrix.IsHermitian.spectral_theorem hAs
    choose idx hidx_eq using fun a : Fin d ↦ (hμ_roots (s : ℂ)
      (Ioo_pos_mem_ball_compl_zero hs).1 (α a : ℂ)).mp <| by
      rw [Matrix.IsHermitian.charpoly_eq hAs, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [α])
    let D : Fin k → Mat d := fun j ↦ Matrix.diagonal fun a ↦ if idx a = j then (1 : ℂ) else 0
    have hD_mul : ∀ j l, D j * D l = if j = l then D j else 0 := fun j l ↦ by
      ext a c; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp_all
    have hP_diag : ∀ j : Fin k, P_lag j (s : ℂ) = φ (D j) := fun j ↦ by
      dsimp only [P_lag, D]; rw [show ((others j).map fun l ↦ (μ j (s : ℂ) - μ l (s : ℂ))⁻¹ •
            (H_C ((s : ℂ) ^ M) - μ l (s : ℂ) • 1)) = ((others j).map fun l ↦ (μ j (s : ℂ) -
              μ l (s : ℂ))⁻¹ • (Matrix.diagonal (fun a ↦ (α a : ℂ)) - μ l (s : ℂ) • 1)).map φ by
          rw [List.map_map]; exact List.map_congr_left fun l _ ↦ by simp [← hH_diag],
        ← map_list_prod φ]
      congr 1
      rw [show ∀ L : List (Fin k), (L.map fun l ↦ (μ j (s : ℂ) - μ l (s : ℂ))⁻¹ •
            (Matrix.diagonal (fun a ↦ (α a : ℂ)) - μ l (s : ℂ) • 1)).prod = Matrix.diagonal
          fun a ↦ (L.map fun l ↦ (μ j (s : ℂ) - μ l (s : ℂ))⁻¹ * ((α a : ℂ) - μ l (s : ℂ))).prod by
        intro L
        induction L with
        | nil => ext a c; simp [Matrix.one_apply, Matrix.diagonal_apply]
        | cons l L ih =>
            rw [List.map_cons, List.prod_cons, ih]; ext a c
            simp only [Matrix.diagonal_apply]; split_ifs with hac <;> simp [hac, mul_assoc]]
      ext a c; simp only [Matrix.diagonal_apply]; split_ifs with hac hij
      · subst hac hij; refine List.prod_eq_one fun x hx ↦ ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx; rw [hidx_eq a]
        have hne_lj : l ≠ idx a := by
          simp only [others, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hl
          exact hl
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (hμ_distinct (s : ℂ)
          (Ioo_pos_mem_ball_compl_zero hs) (idx a) l hne_lj.symm))
      · refine List.prod_eq_zero (List.mem_map.mpr ⟨idx a, by simp [others, hij], ?_⟩)
        rw [hidx_eq a, sub_self, mul_zero]
      · rfl
    have hidem : ∀ j, P_lag j (s : ℂ) * P_lag j (s : ℂ) = P_lag j (s : ℂ) :=
      fun j ↦ by simp [hP_diag, ← map_mul, hD_mul]
    have hherm : ∀ j, (P_lag j (s : ℂ)).IsHermitian := fun j ↦ by
      rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, hP_diag j, ← map_star]
      congr 1; ext a c; by_cases hac : a = c <;> simp [D, hac, eq_comm]
    have hsum1 : ∑ j : Fin k, P_lag j (s : ℂ) = 1 := by
      simp_rw [hP_diag]; rw [← map_sum, ← map_one φ]; congr 1; ext a c
      simp [D, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    refine ⟨hidem, hherm, fun j l hjl ↦ by simp [hP_diag, ← map_mul, hD_mul, hjl], hsum1,
      fun j ↦ by rw [hH_diag, hP_diag j, ← map_mul, ← map_smul]; congr 1; ext a c
                 simp only [D, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
                   Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> simp_all,
      fun j a c ↦ ?_, fun j ↦ ?_⟩
    · have hdiag : ∀ l, (P_lag l (s : ℂ) c c).re = ∑ p : Fin d, ‖P_lag l (s : ℂ) p c‖ ^ 2 :=
        fun l ↦ by
          rw [show P_lag l (s : ℂ) c c = ((P_lag l (s : ℂ))ᴴ * P_lag l (s : ℂ)) c c by
            rw [(hherm l).eq, hidem l], Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj']
          norm_cast
      have h1 : ‖P_lag j (s : ℂ) a c‖ ^ 2 ≤ 1 :=
        (hdiag j ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans
          ((Finset.single_le_sum (fun l _ ↦ hdiag l ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)).trans_eq (by
              simpa [Matrix.sum_apply, Complex.re_sum] using congrArg (fun M : Mat d ↦ (M c c).re)
                hsum1))
      nlinarith [norm_nonneg (P_lag j (s : ℂ) a c)]
    · have hrt : (∏ a : Fin d, (μ j (s : ℂ) - (α a : ℂ))) = 0 := by
        simpa [α, Matrix.IsHermitian.charpoly_eq hAs, eval_prod, eval_sub, eval_X, eval_C] using
          (hμ_roots _ (Ioo_pos_mem_ball_compl_zero hs).1 _).mpr ⟨j, rfl⟩
      obtain ⟨a₀, _, ha₀⟩ := Finset.prod_eq_zero_iff.mp hrt
      have hidx0 : idx a₀ = j := by_contra fun hne ↦ hμ_distinct _ (Ioo_pos_mem_ball_compl_zero hs)
        (idx a₀) j hne ((hidx_eq a₀).symm.trans (sub_eq_zero.mp ha₀).symm)
      rw [hP_diag j, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Unitary.coe_star_mul_self, Matrix.one_mul]
      change 1 ≤ (∑ i : Fin d, (D j i i)).re
      rw [Complex.re_sum]
      have hdiag_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (D j i i).re := fun i _ ↦ by
        simp only [D, Matrix.diagonal_apply, ↓reduceIte]
        split_ifs <;> simp
      have ha₀_val : (1 : ℝ) = (D j a₀ a₀).re := by
        simp [D, hidx0]
      exact ha₀_val.trans_le (Finset.single_le_sum hdiag_nonneg (Finset.mem_univ a₀))
  have hP_mer : ∀ j a c, MeromorphicAt (fun s ↦ P_lag j s a c) 0 := fun j a c ↦ by
    have hnum : ∀ L : List (Fin k), ∀ p q, AnalyticOnNhd ℂ
        (fun s ↦ (L.map fun l ↦ H_C (s ^ M) - μ l s • 1).prod p q) (Metric.ball 0 r₁) := by
      intro L
      induction L with
      | nil =>
        intro p q _ _
        simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
        split_ifs <;> exact analyticAt_const
      | cons l L ih =>
        refine analyticOnNhd_mat_mul (fun p q s hs ↦ ?_) ih
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        refine ((hH_C_an p q _ (hpow_ball hs)).comp (f := fun z : ℂ ↦ z ^ M)
          ((analyticAt_id (𝕜 := ℂ)).pow M)).sub ?_
        split_ifs with hpq
        · simpa [hpq] using hμ_an l s hs
        · simpa [hpq] using (analyticAt_const : AnalyticAt ℂ (fun _ ↦ (0 : ℂ)) s)
    have hden : ∀ L : List (Fin k),
        AnalyticAt ℂ (fun s ↦ (L.map fun l ↦ μ j s - μ l s).prod) 0 := by
      intro L
      induction L with
      | nil => exact analyticAt_const
      | cons l L ih =>
        exact ((hμ_an j 0 (Metric.mem_ball_self hr₁)).sub
          (hμ_an l 0 (Metric.mem_ball_self hr₁))).fun_mul ih
    rw [show (fun s ↦ P_lag j s a c) = fun s ↦ ((others j).map fun l ↦ H_C (s ^ M) - μ l s • 1).prod
        a c / ((others j).map fun l ↦ μ j s - μ l s).prod by
      funext s
      have hprod_smul : P_lag j s = ((others j).map fun l ↦ μ j s - μ l s).prod⁻¹ •
          ((others j).map fun l ↦ H_C (s ^ M) - μ l s • 1).prod := by
        dsimp only [P_lag]
        induction (others j) with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
            List.prod_cons, mul_inv, smul_mul_smul_comm]
      rw [hprod_smul, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]]
    exact (hnum (others j) a c 0 (Metric.mem_ball_self hr₁)).meromorphicAt.div
      (hden (others j)).meromorphicAt
  choose P_ext_entry hP_ext_an0 hP_ext_ev using fun j a c ↦
    exists_analyticAt_of_meromorphicAt_of_bdd_Ioo (hP_mer j a c) hr₁
      fun s hs0 hsr₁ ↦ (hP_lag_real_spec ⟨hs0, hsr₁⟩).2.2.2.2.2.1 j a c
  obtain ⟨r₂', hr₂', hr₂'_sub⟩ := exists_ball_of_eventually_finite (c := (0 : ℂ))
    fun q : Fin k × Fin d × Fin d ↦ Filter.Eventually.and
      (hP_ext_an0 q.1 q.2.1 q.2.2).eventually_analyticAt
      (eventually_nhdsWithin_iff.mp (hP_ext_ev q.1 q.2.1 q.2.2))
  set r₂ : ℝ := min r₁ r₂'; have hr₂ : 0 < r₂ := lt_min hr₁ hr₂'
  have hball1 : ∀ {z}, z ∈ Metric.ball (0 : ℂ) r₂ → z ∈ Metric.ball (0 : ℂ) r₁ :=
    fun hz ↦ Metric.ball_subset_ball (min_le_left _ _) hz
  have hIoo1 : ∀ {s}, s ∈ Set.Ioo 0 r₂ → s ∈ Set.Ioo 0 r₁ :=
    fun hs ↦ ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  let P_ext : Fin k → ℂ → Mat d := fun j s a c ↦ P_ext_entry j a c s
  have hP_ext_an : ∀ j a c, AnalyticOnNhd ℂ (fun s ↦ P_ext j s a c) (Metric.ball 0 r₂) :=
    fun j a c s hs ↦ (hr₂'_sub s (Metric.ball_subset_ball (min_le_right _ _) hs) (j, a, c)).1
  have hP_ext_eq : ∀ s ∈ Metric.ball (0 : ℂ) r₂ \ {(0 : ℂ)}, ∀ j, P_ext j s = P_lag j s :=
    fun s hs j ↦ Matrix.ext fun a c ↦
      ((hr₂'_sub s (Metric.ball_subset_ball (min_le_right _ _) hs.1) (j, a, c)).2 hs.2).symm
  have hP_ext_s : ∀ {s : ℝ}, s ∈ Set.Ioo 0 r₂ → ∀ j, P_ext j (s : ℂ) = P_lag j (s : ℂ) :=
    fun hs j ↦ hP_ext_eq _ (Ioo_pos_mem_ball_compl_zero hs) j
  have hP_ext_real : ∀ {F G : ℂ → Mat d},
      (∀ a c, AnalyticOnNhd ℂ (fun z ↦ F z a c) (Metric.ball 0 r₂)) →
      (∀ a c, AnalyticOnNhd ℂ (fun z ↦ G z a c) (Metric.ball 0 r₂)) →
      (∀ s : ℝ, s ∈ Set.Ioo 0 r₂ → F (s : ℂ) = G (s : ℂ)) →
      ∀ z ∈ Metric.ball (0 : ℂ) r₂, F z = G z := fun hF hG heq ↦
    analyticOnNhd_ball_mat_eq_of_Ioo hr₂ hF hG fun s hs0 hsr₂ ↦ by simpa using heq s ⟨hs0, hsr₂⟩
  have hP_ext_idem : ∀ j, ∀ z ∈ Metric.ball (0 : ℂ) r₂, P_ext j z * P_ext j z = P_ext j z :=
    fun j ↦ hP_ext_real (analyticOnNhd_mat_mul (hP_ext_an j) (hP_ext_an j)) (hP_ext_an j)
      fun s hs ↦ by rw [hP_ext_s hs]; exact (hP_lag_real_spec (hIoo1 hs)).1 j
  have hP_ext_orth : ∀ j l, j ≠ l → ∀ z ∈ Metric.ball (0 : ℂ) r₂, P_ext j z * P_ext l z = 0 :=
    fun j l hjl ↦ hP_ext_real (analyticOnNhd_mat_mul (hP_ext_an j) (hP_ext_an l))
      (fun _ _ ↦ analyticOnNhd_const) fun s hs ↦ by
        rw [hP_ext_s hs, hP_ext_s hs]; exact (hP_lag_real_spec (hIoo1 hs)).2.2.1 j l hjl
  have hP_ext_eig : ∀ j, ∀ z ∈ Metric.ball (0 : ℂ) r₂,
      H_C (z ^ M) * P_ext j z = μ j z • P_ext j z :=
    fun j ↦ hP_ext_real (analyticOnNhd_mat_mul (fun a c w hw ↦
      (hH_C_an a c _ (hpow_ball (hball1 hw))).comp (f := fun z : ℂ ↦ z ^ M)
        ((analyticAt_id (𝕜 := ℂ)).pow M)) (hP_ext_an j))
      (fun a c w hw ↦ (hμ_an j w (hball1 hw)).fun_mul (hP_ext_an j a c w hw)) fun s hs ↦ by
        rw [hP_ext_s hs]; exact (hP_lag_real_spec (hIoo1 hs)).2.2.2.2.1 j
  have hP_ext_tr_ne : ∀ j : Fin k, Matrix.trace (P_ext j 0) ≠ 0 := fun j htr0 ↦ by
    have htr_an : AnalyticAt ℝ (fun s : ℝ ↦ (Matrix.trace (P_ext j (s : ℂ))).re) 0 :=
      (Complex.reCLM.analyticAt _).comp
        (Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin d)) fun a _ ↦
          analyticAt_ofReal_comp (hP_ext_an j a a 0 (Metric.mem_ball_self hr₂)))
    have hcont0 : ContinuousAt (fun s : ℝ ↦ (Matrix.trace (P_ext j (s : ℂ))).re) 0 :=
      htr_an.continuousAt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhds_iff.mp
      (hcont0.tendsto.eventually (Iio_mem_nhds (by simp [htr0] :
        (Matrix.trace (P_ext j ((0 : ℝ) : ℂ))).re < 1)))
    set s : ℝ := min r₂ δ / 2; have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hs_lt : s < min r₂ δ := div_lt_self (lt_min hr₂ hδ) one_lt_two
    have hs_r₂ : s < r₂ := hs_lt.trans_le (min_le_left _ _)
    have hlt : (Matrix.trace (P_ext j (s : ℂ))).re < 1 := hδ_lt (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact hs_lt.trans_le (min_le_right _ _))
    have hge := (hP_lag_real_spec (hIoo1 ⟨hs_pos, hs_r₂⟩)).2.2.2.2.2.2 j
    rw [← hP_ext_s ⟨hs_pos, hs_r₂⟩] at hge; linarith
  set ζ : ℂ := rootOfUnityZeta M
  have hζ_ne : ζ ≠ 0 := by simp [ζ, rootOfUnityZeta, Complex.exp_ne_zero]
  have hζ_ball : ∀ {s : ℂ}, s ∈ Metric.ball (0 : ℂ) r₂ → ζ * s ∈ Metric.ball (0 : ℂ) r₂ :=
    fun hs ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_rootOfUnityZeta, one_mul]
      exact mem_ball_zero_iff.mp hs
  have hPlag_perm_eq : ∀ {j l : Fin k} {w : ℂ}, w ∈ Metric.ball (0 : ℂ) r₂ \ {(0 : ℂ)} →
      μ j (ζ * w) = μ l w → P_lag j (ζ * w) = P_lag l w := fun {j l w} hw hjl_eq ↦ by
    have hζw : ζ * w ∈ Metric.ball (0 : ℂ) r₁ \ {(0 : ℂ)} := ⟨hball1 (hζ_ball hw.1), mul_ne_zero
      hζ_ne hw.2⟩
    choose σ hσ using fun i : Fin k ↦ by
      have hroot := (hμ_roots (ζ * w) hζw.1 (μ i (ζ * w))).mpr ⟨i, rfl⟩
      rw [mul_pow, rootOfUnityZeta_pow_eq_one hM, one_mul] at hroot
      exact (hμ_roots w (hball1 hw.1) (μ i (ζ * w))).mp hroot
    let eσ : Fin k ≃ Fin k := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp
      fun i₁ i₂ h ↦ by_contra fun hne ↦ hμ_distinct (ζ * w) hζw i₁ i₂ hne
        ((hσ i₁).trans ((congrArg (fun x ↦ μ x w) h).trans (hσ i₂).symm)))
    have heσ_l : eσ j = l := by_contra fun hne ↦
      hμ_distinct w ⟨hball1 hw.1, hw.2⟩ (eσ j) l hne ((hσ j).symm.trans hjl_eq)
    dsimp only [P_lag]; rw [mul_pow, rootOfUnityZeta_pow_eq_one hM, one_mul,
      show ((others j).map fun i ↦ (μ j (ζ * w) - μ i (ζ * w))⁻¹ •
          (H_C (w ^ M) - μ i (ζ * w) • 1)) =
        ((others j).map eσ).map fun i' ↦ (μ l w - μ i' w)⁻¹ • (H_C (w ^ M) - μ i' w • 1) by
      rw [List.map_map]; exact List.map_congr_left fun i _ ↦ by
        change (μ j (ζ * w) - μ i (ζ * w))⁻¹ • _ = (μ l w - μ (eσ i) w)⁻¹ • _
        rw [hjl_eq, show eσ i = σ i from rfl, hσ i]]
    refine (((List.perm_ext_iff_of_nodup ((List.nodup_finRange k).filter _ |>.map eσ.injective)
      ((List.nodup_finRange k).filter _)).mpr fun i' ↦ ?_).map _).prod_eq' ?_
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨by rintro ⟨i, hij, rfl⟩ h0; exact hij (eσ.injective (h0.trans heσ_l.symm)),
        fun hil ↦ ⟨eσ.symm i', fun h0 ↦ hil (by rw [← heσ_l, ← h0, Equiv.apply_symm_apply]),
          Equiv.apply_symm_apply eσ i'⟩⟩
    · rw [List.pairwise_iff_getElem]; intro i₁ i₂ _ _ _; simp only [List.getElem_map]
      exact (((Commute.refl (H_C (w ^ M))).sub_right ((Commute.one_right _).smul_right _)).sub_left
        ((Commute.one_left _).smul_left _)).smul_left _ |>.smul_right _
  have hP_inv : ∀ j : Fin k, ∀ s ∈ Metric.ball (0 : ℂ) r₂, P_ext j (ζ * s) = P_ext j s := fun j ↦ by
    obtain ⟨l, hl_eq⟩ : ∃ l : Fin k, ∀ s ∈ Metric.ball (0 : ℂ) r₂, μ j (ζ * s) = μ l s := by
      let seq : ℕ → ℂ := fun n ↦ ((0 + r₂ / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)
      have hseq : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℂ) r₂ \ {(0 : ℂ)} := fun n ↦
        Ioo_pos_mem_ball_compl_zero ⟨by positivity, by simpa using div_nat_add_two_lt hr₂ n⟩
      choose f_idx hf_idx using fun n : ℕ ↦ by
        have hroot := (hμ_roots (ζ * seq n) (hball1 (hζ_ball (hseq n).1)) (μ j (ζ * seq n))).mpr
          ⟨j, rfl⟩; rw [mul_pow, rootOfUnityZeta_pow_eq_one hM, one_mul] at hroot
        exact (hμ_roots (seq n) (hball1 (hseq n).1) (μ j (ζ * seq n))).mp hroot
      obtain ⟨l, hl_gt⟩ := exists_inf_fiber_gt f_idx
      refine ⟨l, fun s hs ↦ sub_eq_zero.mp (analyticOnNhd_eq_zero_of_seq
        (convex_ball 0 r₂).isPreconnected (Metric.mem_ball_self hr₂)
        (fun w hw ↦ ((hμ_an j (ζ * w) (hball1 (hζ_ball hw))).comp
          (analyticAt_const.mul analyticAt_id)).sub (hμ_an l w (hball1 hw))) (fun n ↦ (hseq n).2)
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_add_div_nat_add_two 0 r₂))
        (fun N ↦ let ⟨n, hfn, hnN⟩ := hl_gt N; ⟨n, hnN, sub_eq_zero.mpr (hfn ▸ hf_idx n)⟩) s hs)⟩
    have hP_rot : ∀ s ∈ Metric.ball (0 : ℂ) r₂, P_ext j (ζ * s) = P_ext l s :=
      hP_ext_real (fun a c w hw ↦ (hP_ext_an j a c (ζ * w) (hζ_ball hw)).comp
          (analyticAt_const.mul analyticAt_id)) (hP_ext_an l) fun x hx ↦ by
        have hxm := Ioo_pos_mem_ball_compl_zero hx; rw [hP_ext_eq (ζ * (x : ℂ))
          ⟨hζ_ball hxm.1, mul_ne_zero hζ_ne hxm.2⟩ j, hP_ext_s hx l,
          hPlag_perm_eq hxm (hl_eq (x : ℂ) hxm.1)]
    obtain rfl : l = j := by_contra fun hne ↦ by
      have h0 := hP_rot 0 (Metric.mem_ball_self hr₂); rw [mul_zero] at h0; refine hP_ext_tr_ne j ?_
      rw [← hP_ext_idem j 0 (Metric.mem_ball_self hr₂)]; nth_rw 2 [h0]
      rw [hP_ext_orth j l (Ne.symm hne) 0 (Metric.mem_ball_self hr₂), Matrix.trace_zero]
    exact hP_rot
  set ρ : ℝ := r₂ ^ M; have hρ : 0 < ρ := pow_pos hr₂ M
  have hρ_le : ρ ≤ ρ₀ := (pow_le_pow_left₀ hr₂.le (min_le_left _ _) M).trans hr₁_pow
  have hsub_ball : ∀ {t : ℝ}, t ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ) →
      ((t - t₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ :=
    fun ht ↦ ofReal_mem_ball_zero (abs_lt.mpr (sub_mem_Ioo_iff.mpr ht))
  have hH_eq_H_C : ∀ {t : ℝ}, t ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ) →
      H t = H_C ((t - t₀ : ℝ) : ℂ) := fun {t} ht ↦ by
    have hsub := sub_mem_Ioo_iff.mpr ht
    have heq := hH_C_eq (t - t₀) ⟨by linarith [hsub.1], hsub.2.trans_le hρ_le⟩
    rw [add_sub_cancel] at heq; exact heq.symm
  let Ptilde : Fin k → ℂ → Mat d := fun j z a c ↦ descendZeta (fun s ↦ P_ext j s a c) M z
  have hex_root : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∃ s ∈ Metric.ball (0 : ℂ) r₂, s ^ M = z :=
    fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0
        exact ⟨0, Metric.mem_ball_self hr₂, zero_pow (Nat.ne_of_gt hM)⟩
      refine ⟨Complex.exp (Complex.log z / (M : ℂ)), ?_, exp_log_div_nat_pow hz0 hM⟩
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_exp_log_div_nat hz0 M]
      exact rpow_one_div_nat_lt (norm_nonneg z) hr₂.le hM hz
  have hPtilde_pow : ∀ j, ∀ s ∈ Metric.ball (0 : ℂ) r₂, Ptilde j (s ^ M) = P_ext j s :=
    fun j s hs ↦ Matrix.ext fun a c ↦
      descendZeta_pow hM (fun w hw ↦ congrFun (congrFun (hP_inv j w hw) a) c) hs
  have hPtilde_an : ∀ j a c, AnalyticOnNhd ℂ (fun z ↦ Ptilde j z a c) (Metric.ball 0 ρ) :=
    fun j a c ↦ analyticOnNhd_descendZeta hr₂ hM (hP_ext_an j a c)
      (fun w hw ↦ congrFun (congrFun (hP_inv j w hw) a) c)
  have hPtilde_at : ∀ {t : ℝ}, t ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ) → ∃ s ∈ Metric.ball (0 : ℂ) r₂,
      s ^ M = ((t - t₀ : ℝ) : ℂ) ∧ ∀ j, Ptilde j ((t - t₀ : ℝ) : ℂ) = P_ext j s := fun ht ↦
    let ⟨s, hs, hsp⟩ := hex_root _ (hsub_ball ht)
    ⟨s, hs, hsp, fun j ↦ by rw [← hsp, hPtilde_pow j s hs]⟩
  have hpos_rpow : ∀ {x : ℝ}, 0 < x → x < ρ →
      ((x ^ (1 / (M : ℝ)) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₂ \ {(0 : ℂ)} ∧
      (((x ^ (1 / (M : ℝ)) : ℝ) : ℂ)) ^ M = (x : ℂ) := fun hx0 hxρ ↦ ⟨Ioo_pos_mem_ball_compl_zero
      ⟨Real.rpow_pos_of_pos hx0 _, rpow_one_div_nat_lt hx0.le hr₂.le hM hxρ⟩, by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; simp [hM_pos.ne']⟩
  have hPtilde_herm : ∀ j, ∀ x ∈ Set.Ioo (-ρ) ρ, (Ptilde j (x : ℂ)).IsHermitian := fun j x hx ↦ by
    ext a c; have hcomp : ∀ p q, AnalyticOnNhd ℝ (fun y : ℝ ↦ Ptilde j (y : ℂ) p q)
        (Set.Ioo (-ρ) ρ) := fun p q y hy ↦ analyticAt_ofReal_comp
      (hPtilde_an j p q (y : ℂ) (ofReal_mem_ball_zero (abs_lt.mpr hy)))
    exact (sub_eq_zero.mp (analyticOnNhd_Ioo_eq_zero_of_right_Ioo (c := 0) (δ := ρ)
      (fun y hy ↦ (hcomp a c y hy).sub ((Complex.conjCLE.analyticAt _).comp (hcomp c a y hy)))
      ⟨neg_lt_zero.mpr hρ, hρ⟩ hρ (fun y hy0 hyρ _ ↦ by
        rw [zero_add] at hyρ; obtain ⟨hym, hyp⟩ := hpos_rpow hy0 hyρ
        simp only [Pi.sub_apply, Function.comp_apply, Complex.conjCLE_apply]
        rw [← hyp, hPtilde_pow j _ hym.1, hP_ext_eq _ hym j]
        have he := congrFun (congrFun ((hP_lag_real_spec (hIoo1
          ⟨Real.rpow_pos_of_pos hy0 _, rpow_one_div_nat_lt hy0.le hr₂.le hM hyρ⟩)).2.1 j) a) c
        exact sub_eq_zero.mpr (by simpa using he.symm)) x hx)).symm
  have hPtilde_tr : ∀ j, ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      Matrix.trace (Ptilde j z) = Matrix.trace (P_ext j 0) := fun j z hz ↦ by
    obtain ⟨s, hs, rfl⟩ := hex_root z hz; rw [hPtilde_pow j s hs]
    obtain ⟨_, _, _, _, _, _, hUV⟩ := Complex.exists_kato_transformation Metric.isOpen_ball
      (convex_ball 0 r₂) (Metric.mem_ball_self hr₂)
      (Matrix.differentiableOn_iff_entrywise.mpr fun a c ↦ (hP_ext_an j a c).differentiableOn)
      (hP_ext_idem j); obtain ⟨_, _, _, hVU, hPs⟩ := hUV s hs
    rw [hPs, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  let lam_loc : Fin k → ℝ → ℝ := fun j t ↦
    (Matrix.trace (H t * Ptilde j ((t - t₀ : ℝ) : ℂ)) / Matrix.trace (P_ext j 0)).re
  have hlam_eq_μ : ∀ j t (ht : t ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ)) {s : ℂ}
      (hs : s ∈ Metric.ball (0 : ℂ) r₂) (hsp : s ^ M = ((t - t₀ : ℝ) : ℂ)),
      ((lam_loc j t : ℝ) : ℂ) = μ j s := fun j t ht s hs hsp ↦ by
    have hdiv : Matrix.trace (H t * Ptilde j ((t - t₀ : ℝ) : ℂ)) /
        Matrix.trace (P_ext j 0) = μ j s := by
      rw [hH_eq_H_C ht, ← hsp, hPtilde_pow j s hs, hP_ext_eig j s hs, Matrix.trace_smul,
        smul_eq_mul, ← hPtilde_pow j s hs, hPtilde_tr j _ (hsp ▸ hsub_ball ht)]
      exact mul_div_cancel_right₀ _ (hP_ext_tr_ne j)
    have hP0_herm : (P_ext j 0).IsHermitian := by
      have h0 : Ptilde j ((0 : ℝ) : ℂ) = P_ext j 0 := by
        simpa [zero_pow (by omega : M ≠ 0)] using hPtilde_pow j 0 (Metric.mem_ball_self hr₂)
      rw [← h0]
      exact hPtilde_herm j 0 ⟨neg_lt_zero.mpr hρ, hρ⟩
    have him0 : (Matrix.trace (P_ext j 0)).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      change star (Matrix.trace (P_ext j 0)) = Matrix.trace (P_ext j 0)
      rw [← Matrix.trace_conjTranspose, hP0_herm.eq]
    have hnum_im : (Matrix.trace (H t * Ptilde j ((t - t₀ : ℝ) : ℂ))).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      change star (Matrix.trace (H t * Ptilde j ((t - t₀ : ℝ) : ℂ))) =
        Matrix.trace (H t * Ptilde j ((t - t₀ : ℝ) : ℂ))
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        (hPtilde_herm j (t - t₀) (sub_mem_Ioo_iff.mpr ht)).eq, (hH_herm t).eq,
        Matrix.trace_mul_comm]
    dsimp only [lam_loc]
    rw [hdiv]
    refine Complex.ext rfl ?_
    rw [← hdiv, Complex.div_im, him0, hnum_im]
    simp
  refine ⟨ρ, hρ, ⟨{
    k := k
    hk := hk
    P := fun j t ↦ Ptilde j ((t - t₀ : ℝ) : ℂ)
    lam := lam_loc
    P_an := fun j a c t ht ↦ analyticAt_comp_ofReal_sub (hPtilde_an j a c _ (hsub_ball ht))
    lam_an := fun j t ht ↦ ((Complex.reCLM.analyticAt _).comp
      ((Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin d)) fun a _ ↦
        Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin d)) fun u _ ↦
          (hH_an a u t trivial).fun_mul
            (analyticAt_comp_ofReal_sub (hPtilde_an j u a _ (hsub_ball ht)))).div
        analyticAt_const (hP_ext_tr_ne j))).congr (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [lam_loc, Function.comp_apply, Complex.reCLM_apply]
      congr 2)
    idem := fun j t ht ↦ let ⟨s, hs, _, hP⟩ := hPtilde_at ht; by rw [hP]; exact hP_ext_idem j s hs
    herm := fun j t ht ↦ hPtilde_herm j (t - t₀) (sub_mem_Ioo_iff.mpr ht)
    orth := fun j l hjl t ht ↦
      let ⟨s, hs, _, hP⟩ := hPtilde_at ht; by rw [hP, hP]; exact hP_ext_orth j l hjl s hs
    sum_one := fun t ht ↦ by
      obtain ⟨s, hs, _, hP⟩ := hPtilde_at ht
      have hP' : (∑ j : Fin k, Ptilde j ((t - t₀ : ℝ) : ℂ)) = ∑ j : Fin k, P_ext j s :=
        Finset.sum_congr rfl fun j _ ↦ hP j
      rw [hP']
      exact hP_ext_real (G := fun _ ↦ (1 : Mat d)) (fun a c w hw ↦ by
          have hsum : (fun z ↦ (∑ i : Fin k, P_ext i z) a c) = fun z ↦ ∑ i : Fin k, P_ext i z a c :=
            funext fun z ↦ by simp [Matrix.sum_apply]
          rw [hsum]
          exact Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin k)) fun i _ ↦
            hP_ext_an i a c w hw)
        (fun _ _ ↦ analyticOnNhd_const) (fun x hx ↦ by
          have hPx : (∑ j : Fin k, P_ext j (x : ℂ)) = ∑ j : Fin k, P_lag j (x : ℂ) :=
            Finset.sum_congr rfl fun j _ ↦ hP_ext_s hx j
          rw [hPx]
          exact (hP_lag_real_spec (hIoo1 hx)).2.2.2.1) s hs
    eig := fun j t ht ↦ by
      obtain ⟨s, hs, hsp, hP⟩ := hPtilde_at ht
      rw [hH_eq_H_C ht, hP j, ← hsp, hlam_eq_μ j t ht hs hsp]
      exact hP_ext_eig j s hs
    ne_zero := fun j t ht h0 ↦ hP_ext_tr_ne j <| by
      have h := hPtilde_tr j _ (hsub_ball ht); rw [h0, Matrix.trace_zero] at h; exact h.symm
    distinct := fun j l hjl ↦ by
      set s : ℝ := r₂ / 2
      have hs_pos : 0 < s := half_pos hr₂; have hs_r₂ : s < r₂ := half_lt_self hr₂
      have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) r₂ :=
        ofReal_mem_ball_zero (by rw [abs_of_pos hs_pos]; exact hs_r₂)
      have ht_mem : t₀ + s ^ M ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ) := ⟨by linarith [pow_pos hs_pos M],
        by linarith [pow_lt_pow_left₀ hs_r₂ hs_pos.le (by omega : M ≠ 0)]⟩
      refine ⟨t₀ + s ^ M, ht_mem, fun hre_eq ↦ hμ_distinct (s : ℂ)
        ⟨hball1 hs_ball, Complex.ofReal_ne_zero.mpr hs_pos.ne'⟩ j l hjl ?_⟩
      rw [← hlam_eq_μ j _ ht_mem hs_ball (by push_cast; ring),
        ← hlam_eq_μ l _ ht_mem hs_ball (by push_cast; ring), hre_eq]
    real_entries := fun hreal j t ht a c ↦
      analyticOnNhd_ball_im_eq_zero_of_Ioo hρ (hPtilde_an j a c) (fun y hy0 hyρ ↦ by
        obtain ⟨hxm, hxp⟩ := hpos_rpow hy0 hyρ; rw [← hxp, hPtilde_pow j _ hxm.1, hP_ext_eq _ hxm j]
        have hμ_im : ∀ l : Fin k, (μ l _).im = 0 := fun l ↦ by
          have hy_mem : t₀ + y ∈ Set.Ioo (t₀ - ρ) (t₀ + ρ) := ⟨by linarith, by linarith⟩
          rw [← hlam_eq_μ l _ hy_mem hxm.1 (by rw [hxp]; push_cast; ring), Complex.ofReal_im]
        refine list_prod_matrix_im_zero _ (fun N hN p q ↦ ?_) a c
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hN
        have hmat_im : (H_C ((↑(y ^ (1 / (M : ℝ))) : ℂ) ^ M) p q).im = 0 := by
          rw [hxp, hH_C_eq _ ⟨by linarith, hyρ.trans_le hρ_le⟩]
          exact hreal _ ⟨by linarith, by linarith⟩ p q
        have hfac_im :
            ((H_C ((↑(y ^ (1 / (M : ℝ))) : ℂ) ^ M) - μ l ↑(y ^ (1 / (M : ℝ))) • 1) p q).im =
              0 := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Complex.sub_im, hmat_im, zero_sub, neg_eq_zero]
          split_ifs
          · simpa using hμ_im l
          · simp
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.inv_im, Complex.sub_im,
          hμ_im j, hμ_im l, hfac_im]
        ring) (t - t₀) (sub_mem_Ioo_iff.mpr ht) }⟩⟩
end LocalSpectralDecomp

/-! ### Global Analytic Continuation along `ℝ` -/

section GlobalContinuation
private lemma spectralDecomp_perm_unique {d : ℕ} {H : ℝ → Mat d}
    {S : Set ℝ} {D₁ D₂ : SpectralDecomp H S} {t : ℝ} (ht : t ∈ S) {σ₁ σ₂ : Fin D₁.k ≃ Fin D₂.k}
    (h1 : ∀ j, D₁.P j t = D₂.P (σ₁ j) t) (h2 : ∀ j, D₁.P j t = D₂.P (σ₂ j) t) : σ₁ = σ₂ :=
  Equiv.ext fun j ↦ by_contra fun hne ↦ D₁.ne_zero j t ht <| by
    have h0 := D₂.orth (σ₁ j) (σ₂ j) hne t ht; rwa [← h1 j, ← h2 j, D₁.idem j t ht] at h0
private def SpectralDecomp.monoIoo {d : ℕ} {H : ℝ → Mat d}
    (hH_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H t a b) Set.univ) {a₁ b₁ a₂ b₂ : ℝ}
    (D : SpectralDecomp H (Set.Ioo a₂ b₂)) (hsub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂)
    (hab₁ : a₁ < b₁) : SpectralDecomp H (Set.Ioo a₁ b₁) where
  k := D.k; hk := D.hk; P := D.P; lam := D.lam
  P_an j a b := (D.P_an j a b).mono hsub; lam_an j := (D.lam_an j).mono hsub
  idem j t ht := D.idem j t (hsub ht); herm j t ht := D.herm j t (hsub ht)
  orth j l hjl t ht := D.orth j l hjl t (hsub ht); sum_one t ht := D.sum_one t (hsub ht)
  eig j t ht := D.eig j t (hsub ht); ne_zero j t ht := D.ne_zero j t (hsub ht)
  distinct j l hjl := by_contra fun hnone ↦ by
    push Not at hnone; obtain ⟨ts, hts, hne⟩ := D.distinct j l hjl
    have hmid : (a₁ + b₁) / 2 ∈ Set.Ioo a₂ b₂ := hsub ⟨by linarith, by linarith⟩
    have hδ : 0 < (b₁ - a₁) / 2 := by linarith
    exact hne (analyticOnNhd_Ioo_eq_of_subseq (D.lam_an j) (D.lam_an l) hmid hδ
      (fun N ↦ ⟨N, le_rfl, trivial⟩) (fun n _ ↦ hnone _ ⟨by
        have := div_pos (lt_min (sub_pos.mpr hmid.2) hδ) (by positivity : (0 : ℝ) < (n + 2 : ℕ))
        linarith, by
        have := div_nat_add_two_lt (lt_min (sub_pos.mpr hmid.2) hδ) n
        linarith [min_le_right (b₂ - (a₁ + b₁) / 2) ((b₁ - a₁) / 2)]⟩) ts hts)
  real_entries hr j t ht a b := by
    have hmid : (a₁ + b₁) / 2 ∈ Set.Ioo a₂ b₂ := hsub ⟨by linarith, by linarith⟩
    have hδ : 0 < (b₁ - a₁) / 2 := by linarith
    refine D.real_entries (fun s hs a' b' ↦ analyticOnNhd_Ioo_eq_of_subseq
      (fun u _ ↦ (Complex.imCLM.analyticAt _).comp (hH_an a' b' u trivial))
      analyticOnNhd_const hmid hδ (fun N ↦ ⟨N, le_rfl, trivial⟩) (fun n _ ↦ hr _ ⟨by
        have := div_pos (lt_min (sub_pos.mpr hmid.2) hδ) (by positivity : (0 : ℝ) < (n + 2 : ℕ))
        linarith, by
        have := div_nat_add_two_lt (lt_min (sub_pos.mpr hmid.2) hδ) n
        linarith [min_le_right (b₂ - (a₁ + b₁) / 2) ((b₁ - a₁) / 2)]⟩ a' b') s hs)
      j t (hsub ht) a b
private lemma spectralDecomp_unique_on_Ioo {d : ℕ} {H : ℝ → Mat d}
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian) {a b : ℝ} (hab : a < b)
    (D₁ D₂ : SpectralDecomp H (Set.Ioo a b)) :
    ∃ σ : Fin D₁.k ≃ Fin D₂.k, (∀ j, ∀ t ∈ Set.Ioo a b, D₁.P j t = D₂.P (σ j) t) ∧
      (∀ j, ∀ t ∈ Set.Ioo a b, D₁.lam j t = D₂.lam (σ j) t) := by
  classical
  set mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Set.Ioo a b := ⟨by simp [mid]; linarith, by simp [mid]; linarith⟩
  have h_ev : ∀ E : SpectralDecomp H (Set.Ioo a b),
      ∀ᶠ t in 𝓝[≠] mid, ∀ j l, j ≠ l → E.lam j t ≠ E.lam l t := fun E ↦
    eventually_pairwise_ne_of_analyticOnNhd (convex_Ioo a b).isPreconnected hmid E.lam_an
      fun j l hjl heq ↦ let ⟨ts, hts, hne⟩ := E.distinct j l hjl; hne (heq ts hts)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmid))
      (Filter.Eventually.and (h_ev D₁) (h_ev D₂))))
  have hpt_step : ∀ (E₁ E₂ : SpectralDecomp H (Set.Ioo a b)) {t : ℝ},
      t ∈ Set.Ioo a b → (∀ j₂ l₂, j₂ ≠ l₂ → E₂.lam j₂ t ≠ E₂.lam l₂ t) →
      ∀ j : Fin E₁.k, ∃ j' : Fin E₂.k,
        E₁.P j t = E₂.P j' t * E₁.P j t ∧ E₁.lam j t = E₂.lam j' t := fun E₁ E₂ t ht hd2 j ↦ by
    have hmul : ∀ l' : Fin E₂.k,
        ((E₂.lam l' t - E₁.lam j t : ℝ) : ℂ) • (E₂.P l' t * E₁.P j t) = 0 := fun l' ↦ by
      have hc := congrArg Matrix.conjTranspose (E₂.eig l' t ht)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (E₂.herm l' t ht).eq,
        (hH_herm t).eq, Complex.star_def, Complex.conj_ofReal] at hc
      push_cast; rw [sub_smul, sub_eq_zero, ← smul_mul_assoc, ← hc, Matrix.mul_assoc,
        E₁.eig j t ht, mul_smul_comm]
    have hsum : E₁.P j t = ∑ l' : Fin E₂.k, E₂.P l' t * E₁.P j t := by
      rw [← Finset.sum_mul, E₂.sum_one t ht, Matrix.one_mul]
    obtain ⟨j', hj'⟩ : ∃ j' : Fin E₂.k, E₂.P j' t * E₁.P j t ≠ 0 := by_contra fun hn ↦ by
      push Not at hn; exact E₁.ne_zero j t ht (hsum.trans (Finset.sum_eq_zero fun l' _ ↦ hn l'))
    have hl : E₁.lam j t = E₂.lam j' t := (smul_eq_zero.mp (hmul j')).elim
      (fun h ↦ (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h)).symm) (fun h ↦ (hj' h).elim)
    exact ⟨j', hsum.trans (Finset.sum_eq_single j' (fun l' _ hl' ↦
      (smul_eq_zero.mp (hmul l')).elim (fun h ↦ (hd2 l' j' hl'
        ((sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h)).trans hl)).elim) id)
      (fun h ↦ absurd (Finset.mem_univ j') h)), hl⟩
  have hpt_match : ∀ t : ℝ, mid < t → t < mid + δ →
      ∀ j : Fin D₁.k, ∃ j' : Fin D₂.k, D₁.P j t = D₂.P j' t ∧ D₁.lam j t = D₂.lam j' t :=
    fun t hmt htδ j ↦ by
      obtain ⟨ht, hd1, hd2⟩ := hδ_sub (a := t) (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hmt)]; linarith)
        (sub_ne_zero.mp (sub_pos.mpr hmt).ne')
      obtain ⟨j', hP1, hl1⟩ := hpt_step D₁ D₂ ht hd2 j
      obtain ⟨j'', hP2, hl2⟩ := hpt_step D₂ D₁ ht hd1 j'
      have hj'' : j'' = j := by_contra fun hne ↦ hd1 j'' j hne (hl2.symm.trans hl1.symm)
      rw [hj''] at hP2
      refine ⟨j', ?_, hl1⟩
      calc D₁.P j t = D₂.P j' t * D₁.P j t := hP1
        _ = (D₁.P j t * D₂.P j' t)ᴴ := by
          rw [Matrix.conjTranspose_mul, (D₂.herm j' t ht).eq, (D₁.herm j t ht).eq]
        _ = D₂.P j' t := by rw [← hP2, (D₂.herm j' t ht).eq]
  set δ' : ℝ := min (b - mid) δ; have hδ' : 0 < δ' := lt_min (sub_pos.mpr hmid.2) hδ
  have hbranch : ∀ j : Fin D₁.k, ∃ j' : Fin D₂.k,
      (∀ t ∈ Set.Ioo a b, D₁.P j t = D₂.P j' t) ∧
      (∀ t ∈ Set.Ioo a b, D₁.lam j t = D₂.lam j' t) := fun j ↦ by
    have hstep : ∀ n : ℕ, ∃ j' : Fin D₂.k,
        D₁.P j (mid + δ' / ((n + 2 : ℕ) : ℝ)) = D₂.P j' (mid + δ' / ((n + 2 : ℕ) : ℝ)) ∧
        D₁.lam j (mid + δ' / ((n + 2 : ℕ) : ℝ)) = D₂.lam j' (mid + δ' / ((n + 2 : ℕ) : ℝ)) :=
      fun n ↦
        have hlt : δ' / ((n + 2 : ℕ) : ℝ) < δ' := div_nat_add_two_lt hδ' n
        hpt_match (mid + δ' / ((n + 2 : ℕ) : ℝ)) (lt_add_of_pos_right mid (by positivity))
          (by linarith [min_le_right (b - mid) δ]) j
    choose f_idx hf_idx using hstep
    obtain ⟨j', hj'_gt⟩ := exists_inf_fiber_gt f_idx
    exact ⟨j', fun t ht ↦ Matrix.ext fun p q ↦ analyticOnNhd_Ioo_eq_of_subseq
      (D₁.P_an j p q) (D₂.P_an j' p q) hmid hδ
      (fun N ↦ let ⟨n, hf, hn⟩ := hj'_gt N; ⟨n, hn, hf⟩) (fun n hfn ↦
        congrFun (congrFun ((hf_idx n).1.trans (congrArg (fun l ↦ D₂.P l _) hfn)) p) q) t ht,
      analyticOnNhd_Ioo_eq_of_subseq (D₁.lam_an j) (D₂.lam_an j') hmid hδ
        (fun N ↦ let ⟨n, hf, hn⟩ := hj'_gt N; ⟨n, hn, hf⟩)
        (fun n hfn ↦ (hf_idx n).2.trans (congrArg (fun l ↦ D₂.lam l _) hfn))⟩
  choose σ hσP hσlam using hbranch
  set t₀ : ℝ := mid + δ' / 2; have : 0 < δ' / 2 := half_pos hδ'
  have ht₀ : t₀ ∈ Set.Ioo a b ∧ t₀ ∈ Set.Ioo mid (mid + δ) :=
    ⟨⟨by simp [t₀]; linarith [hmid.1], by simp [t₀]; linarith [hmid.2, min_le_left (b - mid) δ]⟩,
      ⟨by simp [t₀]; linarith, by simp [t₀]; linarith [min_le_right (b - mid) δ]⟩⟩
  refine ⟨Equiv.ofBijective σ ⟨fun j₁ j₂ h_eq ↦ by_contra fun hne ↦ D₂.ne_zero (σ j₂) t₀ ht₀.1 <| by
    have h0 := D₁.orth j₁ j₂ hne t₀ ht₀.1
    rwa [hσP j₁ t₀ ht₀.1, hσP j₂ t₀ ht₀.1, h_eq, D₂.idem (σ j₂) t₀ ht₀.1] at h0, fun j' ↦ ?_⟩,
    hσP, hσlam⟩
  obtain ⟨_, hd1, _⟩ := hδ_sub (a := t₀) (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀.2.1)]; linarith [ht₀.2.2])
    (sub_ne_zero.mp (sub_pos.mpr ht₀.2.1).ne')
  obtain ⟨j, hP_prod, _⟩ := hpt_step D₂ D₁ ht₀.1 hd1 j'
  refine ⟨j, by_contra fun hne ↦ D₂.ne_zero j' t₀ ht₀.1 ?_⟩
  rwa [hσP j t₀ ht₀.1, D₂.orth (σ j) j' hne t₀ ht₀.1] at hP_prod
private lemma spectralDecomp_glue_Ioo {d : ℕ} {H : ℝ → Mat d}
    (hH_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H t a b) Set.univ)
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hov : a₂ < b₁) (hb : b₁ < b₂)
    (D₁ : SpectralDecomp H (Set.Ioo a₁ b₁)) (D₂ : SpectralDecomp H (Set.Ioo a₂ b₂)) :
    Nonempty (SpectralDecomp H (Set.Ioo a₁ b₂)) := by
  classical
  obtain ⟨σ, hσP, hσlam⟩ := spectralDecomp_unique_on_Ioo hH_herm hov
    (D₁.monoIoo hH_an (fun _ ht ↦ ⟨ha.trans ht.1, ht.2⟩) hov)
    (D₂.monoIoo hH_an (fun _ ht ↦ ⟨ht.1, ht.2.trans hb⟩) hov)
  have hlr : ∀ {t : ℝ}, t ∈ Set.Ioo a₁ b₂ →
      (t < (a₂ + b₁) / 2 ∧ t ∈ Set.Ioo a₁ b₁) ∨ (¬ t < (a₂ + b₁) / 2 ∧ t ∈ Set.Ioo a₂ b₂) :=
    fun ht ↦ mem_Ioo_left_or_right hov ht
  refine ⟨{
    k := D₁.k
    hk := D₁.hk
    P := fun j t ↦ if t < (a₂ + b₁) / 2 then D₁.P j t else D₂.P (σ j) t
    lam := fun j t ↦ if t < (a₂ + b₁) / 2 then D₁.lam j t else D₂.lam (σ j) t
    P_an := fun j p q ↦ (analyticOnNhd_if_lt_mid hov (D₁.P_an j p q) (D₂.P_an (σ j) p q)
      (fun s hs ↦ congrFun (congrFun (hσP j s hs) p) q)).congr isOpen_Ioo fun t _ ↦ by
        split_ifs <;> rfl
    lam_an := fun j ↦ analyticOnNhd_if_lt_mid hov (D₁.lam_an j) (D₂.lam_an (σ j)) (hσlam j)
    idem := fun j t ht ↦ by rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩ <;>
      [simp [hm, D₁.idem j t h]; simp [hm, D₂.idem (σ j) t h]]
    herm := fun j t ht ↦ by rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩ <;>
      [simp [hm, D₁.herm j t h]; simp [hm, D₂.herm (σ j) t h]]
    orth := fun j l hjl t ht ↦ by rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩ <;>
      [simp [hm, D₁.orth j l hjl t h]; simp [hm, D₂.orth (σ j) (σ l) (σ.injective.ne hjl) t h]]
    sum_one := fun t ht ↦ by
      rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩
      · simp [hm, D₁.sum_one t h]
      · simp only [hm, ↓reduceIte]
        exact (Equiv.sum_comp σ _).trans (D₂.sum_one t h)
    eig := fun j t ht ↦ by
      rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩
      · simp only [hm, ↓reduceIte]; exact D₁.eig j t h
      · simp only [hm, ↓reduceIte]; exact D₂.eig (σ j) t h
    ne_zero := fun j t ht ↦ by rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩ <;>
      [simp [hm, D₁.ne_zero j t h]; simp [hm, D₂.ne_zero (σ j) t h]]
    distinct := fun j l hjl ↦ by
      obtain ⟨ts, hts, hne⟩ := D₁.distinct j l hjl; refine ⟨ts, ⟨hts.1, hts.2.trans hb⟩, ?_⟩
      split_ifs with htm
      · exact hne
      · have hts_ov : ts ∈ Set.Ioo a₂ b₁ := ⟨not_lt.mp htm |>.trans_lt' (by linarith), hts.2⟩
        have h1 : D₁.lam j ts = D₂.lam (σ j) ts := hσlam j ts hts_ov
        have h2 : D₁.lam l ts = D₂.lam (σ l) ts := hσlam l ts hts_ov
        rw [← h1, ← h2]
        exact hne
    real_entries := fun hr j t ht p q ↦ by
      rcases hlr ht with ⟨hm, h⟩ | ⟨hm, h⟩
      · simp [hm, D₁.real_entries (fun s hs ↦ hr s ⟨hs.1, hs.2.trans hb⟩) j t h p q]
      · simp [hm, D₂.real_entries (fun s hs ↦ hr s ⟨ha.trans hs.1, hs.2⟩) (σ j) t h p q] }⟩
public section
/-- Existence of a global real-analytic spectral decomposition on `Set.univ` for any real-analytic
Hermitian matrix family `H : ℝ → Matrix (Fin d) (Fin d) ℂ` with `1 ≤ d`. -/
theorem exists_global_spectralDecomp {d : ℕ} (hd : 1 ≤ d)
    {H : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hH_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H t a b) Set.univ)
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian) :
    Nonempty (SpectralDecomp H Set.univ) := by
  let D_N : ∀ N : ℕ, SpectralDecomp H (unitIoo N) := fun N ↦ Classical.choice
    (exists_global_unitIoo_of_local_glue
      (Q := fun a b ↦ Nonempty (SpectralDecomp H (Set.Ioo a b)))
      (fun ha hb hab ⟨D⟩ ↦ ⟨D.monoIoo hH_an (fun _ ht ↦ ⟨lt_of_le_of_lt ha ht.1,
        lt_of_lt_of_le ht.2 hb⟩) hab⟩) (exists_local_spectralDecomp hd hH_an hH_herm)
      (fun ha hov hb ⟨D₁⟩ ⟨D₂⟩ ↦ spectralDecomp_glue_Ioo hH_an hH_herm ha hov hb D₁ D₂) N)
  have hsub0 : ∀ N : ℕ, Set.Ioo (-1 : ℝ) 1 ⊆ unitIoo N :=
    fun N ↦ by simpa [unitIoo] using unitIoo_mono (Nat.zero_le N)
  have h0_in : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let D_loc (N : ℕ) := (D_N N).monoIoo hH_an (hsub0 N) (by norm_num)
  choose σ hσP hσlam using
    fun N : ℕ ↦ spectralDecomp_unique_on_Ioo hH_herm (by norm_num) (D_loc 0) (D_loc N)
  have hcompat : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → ∀ j, ∀ t ∈ unitIoo N₁,
      (D_N N₁).P (σ N₁ j) t = (D_N N₂).P (σ N₂ j) t ∧
      (D_N N₁).lam (σ N₁ j) t = (D_N N₂).lam (σ N₂ j) t := fun {N₁ N₂} hle j t ht ↦ by
    let D₂_sub := (D_N N₂).monoIoo hH_an (unitIoo_mono hle)
      (by linarith [Nat.cast_nonneg (α := ℝ) N₁])
    obtain ⟨τ, hτP, hτlam⟩ := spectralDecomp_unique_on_Ioo hH_herm
      (by linarith [Nat.cast_nonneg (α := ℝ) N₁]) (D_N N₁) D₂_sub
    have hτ_eq : ∀ i : Fin (D_loc 0).k,
        (D_loc 0).P i 0 = (D_loc N₂).P ((σ N₁).trans τ i) 0 := fun i ↦
      (hσP N₁ i 0 h0_in).trans (hτP (σ N₁ i) 0 (hsub0 N₁ h0_in))
    have hτj : ((σ N₁).trans τ) j = σ N₂ j := DFunLike.congr_fun
      (spectralDecomp_perm_unique h0_in hτ_eq (fun i ↦ hσP N₂ i 0 h0_in)) j
    exact ⟨(hτP (σ N₁ j) t ht).trans (hτj ▸ rfl), (hτlam (σ N₁ j) t ht).trans (hτj ▸ rfl)⟩
  refine ⟨{
    k := (D_N 0).k
    hk := (D_N 0).hk
    P := fun j t ↦ (D_N (Nat.floor |t|)).P (σ (Nat.floor |t|) j) t
    lam := fun j t ↦ (D_N (Nat.floor |t|)).lam (σ (Nat.floor |t|) j) t
    P_an := fun j p q ↦ analyticOnNhd_glue_unitIoo (f := fun N t ↦ (D_N N).P (σ N j) t p q)
      (fun hle t ht ↦ congrFun (congrFun (hcompat hle j t ht).1 p) q)
      (fun N ↦ (D_N N).P_an (σ N j) p q)
    lam_an := fun j ↦ analyticOnNhd_glue_unitIoo (f := fun N t ↦ (D_N N).lam (σ N j) t)
      (fun hle t ht ↦ (hcompat hle j t ht).2) (fun N ↦ (D_N N).lam_an (σ N j))
    idem := fun j t _ ↦ (D_N _).idem (σ _ j) t (mem_unitIoo_floor t)
    herm := fun j t _ ↦ (D_N _).herm (σ _ j) t (mem_unitIoo_floor t)
    orth := fun j l hjl t _ ↦ (D_N _).orth (σ _ j) (σ _ l) ((σ _).injective.ne hjl) t
      (mem_unitIoo_floor t)
    sum_one := fun t _ ↦ (Equiv.sum_comp (σ (Nat.floor |t|))
      (fun j' ↦ (D_N (Nat.floor |t|)).P j' t)).trans ((D_N _).sum_one t (mem_unitIoo_floor t))
    eig := fun j t _ ↦ (D_N _).eig (σ _ j) t (mem_unitIoo_floor t)
    ne_zero := fun j t _ ↦ (D_N _).ne_zero (σ _ j) t (mem_unitIoo_floor t)
    distinct := fun j l hjl ↦ by
      obtain ⟨ts, hts, hne⟩ := (D_N 0).distinct j l hjl; refine ⟨ts, trivial, ?_⟩
      rw [glue_unitIoo_eq (fun hle s hs ↦ (hcompat hle j s hs).2) 0 hts,
        glue_unitIoo_eq (fun hle s hs ↦ (hcompat hle l s hs).2) 0 hts]
      have hts' : ts ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [unitIoo] using hts
      have hσ0 : σ 0 = Equiv.refl _ := spectralDecomp_perm_unique
        (D₁ := D_loc 0) (D₂ := D_loc 0) hts' (fun i ↦ hσP 0 i ts hts') (fun _ ↦ rfl)
      rw [hσ0]
      exact hne
    real_entries := fun hreal j t _ p q ↦
      (D_N _).real_entries (fun s _ ↦ hreal s trivial) (σ _ j) t (mem_unitIoo_floor t) p q }⟩
end
end GlobalContinuation

end Papers.arxiv_2512_00278
