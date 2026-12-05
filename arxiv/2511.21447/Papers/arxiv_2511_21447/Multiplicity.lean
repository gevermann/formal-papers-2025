module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Papers.arxiv_2511_21447.FrechetCalculus
public import Papers.arxiv_2511_21447.NehariBranches
public import Papers.arxiv_2511_21447.NehariManifold
public import Papers.arxiv_2511_21447.PalaisSmale
public import Papers.arxiv_2511_21447.SPlusCompactness
public import Papers.arxiv_2511_21447.SobolevFramework

import Mathlib.Analysis.MeanInequalities

/-!
# Multiplicity of Nontrivial Nonnegative Weak Solutions (Theorems 3.1, 3.2, and 1.1)

This module proves the main multiplicity theorems of Kazemipoor and Ebrahimi (`arXiv:2511.21447v1`):

* **Stampacchia modulus symmetry (`(|u|, |v|)`)**: replacing `(u, v) ∈ W` by `(|u|, |v|)` preserves
  gradient norms, `J_{λ,μ}`, `ψ_{λ,μ}`, `⟨ψ'_{λ,μ}(u, v), (u, v)⟩`, and membership in
  `M^+_{λ,μ}` and `M^-_{λ,μ}`.
* **Theorem 3.1**: existence of a nontrivial nonnegative weak solution
  `(u_0^+, v_0^+) ∈ M^+_{λ,μ}` achieving `J_{λ,μ}(u_0^+, v_0^+) = α^+_{λ,μ} < 0`.
* **Theorem 3.2**: existence of a nontrivial nonnegative weak solution
  `(u_0^-, v_0^-) ∈ M^-_{λ,μ}` achieving `J_{λ,μ}(u_0^-, v_0^-) = α^-_{λ,μ}`.
* **Theorem 1.1 (`Kazemipoor,Ebrahimi.tex`, lines 121–125 & 429–436)**: for `0 < |λ| < λ_0` and
  `0 < |μ| < μ_0`, system `(E_{λ,μ})` admits at least two distinct nontrivial nonnegative weak
  solutions `(u_0^+, v_0^+) ∈ M^+_{λ,μ}` and `(u_0^-, v_0^-) ∈ M^-_{λ,μ}`, together with the
  single-parameter semilinear specialization `(E_λ)` (`p = 2, f = g = a, h = b, μ = λ`).

## Main declarations

* `Papers.arxiv_2511_21447.w1p0Abs`
* `Papers.arxiv_2511_21447.systemAbs`
* `Papers.arxiv_2511_21447.exists_nonneg_solution_nehariPlus`
* `Papers.arxiv_2511_21447.exists_nonneg_solution_nehariMinus`
* `Papers.arxiv_2511_21447.exists_two_distinct_nonneg_solutions`
* `Papers.arxiv_2511_21447.exists_two_distinct_nonneg_solutions_p2_singleParam`

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 3 (Theorem 3.1, Theorem 3.2, and proof of Theorem 1.1,
  lines 332–436) and Section 1 (Theorem 1.1, lines 121–125, and `(E_λ)` specialization,
  lines 69–88):
  `Papers.arxiv_2511_21447.exists_nonneg_solution_nehariPlus`,
  `Papers.arxiv_2511_21447.exists_nonneg_solution_nehariMinus`,
  `Papers.arxiv_2511_21447.exists_two_distinct_nonneg_solutions`,
  `Papers.arxiv_2511_21447.exists_two_distinct_nonneg_solutions_p2_singleParam`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2511_21447/PositivityAndErrata.lean` for
the analysis of the paper's claim of strict positivity (`u > 0, v > 0`) under sign-changing weights
for `1 < q < p` (dead-core counterexample) and the `p ∈ (1, p^*)` vs `1 < p` typo.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section Multiplicity

variable {N : ℕ}

/-- Pointwise modulus `|u|` on the zero-trace Sobolev space `W^{1,p}_0(Ω, m)` via Stampacchia
truncation (`TauCeti.W1p.abs`). -/
def w1p0Abs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p0 m Ω (ENNReal.ofReal p)) : W1p0 m Ω (ENNReal.ofReal p) :=
  ⟨W1p.abs ENNReal.ofReal_ne_top u.1, W1p.abs_mem_w1p0Submodule ENNReal.ofReal_ne_top u.2⟩

/-- Componentwise modulus `(|u|, |v|)` on `W = W^{1,p}_0(Ω, m) × W^{1,p}_0(Ω, m)`. -/
def systemAbs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) : SystemSobolevSpace m Ω p :=
  (w1p0Abs uv.1, w1p0Abs uv.2)

theorem w1p0Abs_value_nonneg_ae {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) (w1p0Abs u).1 x := by
  filter_upwards [W1p.value_abs_ae ENNReal.ofReal_ne_top u.1] with x hx
  dsimp only [w1p0Abs]
  rw [hx]
  exact abs_nonneg _

theorem w1p0Abs_eq_zero_iff {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    w1p0Abs u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hnorm : ‖(w1p0Abs u).1‖ = 0 := by rw [h]; simp
    rw [w1p0Abs, W1p.norm_abs] at hnorm
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · rintro rfl
    ext1
    exact W1p.abs_zero _

theorem systemAbs_eq_zero_iff {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    systemAbs uv = 0 ↔ uv = 0 := by
  simp only [systemAbs, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, w1p0Abs_eq_zero_iff]

theorem norm_gradient_w1p0Abs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    ‖W1p.gradient (w1p0Abs u).1‖ = ‖W1p.gradient u.1‖ :=
  le_antisymm
    (Lp.norm_le_norm_of_ae_le ((W1p.norm_gradient_abs_ae ENNReal.ofReal_ne_top u.1).mono
      fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le ((W1p.norm_gradient_abs_ae ENNReal.ofReal_ne_top u.1).mono
      fun _ h ↦ h.ge))

theorem pGradNormPow_systemAbs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (uv : SystemSobolevSpace m Ω p) :
    pGradNormPow p (systemAbs uv) = pGradNormPow p uv := by
  simp only [pGradNormPow_def, systemAbs, norm_gradient_w1p0Abs]

theorem singlePowerTerm_systemAbs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (f g : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    singlePowerTerm f g p q lam mu (systemAbs uv) = singlePowerTerm f g p q lam mu uv := by
  have hi1 : ∫ x in Ω, f x * |W1p.value (mu := m) (w1p0Abs uv.1).1 x| ^ q ∂m =
      ∫ x in Ω, f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_abs_ae ENNReal.ofReal_ne_top uv.1.1] with x hx
    dsimp only [w1p0Abs]
    rw [hx, abs_abs]
  have hi2 : ∫ x in Ω, g x * |W1p.value (mu := m) (w1p0Abs uv.2).1 x| ^ q ∂m =
      ∫ x in Ω, g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_abs_ae ENNReal.ofReal_ne_top uv.2.1] with x hx
    dsimp only [w1p0Abs]
    rw [hx, abs_abs]
  simp only [singlePowerTerm_def, systemAbs, hi1, hi2]

theorem coupledPowerTerm_systemAbs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    coupledPowerTerm h p r s (systemAbs uv) = coupledPowerTerm h p r s uv := by
  simp only [coupledPowerTerm_def, systemAbs]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_abs_ae ENNReal.ofReal_ne_top uv.1.1,
    W1p.value_abs_ae ENNReal.ofReal_ne_top uv.2.1] with x hx1 hx2
  dsimp only [w1p0Abs]
  rw [hx1, hx2, abs_abs, abs_abs]

theorem energyJ_systemAbs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    energyJ f g h p q r s lam mu (systemAbs uv) = energyJ f g h p q r s lam mu uv := by
  simp only [energyJ_def, pGradNormPow_systemAbs, singlePowerTerm_systemAbs,
    coupledPowerTerm_systemAbs]

theorem nehariPsi_systemAbs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    nehariPsi f g h p q r s lam mu (systemAbs uv) = nehariPsi f g h p q r s lam mu uv := by
  simp only [nehariPsi_def, pGradNormPow_systemAbs, singlePowerTerm_systemAbs,
    coupledPowerTerm_systemAbs]

theorem nehariDerivSelf_systemAbs {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    nehariDerivSelf f g h p q r s lam mu (systemAbs uv) =
      nehariDerivSelf f g h p q r s lam mu uv := by
  simp only [nehariDerivSelf_def, pGradNormPow_systemAbs, singlePowerTerm_systemAbs,
    coupledPowerTerm_systemAbs]

theorem systemAbs_mem_nehariPlus_iff {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    systemAbs uv ∈ nehariPlus m Ω f g h p q r s lam mu ↔
      uv ∈ nehariPlus m Ω f g h p q r s lam mu := by
  simp only [mem_nehariPlus_iff, mem_nehariManifold_iff, ne_eq, systemAbs_eq_zero_iff,
    nehariPsi_systemAbs, nehariDerivSelf_systemAbs]

theorem systemAbs_mem_nehariMinus_iff {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (f g h : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (uv : SystemSobolevSpace m Ω p) :
    systemAbs uv ∈ nehariMinus m Ω f g h p q r s lam mu ↔
      uv ∈ nehariMinus m Ω f g h p q r s lam mu := by
  simp only [mem_nehariMinus_iff, mem_nehariManifold_iff, ne_eq, systemAbs_eq_zero_iff,
    nehariPsi_systemAbs, nehariDerivSelf_systemAbs]

variable [NeZero N]

private lemma continuous_nehariDerivSelf_mult
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    Continuous (nehariDerivSelf (m := m) (Ω := Ω) f g h p q r s lam mu) := by
  have hc1 := contDiff_one_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hfd : Continuous (fun uv : SystemSobolevSpace m Ω p ↦
      fderiv ℝ (nehariPsi f g h p q r s lam mu) uv uv) :=
    (hc1.continuous_fderiv one_ne_zero).clm_apply continuous_id
  refine hfd.congr fun uv ↦ ?_
  exact fderiv_nehariPsi_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv

private lemma isWeakSolutionSystem_of_nehariPlus_min
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu : ℝ}
    {uv₀ : SystemSobolevSpace m Ω p} (hplus : uv₀ ∈ nehariPlus m Ω f g h p q r s lam mu)
    (hmin : ∀ uv ∈ nehariPlus m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu uv₀ ≤ energyJ f g h p q r s lam mu uv) :
    IsWeakSolutionSystem f g h p q r s lam mu uv₀ := by
  have hplus' := mem_nehariPlus_iff.mp hplus
  have hcont :=
    continuous_nehariDerivSelf_mult (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hcont.continuousAt (x := uv₀)) (nehariDerivSelf f g h p q r s lam mu uv₀ / 2)
    (half_pos hplus'.2)
  refine isWeakSolutionSystem_of_nehari_localMin hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
    hplus'.1 (fun h0 ↦ lt_irrefl _ ((mem_nehariZero_iff.mp h0).2 ▸ hplus'.2))
    ⟨δ, hδ_pos, fun uv huv hdist ↦ ?_⟩
  have hd_pos : 0 < nehariDerivSelf f g h p q r s lam mu uv := by
    have h1 := Real.dist_eq (nehariDerivSelf f g h p q r s lam mu uv)
      (nehariDerivSelf f g h p q r s lam mu uv₀) ▸ hδ (by simpa [dist_eq_norm] using hdist)
    linarith [(abs_lt.mp h1).1]
  exact hmin uv (mem_nehariPlus_iff.mpr ⟨huv, hd_pos⟩)

private lemma isWeakSolutionSystem_of_nehariMinus_min
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu : ℝ}
    {uv₀ : SystemSobolevSpace m Ω p} (hminus : uv₀ ∈ nehariMinus m Ω f g h p q r s lam mu)
    (hmin : ∀ uv ∈ nehariMinus m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu uv₀ ≤ energyJ f g h p q r s lam mu uv) :
    IsWeakSolutionSystem f g h p q r s lam mu uv₀ := by
  have hminus' := mem_nehariMinus_iff.mp hminus
  have hcont :=
    continuous_nehariDerivSelf_mult (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hcont.continuousAt (x := uv₀)) (-nehariDerivSelf f g h p q r s lam mu uv₀ / 2)
    (half_pos (neg_pos.mpr hminus'.2))
  refine isWeakSolutionSystem_of_nehari_localMin hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
    hminus'.1 (fun h0 ↦ lt_irrefl _ ((mem_nehariZero_iff.mp h0).2 ▸ hminus'.2))
    ⟨δ, hδ_pos, fun uv huv hdist ↦ ?_⟩
  have hd_neg : nehariDerivSelf f g h p q r s lam mu uv < 0 := by
    have h1 := Real.dist_eq (nehariDerivSelf f g h p q r s lam mu uv)
      (nehariDerivSelf f g h p q r s lam mu uv₀) ▸ hδ (by simpa [dist_eq_norm] using hdist)
    linarith [(abs_lt.mp h1).2]
  exact hmin uv (mem_nehariMinus_iff.mpr ⟨huv, hd_neg⟩)

private lemma exists_lower_bound_pGradNormPow_on_nehariMinus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    ∃ g_min > 0, ∀ w ∈ nehariMinus m Ω f g h p q r s lam mu,
      g_min ≤ pGradNormPow p w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hhrs_q : 0 < r + s - q := by linarith
  have hhrs_p : 0 < r + s - p := sub_pos.mpr hprs
  obtain ⟨_, Mh, hMh_nn, hMh⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  have hSrs_pos : 0 < bestSobolevConst m Ω p (r + s) :=
    bestSobolevConst_pos hne hΩ hp (by linarith : 1 < r + s) hsub_rs
  set C_low : ℝ := (p - q) / ((r + s - q) * (Mh + 1) *
    (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p))
  have hC_low_pos : 0 < C_low := by
    have : 0 < p - q := sub_pos.mpr hqp
    positivity
  refine ⟨C_low ^ (p / (r + s - p)), Real.rpow_pos_of_pos hC_low_pos _, fun w hw ↦ ?_⟩
  obtain ⟨hw_man, hd⟩ := mem_nehariMinus_iff.mp hw
  have hw_ne : w ≠ 0 := (mem_nehariManifold_iff.mp hw_man).1
  have hn_pos : 0 < pGradNorm p w := pGradNorm_pos_of_ne_zero hΩ hp hw_ne
  have hpow_p : pGradNormPow p w = (pGradNorm p w) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p w), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  rw [nehariDerivSelf_eq_sub_coupled hw_man, hpow_p] at hd
  have hcoup_le : coupledPowerTerm h p r s w ≤
      (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
        (pGradNorm p w) ^ (r + s) :=
    coupledPowerTerm_le_bestSobolevConst hne hΩ hh hp hr hs hprs hsub_rs hMh w
  have h1 : (p - q) * (pGradNorm p w) ^ p ≤
      (r + s - q) * ((Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
        (pGradNorm p w) ^ (r + s)) := by
    have hc_mul := mul_le_mul_of_nonneg_left hcoup_le hhrs_q.le
    linarith
  have hsplit : (pGradNorm p w) ^ (r + s) =
      (pGradNorm p w) ^ p * (pGradNorm p w) ^ (r + s - p) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [hsplit] at h1
  have hden_pos : 0 < (r + s - q) * (Mh + 1) *
      (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) := by positivity
  have hlow_clow : C_low ≤ (pGradNorm p w) ^ (r + s - p) := by
    dsimp only [C_low]
    rw [div_le_iff₀ hden_pos]
    have hp_pow_pos : 0 < (pGradNorm p w) ^ p := Real.rpow_pos_of_pos hn_pos p
    have h2 : (p - q) * (pGradNorm p w) ^ p ≤
        ((pGradNorm p w) ^ (r + s - p) *
          ((r + s - q) * (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p))) *
          (pGradNorm p w) ^ p := by linarith
    exact le_of_mul_le_mul_right h2 hp_pow_pos
  have hrpow := Real.rpow_le_rpow hC_low_pos.le hlow_clow (div_pos hp0 hhrs_p).le
  rwa [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ p hhrs_p.ne', ← hpow_p] at hrpow

omit [NeZero N] in
private lemma scalar_energyJ_lt_zero_of_nehariPlus {p q r s G S C : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hqp : q < p) (hprs : p < r + s) (hG : 0 < G)
    (hψ : G - S - C = 0) (hd : 0 < p * G - q * S - (r + s) * C) :
    (1 / p) * G - (1 / q) * S - (1 / (r + s)) * C < 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  have hS : S = G - C := by linarith
  have hhd : 0 < (p - q) * G - (r + s - q) * C := by
    have heq : p * G - q * S - (r + s) * C = (p - q) * G - (r + s - q) * C := by
      rw [hS]; ring
    linarith
  have hlt_C : (r + s - q) * C < (p - q) * G := sub_pos.mp hhd
  have hmul : p * ((r + s - q) * C) < p * ((p - q) * G) := mul_lt_mul_of_pos_left hlt_C hp0
  have hprod : p * q * (r + s) * ((1 / p) * G - (1 / q) * S - (1 / (r + s)) * C) =
      (q - p) * (r + s) * G + p * ((r + s - q) * C) := by
    rw [hS]
    field_simp [hp0.ne', hq0.ne', hrs0.ne']
    ring
  have hrhs_neg : (q - p) * (r + s) * G + p * ((r + s - q) * C) < 0 := by
    have hpos_gap : 0 < (p - q) * (r + s - p) * G :=
      mul_pos (mul_pos (sub_pos.mpr hqp) (sub_pos.mpr hprs)) hG
    have hid : (q - p) * (r + s) * G + p * ((p - q) * G) = -((p - q) * (r + s - p) * G) := by
      ring
    linarith
  have hmul_neg : p * q * (r + s) * ((1 / p) * G - (1 / q) * S - (1 / (r + s)) * C) < 0 :=
    hprod.symm ▸ hrhs_neg
  by_contra! hge
  have hnonneg : 0 ≤ p * q * (r + s) * ((1 / p) * G - (1 / q) * S - (1 / (r + s)) * C) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp0.le hq0.le) hrs0.le) hge
  linarith

/-- Branch-existence criterion for `M^+_{λ,μ}`: when `M^0_{λ,μ} = ∅`, `M^+_{λ,μ} ≠ ∅`, and
`η * ‖uv‖^p ≤ |⟨ψ'_{λ,μ}(uv), uv⟩|` on `M_{λ,μ}`, system `(E_{λ,μ})` admits a nontrivial
nonnegative weak solution `(u_0^+, v_0^+) ∈ M^+_{λ,μ}` with
`J_{λ,μ}(u_0^+, v_0^+) = α^+_{λ,μ} < 0`. -/
theorem exists_nonneg_solution_nehariPlus_of_nondeg
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hemp : nehariZero m Ω f g h p q r s lam mu = ∅)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|)
    (hne_plus : (nehariPlus m Ω f g h p q r s lam mu).Nonempty) :
    ∃ uv_pos : SystemSobolevSpace m Ω p,
      uv_pos ∈ nehariPlus m Ω f g h p q r s lam mu ∧
      (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.1.1 x) ∧
      (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.2.1 x) ∧
      IsWeakSolutionSystem f g h p q r s lam mu uv_pos ∧
      energyJ f g h p q r s lam mu uv_pos = alphaPlus m Ω f g h p q r s lam mu ∧
      alphaPlus m Ω f g h p q r s lam mu < 0 := by
  have hα_neg : alphaPlus m Ω f g h p q r s lam mu < 0 :=
    alphaPlus_lt_zero hne hΩ hf hg hp hq hqp hprs hsub_rs hne_plus
  obtain ⟨uv, huv_plus, huv_lim, huv_ps⟩ :=
    exists_ps_seq_nehariPlus hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta hnondeg hne_plus
  obtain ⟨Bgrad, _, hBgrad⟩ :=
    energyJ_coercive_on_nehariManifold (m := m) hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu 1
  have huv_grad_bdd : ∀ n, pGradNorm p (uv n) ≤ Bgrad := by
    intro n
    by_contra! hgt
    obtain ⟨huv_man, hd⟩ := mem_nehariPlus_iff.mp (huv_plus n)
    obtain ⟨huv_ne, hψ⟩ := mem_nehariManifold_iff.mp huv_man
    have h1 := hBgrad (uv n) huv_man hgt.le
    have h2 : energyJ f g h p q r s lam mu (uv n) < 0 := by
      have hgp : 0 < pGradNormPow p (uv n) := pGradNormPow_pos_of_ne_zero hΩ hp huv_ne
      rw [energyJ_def]
      rw [nehariPsi_def] at hψ
      rw [nehariDerivSelf_def] at hd
      exact scalar_energyJ_lt_zero_of_nehariPlus hp hq hqp hprs hgp hψ hd
    linarith
  obtain ⟨Cnorm, hCnorm_pos, hCnorm⟩ := norm_le_of_pGradNorm_le (m := m) hΩ hp
  have huv_bdd : ∃ B : ℝ, ∀ n, ‖uv n‖ ≤ B :=
    ⟨Cnorm * Bgrad, fun n ↦ (hCnorm (uv n)).trans
      (mul_le_mul_of_nonneg_left (huv_grad_bdd n) hCnorm_pos.le)⟩
  have hderiv0 : Tendsto (fun n ↦ fderiv ℝ (energyJ f g h p q r s lam mu) (uv n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr huv_ps
  obtain ⟨uv₀, hsol₀, φ, hφ_mono, hconv₀⟩ :=
    exists_subseq_tendsto_of_bounded_ps hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv
      huv_bdd hderiv0
  have hJ_cont :=
    (contDiff_one_energyJ (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  have hJ_uv₀ : energyJ f g h p q r s lam mu uv₀ = alphaPlus m Ω f g h p q r s lam mu :=
    tendsto_nhds_unique ((hJ_cont.tendsto uv₀).comp hconv₀) (huv_lim.comp hφ_mono.tendsto_atTop)
  have huv₀_ne : uv₀ ≠ 0 := by
    rintro rfl
    have hJ0 : energyJ f g h p q r s lam mu (0 : SystemSobolevSpace m Ω p) = 0 :=
      energyJ_zero_eq f g h hp hq hr hs
    linarith [hJ0.symm.trans hJ_uv₀]
  have hψ_uv₀ : nehariPsi f g h p q r s lam mu uv₀ = 0 := by
    have hfd0 := (fderiv_energyJ_eq_zero_iff hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
      uv₀).mpr hsol₀
    have hself := fderiv_energyJ_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv₀
    have h0 : fderiv ℝ (energyJ f g h p q r s lam mu) uv₀ uv₀ = 0 :=
      (congrArg (fun L : SystemSobolevSpace m Ω p →L[ℝ] ℝ ↦ L uv₀) hfd0).trans
        (zero_apply uv₀)
    exact hself.symm.trans h0
  have hd_cont :=
    continuous_nehariDerivSelf_mult (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hd_nonneg : 0 ≤ nehariDerivSelf f g h p q r s lam mu uv₀ :=
    ge_of_tendsto' ((hd_cont.tendsto uv₀).comp hconv₀) fun k ↦
      (mem_nehariPlus_iff.mp (huv_plus (φ k))).2.le
  have hd_ne : nehariDerivSelf f g h p q r s lam mu uv₀ ≠ 0 := by
    intro h0
    have hmem0 : uv₀ ∈ nehariZero m Ω f g h p q r s lam mu :=
      mem_nehariZero_iff.mpr ⟨mem_nehariManifold_iff.mpr ⟨huv₀_ne, hψ_uv₀⟩, h0⟩
    rw [hemp] at hmem0
    exact hmem0
  have huv₀_plus : uv₀ ∈ nehariPlus m Ω f g h p q r s lam mu :=
    mem_nehariPlus_iff.mpr
      ⟨mem_nehariManifold_iff.mpr ⟨huv₀_ne, hψ_uv₀⟩, lt_of_le_of_ne hd_nonneg hd_ne.symm⟩
  have hbdd_plus : BddBelow (energyJ f g h p q r s lam mu '' nehariPlus m Ω f g h p q r s lam mu) :=
    (bddBelow_energyJ_on_nehariManifold hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu).mono
      (image_mono fun _ h ↦ (mem_nehariPlus_iff.mp h).1)
  have hmin_plus : ∀ w ∈ nehariPlus m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu (systemAbs uv₀) ≤ energyJ f g h p q r s lam mu w := by
    intro w hw
    rw [energyJ_systemAbs, hJ_uv₀, alphaPlus_def]
    exact csInf_le hbdd_plus ⟨w, hw, rfl⟩
  have habs_plus : systemAbs uv₀ ∈ nehariPlus m Ω f g h p q r s lam mu :=
    (systemAbs_mem_nehariPlus_iff f g h uv₀).mpr huv₀_plus
  refine ⟨systemAbs uv₀, habs_plus, w1p0Abs_value_nonneg_ae uv₀.1, w1p0Abs_value_nonneg_ae uv₀.2,
    isWeakSolutionSystem_of_nehariPlus_min hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs habs_plus
      hmin_plus,
    (energyJ_systemAbs f g h uv₀).trans hJ_uv₀, hα_neg⟩

/-- Branch-existence criterion for `M^-_{λ,μ}`: when `M^0_{λ,μ} = ∅`, `M^-_{λ,μ} ≠ ∅`, and
`η * ‖uv‖^p ≤ |⟨ψ'_{λ,μ}(uv), uv⟩|` on `M_{λ,μ}`, system `(E_{λ,μ})` admits a nontrivial
nonnegative weak solution `(u_0^-, v_0^-) ∈ M^-_{λ,μ}` with
`J_{λ,μ}(u_0^-, v_0^-) = α^-_{λ,μ}`. -/
theorem exists_nonneg_solution_nehariMinus_of_nondeg
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hemp : nehariZero m Ω f g h p q r s lam mu = ∅)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|)
    (hne_minus : (nehariMinus m Ω f g h p q r s lam mu).Nonempty) :
    ∃ uv_neg : SystemSobolevSpace m Ω p,
      uv_neg ∈ nehariMinus m Ω f g h p q r s lam mu ∧
      (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.1.1 x) ∧
      (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.2.1 x) ∧
      IsWeakSolutionSystem f g h p q r s lam mu uv_neg ∧
      energyJ f g h p q r s lam mu uv_neg = alphaMinus m Ω f g h p q r s lam mu := by
  obtain ⟨uv, huv_minus, huv_lim, huv_ps⟩ :=
    exists_ps_seq_nehariMinus hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta hnondeg hne_minus
  obtain ⟨Bgrad, _, hBgrad⟩ :=
    energyJ_coercive_on_nehariManifold (m := m) hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu
      (|alphaMinus m Ω f g h p q r s lam mu| + 2)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp huv_lim 1 zero_lt_one
  have huv_grad_bdd : ∀ n, pGradNorm p (uv n) ≤
      max Bgrad (Finset.sup' (Finset.range (N₀ + 1)) Finset.nonempty_range_add_one
        (fun k ↦ pGradNorm p (uv k))) := by
    intro n
    rcases le_or_gt n N₀ with hle | hgt
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup' (fun k ↦ pGradNorm p (uv k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    · refine le_trans ?_ (le_max_left _ _)
      by_contra! hgrad
      have h1 := hBgrad (uv n) (mem_nehariMinus_iff.mp (huv_minus n)).1 hgrad.le
      have h2 := Real.dist_eq (energyJ f g h p q r s lam mu (uv n))
        (alphaMinus m Ω f g h p q r s lam mu) ▸ hN₀ n hgt.le
      linarith [(abs_lt.mp h2).2, le_abs_self (alphaMinus m Ω f g h p q r s lam mu)]
  obtain ⟨Cnorm, hCnorm_pos, hCnorm⟩ := norm_le_of_pGradNorm_le (m := m) hΩ hp
  have huv_bdd : ∃ B : ℝ, ∀ n, ‖uv n‖ ≤ B :=
    ⟨Cnorm * max Bgrad (Finset.sup' (Finset.range (N₀ + 1)) Finset.nonempty_range_add_one
        (fun k ↦ pGradNorm p (uv k))),
      fun n ↦ (hCnorm (uv n)).trans
        (mul_le_mul_of_nonneg_left (huv_grad_bdd n) hCnorm_pos.le)⟩
  have hderiv0 : Tendsto (fun n ↦ fderiv ℝ (energyJ f g h p q r s lam mu) (uv n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr huv_ps
  obtain ⟨uv₀, hsol₀, φ, hφ_mono, hconv₀⟩ :=
    exists_subseq_tendsto_of_bounded_ps hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv
      huv_bdd hderiv0
  have hJ_cont :=
    (contDiff_one_energyJ (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  have hJ_uv₀ : energyJ f g h p q r s lam mu uv₀ = alphaMinus m Ω f g h p q r s lam mu :=
    tendsto_nhds_unique ((hJ_cont.tendsto uv₀).comp hconv₀) (huv_lim.comp hφ_mono.tendsto_atTop)
  obtain ⟨g_min, hg_min_pos, hg_min⟩ :=
    exists_lower_bound_pGradNormPow_on_nehariMinus (m := m) (f := f) (g := g) hne hΩ hh hp hqp
      hr hs hprs hsub_rs lam mu
  have hgp_cont : Continuous (pGradNormPow (m := m) (Ω := Ω) p) := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have h1L : Continuous (fun w : SystemSobolevSpace m Ω p ↦
        ‖W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p) w.1.1‖ ^ p) :=
      ((W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).norm.rpow_const fun _ ↦ Or.inr hp0.le
    have h2L : Continuous (fun w : SystemSobolevSpace m Ω p ↦
        ‖W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p) w.2.1‖ ^ p) :=
      ((W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).norm.rpow_const fun _ ↦ Or.inr hp0.le
    have h1 : Continuous (fun w : SystemSobolevSpace m Ω p ↦
        ‖W1p.gradient (mu := m) w.1.1‖ ^ p) := by
      simpa only [W1p.gradientL_apply] using h1L
    have h2 : Continuous (fun w : SystemSobolevSpace m Ω p ↦
        ‖W1p.gradient (mu := m) w.2.1‖ ^ p) := by
      simpa only [W1p.gradientL_apply] using h2L
    exact (h1.add h2).congr fun w ↦ (pGradNormPow_def p w).symm
  have hgp_uv₀ : g_min ≤ pGradNormPow p uv₀ :=
    ge_of_tendsto' ((hgp_cont.tendsto uv₀).comp hconv₀) fun k ↦ hg_min (uv (φ k)) (huv_minus (φ k))
  have huv₀_ne : uv₀ ≠ 0 := by
    rintro rfl
    rw [pGradNormPow_zero hp] at hgp_uv₀
    linarith
  have hψ_uv₀ : nehariPsi f g h p q r s lam mu uv₀ = 0 := by
    have hfd0 := (fderiv_energyJ_eq_zero_iff hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
      uv₀).mpr hsol₀
    have hself := fderiv_energyJ_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv₀
    have h0 : fderiv ℝ (energyJ f g h p q r s lam mu) uv₀ uv₀ = 0 :=
      (congrArg (fun L : SystemSobolevSpace m Ω p →L[ℝ] ℝ ↦ L uv₀) hfd0).trans
        (zero_apply uv₀)
    exact hself.symm.trans h0
  have hd_cont :=
    continuous_nehariDerivSelf_mult (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hd_nonpos : nehariDerivSelf f g h p q r s lam mu uv₀ ≤ 0 :=
    le_of_tendsto' ((hd_cont.tendsto uv₀).comp hconv₀) fun k ↦
      (mem_nehariMinus_iff.mp (huv_minus (φ k))).2.le
  have hd_ne : nehariDerivSelf f g h p q r s lam mu uv₀ ≠ 0 := by
    intro h0
    have hmem0 : uv₀ ∈ nehariZero m Ω f g h p q r s lam mu :=
      mem_nehariZero_iff.mpr ⟨mem_nehariManifold_iff.mpr ⟨huv₀_ne, hψ_uv₀⟩, h0⟩
    rw [hemp] at hmem0
    exact hmem0
  have huv₀_minus : uv₀ ∈ nehariMinus m Ω f g h p q r s lam mu :=
    mem_nehariMinus_iff.mpr
      ⟨mem_nehariManifold_iff.mpr ⟨huv₀_ne, hψ_uv₀⟩, lt_of_le_of_ne hd_nonpos hd_ne⟩
  have hbdd_minus :
      BddBelow (energyJ f g h p q r s lam mu '' nehariMinus m Ω f g h p q r s lam mu) :=
    (bddBelow_energyJ_on_nehariManifold hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu).mono
      (image_mono fun _ h ↦ (mem_nehariMinus_iff.mp h).1)
  have hmin_minus : ∀ w ∈ nehariMinus m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu (systemAbs uv₀) ≤ energyJ f g h p q r s lam mu w := by
    intro w hw
    rw [energyJ_systemAbs, hJ_uv₀, alphaMinus_def]
    exact csInf_le hbdd_minus ⟨w, hw, rfl⟩
  have habs_minus : systemAbs uv₀ ∈ nehariMinus m Ω f g h p q r s lam mu :=
    (systemAbs_mem_nehariMinus_iff f g h uv₀).mpr huv₀_minus
  refine ⟨systemAbs uv₀, habs_minus, w1p0Abs_value_nonneg_ae uv₀.1, w1p0Abs_value_nonneg_ae uv₀.2,
    isWeakSolutionSystem_of_nehariMinus_min hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs habs_minus
      hmin_minus,
    (energyJ_systemAbs f g h uv₀).trans hJ_uv₀⟩

/-- **Theorem 3.1 (`\label{maintheorem1}`, `Kazemipoor,Ebrahimi.tex`, lines 332–397).**
Under the standing assumptions on `Ω`, exponents `1 < q < p < r + s < p^*` (`r > 1, s > 1`),
and continuous weights `f, g, h ∈ C(closure Ω)` with `f^± ≢ 0` on `Ω` (strictly generalizing
`f^±, g^±, h^± ≢ 0`), there exist `λ_0 > 0` and `μ_0 > 0` such that for all `0 < |λ| < λ_0` and
`0 < |μ| < μ_0`, system `(E_{λ,μ})` admits a nontrivial nonnegative weak solution
`(u_0^+, v_0^+) ∈ M^+_{λ,μ}` satisfying `J_{λ,μ}(u_0^+, v_0^+) = α^+_{λ,μ} < 0`. -/
theorem exists_nonneg_solution_nehariPlus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < f x)
    (hf_neg : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), f x < 0)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    ∃ lam₀ > 0, ∃ mu₀ > 0, ∀ lam mu : ℝ,
      0 < |lam| → |lam| < lam₀ → 0 < |mu| → |mu| < mu₀ →
      ∃ uv_pos : SystemSobolevSpace m Ω p,
        uv_pos ≠ 0 ∧
        uv_pos ∈ nehariPlus m Ω f g h p q r s lam mu ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.1.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.2.1 x) ∧
        IsWeakSolutionSystem f g h p q r s lam mu uv_pos ∧
        energyJ f g h p q r s lam mu uv_pos = alphaPlus m Ω f g h p q r s lam mu ∧
        alphaPlus m Ω f g h p q r s lam mu < 0 := by
  obtain ⟨lam₁, hlam₁, mu₁, hmu₁, eta, heta, hnondeg⟩ :=
    exists_threshold_abs_nehariDerivSelf_ge (m := m) hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
  refine ⟨lam₁, hlam₁, mu₁, hmu₁, fun lam mu hlam_pos hlam_lt hmu_pos hmu_lt ↦ ?_⟩
  have hemp : nehariZero m Ω f g h p q r s lam mu = ∅ := by
    ext uv
    simp only [mem_empty_iff_false, iff_false]
    intro huv0
    obtain ⟨huv_man, huv_d0⟩ := mem_nehariZero_iff.mp huv0
    have hnd := hnondeg lam mu hlam_pos hlam_lt hmu_pos hmu_lt uv huv_man
    have hgp := pGradNormPow_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp huv_man).1
    rw [huv_d0, abs_zero] at hnd
    linarith [mul_pos heta hgp]
  have hne_plus : (nehariPlus m Ω f g h p q r s lam mu).Nonempty :=
    exists_mem_nehariPlus_of_signChanging (m := m) hΩ hf hf_pos hf_neg hp hq hqp hs hprs
      (abs_pos.mp hlam_pos)
  obtain ⟨uv_pos, hmem, hu, hv, hsol, hJ, hneg⟩ :=
    exists_nonneg_solution_nehariPlus_of_nondeg hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
      heta hemp (hnondeg lam mu hlam_pos hlam_lt hmu_pos hmu_lt) hne_plus
  exact ⟨uv_pos, (mem_nehariManifold_iff.mp (mem_nehariPlus_iff.mp hmem).1).1, hmem, hu, hv, hsol,
    hJ, hneg⟩

/-- **Theorem 3.2 (`\label{maintheorem2}`, `Kazemipoor,Ebrahimi.tex`, lines 398–427).**
Under the standing assumptions on `Ω`, exponents `1 < q < p < r + s < p^*` (`r > 1, s > 1`),
and continuous weights `f, g, h ∈ C(closure Ω)` with `h^+ ≢ 0` on `Ω` (strictly generalizing
`f^±, g^±, h^± ≢ 0`), there exist `λ_0 > 0` and `μ_0 > 0` such that for all `0 < |λ| < λ_0` and
`0 < |μ| < μ_0`, system `(E_{λ,μ})` admits a nontrivial nonnegative weak solution
`(u_0^-, v_0^-) ∈ M^-_{λ,μ}` satisfying `J_{λ,μ}(u_0^-, v_0^-) = α^-_{λ,μ}`. -/
theorem exists_nonneg_solution_nehariMinus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < h x)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    ∃ lam₀ > 0, ∃ mu₀ > 0, ∀ lam mu : ℝ,
      0 < |lam| → |lam| < lam₀ → 0 < |mu| → |mu| < mu₀ →
      ∃ uv_neg : SystemSobolevSpace m Ω p,
        uv_neg ≠ 0 ∧
        uv_neg ∈ nehariMinus m Ω f g h p q r s lam mu ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.1.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.2.1 x) ∧
        IsWeakSolutionSystem f g h p q r s lam mu uv_neg ∧
        energyJ f g h p q r s lam mu uv_neg = alphaMinus m Ω f g h p q r s lam mu := by
  obtain ⟨lam₁, hlam₁, mu₁, hmu₁, eta, heta, hnondeg⟩ :=
    exists_threshold_abs_nehariDerivSelf_ge (m := m) hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
  obtain ⟨delta₁, hdelta₁_pos, hne_minus_all⟩ :=
    exists_mem_nehariMinus_of_signChanging (m := m) hΩ hf hg hh hh_pos hp hq hqp hprs hsub_rs
  refine ⟨min lam₁ (delta₁ / 2), lt_min hlam₁ (half_pos hdelta₁_pos),
    min mu₁ (delta₁ / 2), lt_min hmu₁ (half_pos hdelta₁_pos),
    fun lam mu hlam_pos hlam_lt hmu_pos hmu_lt ↦ ?_⟩
  have hlam_lt₁ : |lam| < lam₁ := hlam_lt.trans_le (min_le_left _ _)
  have hmu_lt₁ : |mu| < mu₁ := hmu_lt.trans_le (min_le_left _ _)
  have hlam_mu_lt : |lam| + |mu| < delta₁ := by
    linarith [hlam_lt.trans_le (min_le_right lam₁ (delta₁ / 2)),
      hmu_lt.trans_le (min_le_right mu₁ (delta₁ / 2))]
  have hemp : nehariZero m Ω f g h p q r s lam mu = ∅ := by
    ext uv
    simp only [mem_empty_iff_false, iff_false]
    intro huv0
    obtain ⟨huv_man, huv_d0⟩ := mem_nehariZero_iff.mp huv0
    have hnd := hnondeg lam mu hlam_pos hlam_lt₁ hmu_pos hmu_lt₁ uv huv_man
    have hgp := pGradNormPow_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp huv_man).1
    rw [huv_d0, abs_zero] at hnd
    linarith [mul_pos heta hgp]
  have hne_minus : (nehariMinus m Ω f g h p q r s lam mu).Nonempty :=
    hne_minus_all lam mu hlam_mu_lt
  obtain ⟨uv_neg, hmem, hu, hv, hsol, hJ⟩ :=
    exists_nonneg_solution_nehariMinus_of_nondeg hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
      heta hemp (hnondeg lam mu hlam_pos hlam_lt₁ hmu_pos hmu_lt₁) hne_minus
  exact ⟨uv_neg, (mem_nehariManifold_iff.mp (mem_nehariMinus_iff.mp hmem).1).1, hmem, hu, hv, hsol,
    hJ⟩

/-- **Theorem 1.1 (`Kazemipoor,Ebrahimi.tex`, lines 121–125 & 429–436).** Assume `Ω ⊂ ℝ^N` is a
nonempty bounded open domain, `1 < q < p < r + s < p^*` with `r > 1, s > 1` (in particular
`r > p, s > p`), and `f, g, h ∈ C(closure Ω)` satisfy `f^± ≢ 0` and `h^+ ≢ 0` on `Ω` (strictly
generalizing `f^±, g^±, h^± ≢ 0`). Then there exist `λ_0 > 0` and `μ_0 > 0` such that for all
`0 < |λ| < λ_0` and `0 < |μ| < μ_0`, system `(E_{λ,μ})` admits at least two distinct nontrivial
nonnegative weak solutions `(u_0^+, v_0^+) ∈ M^+_{λ,μ}` and `(u_0^-, v_0^-) ∈ M^-_{λ,μ}` with
`J_{λ,μ}(u_0^+, v_0^+) = α^+_{λ,μ} < 0` and `J_{λ,μ}(u_0^-, v_0^-) = α^-_{λ,μ}`. -/
theorem exists_two_distinct_nonneg_solutions
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < f x)
    (hf_neg : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), f x < 0)
    (hh_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < h x)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    ∃ lam₀ > 0, ∃ mu₀ > 0, ∀ lam mu : ℝ,
      0 < |lam| → |lam| < lam₀ → 0 < |mu| → |mu| < mu₀ →
      ∃ uv_pos uv_neg : SystemSobolevSpace m Ω p,
        uv_pos ≠ 0 ∧ uv_neg ≠ 0 ∧ uv_pos ≠ uv_neg ∧
        uv_pos ∈ nehariPlus m Ω f g h p q r s lam mu ∧
        uv_neg ∈ nehariMinus m Ω f g h p q r s lam mu ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.1.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.2.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.1.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.2.1 x) ∧
        IsWeakSolutionSystem f g h p q r s lam mu uv_pos ∧
        IsWeakSolutionSystem f g h p q r s lam mu uv_neg ∧
        energyJ f g h p q r s lam mu uv_pos = alphaPlus m Ω f g h p q r s lam mu ∧
        alphaPlus m Ω f g h p q r s lam mu < 0 ∧
        energyJ f g h p q r s lam mu uv_neg = alphaMinus m Ω f g h p q r s lam mu := by
  obtain ⟨lam₁, hlam₁, mu₁, hmu₁, hplus⟩ :=
    exists_nonneg_solution_nehariPlus (m := m) hne hΩ hf hg hh hf_pos hf_neg
      hp hq hqp hr hs hprs hsub_rs
  obtain ⟨lam₂, hlam₂, mu₂, hmu₂, hminus⟩ :=
    exists_nonneg_solution_nehariMinus (m := m) hne hΩ hf hg hh hh_pos
      hp hq hqp hr hs hprs hsub_rs
  refine ⟨min lam₁ lam₂, lt_min hlam₁ hlam₂, min mu₁ mu₂, lt_min hmu₁ hmu₂,
    fun lam mu hlam_pos hlam_lt hmu_pos hmu_lt ↦ ?_⟩
  obtain ⟨uv_pos, hpos_ne, hpos_mem, hpos_u, hpos_v, hpos_sol, hpos_J, hpos_neg⟩ :=
    hplus lam mu hlam_pos (hlam_lt.trans_le (min_le_left _ _)) hmu_pos
      (hmu_lt.trans_le (min_le_left _ _))
  obtain ⟨uv_neg, hneg_ne, hneg_mem, hneg_u, hneg_v, hneg_sol, hneg_J⟩ :=
    hminus lam mu hlam_pos (hlam_lt.trans_le (min_le_right _ _)) hmu_pos
      (hmu_lt.trans_le (min_le_right _ _))
  have hne_distinct : uv_pos ≠ uv_neg := by
    intro heq
    have h1 := (mem_nehariPlus_iff.mp hpos_mem).2
    have h2 := heq ▸ (mem_nehariMinus_iff.mp hneg_mem).2
    linarith
  exact ⟨uv_pos, uv_neg, hpos_ne, hneg_ne, hne_distinct, hpos_mem, hneg_mem,
    hpos_u, hpos_v, hneg_u, hneg_v, hpos_sol, hneg_sol, hpos_J, hpos_neg, hneg_J⟩

/-- **Single-parameter semilinear specialization `(E_λ)` (`Kazemipoor,Ebrahimi.tex`, lines 69–88).**
Specializing Theorem 1.1 to `p = 2`, `f = g = a`, `h = b`, `μ = λ`, `r = α`, `s = β` under
`a^± ≢ 0` and `b^+ ≢ 0` on `Ω` (strictly generalizing `a^±, b^± ≢ 0`) yields `λ_0 > 0` such that
for `0 < λ < λ_0`, system `(E_λ)` admits two distinct nontrivial nonnegative weak solutions
`(u^+, v^+) ∈ M^+_λ(Ω)` and `(u^-, v^-) ∈ M^-_λ(Ω)`. -/
theorem exists_two_distinct_nonneg_solutions_p2_singleParam
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {a b : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : ContinuousOn a (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hb : ContinuousOn b (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (ha_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < a x)
    (ha_neg : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), a x < 0)
    (hb_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < b x)
    {q α β : ℝ} (hq : 1 < q) (hq2 : q < 2) (hα : 1 < α) (hβ : 1 < β) (h2ab : 2 < α + β)
    (hsub_ab : IsSubcriticalExponent N 2 (α + β)) :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    ∃ lam₀ > 0, ∀ lam : ℝ, 0 < lam → lam < lam₀ →
      ∃ uv_pos uv_neg : SystemSobolevSpace m Ω 2,
        uv_pos ≠ 0 ∧ uv_neg ≠ 0 ∧ uv_pos ≠ uv_neg ∧
        uv_pos ∈ nehariPlus m Ω a a b 2 q α β lam lam ∧
        uv_neg ∈ nehariMinus m Ω a a b 2 q α β lam lam ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.1.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_pos.2.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.1.1 x) ∧
        (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (mu := m) uv_neg.2.1 x) ∧
        IsWeakSolutionSystem a a b 2 q α β lam lam uv_pos ∧
        IsWeakSolutionSystem a a b 2 q α β lam lam uv_neg := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  obtain ⟨lam₁, hlam₁, mu₁, hmu₁, hmain⟩ :=
    exists_two_distinct_nonneg_solutions (m := m) hne hΩ ha ha hb ha_pos ha_neg
      hb_pos one_lt_two hq hq2 hα hβ h2ab hsub_ab
  refine ⟨min lam₁ mu₁, lt_min hlam₁ hmu₁, fun lam hlam_pos hlam_lt ↦ ?_⟩
  have habs_pos : 0 < |lam| := abs_pos.mpr hlam_pos.ne'
  have habs_eq : |lam| = lam := abs_of_pos hlam_pos
  obtain ⟨uv_pos, uv_neg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, _⟩ :=
    hmain lam lam habs_pos (habs_eq.trans_lt (hlam_lt.trans_le (min_le_left _ _)))
      habs_pos (habs_eq.trans_lt (hlam_lt.trans_le (min_le_right _ _)))
  exact ⟨uv_pos, uv_neg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Multiplicity

end Papers.arxiv_2511_21447
