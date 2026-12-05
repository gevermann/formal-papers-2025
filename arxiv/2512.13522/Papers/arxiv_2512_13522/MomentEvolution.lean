module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_13522.KineticOperators

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Evolution of Temperature Moments for Collective Annealing by Switching Temperatures

This module formalizes Section 3.1.2 ("Evolution of moments in temperature") of Blondeel,
Pareschi, and Samaey (*Collective Annealing by Switching Temperatures: a Boltzmann-type framework*,
`arXiv:2512.13522v2`):

1. **Symmetric split of pairwise orderings**:
   the symmetric partitioning identity
   `Papers.«arxiv-2512.13522».integral_indicator_lt_eq_half_sub`, sharp upper/lower bounds and
   tie-free equality characterization
   `Papers.«arxiv-2512.13522».integral_indicator_lt_bounds`, and the one-dimensional temperature
   analog `Papers.«arxiv-2512.13522».setIntegral_Ioi_indicator_lt_eq_half_sub`.
2. **Temperature moments $M_1, M_2$ and variance nonnegativity**:
   `Papers.«arxiv-2512.13522».tempFirstMoment`, `Papers.«arxiv-2512.13522».tempSecondMoment`,
   nonnegativity for nonnegative densities, and the variance inequality
   `Papers.«arxiv-2512.13522».tempFirstMoment_sq_le_tempSecondMoment` ($M_1^2 \le M_2$).
3. **First-moment evolution (Lemma 3.1 & Remark 3.2)**:
   exact weak-form identity `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_eq`,
   nonpositivity for $\mu \le \lambda$
   (`Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_nonpos`), conservation when $\lambda = \mu$
   (`Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_eq_zero_of_eq`), and the tie-free
   separable reduction `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_separable`.
4. **Second-moment evolution and noise threshold (Lemma 3.2 & Remark 3.3)**:
   exact deterministic second-moment identity
   `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_sq_eq`, dissipation for
   $\lambda, \mu \in [0, 1]$ with $\mu \le \lambda$
   (`Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_sq_nonpos`), tie-free separable identity
   `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_sq_separable`, and the noisy
   decomposition `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_sq_noisy_eq` with small-noise
   dissipation `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_sq_noisy_neg_of_small_noise`.
5. **$L^2$ temperature concentration as $M_2 \to 0$**:
   Chebyshev tail bound `Papers.«arxiv-2512.13522».measure_temp_ge_le_tempSecondMoment_div_sq` and
   convergence of high-temperature mass to zero
   `Papers.«arxiv-2512.13522».tendsto_tail_mass_zero_of_tendsto_tempSecondMoment`.
-/

namespace Papers.arxiv_2512_13522

open scoped MeasureTheory ENNReal Topology
open Filter MeasureTheory

public section

/-! ### Internal linearity helpers for pointwise Bochner integrals -/

private lemma Integrable.add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

private lemma Integrable.sub_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ :=
  hf.sub hg

private lemma integral_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) :=
  integral_add hf hg

private lemma integral_sub_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x - g x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) :=
  integral_sub hf hg

/-! ### Symmetric split of pairwise orderings -/

section SymmetricSplit

private lemma prod_integral_indicator_lt_eq_half_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {g h : α → ℝ} (hg : Integrable g μ) (hh : Measurable h) :
    ∫ q : α × α, Set.indicator {p | h p.1 < h p.2} (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ) =
      (1 / 2 : ℝ) * (∫ q : α × α, g q.1 * g q.2 ∂(μ.prod μ)) -
        (1 / 2 : ℝ) * (∫ q : α × α,
          Set.indicator {p | h p.1 = h p.2} (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ)) := by
  let A : Set (α × α) := {p | h p.1 < h p.2}
  let B : Set (α × α) := {p | h p.2 < h p.1}
  let E : Set (α × α) := {p | h p.1 = h p.2}
  have hA : MeasurableSet A := measurableSet_lt (hh.comp measurable_fst) (hh.comp measurable_snd)
  have hB : MeasurableSet B := measurableSet_lt (hh.comp measurable_snd) (hh.comp measurable_fst)
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (hh.comp measurable_fst) (hh.comp measurable_snd)
  have hprod : Integrable (fun q : α × α ↦ g q.1 * g q.2) (μ.prod μ) := hg.mul_prod hg
  have hintA : Integrable (A.indicator (fun q : α × α ↦ g q.1 * g q.2)) (μ.prod μ) :=
    hprod.indicator hA
  have hintB : Integrable (B.indicator (fun q : α × α ↦ g q.1 * g q.2)) (μ.prod μ) :=
    hprod.indicator hB
  have hintE : Integrable (E.indicator (fun q : α × α ↦ g q.1 * g q.2)) (μ.prod μ) :=
    hprod.indicator hE
  let e : α × α ≃ᵐ α × α := MeasurableEquiv.prodComm
  have hmap : Measure.map e (μ.prod μ) = μ.prod μ := by
    have hfn : (⇑e : α × α → α × α) = Prod.swap := rfl
    rw [hfn]
    exact Measure.prod_swap
  have hswap :
      ∫ q : α × α, B.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ) =
        ∫ q : α × α, A.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ) := by
    have hcongr : ∀ q : α × α,
        B.indicator (fun p ↦ g p.1 * g p.2) q =
          A.indicator (fun p ↦ g p.1 * g p.2) (e q) := by
      intro q
      change B.indicator (fun p ↦ g p.1 * g p.2) q =
        A.indicator (fun p ↦ g p.1 * g p.2) q.swap
      simp only [A, B, Set.indicator, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
        mul_comm (g q.1) (g q.2)]
    simp_rw [hcongr]
    calc ∫ q : α × α, A.indicator (fun p ↦ g p.1 * g p.2) (e q) ∂(μ.prod μ)
        = ∫ q : α × α, A.indicator (fun p ↦ g p.1 * g p.2) q ∂(Measure.map e (μ.prod μ)) :=
          (e.measurableEmbedding.integral_map _).symm
      _ = ∫ q : α × α, A.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ) := by rw [hmap]
  have hpart : ∀ q : α × α,
      g q.1 * g q.2 =
        A.indicator (fun p ↦ g p.1 * g p.2) q +
          B.indicator (fun p ↦ g p.1 * g p.2) q +
          E.indicator (fun p ↦ g p.1 * g p.2) q := by
    intro q
    rcases lt_trichotomy (h q.1) (h q.2) with hlt | heq | hgt
    · have h1 : q ∈ A := hlt
      have h2 : q ∉ B := not_lt.mpr hlt.le
      have h3 : q ∉ E := ne_of_lt hlt
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
    · have h1 : q ∉ A := by simp [A, heq]
      have h2 : q ∉ B := by simp [B, heq]
      have h3 : q ∈ E := heq
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3]
    · have h1 : q ∉ A := not_lt.mpr hgt.le
      have h2 : q ∈ B := hgt
      have h3 : q ∉ E := ne_of_gt hgt
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3]
  have hsum :
      ∫ q : α × α, g q.1 * g q.2 ∂(μ.prod μ) =
        (∫ q : α × α, A.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ)) +
          (∫ q : α × α, B.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ)) +
          (∫ q : α × α, E.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ)) := by
    calc ∫ q : α × α, g q.1 * g q.2 ∂(μ.prod μ)
        = ∫ q : α × α,
            (A.indicator (fun p ↦ g p.1 * g p.2) q +
              B.indicator (fun p ↦ g p.1 * g p.2) q +
              E.indicator (fun p ↦ g p.1 * g p.2) q) ∂(μ.prod μ) := by
          congr 1; ext q; exact hpart q
      _ = (∫ q : α × α, A.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ)) +
            (∫ q : α × α, B.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ)) +
            (∫ q : α × α, E.indicator (fun p ↦ g p.1 * g p.2) q ∂(μ.prod μ)) := by
          rw [integral_add_fn (Integrable.add_fn hintA hintB) hintE, integral_add_fn hintA hintB]
  linarith

/-- **Symmetric split of pairwise orderings**:
for an integrable density $g : \mathbb{R}^d \to \mathbb{R}$ and measurable objective
$\mathcal{F} : \mathbb{R}^d \to \mathbb{R}$,
$$\iint_{\mathbb{R}^d \times \mathbb{R}^d} \mathbf{1}_{\{\mathcal{F}(x) < \mathcal{F}(x_*)\}}\,
g(x)\,g(x_*)\,dx\,dx_* = \frac{1}{2}\iint g(x)\,g(x_*)\,dx\,dx_* -
\frac{1}{2}\iint \mathbf{1}_{\{\mathcal{F}(x) = \mathcal{F}(x_*)\}}\,
g(x)\,g(x_*)\,dx\,dx_*.$$ -/
theorem integral_indicator_lt_eq_half_sub {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g) (hF : Measurable F) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Set.indicator {q | F q.1 < F q.2} (fun q ↦ g q.1 * g q.2) p =
        (1 / 2 : ℝ) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          g p.1 * g p.2) -
        (1 / 2 : ℝ) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          Set.indicator {q | F q.1 = F q.2} (fun q ↦ g q.1 * g q.2) p) :=
  prod_integral_indicator_lt_eq_half_sub hg hF

/-- **Pairwise ordering bounds and tie-free equality**:
when $g : \mathbb{R}^d \to [0, \infty)$ is integrable and
$\mathcal{F} : \mathbb{R}^d \to \mathbb{R}$ is measurable, the strict-ordering integral lies in
$\bigl[0, \frac{1}{2}\iint g(x)\,g(x_*)\,dx\,dx_*\bigr]$, attaining the upper bound if and only if
the tie integral $\iint \mathbf{1}_{\{\mathcal{F}(x) = \mathcal{F}(x_*)\}}\,g(x)\,g(x_*)\,dx\,dx_*$
vanishes. -/
theorem integral_indicator_lt_bounds {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg : Integrable g) (hF : Measurable F) :
    (0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Set.indicator {q | F q.1 < F q.2} (fun q ↦ g q.1 * g q.2) p ∧
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Set.indicator {q | F q.1 < F q.2} (fun q ↦ g q.1 * g q.2) p ≤
          (1 / 2 : ℝ) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            g p.1 * g p.2)) ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Set.indicator {q | F q.1 < F q.2} (fun q ↦ g q.1 * g q.2) p =
          (1 / 2 : ℝ) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            g p.1 * g p.2) ↔
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Set.indicator {q | F q.1 = F q.2} (fun q ↦ g q.1 * g q.2) p = 0) := by
  have hsplit := integral_indicator_lt_eq_half_sub hg hF
  have hnonneg_lt : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Set.indicator {q | F q.1 < F q.2} (fun q ↦ g q.1 * g q.2) p :=
    integral_nonneg fun p ↦
      Set.indicator_nonneg (fun q _ ↦ mul_nonneg (hg_nonneg q.1) (hg_nonneg q.2)) p
  have hnonneg_eq : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Set.indicator {q | F q.1 = F q.2} (fun q ↦ g q.1 * g q.2) p :=
    integral_nonneg fun p ↦
      Set.indicator_nonneg (fun q _ ↦ mul_nonneg (hg_nonneg q.1) (hg_nonneg q.2)) p
  exact ⟨⟨hnonneg_lt, by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩

/-- **One-dimensional symmetric split on $\mathbb{R}^+ \times \mathbb{R}^+$**: for an integrable
temperature density $G$ on $(0, \infty)$ and measurable $h : \mathbb{R} \to \mathbb{R}$,
$$\iint_{\mathbb{R}^+ \times \mathbb{R}^+} \mathbf{1}_{\{h(T) < h(T_*)\}}\,G(T)\,G(T_*)\,dT\,dT_* =
\frac{1}{2}\iint_{\mathbb{R}^+ \times \mathbb{R}^+} G(T)\,G(T_*)\,dT\,dT_* -
\frac{1}{2}\iint_{\mathbb{R}^+ \times \mathbb{R}^+} \mathbf{1}_{\{h(T) = h(T_*)\}}\,
G(T)\,G(T_*)\,dT\,dT_*.$$ -/
theorem setIntegral_Ioi_indicator_lt_eq_half_sub {G h : ℝ → ℝ}
    (hG : IntegrableOn G (Set.Ioi (0 : ℝ))) (hh : Measurable h) :
    ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      Set.indicator {p | h p.1 < h p.2} (fun p ↦ G p.1 * G p.2) q =
        (1 / 2 : ℝ) * (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), G q.1 * G q.2) -
          (1 / 2 : ℝ) * (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
            Set.indicator {p | h p.1 = h p.2} (fun p ↦ G p.1 * G p.2) q) := by
  have h := prod_integral_indicator_lt_eq_half_sub hG hh
  rwa [Measure.prod_restrict] at h

private lemma setIntegral_Ioi_symm_kernel_indicator_lt {G : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hK_symm : ∀ a b, K b a = K a b) (hK_diag : ∀ a, K a a = 0)
    (hK_int : IntegrableOn (fun q : ℝ × ℝ ↦ K q.1 q.2 * (G q.1 * G q.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q =
        (1 / 2 : ℝ) * ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          K q.1 q.2 * (G q.1 * G q.2) := by
  let μIoi : Measure (ℝ × ℝ) :=
    (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
  let A : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let B : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hB : MeasurableSet B := measurableSet_lt measurable_fst measurable_snd
  have hintA := hK_int.indicator hA
  have hintB := hK_int.indicator hB
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodComm
  have hmap : Measure.map e μIoi = μIoi := by
    have hswap : Measure.map e (volume.prod volume) = volume.prod volume := Measure.prod_swap
    have hpre : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      ext q; exact and_comm
    calc Measure.map e ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
        = Measure.map e ((volume.prod volume).restrict
            (e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))) := by rw [hpre]
      _ = (Measure.map e (volume.prod volume)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
          (e.restrict_map (volume.prod volume) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))).symm
      _ = μIoi := by rw [hswap]
  have hswap_int :
      ∫ q, B.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q ∂μIoi =
        ∫ q, A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q ∂μIoi := by
    have hcongr : ∀ q : ℝ × ℝ,
        B.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q =
          A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) (e q) := by
      intro q
      change B.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q =
        A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q.swap
      simp only [A, B, Set.indicator, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
        hK_symm q.1 q.2, mul_comm (G q.1) (G q.2)]
    simp_rw [hcongr]
    rw [← e.measurableEmbedding.integral_map _, hmap]
  have hpart : ∀ q : ℝ × ℝ,
      K q.1 q.2 * (G q.1 * G q.2) =
        A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q +
          B.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q := by
    intro q
    rcases lt_trichotomy q.2 q.1 with hlt | heq | hgt
    · have h1 : q ∈ A := hlt
      have h2 : q ∉ B := not_lt.mpr hlt.le
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · have h1 : q ∉ A := by simp [A, heq]
      have h2 : q ∉ B := by simp [B, heq]
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, heq, hK_diag]
    · have h1 : q ∉ A := not_lt.mpr hgt.le
      have h2 : q ∈ B := hgt
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
  have hsum :
      ∫ q, K q.1 q.2 * (G q.1 * G q.2) ∂μIoi =
        (∫ q, A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q ∂μIoi) +
          (∫ q, B.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q ∂μIoi) := by
    calc ∫ q, K q.1 q.2 * (G q.1 * G q.2) ∂μIoi
        = ∫ q, (A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q +
            B.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q) ∂μIoi := by
          congr 1; ext q; exact hpart q
      _ = (∫ q, A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q ∂μIoi) +
            (∫ q, B.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q ∂μIoi) :=
          integral_add_fn hintA hintB
  change ∫ q, A.indicator (fun p ↦ K p.1 p.2 * (G p.1 * G p.2)) q ∂μIoi =
    (1 / 2 : ℝ) * ∫ q, K q.1 q.2 * (G q.1 * G q.2) ∂μIoi
  linarith

end SymmetricSplit

/-! ### Temperature moments $M_1, M_2$ and variance inequality -/

section TemperatureMoments

/-- First temperature moment $M_1(f) = \int_{\Omega} f(x, T)\,T\,d\Omega$. -/
@[expose] noncomputable def tempFirstMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  ∫ p in omegaPhase d, f p.1 p.2 * p.2

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempFirstMoment`. -/
theorem tempFirstMoment_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    tempFirstMoment f = ∫ p in omegaPhase d, f p.1 p.2 * p.2 := rfl

/-- Second temperature moment $M_2(f) = \int_{\Omega} f(x, T)\,T^2\,d\Omega$. -/
@[expose] noncomputable def tempSecondMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  ∫ p in omegaPhase d, f p.1 p.2 * p.2 ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempSecondMoment`. -/
theorem tempSecondMoment_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    tempSecondMoment f = ∫ p in omegaPhase d, f p.1 p.2 * p.2 ^ 2 := rfl

/-- Nonnegativity of `Papers.«arxiv-2512.13522».tempFirstMoment` for nonnegative densities on
$\Omega$. -/
theorem tempFirstMoment_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2) :
    0 ≤ tempFirstMoment f := by
  rw [tempFirstMoment_def]
  refine setIntegral_nonneg (measurableSet_omegaPhase d) fun p hp ↦ ?_
  exact mul_nonneg (hf p hp) (mem_omegaPhase_iff p |>.mp hp).le

/-- Nonnegativity of `Papers.«arxiv-2512.13522».tempSecondMoment` for nonnegative densities on
$\Omega$. -/
theorem tempSecondMoment_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2) :
    0 ≤ tempSecondMoment f := by
  rw [tempSecondMoment_def]
  refine setIntegral_nonneg (measurableSet_omegaPhase d) fun p hp ↦ ?_
  exact mul_nonneg (hf p hp) (sq_nonneg p.2)

/-- Variance identity $\int_\Omega f(x, T)(T - M_1)^2\,d\Omega = M_2 - M_1^2$ for unit-mass
densities on $\Omega$. -/
theorem tempSecondMoment_sub_tempFirstMoment_sq_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_mass : ∫ p in omegaPhase d, f p.1 p.2 = 1)
    (hf0 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) (omegaPhase d))
    (hf1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2 * p.2) (omegaPhase d))
    (hf2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2 * p.2 ^ 2)
      (omegaPhase d)) :
    ∫ p in omegaPhase d, f p.1 p.2 * (p.2 - tempFirstMoment f) ^ 2 =
      tempSecondMoment f - tempFirstMoment f ^ 2 := by
  set M₁ : ℝ := tempFirstMoment f
  have hexp : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      f p.1 p.2 * (p.2 - M₁) ^ 2 =
        f p.1 p.2 * p.2 ^ 2 - 2 * M₁ * (f p.1 p.2 * p.2) + M₁ ^ 2 * f p.1 p.2 := fun p ↦ by ring
  simp_rw [hexp]
  rw [integral_add_fn (Integrable.sub_fn hf2 (hf1.const_mul (2 * M₁))) (hf0.const_mul (M₁ ^ 2)),
    integral_sub_fn hf2 (hf1.const_mul (2 * M₁)),
    integral_const_mul, integral_const_mul,
    ← tempSecondMoment_def, ← tempFirstMoment_def, hf_mass]
  change tempSecondMoment f - 2 * M₁ * M₁ + M₁ ^ 2 * 1 = tempSecondMoment f - M₁ ^ 2
  ring

/-- Variance inequality $M_1(f)^2 \le M_2(f)$ for nonnegative unit-mass densities on $\Omega$. -/
theorem tempFirstMoment_sq_le_tempSecondMoment {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hf_mass : ∫ p in omegaPhase d, f p.1 p.2 = 1)
    (hf0 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) (omegaPhase d))
    (hf1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2 * p.2) (omegaPhase d))
    (hf2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2 * p.2 ^ 2)
      (omegaPhase d)) :
    tempFirstMoment f ^ 2 ≤ tempSecondMoment f := by
  have hvar : 0 ≤ ∫ p in omegaPhase d, f p.1 p.2 * (p.2 - tempFirstMoment f) ^ 2 :=
    setIntegral_nonneg (measurableSet_omegaPhase d) fun p hp ↦
      mul_nonneg (hf_nonneg p hp) (sq_nonneg _)
  rw [tempSecondMoment_sub_tempFirstMoment_sq_eq hf_mass hf0 hf1 hf2] at hvar
  linarith

end TemperatureMoments

/-! ### Phase-space swap and Fubini helpers -/

section PhaseProductHelpers

private lemma measure_map_prodComm_omegaPhaseProd (d : ℕ) :
    Measure.map (MeasurableEquiv.prodComm :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
        (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ))
      ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)) =
    (volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d) := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) := MeasurableEquiv.prodComm
  have hswap : Measure.map e (volume.prod volume) = volume.prod volume := Measure.prod_swap
  have hpre : e ⁻¹' (omegaPhase d ×ˢ omegaPhase d) = omegaPhase d ×ˢ omegaPhase d := by
    ext q; exact and_comm
  calc Measure.map e ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d))
      = Measure.map e ((volume.prod volume).restrict (e ⁻¹' (omegaPhase d ×ˢ omegaPhase d))) := by
        rw [hpre]
    _ = (Measure.map e (volume.prod volume)).restrict (omegaPhase d ×ˢ omegaPhase d) :=
        (e.restrict_map (volume.prod volume) (omegaPhase d ×ˢ omegaPhase d)).symm
    _ = (volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d) := by rw [hswap]

private lemma integrableOn_omegaPhaseProd_swap {d : ℕ}
    {h : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (hint : IntegrableOn h (omegaPhase d ×ˢ omegaPhase d)) :
    IntegrableOn (fun q ↦ h q.swap) (omegaPhase d ×ˢ omegaPhase d) := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) := MeasurableEquiv.prodComm
  change Integrable (h ∘ e) ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d))
  rw [← e.measurableEmbedding.integrable_map_iff, measure_map_prodComm_omegaPhaseProd]
  exact hint

private lemma setIntegral_omegaPhaseProd_swap {d : ℕ}
    (h : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) :
    ∫ q in omegaPhase d ×ˢ omegaPhase d, h q.swap =
      ∫ q in omegaPhase d ×ˢ omegaPhase d, h q := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) := MeasurableEquiv.prodComm
  change ∫ q in omegaPhase d ×ˢ omegaPhase d, h (e q) = _
  rw [Measure.volume_eq_prod, ← e.measurableEmbedding.integral_map h,
    measure_map_prodComm_omegaPhaseProd]

private def sepEquiv (d : ℕ) :
    ((EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ)) ≃ᵐ
      ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ)) :=
  let X := EuclideanSpace ℝ (Fin d)
  let e1 : (X × ℝ) × (X × ℝ) ≃ᵐ X × (ℝ × (X × ℝ)) := MeasurableEquiv.prodAssoc
  let e2 : X × (ℝ × (X × ℝ)) ≃ᵐ X × ((ℝ × X) × ℝ) :=
    (MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodAssoc.symm
  let e3 : X × ((ℝ × X) × ℝ) ≃ᵐ X × ((X × ℝ) × ℝ) :=
    (MeasurableEquiv.refl X).prodCongr
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ))
  let e4 : X × ((X × ℝ) × ℝ) ≃ᵐ (X × (X × ℝ)) × ℝ := MeasurableEquiv.prodAssoc.symm
  let e5 : (X × (X × ℝ)) × ℝ ≃ᵐ ((X × X) × ℝ) × ℝ :=
    MeasurableEquiv.prodAssoc.symm.prodCongr (MeasurableEquiv.refl ℝ)
  let e6 : ((X × X) × ℝ) × ℝ ≃ᵐ (X × X) × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))

private lemma sepEquiv_apply (d : ℕ)
    (q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ)) :
    sepEquiv d q = ((q.1.1, q.2.1), (q.1.2, q.2.2)) := rfl

private lemma sepEquiv_measurePreserving (d : ℕ) :
    MeasurePreserving (sepEquiv d) (volume.prod volume)
      ((volume.prod volume).prod (volume.prod volume)) := by
  dsimp only [sepEquiv]
  refine (measurePreserving_prodAssoc _ _ _).trans ?_
  refine ((MeasurePreserving.id volume).prod (measurePreserving_prodAssoc _ _ _).symm).trans ?_
  refine ((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))).trans ?_
  refine (measurePreserving_prodAssoc _ _ _).symm.trans ?_
  refine ((measurePreserving_prodAssoc _ _ _).symm.prod (MeasurePreserving.id volume)).trans ?_
  exact measurePreserving_prodAssoc _ _ _

private lemma sepEquiv_preimage_omegaProd (d : ℕ) :
    (sepEquiv d) ⁻¹' (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) =
      omegaPhase d ×ˢ omegaPhase d := by
  ext q
  simp only [Set.mem_preimage, sepEquiv_apply, Set.mem_prod, Set.mem_univ, true_and,
    mem_omegaPhase_iff]
  tauto

private lemma sepEquiv_map_omegaProd (d : ℕ) :
    Measure.map (sepEquiv d) ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)) =
      ((volume.prod volume).prod (volume.prod volume)).restrict
        (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
  let e := sepEquiv d
  rw [← sepEquiv_preimage_omegaProd d,
    ← e.restrict_map (volume.prod volume) (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))),
    (sepEquiv_measurePreserving d).map_eq]

private lemma setIntegral_omegaPhaseProd_sep {d : ℕ}
    (Kx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Kt : ℝ → ℝ → ℝ) :
    (∫ q in omegaPhase d ×ˢ omegaPhase d, Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2) =
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), Kx p.1 p.2) *
        (∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), Kt r.1 r.2) := by
  let e := sepEquiv d
  have hcongr : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
      Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2 =
        (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
          Kx z.1.1 z.1.2 * Kt z.2.1 z.2.2) (e q) := fun q ↦ by simp [e, sepEquiv_apply]
  simp_rw [hcongr]
  rw [← e.measurableEmbedding.integral_map
      (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        Kx z.1.1 z.1.2 * Kt z.2.1 z.2.2),
    Measure.volume_eq_prod, sepEquiv_map_omegaProd, ← Measure.prod_restrict,
    Measure.restrict_univ,
    integral_prod_mul
      (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Kx p.1 p.2)
      (g := fun r : ℝ × ℝ ↦ Kt r.1 r.2),
    ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]

private lemma integrableOn_omegaPhaseProd_sep {d : ℕ}
    {Kx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Kt : ℝ → ℝ → ℝ}
    (hKx : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Kx p.1 p.2))
    (hKt : IntegrableOn (fun r : ℝ × ℝ ↦ Kt r.1 r.2) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2)
      (omegaPhase d ×ˢ omegaPhase d) := by
  let e := sepEquiv d
  have hcongr : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
      Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2 =
        ((fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
          Kx z.1.1 z.1.2 * Kt z.2.1 z.2.2) ∘ e) q := fun q ↦ by simp [e, sepEquiv_apply]
  simp_rw [hcongr]
  rw [IntegrableOn, Measure.volume_eq_prod, ← e.measurableEmbedding.integrable_map_iff,
    sepEquiv_map_omegaProd, ← Measure.prod_restrict, Measure.restrict_univ]
  exact hKx.mul_prod hKt

private lemma integrableOn_omegaPhaseProd_castChi_mul_sep {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ)
    (hG_nonneg : ∀ T ∈ Set.Ioi (0 : ℝ), 0 ≤ G T)
    (hG0 : IntegrableOn G (Set.Ioi (0 : ℝ)))
    {K M : ℝ → ℝ → ℝ}
    (hK_meas : Measurable (fun r : ℝ × ℝ ↦ K r.1 r.2))
    (hK_bound : ∀ r ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), |K r.1 r.2| ≤ M r.1 r.2)
    (hM_int : IntegrableOn (fun r : ℝ × ℝ ↦ M r.1 r.2 * (G r.1 * G r.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        K q.1.2 q.2.2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)))
      (omegaPhase d ×ˢ omegaPhase d) := by
  have hdom := integrableOn_omegaPhaseProd_sep
    (Kx := fun x x' ↦ ρ x * ρ x') (Kt := fun T T' ↦ M T T' * (G T * G T'))
    (hρ_int.mul_prod hρ_int) hM_int
  refine hdom.mono' ?_ ?_
  · have hmeas_chi : Measurable
        (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          castChi F q.1.1 q.2.1 q.1.2 q.2.2) := by
      have hcomp :
          (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
            castChi F q.1.1 q.2.1 q.1.2 q.2.2) =
          (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
            castChi F z.1.1 z.1.2 z.2.1 z.2.2) ∘ sepEquiv d := by ext q; simp [sepEquiv_apply]
      rw [hcomp]
      exact (measurable_castChi hF).comp (sepEquiv d).measurable
    have hmeas_K : Measurable
        (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          K q.1.2 q.2.2) := by
      have hcompK :
          (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
            K q.1.2 q.2.2) =
          (fun r : ℝ × ℝ ↦ K r.1 r.2) ∘ fun q ↦ (sepEquiv d q).2 := by ext q; simp [sepEquiv_apply]
      rw [hcompK]
      exact hK_meas.comp (sepEquiv d).measurable.snd
    have hmeas_f : AEStronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2))
        ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)) := by
      have hprod_meas := ((hρ_int.mul_prod hρ_int).mul_prod (hG0.mul_prod hG0)).aestronglyMeasurable
      rw [Measure.prod_restrict] at hprod_meas
      have hcomp_meas : AEStronglyMeasurable
          (((fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
            (ρ z.1.1 * ρ z.1.2) * (G z.2.1 * G z.2.2)) ∘ sepEquiv d))
          ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)) := by
        rw [← (sepEquiv d).measurableEmbedding.aestronglyMeasurable_map_iff,
          sepEquiv_map_omegaProd, ← Measure.prod_restrict, Measure.restrict_univ]
        exact hprod_meas
      refine hcomp_meas.congr (Filter.Eventually.of_forall fun q ↦ ?_)
      simp only [Function.comp_apply, sepEquiv_apply]; ring
    exact ((hmeas_K.mul hmeas_chi).aestronglyMeasurable).mul hmeas_f
  · filter_upwards [ae_restrict_mem
      ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))] with q hq
    rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
    have hT1 : q.1.2 ∈ Set.Ioi (0 : ℝ) := mem_omegaPhase_iff q.1 |>.mp hq1
    have hT2 : q.2.2 ∈ Set.Ioi (0 : ℝ) := mem_omegaPhase_iff q.2 |>.mp hq2
    have hf1 : 0 ≤ ρ q.1.1 * G q.1.2 := mul_nonneg (hρ_nonneg q.1.1) (hG_nonneg q.1.2 hT1)
    have hf2 : 0 ≤ ρ q.2.1 * G q.2.2 := mul_nonneg (hρ_nonneg q.2.1) (hG_nonneg q.2.2 hT2)
    have hK_le : |K q.1.2 q.2.2| ≤ M q.1.2 q.2.2 := hK_bound (q.1.2, q.2.2) ⟨hT1, hT2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (castChi_nonneg F q.1.1 q.2.1 q.1.2 q.2.2),
      abs_of_nonneg (mul_nonneg hf1 hf2)]
    calc |K q.1.2 q.2.2| * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
            ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2))
        ≤ M q.1.2 q.2.2 * 1 * ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hK_le (castChi_le_one F q.1.1 q.2.1 q.1.2 q.2.2)
              (castChi_nonneg _ _ _ _ _) (le_trans (abs_nonneg _) hK_le))
            (mul_nonneg hf1 hf2)
      _ = (ρ q.1.1 * ρ q.2.1) * (M q.1.2 q.2.2 * (G q.1.2 * G q.2.2)) := by ring

end PhaseProductHelpers

/-! ### Evolution of the first temperature moment (Lemma 3.1 & Remark 3.2) -/

section FirstMomentEvolution

/-- **First-moment evolution identity (Lemma 3.1)**: for zero-mean first noise
marginal $\mathbb{E}[\xi] = 0$, the weak Boltzmann–Povzner operator paired with $\varphi(x, T) = T$
equals
$$\frac{dM_1}{dt} = (\mu - \lambda)\int_{\Omega \times \Omega} (T - T_*)\,
\chi_{\mathcal{F}}(x, x_*, T, T_*)\,f(x, T)\,f(x_*, T_*)\,d\Omega\,d\Omega_*.$$ -/
theorem boltzmannPovznerWeak_temp_eq {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hξ_int : Integrable (fun ξ : ℝ ↦ ξ) (νξ.map Prod.fst))
    (hξ_mean : ∫ ξ, ξ ∂(νξ.map Prod.fst) = 0)
    (hint_fwd : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_sig : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun _ T ↦ T) =
      (mu - lam) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
  let I_fwd : ℝ := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let I_sig : ℝ := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  have hint_rev : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) := by
    have hsw := integrableOn_omegaPhaseProd_swap hint_fwd
    exact IntegrableOn.congr_fun hsw.neg
      (fun q _ ↦ by dsimp only [Pi.neg_apply, Prod.swap]; ring)
      ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))
  have hrev_eq :
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) = -I_fwd := by
    have hrew : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
          -((q.swap.1.2 - q.swap.2.2) * castChi F q.swap.1.1 q.swap.2.1 q.swap.1.2 q.swap.2.2 *
            (f q.swap.1.1 q.swap.1.2 * f q.swap.2.1 q.swap.2.2)) := fun q ↦ by
      dsimp only [Prod.swap]
      ring
    simp_rw [hrew, integral_neg]
    rw [setIntegral_omegaPhaseProd_swap
      (fun q ↦ (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2))]
  have hinner : ∀ ξp : ℝ × ℝ,
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1 - q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      (mu - lam) * I_fwd + ξp.1 * I_sig := fun ξp ↦ by
    have hsplit : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1 - q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
        (-lam) * ((q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
          (-mu) * ((q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
          ξp.1 * (σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) := fun q ↦ by
      rw [tempUpdateLeft_def]
      ring
    simp_rw [hsplit]
    rw [integral_add_fn (Integrable.add_fn (hint_fwd.const_mul (-lam))
          (hint_rev.const_mul (-mu))) (hint_sig.const_mul ξp.1),
      integral_add_fn (hint_fwd.const_mul (-lam)) (hint_rev.const_mul (-mu)),
      integral_const_mul, integral_const_mul, integral_const_mul, hrev_eq]
    change (-lam) * I_fwd + (-mu) * (-I_fwd) + ξp.1 * I_sig = (mu - lam) * I_fwd + ξp.1 * I_sig
    ring
  rw [boltzmannPovznerWeak_def]
  simp_rw [hinner]
  have hfst_int : Integrable (fun ξp : ℝ × ℝ ↦ ξp.1) νξ :=
    (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp hξ_int
  have hfst_mean : ∫ ξp : ℝ × ℝ, ξp.1 ∂νξ = 0 := by
    change ∫ ξp : ℝ × ℝ, id ξp.1 ∂νξ = 0
    rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id]
    exact hξ_mean
  rw [integral_add_fn (integrable_const ((mu - lam) * I_fwd)) (hfst_int.mul_const I_sig),
    integral_const, probReal_univ, one_smul, integral_mul_const, hfst_mean, zero_mul, add_zero]

/-- **Dissipation of the first temperature moment (Lemma 3.1)**: when
$\mu \le \lambda$, $\mathbb{E}[\xi] = 0$, and $f \ge 0$ on $\Omega$, the weak Boltzmann–Povzner
pairing with $\varphi(x, T) = T$ is nonpositive. -/
theorem boltzmannPovznerWeak_temp_nonpos {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {lam mu : ℝ}
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hmu_le : mu ≤ lam)
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hξ_int : Integrable (fun ξ : ℝ ↦ ξ) (νξ.map Prod.fst))
    (hξ_mean : ∫ ξ, ξ ∂(νξ.map Prod.fst) = 0)
    (hint_fwd : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_sig : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun _ T ↦ T) ≤ 0 := by
  rw [boltzmannPovznerWeak_temp_eq F lam mu σ νξ f hξ_int hξ_mean hint_fwd hint_sig]
  refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmu_le) ?_
  refine setIntegral_nonneg ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d)) ?_
  intro q hq
  rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
  refine mul_nonneg ?_ (mul_nonneg (hf_nonneg q.1 hq1) (hf_nonneg q.2 hq2))
  rw [castChi_def]
  split_ifs with hcond
  · linarith [hcond.2]
  · simp

/-- **Conservation of the first temperature moment when $\lambda = \mu$ (Remark 3.2)**:
when $\lambda = \mu$ and $\mathbb{E}[\xi] = 0$, the weak Boltzmann–Povzner pairing with
$\varphi(x, T) = T$ vanishes identically. -/
theorem boltzmannPovznerWeak_temp_eq_zero_of_eq {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) {lam mu : ℝ}
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hlam_mu : lam = mu)
    (hξ_int : Integrable (fun ξ : ℝ ↦ ξ) (νξ.map Prod.fst))
    (hξ_mean : ∫ ξ, ξ ∂(νξ.map Prod.fst) = 0)
    (hint_fwd : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_sig : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun _ T ↦ T) = 0 := by
  rw [boltzmannPovznerWeak_temp_eq F lam mu σ νξ f hξ_int hξ_mean hint_fwd hint_sig,
    hlam_mu, sub_self, zero_mul]

/-- **Tie-free separable first-moment evolution (cf. Lemma 3.1)**: for separable
$f(x, T) = \rho(x)\,G(T)$ with $\rho, G \ge 0$ integrable and negligible tie mass
$\iint_{\{\mathcal{F}(x) = \mathcal{F}(x_*)\}} \rho(x)\,\rho(x_*)\,dx\,dx_* = 0$,
$$\langle Q(f, f), T \rangle = \frac{1}{4}(\mu - \lambda)
\int_{\Omega \times \Omega} |T - T_*|\,f(x, T)\,f(x_*, T_*)\,d\Omega\,d\Omega_*.$$ -/
theorem boltzmannPovznerWeak_temp_separable {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ)
    (hρ_tie : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Set.indicator {p | F p.1 = F p.2} (fun p ↦ ρ p.1 * ρ p.2) q = 0)
    (hG_nonneg : ∀ T ∈ Set.Ioi (0 : ℝ), 0 ≤ G T)
    (hG0 : IntegrableOn G (Set.Ioi (0 : ℝ)))
    (hG1 : IntegrableOn (fun T : ℝ ↦ G T * T) (Set.Ioi (0 : ℝ)))
    (hξ_int : Integrable (fun ξ : ℝ ↦ ξ) (νξ.map Prod.fst))
    (hξ_mean : ∫ ξ, ξ ∂(νξ.map Prod.fst) = 0)
    (hint_sig : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        σ q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu σ νξ (fun x T ↦ ρ x * G T) (fun _ T ↦ T) =
      (1 / 4 : ℝ) * (mu - lam) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
        |q.1.2 - q.2.2| * ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) := by
  have hG_prod_meas : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ G r.1 * G r.2)
      ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [← Measure.prod_restrict]
    exact (hG0.aestronglyMeasurable.comp_fst).mul (hG0.aestronglyMeasurable.comp_snd)
  have hG_abs_int : IntegrableOn (fun r : ℝ × ℝ ↦ |r.1 - r.2| * (G r.1 * G r.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    have hprod10 : IntegrableOn (fun r : ℝ × ℝ ↦ (G r.1 * r.1) * G r.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hG1.mul_prod hG0
    have hprod01 : IntegrableOn (fun r : ℝ × ℝ ↦ G r.1 * (G r.2 * r.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hG0.mul_prod hG1
    refine (hprod10.add hprod01).mono' ?_ ?_
    · exact ((continuous_fst.sub continuous_snd).abs.measurable.aestronglyMeasurable).mul
        hG_prod_meas
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with r hr
      rcases Set.mem_prod.mp hr with ⟨hr1, hr2⟩
      have hG1_nn : 0 ≤ G r.1 := hG_nonneg r.1 hr1
      have hG2_nn : 0 ≤ G r.2 := hG_nonneg r.2 hr2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hG1_nn hG2_nn))]
      have habs : |r.1 - r.2| ≤ r.1 + r.2 := by
        calc |r.1 - r.2| ≤ |r.1| + |r.2| := abs_sub r.1 r.2
          _ = r.1 + r.2 := by rw [abs_of_nonneg hr1.out.le, abs_of_nonneg hr2.out.le]
      calc |r.1 - r.2| * (G r.1 * G r.2)
          ≤ (r.1 + r.2) * (G r.1 * G r.2) :=
            mul_le_mul_of_nonneg_right habs (mul_nonneg hG1_nn hG2_nn)
        _ = (G r.1 * r.1) * G r.2 + G r.1 * (G r.2 * r.2) := by ring
  have hint_fwd : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)))
      (omegaPhase d ×ˢ omegaPhase d) :=
    integrableOn_omegaPhaseProd_castChi_mul_sep hF hρ_nonneg hρ_int hG_nonneg hG0
      (K := fun a b ↦ a - b) (M := fun a b ↦ |a - b|)
      (continuous_fst.sub continuous_snd).measurable
      (fun _ _ ↦ le_rfl) hG_abs_int
  rw [boltzmannPovznerWeak_temp_eq F lam mu σ νξ _ hξ_int hξ_mean hint_fwd hint_sig]
  have hfac1 : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) =
        (Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | F p.1 < F p.2}
          (fun p ↦ ρ p.1 * ρ p.2) (q.1.1, q.2.1)) *
        (Set.indicator {r : ℝ × ℝ | r.2 < r.1}
          (fun r ↦ |r.1 - r.2| * (G r.1 * G r.2)) (q.1.2, q.2.2)) := by
    intro q
    rw [castChi_def]
    split_ifs with hcond
    · rcases hcond with ⟨hFlt, hTlt⟩
      have h1 : (q.1.1, q.2.1) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          F p.1 < F p.2} := hFlt
      have h2 : (q.1.2, q.2.2) ∈ {r : ℝ × ℝ | r.2 < r.1} := hTlt
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, abs_of_pos (sub_pos.mpr hTlt)]
      ring
    · push Not at hcond
      by_cases hFlt : F q.1.1 < F q.2.1
      · have h2 : (q.1.2, q.2.2) ∉ {r : ℝ × ℝ | r.2 < r.1} := not_lt.mpr (hcond hFlt)
        simp [Set.indicator_of_notMem h2]
      · have h1 : (q.1.1, q.2.1) ∉ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            F p.1 < F p.2} := hFlt
        simp [Set.indicator_of_notMem h1]
  have hfac2 : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
      |q.1.2 - q.2.2| * ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) =
        (ρ q.1.1 * ρ q.2.1) * (|q.1.2 - q.2.2| * (G q.1.2 * G q.2.2)) := fun q ↦ by ring
  simp_rw [hfac1, hfac2]
  rw [setIntegral_omegaPhaseProd_sep
      (Kx := fun x x' ↦ Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        F p.1 < F p.2} (fun p ↦ ρ p.1 * ρ p.2) (x, x'))
      (Kt := fun T T' ↦ Set.indicator {r : ℝ × ℝ | r.2 < r.1}
        (fun r ↦ |r.1 - r.2| * (G r.1 * G r.2)) (T, T')),
    setIntegral_omegaPhaseProd_sep
      (Kx := fun x x' ↦ ρ x * ρ x')
      (Kt := fun T T' ↦ |T - T'| * (G T * G T')),
    integral_indicator_lt_eq_half_sub hρ_int hF, hρ_tie, mul_zero, sub_zero,
    setIntegral_Ioi_symm_kernel_indicator_lt
      (K := fun a b ↦ |a - b|)
      (fun a b ↦ abs_sub_comm b a) (fun a ↦ by simp) hG_abs_int]
  set Ix : ℝ := ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ρ p.1 * ρ p.2
  set It : ℝ := ∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), |r.1 - r.2| * (G r.1 * G r.2)
  ring

end FirstMomentEvolution

/-! ### Evolution of the second temperature moment (Lemma 3.2) -/

section SecondMomentEvolution

/-- **Deterministic second-moment evolution identity (Lemma 3.2)**: when
$\sigma \equiv 0$, the weak Boltzmann–Povzner pairing with $\varphi(x, T) = T^2$ equals
$$\frac{dM_2}{dt} = \int_{\Omega \times \Omega} \bigl[(\mu - \lambda)(T^2 - T_*^2) +
(\lambda^2 + \mu^2 - \lambda - \mu)(T - T_*)^2\bigr]\,
\chi_{\mathcal{F}}(x, x_*, T, T_*)\,f(x, T)\,f(x_*, T_*)\,d\Omega\,d\Omega_*.$$ -/
theorem boltzmannPovznerWeak_temp_sq_eq {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hint_diff_sq : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 ^ 2 - q.2.2 ^ 2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_sq_diff : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) ^ 2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu (fun _ _ _ _ ↦ 0) νξ f (fun _ T ↦ T ^ 2) =
      ∫ q in omegaPhase d ×ˢ omegaPhase d,
        ((mu - lam) * (q.1.2 ^ 2 - q.2.2 ^ 2) +
          (lam ^ 2 + mu ^ 2 - lam - mu) * (q.1.2 - q.2.2) ^ 2) *
          castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
  let σ0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
  have hint_cross_fwd : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        q.1.2 * (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) := by
    have hcongr : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        q.1.2 * (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
          (1 / 2 : ℝ) * ((q.1.2 ^ 2 - q.2.2 ^ 2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
              (f q.1.1 q.1.2 * f q.2.1 q.2.2) +
            (q.1.2 - q.2.2) ^ 2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
              (f q.1.1 q.1.2 * f q.2.1 q.2.2)) := fun q ↦ by ring
    simp_rw [hcongr]
    exact (Integrable.add_fn hint_diff_sq hint_sq_diff).const_mul (1 / 2)
  have hint_rev_term : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (-2 * mu * q.1.2 * (q.1.2 - q.2.2) + mu ^ 2 * (q.1.2 - q.2.2) ^ 2) *
          castChi F q.2.1 q.1.1 q.2.2 q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) := by
    have hsw1 := integrableOn_omegaPhaseProd_swap hint_cross_fwd
    have hsw2 := integrableOn_omegaPhaseProd_swap hint_sq_diff
    have hsum := Integrable.add_fn
      ((Integrable.sub_fn hsw2 hsw1).const_mul (-2 * mu)) (hsw2.const_mul (mu ^ 2))
    exact IntegrableOn.congr_fun hsum (fun q _ ↦ by dsimp only [Prod.swap]; ring)
      ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))
  have hrev_eq :
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (-2 * mu * q.1.2 * (q.1.2 - q.2.2) + mu ^ 2 * (q.1.2 - q.2.2) ^ 2) *
          castChi F q.2.1 q.1.1 q.2.2 q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      ∫ q in omegaPhase d ×ˢ omegaPhase d,
        (-2 * mu * q.2.2 * (q.2.2 - q.1.2) + mu ^ 2 * (q.2.2 - q.1.2) ^ 2) *
          castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
    have hrew : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (-2 * mu * q.1.2 * (q.1.2 - q.2.2) + mu ^ 2 * (q.1.2 - q.2.2) ^ 2) *
            castChi F q.2.1 q.1.1 q.2.2 q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
          (-2 * mu * q.swap.2.2 * (q.swap.2.2 - q.swap.1.2) +
              mu ^ 2 * (q.swap.2.2 - q.swap.1.2) ^ 2) *
            castChi F q.swap.1.1 q.swap.2.1 q.swap.1.2 q.swap.2.2 *
            (f q.swap.1.1 q.swap.1.2 * f q.swap.2.1 q.swap.2.2) := fun q ↦ by
      dsimp only [Prod.swap]; ring
    simp_rw [hrew]
    exact setIntegral_omegaPhaseProd_swap
      (fun q ↦ (-2 * mu * q.2.2 * (q.2.2 - q.1.2) + mu ^ 2 * (q.2.2 - q.1.2) ^ 2) *
        castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
  have hint_fwd_term : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (-2 * lam * q.1.2 * (q.1.2 - q.2.2) + lam ^ 2 * (q.1.2 - q.2.2) ^ 2) *
          castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) := by
    have hsum := Integrable.add_fn
      (hint_cross_fwd.const_mul (-2 * lam)) (hint_sq_diff.const_mul (lam ^ 2))
    exact IntegrableOn.congr_fun hsum (fun q _ ↦ by ring)
      ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))
  have hint_rev_swapped : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (-2 * mu * q.2.2 * (q.2.2 - q.1.2) + mu ^ 2 * (q.2.2 - q.1.2) ^ 2) *
          castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) := by
    have hsw := integrableOn_omegaPhaseProd_swap hint_rev_term
    refine hsw.congr_fun (fun q _ ↦ ?_)
      ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))
    dsimp only [Prod.swap]; ring
  have hinner : ∀ ξp : ℝ × ℝ,
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (tempUpdateLeft F lam mu σ0 q.1.1 q.2.1 q.1.2 q.2.2 ξp.1 ^ 2 - q.1.2 ^ 2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      ∫ q in omegaPhase d ×ˢ omegaPhase d,
        ((mu - lam) * (q.1.2 ^ 2 - q.2.2 ^ 2) +
          (lam ^ 2 + mu ^ 2 - lam - mu) * (q.1.2 - q.2.2) ^ 2) *
          castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := fun ξp ↦ by
    have hpt : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (tempUpdateLeft F lam mu σ0 q.1.1 q.2.1 q.1.2 q.2.2 ξp.1 ^ 2 - q.1.2 ^ 2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
        (-2 * lam * q.1.2 * (q.1.2 - q.2.2) + lam ^ 2 * (q.1.2 - q.2.2) ^ 2) *
          castChi F q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) +
        (-2 * mu * q.1.2 * (q.1.2 - q.2.2) + mu ^ 2 * (q.1.2 - q.2.2) ^ 2) *
          castChi F q.2.1 q.1.1 q.2.2 q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := fun q ↦ by
      have hchi12 := castChi_sq F q.1.1 q.2.1 q.1.2 q.2.2
      have hchi21 := castChi_sq F q.2.1 q.1.1 q.2.2 q.1.2
      have hmut := castChi_mul_symm_eq_zero F q.1.1 q.2.1 q.1.2 q.2.2
      rw [tempUpdateLeft_def]; dsimp only [σ0]
      linear_combination
        (lam ^ 2 * (q.1.2 - q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) * hchi12 +
        (mu ^ 2 * (q.1.2 - q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) * hchi21 +
        (2 * lam * mu * (q.1.2 - q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) * hmut
    simp_rw [hpt]
    rw [integral_add_fn hint_fwd_term hint_rev_term, hrev_eq,
      ← integral_add_fn hint_fwd_term hint_rev_swapped]
    refine setIntegral_congr_fun ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))
      fun q _ ↦ by ring
  rw [boltzmannPovznerWeak_def]
  change ∫ ξp, (∫ q in omegaPhase d ×ˢ omegaPhase d,
    (tempUpdateLeft F lam mu σ0 q.1.1 q.2.1 q.1.2 q.2.2 ξp.1 ^ 2 - q.1.2 ^ 2) *
      (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ∂νξ = _
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- **Dissipation of the second temperature moment (Lemma 3.2)**: when
$\lambda, \mu \in [0, 1]$ with $\mu \le \lambda$, $\sigma \equiv 0$, and $f \ge 0$ on $\Omega$,
the weak Boltzmann–Povzner pairing with $\varphi(x, T) = T^2$ is nonpositive. -/
theorem boltzmannPovznerWeak_temp_sq_nonpos {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {lam mu : ℝ}
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hmu : mu ∈ Set.Icc (0 : ℝ) 1) (hmu_le : mu ≤ lam)
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hint_diff_sq : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 ^ 2 - q.2.2 ^ 2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_sq_diff : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) ^ 2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu (fun _ _ _ _ ↦ 0) νξ f (fun _ T ↦ T ^ 2) ≤ 0 := by
  rw [boltzmannPovznerWeak_temp_sq_eq F lam mu νξ f hint_diff_sq hint_sq_diff]
  refine setIntegral_nonpos ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d)) ?_
  intro q hq
  rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
  have hf_nn : 0 ≤ f q.1.1 q.1.2 * f q.2.1 q.2.2 :=
    mul_nonneg (hf_nonneg q.1 hq1) (hf_nonneg q.2 hq2)
  rw [castChi_def]
  split_ifs with hcond
  · rw [mul_one]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hf_nn
    have hT2_pos : 0 < q.2.2 := mem_omegaPhase_iff q.2 |>.mp hq2
    have hT1_pos : 0 < q.1.2 := mem_omegaPhase_iff q.1 |>.mp hq1
    have hsq_nonneg : 0 ≤ q.1.2 ^ 2 - q.2.2 ^ 2 := by nlinarith [hcond.2]
    have hterm1 : (mu - lam) * (q.1.2 ^ 2 - q.2.2 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmu_le) hsq_nonneg
    have hcoeff2 : lam ^ 2 + mu ^ 2 - lam - mu ≤ 0 := by nlinarith [hlam.1, hlam.2, hmu.1, hmu.2]
    have hterm2 : (lam ^ 2 + mu ^ 2 - lam - mu) * (q.1.2 - q.2.2) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff2 (sq_nonneg _)
    linarith
  · simp

/-- **Tie-free separable second-moment evolution (cf. Lemma 3.2)**: for separable
normalized $f(x, T) = \rho(x)\,G(T)$ with $\int \rho = 1$, $\int_{\mathbb{R}^+} G = 1$,
$\rho, G \ge 0$, $\sigma \equiv 0$, and negligible tie mass on $\mathcal{F}$,
$$\frac{dM_2}{dt} = \frac{1}{4}(\mu - \lambda)\int_{\Omega \times \Omega} |T^2 - T_*^2|\,
f(x, T)\,f(x_*, T_*)\,d\Omega\,d\Omega_* +
\frac{1}{2}(\lambda^2 + \mu^2 - \lambda - \mu)\bigl(M_2(f) - M_1(f)^2\bigr).$$ -/
theorem boltzmannPovznerWeak_temp_sq_separable {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) (lam mu : ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ) (hρ_mass : ∫ x, ρ x = 1)
    (hρ_tie : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Set.indicator {p | F p.1 = F p.2} (fun p ↦ ρ p.1 * ρ p.2) q = 0)
    (hG_nonneg : ∀ T ∈ Set.Ioi (0 : ℝ), 0 ≤ G T)
    (hG0 : IntegrableOn G (Set.Ioi (0 : ℝ)))
    (hG1 : IntegrableOn (fun T : ℝ ↦ G T * T) (Set.Ioi (0 : ℝ)))
    (hG2 : IntegrableOn (fun T : ℝ ↦ G T * T ^ 2) (Set.Ioi (0 : ℝ)))
    (hG_mass : ∫ T in Set.Ioi (0 : ℝ), G T = 1) :
    boltzmannPovznerWeak F lam mu (fun _ _ _ _ ↦ 0) νξ (fun x T ↦ ρ x * G T) (fun _ T ↦ T ^ 2) =
      (1 / 4 : ℝ) * (mu - lam) * (∫ q in omegaPhase d ×ˢ omegaPhase d,
        |q.1.2 ^ 2 - q.2.2 ^ 2| * ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2))) +
      (1 / 2 : ℝ) * (lam ^ 2 + mu ^ 2 - lam - mu) *
        (tempSecondMoment (fun x T ↦ ρ x * G T) - tempFirstMoment (fun x T ↦ ρ x * G T) ^ 2) := by
  have hG_prod_meas : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ G r.1 * G r.2)
      ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [← Measure.prod_restrict]
    exact (hG0.aestronglyMeasurable.comp_fst).mul (hG0.aestronglyMeasurable.comp_snd)
  have hprod20 : IntegrableOn (fun r : ℝ × ℝ ↦ (G r.1 * r.1 ^ 2) * G r.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hG2.mul_prod hG0
  have hprod02 : IntegrableOn (fun r : ℝ × ℝ ↦ G r.1 * (G r.2 * r.2 ^ 2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hG0.mul_prod hG2
  have hG_abs_sq_int : IntegrableOn (fun r : ℝ × ℝ ↦ |r.1 ^ 2 - r.2 ^ 2| * (G r.1 * G r.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    refine (hprod20.add hprod02).mono' ?_ ?_
    · exact (((continuous_fst.pow 2).sub
        (continuous_snd.pow 2)).abs.measurable.aestronglyMeasurable).mul hG_prod_meas
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with r hr
      rcases Set.mem_prod.mp hr with ⟨hr1, hr2⟩
      have hG1_nn : 0 ≤ G r.1 := hG_nonneg r.1 hr1
      have hG2_nn : 0 ≤ G r.2 := hG_nonneg r.2 hr2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hG1_nn hG2_nn))]
      have habs : |r.1 ^ 2 - r.2 ^ 2| ≤ r.1 ^ 2 + r.2 ^ 2 := by
        calc |r.1 ^ 2 - r.2 ^ 2| ≤ |r.1 ^ 2| + |r.2 ^ 2| := abs_sub _ _
          _ = r.1 ^ 2 + r.2 ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      calc |r.1 ^ 2 - r.2 ^ 2| * (G r.1 * G r.2)
          ≤ (r.1 ^ 2 + r.2 ^ 2) * (G r.1 * G r.2) :=
            mul_le_mul_of_nonneg_right habs (mul_nonneg hG1_nn hG2_nn)
        _ = (G r.1 * r.1 ^ 2) * G r.2 + G r.1 * (G r.2 * r.2 ^ 2) := by ring
  have hG_sub_sq_int : IntegrableOn (fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2 * (G r.1 * G r.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    refine ((hprod20.add hprod02).const_mul 2).mono' ?_ ?_
    · exact (((continuous_fst.sub continuous_snd).pow 2).measurable.aestronglyMeasurable).mul
        hG_prod_meas
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with r hr
      rcases Set.mem_prod.mp hr with ⟨hr1, hr2⟩
      have hG1_nn : 0 ≤ G r.1 := hG_nonneg r.1 hr1
      have hG2_nn : 0 ≤ G r.2 := hG_nonneg r.2 hr2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hG1_nn hG2_nn))]
      have hsq_le : (r.1 - r.2) ^ 2 ≤ 2 * (r.1 ^ 2 + r.2 ^ 2) := by
        nlinarith [sq_nonneg (r.1 + r.2)]
      calc (r.1 - r.2) ^ 2 * (G r.1 * G r.2)
          ≤ (2 * (r.1 ^ 2 + r.2 ^ 2)) * (G r.1 * G r.2) :=
            mul_le_mul_of_nonneg_right hsq_le (mul_nonneg hG1_nn hG2_nn)
        _ = 2 * ((G r.1 * r.1 ^ 2) * G r.2 + G r.1 * (G r.2 * r.2 ^ 2)) := by ring
  have hint_diff_sq : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 ^ 2 - q.2.2 ^ 2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)))
      (omegaPhase d ×ˢ omegaPhase d) :=
    integrableOn_omegaPhaseProd_castChi_mul_sep hF hρ_nonneg hρ_int hG_nonneg hG0
      (K := fun a b ↦ a ^ 2 - b ^ 2) (M := fun a b ↦ |a ^ 2 - b ^ 2|)
      ((continuous_fst.pow 2).sub (continuous_snd.pow 2)).measurable
      (fun _ _ ↦ le_rfl) hG_abs_sq_int
  have hint_sq_diff : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (q.1.2 - q.2.2) ^ 2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)))
      (omegaPhase d ×ˢ omegaPhase d) :=
    integrableOn_omegaPhaseProd_castChi_mul_sep hF hρ_nonneg hρ_int hG_nonneg hG0
      (K := fun a b ↦ (a - b) ^ 2) (M := fun a b ↦ (a - b) ^ 2)
      ((continuous_fst.sub continuous_snd).pow 2).measurable
      (fun _ _ ↦ le_of_eq (abs_of_nonneg (sq_nonneg _))) hG_sub_sq_int
  rw [boltzmannPovznerWeak_temp_sq_eq F lam mu νξ _ hint_diff_sq hint_sq_diff]
  have hsplit : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
      ((mu - lam) * (q.1.2 ^ 2 - q.2.2 ^ 2) +
          (lam ^ 2 + mu ^ 2 - lam - mu) * (q.1.2 - q.2.2) ^ 2) *
        castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
        ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) =
      (mu - lam) * ((q.1.2 ^ 2 - q.2.2 ^ 2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
        ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2))) +
      (lam ^ 2 + mu ^ 2 - lam - mu) * ((q.1.2 - q.2.2) ^ 2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
        ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2))) := fun q ↦ by ring
  simp_rw [hsplit]
  rw [integral_add_fn (hint_diff_sq.const_mul (mu - lam))
        (hint_sq_diff.const_mul (lam ^ 2 + mu ^ 2 - lam - mu)),
    integral_const_mul, integral_const_mul]
  have hterm1 :
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 ^ 2 - q.2.2 ^ 2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2))) =
      (1 / 4 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
        |q.1.2 ^ 2 - q.2.2 ^ 2| * ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) := by
    have hfac1 : ∀ q ∈ omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 ^ 2 - q.2.2 ^ 2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
            ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) =
          (Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | F p.1 < F p.2}
            (fun p ↦ ρ p.1 * ρ p.2) (q.1.1, q.2.1)) *
          (Set.indicator {r : ℝ × ℝ | r.2 < r.1}
            (fun r ↦ |r.1 ^ 2 - r.2 ^ 2| * (G r.1 * G r.2)) (q.1.2, q.2.2)) := by
      intro q hq
      rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
      rw [castChi_def]
      split_ifs with hcond
      · rcases hcond with ⟨hFlt, hTlt⟩
        have h1 : (q.1.1, q.2.1) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            F p.1 < F p.2} := hFlt
        have h2 : (q.1.2, q.2.2) ∈ {r : ℝ × ℝ | r.2 < r.1} := hTlt
        have hT1_pos : 0 < q.1.2 := (mem_omegaPhase_iff q.1).mp hq1
        have hT2_pos : 0 < q.2.2 := (mem_omegaPhase_iff q.2).mp hq2
        have hsq_pos : 0 ≤ q.1.2 ^ 2 - q.2.2 ^ 2 := by nlinarith
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, abs_of_nonneg hsq_pos]
        ring
      · push Not at hcond
        by_cases hFlt : F q.1.1 < F q.2.1
        · have h2 : (q.1.2, q.2.2) ∉ {r : ℝ × ℝ | r.2 < r.1} := not_lt.mpr (hcond hFlt)
          simp [Set.indicator_of_notMem h2]
        · have h1 : (q.1.1, q.2.1) ∉ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              F p.1 < F p.2} := hFlt
          simp [Set.indicator_of_notMem h1]
    have hfac2 : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        |q.1.2 ^ 2 - q.2.2 ^ 2| * ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) =
          (ρ q.1.1 * ρ q.2.1) * (|q.1.2 ^ 2 - q.2.2 ^ 2| * (G q.1.2 * G q.2.2)) := fun q ↦ by ring
    rw [setIntegral_congr_fun
      ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d)) hfac1]
    simp_rw [hfac2]
    rw [setIntegral_omegaPhaseProd_sep
        (Kx := fun x x' ↦ Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          F p.1 < F p.2} (fun p ↦ ρ p.1 * ρ p.2) (x, x'))
        (Kt := fun T T' ↦ Set.indicator {r : ℝ × ℝ | r.2 < r.1}
          (fun r ↦ |r.1 ^ 2 - r.2 ^ 2| * (G r.1 * G r.2)) (T, T')),
      setIntegral_omegaPhaseProd_sep
        (Kx := fun x x' ↦ ρ x * ρ x') (Kt := fun T T' ↦ |T ^ 2 - T' ^ 2| * (G T * G T')),
      integral_indicator_lt_eq_half_sub hρ_int hF, hρ_tie, mul_zero, sub_zero,
      setIntegral_Ioi_symm_kernel_indicator_lt
        (K := fun a b ↦ |a ^ 2 - b ^ 2|)
        (fun a b ↦ abs_sub_comm (b ^ 2) (a ^ 2)) (fun a ↦ by simp) hG_abs_sq_int]
    set Ix : ℝ := ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ρ p.1 * ρ p.2
    set It : ℝ := ∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      |r.1 ^ 2 - r.2 ^ 2| * (G r.1 * G r.2)
    ring
  have hM1 : tempFirstMoment (fun x T ↦ ρ x * G T) = ∫ T in Set.Ioi (0 : ℝ), G T * T := by
    rw [tempFirstMoment_def, omegaPhase_def, Measure.volume_eq_prod,
      ← Measure.prod_restrict, Measure.restrict_univ]
    have hrew : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, (ρ p.1 * G p.2) * p.2 = ρ p.1 * (G p.2 * p.2) :=
      fun p ↦ by ring
    simp_rw [hrew]
    rw [integral_prod_mul (f := ρ) (g := fun T ↦ G T * T), hρ_mass, one_mul]
  have hM2 : tempSecondMoment (fun x T ↦ ρ x * G T) = ∫ T in Set.Ioi (0 : ℝ), G T * T ^ 2 := by
    rw [tempSecondMoment_def, omegaPhase_def, Measure.volume_eq_prod,
      ← Measure.prod_restrict, Measure.restrict_univ]
    have hrew : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
        (ρ p.1 * G p.2) * p.2 ^ 2 = ρ p.1 * (G p.2 * p.2 ^ 2) := fun p ↦ by ring
    simp_rw [hrew]
    rw [integral_prod_mul (f := ρ) (g := fun T ↦ G T * T ^ 2), hρ_mass, one_mul]
  have hterm2 :
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 - q.2.2) ^ 2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2))) =
      (1 / 2 : ℝ) *
        (tempSecondMoment (fun x T ↦ ρ x * G T) - tempFirstMoment (fun x T ↦ ρ x * G T) ^ 2) := by
    have hfac : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (q.1.2 - q.2.2) ^ 2 * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
            ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) =
          (Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | F p.1 < F p.2}
            (fun p ↦ ρ p.1 * ρ p.2) (q.1.1, q.2.1)) *
          (Set.indicator {r : ℝ × ℝ | r.2 < r.1}
            (fun r ↦ (r.1 - r.2) ^ 2 * (G r.1 * G r.2)) (q.1.2, q.2.2)) := by
      intro q
      rw [castChi_def]
      split_ifs with hcond
      · rcases hcond with ⟨hFlt, hTlt⟩
        have h1 : (q.1.1, q.2.1) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            F p.1 < F p.2} := hFlt
        have h2 : (q.1.2, q.2.2) ∈ {r : ℝ × ℝ | r.2 < r.1} := hTlt
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; ring
      · push Not at hcond
        by_cases hFlt : F q.1.1 < F q.2.1
        · have h2 : (q.1.2, q.2.2) ∉ {r : ℝ × ℝ | r.2 < r.1} := not_lt.mpr (hcond hFlt)
          simp [Set.indicator_of_notMem h2]
        · have h1 : (q.1.1, q.2.1) ∉ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              F p.1 < F p.2} := hFlt
          simp [Set.indicator_of_notMem h1]
    have hT_var :
        (∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), (r.1 - r.2) ^ 2 * (G r.1 * G r.2)) =
          2 * ((∫ T in Set.Ioi (0 : ℝ), G T * T ^ 2) -
            (∫ T in Set.Ioi (0 : ℝ), G T * T) ^ 2) := by
      have hexp : ∀ r : ℝ × ℝ,
          (r.1 - r.2) ^ 2 * (G r.1 * G r.2) =
            (G r.1 * r.1 ^ 2) * G r.2 - 2 * ((G r.1 * r.1) * (G r.2 * r.2)) +
              G r.1 * (G r.2 * r.2 ^ 2) := fun r ↦ by ring
      have hres :
          (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
            (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (Measure.prod_restrict _ _).symm
      have hi20 : IntegrableOn (fun r : ℝ × ℝ ↦ (G r.1 * r.1 ^ 2) * G r.2)
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, hres]; exact hG2.mul_prod hG0
      have hi11 : IntegrableOn (fun r : ℝ × ℝ ↦ (G r.1 * r.1) * (G r.2 * r.2))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, hres]; exact hG1.mul_prod hG1
      have hi02 : IntegrableOn (fun r : ℝ × ℝ ↦ G r.1 * (G r.2 * r.2 ^ 2))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, hres]; exact hG0.mul_prod hG2
      simp_rw [hexp]
      rw [integral_add_fn (Integrable.sub_fn hi20 (hi11.const_mul 2)) hi02,
        integral_sub_fn hi20 (hi11.const_mul 2), integral_const_mul,
        Measure.volume_eq_prod, hres,
        integral_prod_mul (f := fun T ↦ G T * T ^ 2) (g := G),
        integral_prod_mul (f := fun T ↦ G T * T) (g := fun T ↦ G T * T),
        integral_prod_mul (f := G) (g := fun T ↦ G T * T ^ 2),
        hG_mass]
      ring
    simp_rw [hfac]
    rw [setIntegral_omegaPhaseProd_sep
        (Kx := fun x x' ↦ Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          F p.1 < F p.2} (fun p ↦ ρ p.1 * ρ p.2) (x, x'))
        (Kt := fun T T' ↦ Set.indicator {r : ℝ × ℝ | r.2 < r.1}
          (fun r ↦ (r.1 - r.2) ^ 2 * (G r.1 * G r.2)) (T, T')),
      integral_indicator_lt_eq_half_sub hρ_int hF, hρ_tie, mul_zero, sub_zero,
      Measure.volume_eq_prod, integral_prod_mul (f := ρ) (g := ρ), hρ_mass, mul_one,
      setIntegral_Ioi_symm_kernel_indicator_lt
        (K := fun a b ↦ (a - b) ^ 2)
        (fun a b ↦ by ring) (fun a ↦ by simp) hG_sub_sq_int,
      hT_var, hM1, hM2]
    ring
  rw [hterm1, hterm2, ← mul_assoc (mu - lam), mul_comm (mu - lam) (1 / 4 : ℝ),
    ← mul_assoc (lam ^ 2 + mu ^ 2 - lam - mu),
    mul_comm (lam ^ 2 + mu ^ 2 - lam - mu) (1 / 2 : ℝ)]

/-- **Noisy second-moment evolution decomposition (Remark 3.3)**: when
$\mathbb{E}[\xi] = 0$, including multiplicative noise $\sigma(x, x_*, T, T_*)\,\xi$ adds the
nonnegative variance contribution
$\mathbb{E}[\xi^2]\int_{\Omega \times \Omega}\sigma^2\,f\,f_*\,d\Omega\,d\Omega_*$ to the
deterministic second-moment derivative. -/
theorem boltzmannPovznerWeak_temp_sq_noisy_eq {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hξ_int : Integrable (fun ξ : ℝ ↦ ξ) (νξ.map Prod.fst))
    (hξ_sq_int : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (νξ.map Prod.fst))
    (hξ_mean : ∫ ξ, ξ ∂(νξ.map Prod.fst) = 0)
    (hint_det : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (tempUpdateLeft F lam mu (fun _ _ _ _ ↦ 0) q.1.1 q.2.1 q.1.2 q.2.2 0 ^ 2 - q.1.2 ^ 2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_cross : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        tempUpdateLeft F lam mu (fun _ _ _ _ ↦ 0) q.1.1 q.2.1 q.1.2 q.2.2 0 *
          σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_sig_sq : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun _ T ↦ T ^ 2) =
      boltzmannPovznerWeak F lam mu (fun _ _ _ _ ↦ 0) νξ f (fun _ T ↦ T ^ 2) +
        (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) *
          ∫ q in omegaPhase d ×ˢ omegaPhase d,
            (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
  let σ0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
  let I_det : ℝ := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    (tempUpdateLeft F lam mu σ0 q.1.1 q.2.1 q.1.2 q.2.2 0 ^ 2 - q.1.2 ^ 2) *
      (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let I_cross : ℝ := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    tempUpdateLeft F lam mu σ0 q.1.1 q.2.1 q.1.2 q.2.2 0 *
      σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let I_sig2 : ℝ := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  have hdet_indep : ∀ (x x' : EuclideanSpace ℝ (Fin d)) (T T' ξ : ℝ),
      tempUpdateLeft F lam mu σ0 x x' T T' ξ =
        tempUpdateLeft F lam mu σ0 x x' T T' 0 := fun _ _ _ _ _ ↦ by
    simp [tempUpdateLeft_def, σ0]
  have hinner : ∀ ξp : ℝ × ℝ,
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1 ^ 2 - q.1.2 ^ 2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      I_det + (2 * ξp.1) * I_cross + ξp.1 ^ 2 * I_sig2 := fun ξp ↦ by
    have hsplit : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1 ^ 2 - q.1.2 ^ 2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
        (tempUpdateLeft F lam mu σ0 q.1.1 q.2.1 q.1.2 q.2.2 0 ^ 2 - q.1.2 ^ 2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) +
        (2 * ξp.1) * (tempUpdateLeft F lam mu σ0 q.1.1 q.2.1 q.1.2 q.2.2 0 *
          σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        ξp.1 ^ 2 * ((σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) := fun q ↦ by
      rw [tempUpdateLeft_def, tempUpdateLeft_def]; dsimp only [σ0]; ring
    simp_rw [hsplit]
    rw [integral_add_fn (Integrable.add_fn hint_det (hint_cross.const_mul (2 * ξp.1)))
          (hint_sig_sq.const_mul (ξp.1 ^ 2)),
      integral_add_fn hint_det (hint_cross.const_mul (2 * ξp.1)),
      integral_const_mul, integral_const_mul]
  have hdet_eq : boltzmannPovznerWeak F lam mu σ0 νξ f (fun _ T ↦ T ^ 2) = I_det := by
    rw [boltzmannPovznerWeak_def]; simp_rw [hdet_indep]
    rw [integral_const, probReal_univ, one_smul]
  have hfst_int : Integrable (fun ξp : ℝ × ℝ ↦ ξp.1) νξ :=
    (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp hξ_int
  have hfst_sq_int : Integrable (fun ξp : ℝ × ℝ ↦ ξp.1 ^ 2) νξ :=
    (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hξ_sq_int
  have hfst_mean : ∫ ξp : ℝ × ℝ, ξp.1 ∂νξ = 0 := by
    change ∫ ξp : ℝ × ℝ, id ξp.1 ∂νξ = 0
    rwa [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id]
  have hfst_sq_mean : ∫ ξp : ℝ × ℝ, ξp.1 ^ 2 ∂νξ = ∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst) := by
    rw [← integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  rw [boltzmannPovznerWeak_def, hdet_eq]; simp_rw [hinner]
  rw [integral_add_fn (Integrable.add_fn (integrable_const I_det)
          ((hfst_int.const_mul 2).mul_const I_cross))
        (hfst_sq_int.mul_const I_sig2),
    integral_add_fn (integrable_const I_det) ((hfst_int.const_mul 2).mul_const I_cross),
    integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul,
    hfst_mean, mul_zero, zero_mul, add_zero, integral_mul_const, hfst_sq_mean]

/-- **Strict dissipation under small noise (Remark 3.3)**: if $f \ge 0$ has unit mass on
$\Omega$, $|\sigma| \le S$ on $\Omega \times \Omega$, and
$\mathbb{E}[\xi^2]\,S^2 < -\langle Q_{\sigma = 0}(f, f), T^2 \rangle$, then the noisy second-moment
derivative remains strictly negative. -/
theorem boltzmannPovznerWeak_temp_sq_noisy_neg_of_small_noise {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu S : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hf_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) (omegaPhase d))
    (hf_mass : ∫ p in omegaPhase d, f p.1 p.2 = 1)
    (hσ_bound : ∀ q ∈ omegaPhase d ×ˢ omegaPhase d, |σ q.1.1 q.2.1 q.1.2 q.2.2| ≤ S)
    (hξ_int : Integrable (fun ξ : ℝ ↦ ξ) (νξ.map Prod.fst))
    (hξ_sq_int : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (νξ.map Prod.fst))
    (hξ_mean : ∫ ξ, ξ ∂(νξ.map Prod.fst) = 0)
    (hint_det : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (tempUpdateLeft F lam mu (fun _ _ _ _ ↦ 0) q.1.1 q.2.1 q.1.2 q.2.2 0 ^ 2 - q.1.2 ^ 2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_cross : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        tempUpdateLeft F lam mu (fun _ _ _ _ ↦ 0) q.1.1 q.2.1 q.1.2 q.2.2 0 *
          σ q.1.1 q.2.1 q.1.2 q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_sig_sq : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hsmall : (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) * S ^ 2 <
      -boltzmannPovznerWeak F lam mu (fun _ _ _ _ ↦ 0) νξ f (fun _ T ↦ T ^ 2)) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun _ T ↦ T ^ 2) < 0 := by
  rw [boltzmannPovznerWeak_temp_sq_noisy_eq F lam mu σ νξ f hξ_int hξ_sq_int hξ_mean
    hint_det hint_cross hint_sig_sq]
  have hprod_int : IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        f q.1.1 q.1.2 * f q.2.1 q.2.2) (omegaPhase d ×ˢ omegaPhase d) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hf_int.mul_prod hf_int
  have hprod_mass :
      (∫ q in omegaPhase d ×ˢ omegaPhase d, f q.1.1 q.1.2 * f q.2.1 q.2.2) = 1 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2)
        (g := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2), hf_mass, one_mul]
  have hsig_le :
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ≤ S ^ 2 := by
    calc (∫ q in omegaPhase d ×ˢ omegaPhase d,
            (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
        ≤ ∫ q in omegaPhase d ×ˢ omegaPhase d, S ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
          refine setIntegral_mono_on hint_sig_sq (hprod_int.const_mul (S ^ 2))
            ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d)) fun q hq ↦ ?_
          rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
          have hf_nn : 0 ≤ f q.1.1 q.1.2 * f q.2.1 q.2.2 :=
            mul_nonneg (hf_nonneg q.1 hq1) (hf_nonneg q.2 hq2)
          have hσ2 : (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 ≤ S ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (σ q.1.1 q.2.1 q.1.2 q.2.2), hσ_bound q hq])
              (hσ_bound q hq)
          exact mul_le_mul_of_nonneg_right hσ2 hf_nn
      _ = S ^ 2 := by rw [integral_const_mul, hprod_mass, mul_one]
  have hξ2_nn : 0 ≤ ∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst) := integral_nonneg fun ξ ↦ sq_nonneg ξ
  have hnoise_le :
      (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) *
        (∫ q in omegaPhase d ×ˢ omegaPhase d,
          (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ≤
      (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) * S ^ 2 := mul_le_mul_of_nonneg_left hsig_le hξ2_nn
  linarith

end SecondMomentEvolution

/-! ### $L^2$ temperature concentration as $M_2 \to 0$ -/

section TemperatureConcentration

/-- **Markov/Chebyshev temperature tail bound**: for a nonnegative density $f$ on $\Omega$
and threshold $\delta > 0$, the mass at temperatures $T \ge \delta$ is bounded by
$M_2(f) / \delta^2$. -/
theorem measure_temp_ge_le_tempSecondMoment_div_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hf2 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2 * p.2 ^ 2)
      (omegaPhase d))
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ p in omegaPhase d ∩ {p | δ ≤ p.2}, f p.1 p.2 ≤ tempSecondMoment f / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_div_iff₀ hδ2, ← integral_mul_const]
  have hset : MeasurableSet (omegaPhase d ∩ {p : EuclideanSpace ℝ (Fin d) × ℝ | δ ≤ p.2}) :=
    (measurableSet_omegaPhase d).inter (measurableSet_le measurable_const measurable_snd)
  have htail_int : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2 * δ ^ 2)
      (omegaPhase d ∩ {p | δ ≤ p.2}) := by
    refine (hf2.mono_set Set.inter_subset_left).mono' ?_ ?_
    · have hmeas_prod : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (f p.1 p.2 * p.2 ^ 2) * (p.2 ^ 2)⁻¹)
          (volume.restrict (omegaPhase d ∩ {p | δ ≤ p.2})) :=
        (hf2.mono_set Set.inter_subset_left).aestronglyMeasurable.mul
          (continuous_snd.pow 2).measurable.inv.aestronglyMeasurable
      have hf_meas : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2)
          (volume.restrict (omegaPhase d ∩ {p | δ ≤ p.2})) := by
        refine hmeas_prod.congr ?_
        filter_upwards [ae_restrict_mem hset] with p hp
        have hp_pos : 0 < p.2 := (mem_omegaPhase_iff p).mp hp.1
        field_simp
      exact hf_meas.mul_const (δ ^ 2)
    · filter_upwards [ae_restrict_mem hset] with p hp
      have hf_nn : 0 ≤ f p.1 p.2 := hf_nonneg p hp.1
      have hpδ : δ ≤ p.2 := hp.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf_nn (sq_nonneg δ))]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hf_nn
  calc (∫ p in omegaPhase d ∩ {p | δ ≤ p.2}, f p.1 p.2 * δ ^ 2)
      ≤ ∫ p in omegaPhase d ∩ {p | δ ≤ p.2}, f p.1 p.2 * p.2 ^ 2 := by
        refine setIntegral_mono_on htail_int (hf2.mono_set Set.inter_subset_left) hset fun p hp ↦ ?_
        have hpδ : δ ≤ p.2 := hp.2
        exact mul_le_mul_of_nonneg_left (by nlinarith) (hf_nonneg p hp.1)
    _ ≤ tempSecondMoment f := by
        rw [tempSecondMoment_def]
        refine setIntegral_mono_set hf2 ?_ (Filter.Eventually.of_forall fun _ h ↦ h.1)
        filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
        exact mul_nonneg (hf_nonneg p hp) (sq_nonneg p.2)

/-- **Concentration at zero temperature as $M_2(f(t)) \to 0$**: if $f(t) \ge 0$ on $\Omega$ and
$M_2(f(t)) \to 0$ as $t \to \infty$, then for every $\delta > 0$ the mass in
$\Omega \cap \{T \ge \delta\}$ converges to $0$. -/
theorem tendsto_tail_mass_zero_of_tendsto_tempSecondMoment {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_nonneg : ∀ t, ∀ p ∈ omegaPhase d, 0 ≤ f t p.1 p.2)
    (hf2 : ∀ t, IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f t p.1 p.2 * p.2 ^ 2)
      (omegaPhase d))
    (hM2 : Tendsto (fun t ↦ tempSecondMoment (f t)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t ↦ ∫ p in omegaPhase d ∩ {p | δ ≤ p.2}, f t p.1 p.2) atTop (𝓝 0) := by
  have hupper : Tendsto (fun t ↦ tempSecondMoment (f t) / δ ^ 2) atTop (𝓝 0) := by
    simpa using hM2.div_const (δ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun t ↦ ?_)
    (fun t ↦ measure_temp_ge_le_tempSecondMoment_div_sq (hf_nonneg t) (hf2 t) hδ)
  refine setIntegral_nonneg
    ((measurableSet_omegaPhase d).inter (measurableSet_le measurable_const measurable_snd)) ?_
  exact fun p hp ↦ hf_nonneg t p hp.1

end TemperatureConcentration

end

end Papers.arxiv_2512_13522
