module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.MeasurableSubgradients
public import Papers.arxiv_2512_00184.PseudoNorms
public import Papers.arxiv_2512_00184.PowerOrliczExample

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Duality Inequalities and Perturbations of Luxemburg Pseudo-Norms

This module formalizes Sections 9 and 10 (together with the super-linear growth conjugate finiteness
property from Section 2) of Sergey G. Bobkov and Friedrich Götze, *On Subgradients of Convex
Functions and Orlicz Pseudo-Norms for Vector-Valued Functions* (`arXiv:2512.00184v3`,
`Orlicz-norms6-Revision2.tex`, lines 218–222, 1244–1371, and 1382–1501).

## Main declarations

- `Papers.arxiv_2512_00184.lintegral_inner_pos_le_two_mul`: **Proposition 9.1** (eq. (9.1)),
  the generalized Hölder inequality
  $\int \langle u, v \rangle^+\,d\mu \le 2 \|u\|_L \|v\|_{L^*}$.
- `Papers.arxiv_2512_00184.orliczPseudoNorm_le_two_mul_luxemburgPseudoNorm` and
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_le_orliczPseudoNorm`: **Proposition 9.2**
  (eq. (9.3)), equivalence $\|u\|_L \le |u|_L \le 2 \|u\|_L$ for everywhere finite convex cost
  functions $L$ (under `SigmaFinite μ`).
- `Papers.arxiv_2512_00184.sharp_constant_two_remark` and
  `Papers.arxiv_2512_00184.power_orlicz_constant_bounds`: **Remark 9.3**, sharpness of the
  factor $2$ in eq. (9.3) attained at $p = q = 2$ for $L(x) = |x|^2$ on a Dirac mass, and the
  exact bounds $1 < p^{1/p} q^{1/q} \le 2$ with equality iff $p = 2$.
- `Papers.arxiv_2512_00184.HasSuperlinearGrowth`,
  `Papers.arxiv_2512_00184.extLegendre_lt_top_of_hasSuperlinearGrowth`,
  `Papers.arxiv_2512_00184.costPerturb`, and
  `Papers.arxiv_2512_00184.hasSuperlinearGrowth_costPerturb`: the super-linear growth condition
  $L_0(x) / \|x\| \to \infty$ as $\|x\| \to \infty$, finiteness of $L^*(x)$ under super-linear
  growth, and the perturbed cost function $L_\varepsilon(x) = L(x) + \varepsilon L_0(x)$.
- `Papers.arxiv_2512_00184.costPerturb_ge`, `Papers.arxiv_2512_00184.costPerturb_antitone`,
  `Papers.arxiv_2512_00184.tendsto_costPerturb`,
  `Papers.arxiv_2512_00184.extLegendre_costPerturb_le`,
  `Papers.arxiv_2512_00184.extLegendre_costPerturb_antitone`,
  `Papers.arxiv_2512_00184.tendsto_extLegendre_costPerturb`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_le_costPerturb`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_costPerturb_antitone`,
  `Papers.arxiv_2512_00184.tendsto_luxemburgPseudoNorm_costPerturb`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_extLegendre_costPerturb_le`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_extLegendre_costPerturb_antitone`, and
  `Papers.arxiv_2512_00184.tendsto_luxemburgPseudoNorm_extLegendre_costPerturb`:
  **Proposition 10.1 (a)–(d)** on monotone convergence of $L_\varepsilon$, $L_\varepsilon^*$,
  $\|u\|_{L_\varepsilon}$, and $\|u\|_{L_\varepsilon^*}$ as $\varepsilon \downarrow 0$.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 2 (lines 218–222):
  - Conjugate finiteness under super-linear growth: `HasSuperlinearGrowth`,
    `extLegendre_lt_top_of_hasSuperlinearGrowth`.
- `Orlicz-norms6-Revision2.tex`, Section 9 (lines 1244–1371):
  - Proposition 9.1 (lines 1254–1273, eq. (9.1)–(9.2)): `lintegral_inner_pos_le_two_mul`.
  - Proposition 9.2 (lines 1276–1365, eq. (9.3)–(9.7)):
    `orliczPseudoNorm_le_two_mul_luxemburgPseudoNorm`, `luxemburgPseudoNorm_le_orliczPseudoNorm`.
  - Remark 9.3 (lines 1369–1371): `sharp_constant_two_remark`, `power_orlicz_constant_bounds`.
- `Orlicz-norms6-Revision2.tex`, Section 10 (lines 1382–1501):
  - Super-linear growth & $L_\varepsilon = L + \varepsilon L_0$ (lines 1387–1406):
    `HasSuperlinearGrowth`, `extLegendre_lt_top_of_hasSuperlinearGrowth`, `costPerturb`,
    `hasSuperlinearGrowth_costPerturb`.
  - Proposition 10.1 (a)–(d) (lines 1406–1501): `costPerturb_ge`, `costPerturb_antitone`,
    `tendsto_costPerturb`, `extLegendre_costPerturb_le`, `extLegendre_costPerturb_antitone`,
    `tendsto_extLegendre_costPerturb`, `eq_10_3_inf_conj_counterexample`,
    `luxemburgPseudoNorm_le_costPerturb`, `luxemburgPseudoNorm_costPerturb_antitone`,
    `tendsto_luxemburgPseudoNorm_costPerturb`, `luxemburgPseudoNorm_extLegendre_costPerturb_le`,
    `luxemburgPseudoNorm_extLegendre_costPerturb_antitone`,
    `tendsto_luxemburgPseudoNorm_extLegendre_costPerturb`.

## Formalization notes

- In the proof of Proposition 10.1 (b) (`Orlicz-norms6-Revision2.tex`, lines 1440–1451,
  `arXiv:2512.00184v3`), the displayed lower bound writes $L_0(x)$ inside the supremum over
  $y \in \mathbb{R}^n$ instead of $L_0(y)$, and bounds
  $\inf_y \varepsilon (\langle x, y \rangle - L_0(y))$ below by $-\varepsilon L_0^*(x)$ (whereas
  for $L_0(y) = |y|^2 / 2$ at $x = 0$, $\inf_y (\langle 0, y \rangle - L_0(y)) = -\infty < 0 =
  -L_0^*(0)$, as formalized in `eq_10_3_inf_conj_counterexample`). The convergence
  $L_\varepsilon^*(x) \uparrow L^*(x)$ as $\varepsilon \downarrow 0$
  (`tendsto_extLegendre_costPerturb`) holds unconditionally for any finite $L_0 : E \to [0, \infty)$
  directly by pointwise convergence of $\langle x, y \rangle - L_\varepsilon(y)$ at each $y$ where
  $\langle x, y \rangle - L(y) > a$.
-/

public section

namespace Papers.arxiv_2512_00184

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Conjugate Cost Helpers and Proposition 9.1 -/

section Section9

private lemma convexOn_toReal {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : E → ℝ≥0∞}
    (hK_conv : ∀ (x y : E) (a b : ℝ≥0), a + b = 1 → K (a • x + b • y) ≤ a * K x + b * K y)
    {S : Set E} (hS : Convex ℝ S) (hK_fin : ∀ x ∈ S, K x < ∞) :
    ConvexOn ℝ S (fun x ↦ (K x).toReal) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set a' : ℝ≥0 := ⟨a, ha⟩
  set b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.eq hab
  have hconv := hK_conv x y a' b' hab'
  have hna : (a' : ℝ≥0∞) * K x ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (hK_fin x hx).ne
  have hnb : (b' : ℝ≥0∞) * K y ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (hK_fin y hy).ne
  have hle_toReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hna, hnb⟩) hconv
  rw [ENNReal.toReal_add hna hnb, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal] at hle_toReal
  exact hle_toReal

private lemma ennreal_ofReal_inner_le_add_extLegendre {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : E → ℝ≥0∞) (x y : E) :
    ENNReal.ofReal ⟪x, y⟫ ≤ L x + extLegendre L y := by
  have hle : ENNReal.ofReal ⟪y, x⟫ - L x ≤ extLegendre L y := by
    rw [extLegendre_def]
    exact le_iSup (fun z : E ↦ ENNReal.ofReal ⟪y, z⟫ - L z) x
  rw [real_inner_comm] at hle
  exact tsub_le_iff_left.mp hle

private lemma lowerSemicontinuous_extLegendre {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : E → ℝ≥0∞) :
    LowerSemicontinuous (extLegendre L) := by
  rw [show extLegendre L = fun x ↦ ⨆ y : E, (ENNReal.ofReal ⟪x, y⟫ - L y) from
    funext fun x ↦ extLegendre_def L x]
  refine lowerSemicontinuous_iSup fun y ↦ ?_
  intro x a ha
  dsimp only at ha ⊢
  rcases eq_top_or_lt_top (L y) with htop | hlt
  · simp [htop] at ha
  · rw [gt_iff_lt, lt_tsub_iff_right] at ha
    have hcont : Continuous (fun z : E ↦ ENNReal.ofReal ⟪z, y⟫) :=
      ENNReal.continuous_ofReal.comp (continuous_id.inner continuous_const)
    filter_upwards [hcont.lowerSemicontinuous x (a + L y) ha] with z hz
    exact lt_tsub_iff_right.mpr hz

private lemma extLegendre_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E → ℝ≥0∞) (x y : E) (a b : ℝ≥0) (hab : a + b = 1) :
    extLegendre L (a • x + b • y) ≤
      (a : ℝ≥0∞) * extLegendre L x + (b : ℝ≥0∞) * extLegendre L y := by
  rw [extLegendre_def]
  refine iSup_le fun z ↦ ?_
  rw [tsub_le_iff_left]
  have hLz : L z = (a : ℝ≥0∞) * L z + (b : ℝ≥0∞) * L z := by
    rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  have hinner : ENNReal.ofReal ⟪a • x + b • y, z⟫ ≤
      (a : ℝ≥0∞) * ENNReal.ofReal ⟪x, z⟫ + (b : ℝ≥0∞) * ENNReal.ofReal ⟪y, z⟫ := by
    simp only [NNReal.smul_def, inner_add_left, real_inner_smul_left]
    calc ENNReal.ofReal ((a : ℝ) * ⟪x, z⟫ + (b : ℝ) * ⟪y, z⟫)
        ≤ ENNReal.ofReal ((a : ℝ) * ⟪x, z⟫) + ENNReal.ofReal ((b : ℝ) * ⟪y, z⟫) :=
          ENNReal.ofReal_add_le
      _ = (a : ℝ≥0∞) * ENNReal.ofReal ⟪x, z⟫ + (b : ℝ≥0∞) * ENNReal.ofReal ⟪y, z⟫ := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_mul (NNReal.coe_nonneg b),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have h1 : (a : ℝ≥0∞) * ENNReal.ofReal ⟪x, z⟫ ≤
      (a : ℝ≥0∞) * L z + (a : ℝ≥0∞) * extLegendre L x := by
    calc (a : ℝ≥0∞) * ENNReal.ofReal ⟪x, z⟫
        ≤ (a : ℝ≥0∞) * (L z + (ENNReal.ofReal ⟪x, z⟫ - L z)) :=
          mul_le_mul_right le_add_tsub _
      _ = (a : ℝ≥0∞) * L z + (a : ℝ≥0∞) * (ENNReal.ofReal ⟪x, z⟫ - L z) := mul_add _ _ _
      _ ≤ (a : ℝ≥0∞) * L z + (a : ℝ≥0∞) * extLegendre L x :=
          add_le_add_right
            (mul_le_mul_right (le_iSup (fun w : E ↦ ENNReal.ofReal ⟪x, w⟫ - L w) z) _) _
  have h2 : (b : ℝ≥0∞) * ENNReal.ofReal ⟪y, z⟫ ≤
      (b : ℝ≥0∞) * L z + (b : ℝ≥0∞) * extLegendre L y := by
    calc (b : ℝ≥0∞) * ENNReal.ofReal ⟪y, z⟫
        ≤ (b : ℝ≥0∞) * (L z + (ENNReal.ofReal ⟪y, z⟫ - L z)) :=
          mul_le_mul_right le_add_tsub _
      _ = (b : ℝ≥0∞) * L z + (b : ℝ≥0∞) * (ENNReal.ofReal ⟪y, z⟫ - L z) := mul_add _ _ _
      _ ≤ (b : ℝ≥0∞) * L z + (b : ℝ≥0∞) * extLegendre L y :=
          add_le_add_right
            (mul_le_mul_right (le_iSup (fun w : E ↦ ENNReal.ofReal ⟪y, w⟫ - L w) z) _) _
  calc ENNReal.ofReal ⟪a • x + b • y, z⟫
      ≤ (a : ℝ≥0∞) * ENNReal.ofReal ⟪x, z⟫ + (b : ℝ≥0∞) * ENNReal.ofReal ⟪y, z⟫ := hinner
    _ ≤ ((a : ℝ≥0∞) * L z + (a : ℝ≥0∞) * extLegendre L x) +
          ((b : ℝ≥0∞) * L z + (b : ℝ≥0∞) * extLegendre L y) := add_le_add h1 h2
    _ = ((a : ℝ≥0∞) * L z + (b : ℝ≥0∞) * L z) +
          ((a : ℝ≥0∞) * extLegendre L x + (b : ℝ≥0∞) * extLegendre L y) := by ring
    _ = L z + ((a : ℝ≥0∞) * extLegendre L x + (b : ℝ≥0∞) * extLegendre L y) := by rw [← hLz]

private lemma radial_monotone_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : E → ℝ≥0∞}
    (hK_conv : ∀ (x y : E) (a b : ℝ≥0), a + b = 1 → K (a • x + b • y) ≤ a * K x + b * K y)
    (hK0 : K 0 = 0) (x : E) :
    MonotoneOn (fun r : ℝ ↦ K (r • x)) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rcases hr₂.eq_or_lt with rfl | hr₂_pos
  · have hr₁0 : r₁ = 0 := le_antisymm hr₁₂ hr₁
    rw [hr₁0]
  · set a : ℝ≥0 := ⟨r₁ / r₂, div_nonneg hr₁ hr₂_pos.le⟩
    set b : ℝ≥0 := ⟨1 - r₁ / r₂, sub_nonneg.mpr ((div_le_one hr₂_pos).mpr hr₁₂)⟩
    have hab : a + b = 1 :=
      NNReal.eq (by change r₁ / r₂ + (1 - r₁ / r₂) = 1; ring)
    have hx : a • (r₂ • x) + b • (0 : E) = r₁ • x := by
      simp only [NNReal.smul_def, smul_zero, add_zero, smul_smul]
      congr 1
      dsimp [a]
      exact div_mul_cancel₀ r₁ hr₂_pos.ne'
    have hconv := hK_conv (r₂ • x) 0 a b hab
    rw [hx, hK0, mul_zero, add_zero] at hconv
    have ha_le : (a : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast (show a ≤ 1 by
        change r₁ / r₂ ≤ 1
        exact (div_le_one hr₂_pos).mpr hr₁₂)
    calc K (r₁ • x) ≤ (a : ℝ≥0∞) * K (r₂ • x) := hconv
      _ ≤ 1 * K (r₂ • x) := mul_le_mul_left ha_le _
      _ = K (r₂ • x) := one_mul _

private lemma lintegral_div_luxemburgPseudoNorm_le_one_of_lsc_convex
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {K : E → ℝ≥0∞}
    (hK_lsc : LowerSemicontinuous K)
    (hK_conv : ∀ (x y : E) (a b : ℝ≥0), a + b = 1 → K (a • x + b • y) ≤ a * K x + b * K y)
    (hK0 : K 0 = 0) {μ : Measure Ω} {u : Ω → E} (hu : Measurable u)
    (hpos : 0 < luxemburgPseudoNorm K μ u) (htop : luxemburgPseudoNorm K μ u < ∞) :
    ∫⁻ ω, K (((luxemburgPseudoNorm K μ u).toReal)⁻¹ • u ω) ∂μ ≤ 1 := by
  set R : ℝ≥0∞ := luxemburgPseudoNorm K μ u
  have hR_ne_zero : R ≠ 0 := hpos.ne'
  have hR_ne_top : R ≠ ∞ := htop.ne
  set r₀ : ℝ := R.toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hR_ne_zero hR_ne_top
  have hR_ofReal : ENNReal.ofReal r₀ = R := ENNReal.ofReal_toReal hR_ne_top
  have hmeas_scale : ∀ s : ℝ, Measurable (fun ω ↦ K (s • u ω)) := fun s ↦
    hK_lsc.measurable.comp (measurable_const.smul hu)
  have hex : ∀ n : ℕ, ∃ c : ℝ≥0,
      0 < c ∧ ∫⁻ ω, K ((c : ℝ)⁻¹ • u ω) ∂μ ≤ 1 ∧ (c : ℝ) < r₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : R < ENNReal.ofReal (r₀ + 1 / ((n : ℝ) + 1)) := by
      rw [← hR_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    dsimp only [R] at hlt
    rw [luxemburgPseudoNorm_def] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨c, hc_pos, hc_int, hc_lt⟩ := hlt
    refine ⟨c, hc_pos, hc_int, ?_⟩
    have hc_lt' : (ENNReal.ofReal (c : ℝ)) < ENNReal.ofReal (r₀ + 1 / ((n : ℝ) + 1)) := by
      simpa [ENNReal.ofReal_coe_nnreal] using hc_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hc_lt'
  choose c hc_pos hc_int hc_lt using hex
  have hc_ge_r₀ : ∀ n : ℕ, r₀ ≤ (c n).1 := by
    intro n
    have hR_le : ENNReal.ofReal r₀ ≤ ENNReal.ofNNReal (c n) := by
      rw [hR_ofReal]
      dsimp only [R]
      rw [luxemburgPseudoNorm_def]
      exact iInf₂_le_of_le (c n) (hc_pos n) (iInf_le_of_le (hc_int n) le_rfl)
    rw [← ENNReal.ofReal_coe_nnreal] at hR_le
    exact (ENNReal.ofReal_le_ofReal_iff (c n).2).mp hR_le
  have hc_tendsto : Tendsto (fun n : ℕ ↦ (c n).1) atTop (𝓝 r₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ ↦ r₀) (h := fun n : ℕ ↦ r₀ + 1 / ((n : ℝ) + 1))
      tendsto_const_nhds ?_ hc_ge_r₀ fun n ↦ (hc_lt n).le
    simpa using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  by_cases hex_eq : ∃ N : ℕ, (c N).1 = r₀
  · obtain ⟨N, hN⟩ := hex_eq
    rw [← hN]
    exact hc_int N
  · push Not at hex_eq
    have hc_gt : ∀ n : ℕ, r₀ < (c n).1 := fun n ↦
      lt_of_le_of_ne (hc_ge_r₀ n) (Ne.symm (hex_eq n))
    have hex_next : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ (c m).1 < (c k).1 := by
      intro k
      have hev := (eventually_gt_atTop k).and (hc_tendsto.eventually (gt_mem_nhds (hc_gt k)))
      obtain ⟨m, hm⟩ := eventually_atTop.mp hev
      exact ⟨m, (hm m le_rfl).1, (hm m le_rfl).2⟩
    choose next hnext_gt hnext_lt using hex_next
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n)
    have hd_anti : Antitone (fun n : ℕ ↦ (c (φ n)).1) :=
      antitone_nat_of_succ_le fun n ↦ (hnext_lt (φ n)).le
    have hd_tendsto : Tendsto (fun n : ℕ ↦ (c (φ n)).1) atTop (𝓝 r₀) :=
      hc_tendsto.comp hφ_strict.tendsto_atTop
    have hinv_mono : Monotone (fun n : ℕ ↦ ((c (φ n)).1)⁻¹) := fun m n hmn ↦
      inv_anti₀ (hr₀_pos.trans_le (hc_ge_r₀ (φ n))) (hd_anti hmn)
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((c (φ n)).1)⁻¹) atTop (𝓝 r₀⁻¹) :=
      hd_tendsto.inv₀ hr₀_pos.ne'
    have hpt_mono : ∀ ω : Ω, Monotone (fun n : ℕ ↦ K (((c (φ n)).1)⁻¹ • u ω)) :=
      fun ω m n hmn ↦ radial_monotone_of_convex hK_conv hK0 (u ω)
        (inv_nonneg.mpr (c (φ m)).2) (inv_nonneg.mpr (c (φ n)).2) (hinv_mono hmn)
    have hleft_cont : ∀ x : E,
        ContinuousWithinAt (fun r : ℝ ↦ K (r • x)) (Iio r₀⁻¹) r₀⁻¹ := by
      intro x
      have hlsc : LowerSemicontinuous (fun r : ℝ ↦ K (r • x)) :=
        hK_lsc.comp (continuous_id.smul continuous_const)
      rw [ContinuousWithinAt, tendsto_order]
      refine ⟨fun a ha ↦ nhdsWithin_le_nhds (hlsc r₀⁻¹ a ha), fun b hb ↦ ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (inv_pos.mpr hr₀_pos)] with r hr
      exact (radial_monotone_of_convex hK_conv hK0 x hr.1.le
        (inv_nonneg.mpr hr₀_pos.le) hr.2.le).trans_lt hb
    have hpt_tendsto : ∀ ω : Ω, Tendsto (fun n : ℕ ↦ K (((c (φ n)).1)⁻¹ • u ω))
        atTop (𝓝 (K (r₀⁻¹ • u ω))) := by
      intro ω
      have hwithin : Tendsto (fun n : ℕ ↦ ((c (φ n)).1)⁻¹) atTop (𝓝[<] r₀⁻¹) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_tendsto
          (Eventually.of_forall fun n ↦
            (inv_lt_inv₀ (by exact_mod_cast hc_pos (φ n)) hr₀_pos).mpr (hc_gt (φ n)))
      exact (hleft_cont (u ω)).tendsto.comp hwithin
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (fun n ↦ (hmeas_scale ((c (φ n)).1)⁻¹).aemeasurable)
      (Eventually.of_forall hpt_mono) (Eventually.of_forall hpt_tendsto)
    exact le_of_tendsto' hlim fun n ↦ hc_int (φ n)

private lemma luxemburgPseudoNorm_extLegendre_eq_zero_iff_ae_eq_zero
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    {μ : Measure Ω} {v : Ω → E} (hv : Measurable v) :
    luxemburgPseudoNorm (extLegendre L) μ v = 0 ↔ v =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hint_n : ∀ n : ℕ, ∫⁻ ω, extLegendre L (((n : ℝ) + 1) • v ω) ∂μ ≤ 1 := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : luxemburgPseudoNorm (extLegendre L) μ v < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
        rw [h0]
        exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hn_pos)
      rw [luxemburgPseudoNorm_def] at hlt
      simp only [iInf_lt_iff] at hlt
      obtain ⟨c, hc_pos, hc_int, hc_lt⟩ := hlt
      have hc_lt' : ENNReal.ofReal (c : ℝ) < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
        simpa [ENNReal.ofReal_coe_nnreal] using hc_lt
      have hc_real_lt : (c : ℝ) < ((n : ℝ) + 1)⁻¹ :=
        (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hn_pos)).mp hc_lt'
      have hinv_ge : (n : ℝ) + 1 ≤ (c : ℝ)⁻¹ :=
        (le_inv_comm₀ (by exact_mod_cast hc_pos) hn_pos).mp hc_real_lt.le
      refine (lintegral_mono fun ω ↦ ?_).trans hc_int
      exact radial_monotone_of_convex (extLegendre_convex L) (extLegendre_zero hL.2.2.1) (v ω)
        hn_pos.le (inv_nonneg.mpr c.2) hinv_ge
    have hsup_le : ∫⁻ ω, (⨆ n : ℕ, extLegendre L (((n : ℝ) + 1) • v ω)) ∂μ ≤ 1 := by
      rw [lintegral_iSup (f := fun n ω ↦ extLegendre L (((n : ℝ) + 1) • v ω))
        (fun n ↦ (lowerSemicontinuous_extLegendre L).measurable.comp (measurable_const.smul hv))
        (fun m n hmn ω ↦ radial_monotone_of_convex (extLegendre_convex L)
          (extLegendre_zero hL.2.2.1) (v ω)
          (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
          (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
          (add_le_add_left (Nat.cast_le.mpr hmn) 1))]
      exact iSup_le hint_n
    have hae_fin : ∀ᵐ ω ∂μ, (⨆ n : ℕ, extLegendre L (((n : ℝ) + 1) • v ω)) < ∞ :=
      ae_lt_top (Measurable.iSup fun n ↦
        (lowerSemicontinuous_extLegendre L).measurable.comp (measurable_const.smul hv))
        (hsup_le.trans_lt ENNReal.one_lt_top).ne
    obtain ⟨δ, hδ, hδ_ball⟩ := hL.2.2.2.2
    filter_upwards [hae_fin] with ω hω
    by_contra hx
    have hx_pos : 0 < ‖v ω‖ := norm_pos_iff.mpr hx
    set t : ℝ := δ / (2 * ‖v ω‖)
    have ht_pos : 0 < t := by positivity
    set z : E := t • v ω
    have hz_mem : z ∈ ball (0 : E) δ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc (δ / (2 * ‖v ω‖)) * ‖v ω‖ = δ / 2 := by field_simp [hx_pos.ne']
        _ < δ := half_lt_self hδ
    have hLz_lt : L z < ∞ := hδ_ball z hz_mem
    have htop_eq : (⨆ n : ℕ, extLegendre L (((n : ℝ) + 1) • v ω)) = ∞ := by
      refine eq_top_iff.mpr ?_
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal (((n : ℝ) + 1) * (t * ‖v ω‖ ^ 2)) - L z ≤
            extLegendre L (((n : ℝ) + 1) • v ω) := by
        intro n
        rw [extLegendre_def]
        refine le_iSup_of_le z ?_
        have hinner : ⟪((n : ℝ) + 1) • v ω, z⟫ = ((n : ℝ) + 1) * (t * ‖v ω‖ ^ 2) := by
          simp only [z, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
          ring
        rw [hinner]
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) * (t * ‖v ω‖ ^ 2)) - L z)
          atTop (𝓝 (∞ - L z)) :=
        ENNReal.Tendsto.sub
          (ENNReal.tendsto_ofReal_atTop.comp
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
              (by positivity)))
          tendsto_const_nhds (Or.inr hLz_lt.ne)
      rw [ENNReal.top_sub hLz_lt.ne] at hlim
      exact le_of_tendsto' hlim fun n ↦
        (hterm n).trans (le_iSup (fun k : ℕ ↦ extLegendre L (((k : ℝ) + 1) • v ω)) n)
    exact lt_irrefl ∞ (htop_eq ▸ hω)
  · rw [luxemburgPseudoNorm_def]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hint : ∫⁻ ω, extLegendre L ((ε : ℝ)⁻¹ • v ω) ∂μ ≤ 1 := by
      have hae0 : (fun ω ↦ extLegendre L ((ε : ℝ)⁻¹ • v ω)) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae] with ω hω
        simp [hω, extLegendre_zero hL.2.2.1]
      rw [lintegral_congr_ae hae0, lintegral_zero]
      exact zero_le_one
    exact iInf₂_le_of_le ε hε (iInf_le_of_le hint le_rfl)

/-- **Proposition 9.1** (`Orlicz-norms6-Revision2.tex`, lines 1254–1259, eq. (9.1)): for measurable
functions $u, v : \Omega \to E$,
$\int \langle u, v \rangle^+\,d\mu \le 2 \|u\|_L \|v\|_{L^*}$. -/
theorem lintegral_inner_pos_le_two_mul {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (μ : Measure Ω) {u v : Ω → E}
    (hu : @Measurable Ω E _ (borel E) u) (hv : @Measurable Ω E _ (borel E) v) :
    ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ ≤
      2 * luxemburgPseudoNorm L μ u * luxemburgPseudoNorm (extLegendre L) μ v := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set R₁ : ℝ≥0∞ := luxemburgPseudoNorm L μ u
  set R₂ : ℝ≥0∞ := luxemburgPseudoNorm (extLegendre L) μ v
  rcases eq_or_ne R₁ 0 with hR₁0 | hR₁_ne0
  · have hae : u =ᵐ[μ] 0 := (luxemburgPseudoNorm_eq_zero_iff_ae_eq_zero hL hu).mp hR₁0
    have hae0 : (fun ω ↦ ENNReal.ofReal ⟪u ω, v ω⟫) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [lintegral_congr_ae hae0, lintegral_zero]
    exact zero_le
  rcases eq_or_ne R₂ 0 with hR₂0 | hR₂_ne0
  · have hae : v =ᵐ[μ] 0 :=
      (luxemburgPseudoNorm_extLegendre_eq_zero_iff_ae_eq_zero hL hv).mp hR₂0
    have hae0 : (fun ω ↦ ENNReal.ofReal ⟪u ω, v ω⟫) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [lintegral_congr_ae hae0, lintegral_zero]
    exact zero_le
  rcases eq_or_ne R₁ ∞ with hR₁_top | hR₁_ne_top
  · rw [hR₁_top, ENNReal.mul_top (by norm_num), ENNReal.top_mul hR₂_ne0]
    exact le_top
  rcases eq_or_ne R₂ ∞ with hR₂_top | hR₂_ne_top
  · rw [hR₂_top, ENNReal.mul_top (mul_ne_zero (by norm_num) hR₁_ne0)]
    exact le_top
  set r₁ : ℝ := R₁.toReal
  set r₂ : ℝ := R₂.toReal
  have hr₁_pos : 0 < r₁ := ENNReal.toReal_pos hR₁_ne0 hR₁_ne_top
  have hr₂_pos : 0 < r₂ := ENNReal.toReal_pos hR₂_ne0 hR₂_ne_top
  have hr₁_coe : ENNReal.ofReal r₁ = R₁ := ENNReal.ofReal_toReal hR₁_ne_top
  have hr₂_coe : ENNReal.ofReal r₂ = R₂ := ENNReal.ofReal_toReal hR₂_ne_top
  have hint₁ : ∫⁻ ω, L (r₁⁻¹ • u ω) ∂μ ≤ 1 :=
    lintegral_div_luxemburgPseudoNorm_le_one hL hu (pos_iff_ne_zero.mpr hR₁_ne0)
      (lt_top_iff_ne_top.mpr hR₁_ne_top)
  have hint₂ : ∫⁻ ω, extLegendre L (r₂⁻¹ • v ω) ∂μ ≤ 1 :=
    lintegral_div_luxemburgPseudoNorm_le_one_of_lsc_convex (lowerSemicontinuous_extLegendre L)
      (extLegendre_convex L) (extLegendre_zero hL.2.2.1) hv (pos_iff_ne_zero.mpr hR₂_ne0)
      (lt_top_iff_ne_top.mpr hR₂_ne_top)
  have hpt : ∀ ω : Ω, ENNReal.ofReal ⟪u ω, v ω⟫ ≤
      ENNReal.ofReal (r₁ * r₂) * (L (r₁⁻¹ • u ω) + extLegendre L (r₂⁻¹ • v ω)) := by
    intro ω
    have hinner_eq : ⟪u ω, v ω⟫ = (r₁ * r₂) * ⟪r₁⁻¹ • u ω, r₂⁻¹ • v ω⟫ := by
      simp only [real_inner_smul_left, real_inner_smul_right]
      field_simp [hr₁_pos.ne', hr₂_pos.ne']
    rw [hinner_eq, ENNReal.ofReal_mul (mul_nonneg hr₁_pos.le hr₂_pos.le)]
    exact mul_le_mul_right
      (ennreal_ofReal_inner_le_add_extLegendre L (r₁⁻¹ • u ω) (r₂⁻¹ • v ω)) _
  have hae_meas : AEMeasurable (fun ω ↦ L (r₁⁻¹ • u ω)) μ :=
    (hL.1.measurable.comp (measurable_const.smul hu)).aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (r₁ * r₂) *
          (L (r₁⁻¹ • u ω) + extLegendre L (r₂⁻¹ • v ω)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (r₁ * r₂) *
          (∫⁻ ω, L (r₁⁻¹ • u ω) ∂μ + ∫⁻ ω, extLegendre L (r₂⁻¹ • v ω) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' (f := fun ω ↦ L (r₁⁻¹ • u ω))
            (g := fun ω ↦ extLegendre L (r₂⁻¹ • v ω)) hae_meas]
    _ ≤ ENNReal.ofReal (r₁ * r₂) * (1 + 1) :=
        mul_le_mul_right (add_le_add hint₁ hint₂) _
    _ = 2 * R₁ * R₂ := by
        rw [ENNReal.ofReal_mul hr₁_pos.le, hr₁_coe, hr₂_coe, one_add_one_eq_two]
        ring

/-- **Proposition 9.2 (upper bound)** (`Orlicz-norms6-Revision2.tex`, lines 1276–1281, eq. (9.3)):
$|u|_L \le 2 \|u\|_L$. -/
theorem orliczPseudoNorm_le_two_mul_luxemburgPseudoNorm {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    (μ : Measure Ω) {u : Ω → E} (hu : @Measurable Ω E _ (borel E) u) :
    orliczPseudoNorm L μ u ≤ 2 * luxemburgPseudoNorm L μ u := by
  rw [orliczPseudoNorm_def]
  refine iSup₂_le fun v hv ↦ iSup_le fun hv_norm ↦ ?_
  calc ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ
      ≤ 2 * luxemburgPseudoNorm L μ u * luxemburgPseudoNorm (extLegendre L) μ v :=
        lintegral_inner_pos_le_two_mul hL μ hu hv
    _ ≤ 2 * luxemburgPseudoNorm L μ u * 1 := mul_le_mul_right hv_norm _
    _ = 2 * luxemburgPseudoNorm L μ u := mul_one _

private lemma step2_bounded_unit_orlicz_bound {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (hL_fin : ∀ x : E, L x < ∞)
    {μ : Measure Ω} [IsFiniteMeasure μ] {u : Ω → E} (hu : Measurable u)
    {M : ℝ} (hM : ∀ ω : Ω, ‖u ω‖ ≤ M) (horl : orliczPseudoNorm L μ u ≤ 1) :
    ∫⁻ ω, L (u ω) ∂μ ≤ 1 := by
  let L_real : E → ℝ := fun x ↦ (L x).toReal
  have hL_coe : ∀ x : E, ENNReal.ofReal (L_real x) = L x :=
    fun x ↦ ENNReal.ofReal_toReal (hL_fin x).ne
  have hL_nonneg : ∀ x : E, 0 ≤ L_real x := fun _ ↦ ENNReal.toReal_nonneg
  have hL_real0 : L_real 0 = 0 := by simp [L_real, hL.2.2.1]
  have hL_real_conv : ConvexOn ℝ univ L_real :=
    convexOn_toReal hL.2.1 convex_univ (fun x _ ↦ hL_fin x)
  obtain ⟨y, hy_meas, hy_sub⟩ := exists_measurable_subdiff hL_real_conv
  let v : Ω → E := fun ω ↦ y (u ω)
  have hv_meas : Measurable v := hy_meas.comp hu
  have hsub_zero : ∀ ω : Ω, 0 ≤ ⟪u ω, v ω⟫ - L_real (u ω) := by
    intro ω
    have h0 := (mem_subdiff_iff.1 (hy_sub (u ω))) 0
    rw [zero_sub, inner_neg_left, hL_real0] at h0
    linarith
  have hleg_v : ∀ ω : Ω, extLegendre L (v ω) = ENNReal.ofReal (⟪u ω, v ω⟫ - L_real (u ω)) := by
    intro ω
    refine le_antisymm ?_ ?_
    · rw [extLegendre_def]
      refine iSup_le fun w ↦ ?_
      rw [← hL_coe w, ← ENNReal.ofReal_sub _ (hL_nonneg w)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw := (mem_subdiff_iff.1 (hy_sub (u ω))) w
      rw [inner_sub_left, real_inner_comm] at hw
      linarith
    · rw [extLegendre_def]
      refine le_iSup_of_le (u ω) ?_
      rw [← hL_coe (u ω), ← ENNReal.ofReal_sub _ (hL_nonneg (u ω)), real_inner_comm]
  have hfy_v : ∀ ω : Ω, ENNReal.ofReal ⟪u ω, v ω⟫ = L (u ω) + extLegendre L (v ω) := by
    intro ω
    rw [hleg_v ω, ← hL_coe (u ω), ← ENNReal.ofReal_add (hL_nonneg (u ω)) (hsub_zero ω)]
    congr 1
    ring
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hcont : Continuous L_real := continuous_of_convexOn_univ hL_real_conv
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) (M' + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  set B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right B 0
  have hv_norm : ∀ ω : Ω, ‖v ω‖ ≤ 2 * B₀ := by
    intro ω
    have hnorm := norm_le_of_mem_subdiff hL_real_conv (hy_sub (u ω)) zero_lt_one
    have hbdd : BddAbove ((fun h : E ↦ L_real (u ω + h) - L_real (u ω)) '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : E) 1).image (by fun_prop)).bddAbove
    have hsup_le :
        sSup ((fun h : E ↦ L_real (u ω + h) - L_real (u ω)) '' closedBall 0 1) ≤ 2 * B₀ := by
      refine csSup_le ⟨0, ⟨0, mem_closedBall_self zero_le_one, by simp⟩⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      have huR : u ω ∈ closedBall (0 : E) (M' + 1) := by
        rw [mem_closedBall, dist_zero_right]
        linarith [hM ω, le_max_left M 0]
      have huhR : u ω + h ∈ closedBall (0 : E) (M' + 1) := by
        rw [mem_closedBall, dist_zero_right] at hh ⊢
        calc ‖u ω + h‖ ≤ ‖u ω‖ + ‖h‖ := norm_add_le _ _
          _ ≤ M' + 1 := by linarith [hM ω, le_max_left M 0]
      have h1 : |L_real (u ω + h)| ≤ B₀ := (hB (u ω + h) huhR).trans (le_max_left B 0)
      have h2 : |L_real (u ω)| ≤ B₀ := (hB (u ω) huR).trans (le_max_left B 0)
      linarith [le_abs_self (L_real (u ω + h)), neg_le_abs (L_real (u ω))]
    linarith
  have hleg_bdd : ∀ ω : Ω, extLegendre L (v ω) ≤ ENNReal.ofReal (M' * (2 * B₀) + B₀) := by
    intro ω
    rw [hleg_v ω]
    refine ENNReal.ofReal_le_ofReal ?_
    have huR : u ω ∈ closedBall (0 : E) (M' + 1) := by
      rw [mem_closedBall, dist_zero_right]
      linarith [hM ω, le_max_left M 0]
    have hL_le : L_real (u ω) ≤ B₀ := (le_abs_self _).trans ((hB (u ω) huR).trans (le_max_left B 0))
    have hin : ⟪u ω, v ω⟫ ≤ M' * (2 * B₀) := by
      calc ⟪u ω, v ω⟫ ≤ ‖u ω‖ * ‖v ω‖ := real_inner_le_norm _ _
        _ ≤ M' * (2 * B₀) :=
            mul_le_mul ((hM ω).trans (le_max_left M 0)) (hv_norm ω) (norm_nonneg _) hM'_nonneg
    linarith [hL_nonneg (u ω)]
  set C : ℝ≥0∞ := ∫⁻ ω, extLegendre L (v ω) ∂μ
  have hC_top : C < ∞ := by
    calc C ≤ ∫⁻ _, ENNReal.ofReal (M' * (2 * B₀) + B₀) ∂μ := lintegral_mono hleg_bdd
      _ = ENNReal.ofReal (M' * (2 * B₀) + B₀) * μ univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
  have hint_sum : ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ = ∫⁻ ω, L (u ω) ∂μ + C := by
    simp_rw [hfy_v]
    exact lintegral_add_left' (f := fun ω ↦ L (u ω)) (g := fun ω ↦ extLegendre L (v ω))
      ((hL.1.measurable.comp hu).aemeasurable)
  by_cases hC1 : C ≤ 1
  · have hv_norm_leg : luxemburgPseudoNorm (extLegendre L) μ v ≤ 1 := by
      rw [luxemburgPseudoNorm_def]
      refine iInf₂_le_of_le 1 zero_lt_one (iInf_le_of_le ?_ (by simp))
      simpa using hC1
    have hv_borel : @Measurable Ω E _ (borel E) v := by
      rwa [← BorelSpace.measurable_eq (α := E)]
    have hint_le : ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ ≤ 1 := by
      calc ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ
          ≤ orliczPseudoNorm L μ u := by
            rw [orliczPseudoNorm_def]
            exact le_iSup₂_of_le v hv_borel (le_iSup_of_le hv_norm_leg le_rfl)
        _ ≤ 1 := horl
    calc ∫⁻ ω, L (u ω) ∂μ ≤ ∫⁻ ω, L (u ω) ∂μ + C := le_self_add
      _ = ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ := hint_sum.symm
      _ ≤ 1 := hint_le
  · push Not at hC1
    set c : ℝ := C.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos (zero_lt_one.trans hC1).ne' hC_top.ne
    have hc_coe : ENNReal.ofReal c = C := ENNReal.ofReal_toReal hC_top.ne
    have hc_gt1 : 1 < c := by
      have h1 : ENNReal.ofReal 1 < ENNReal.ofReal c := by simpa [hc_coe] using hC1
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp h1
    let v' : Ω → E := fun ω ↦ c⁻¹ • v ω
    have hv'_meas : Measurable v' := measurable_const.smul hv_meas
    have hv'_borel : @Measurable Ω E _ (borel E) v' := by
      rwa [← BorelSpace.measurable_eq (α := E)]
    have hv'_norm_leg : luxemburgPseudoNorm (extLegendre L) μ v' ≤ 1 := by
      rw [luxemburgPseudoNorm_def]
      refine iInf₂_le_of_le 1 zero_lt_one (iInf_le_of_le ?_ (by simp))
      have hpt : ∀ ω : Ω, extLegendre L ((1 : ℝ)⁻¹ • v' ω) ≤
          ENNReal.ofReal c⁻¹ * extLegendre L (v ω) := by
        intro ω
        rw [inv_one, one_smul]
        set a : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc_pos.le⟩
        set b : ℝ≥0 := ⟨1 - c⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hc_gt1.le)⟩
        have hab : a + b = 1 :=
          NNReal.eq (by change c⁻¹ + (1 - c⁻¹) = 1; ring)
        have hconv := extLegendre_convex L (v ω) 0 a b hab
        rw [smul_zero, add_zero, extLegendre_zero hL.2.2.1, mul_zero, add_zero] at hconv
        have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal c⁻¹ :=
          (ENNReal.ofReal_eq_coe_nnreal a.2).symm
        rwa [ha_coe] at hconv
      calc ∫⁻ ω, extLegendre L ((1 : ℝ)⁻¹ • v' ω) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal c⁻¹ * extLegendre L (v ω) ∂μ := lintegral_mono hpt
        _ = ENNReal.ofReal c⁻¹ * C := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = C⁻¹ * C := by rw [ENNReal.ofReal_inv_of_pos hc_pos, hc_coe]
        _ = 1 := ENNReal.inv_mul_cancel (zero_lt_one.trans hC1).ne' hC_top.ne
    have hint'_le : ∫⁻ ω, ENNReal.ofReal ⟪u ω, v' ω⟫ ∂μ ≤ 1 := by
      calc ∫⁻ ω, ENNReal.ofReal ⟪u ω, v' ω⟫ ∂μ
          ≤ orliczPseudoNorm L μ u := by
            rw [orliczPseudoNorm_def]
            exact le_iSup₂_of_le v' hv'_borel (le_iSup_of_le hv'_norm_leg le_rfl)
        _ ≤ 1 := horl
    have hint_le_C : ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ ≤ C := by
      have hscale : ∀ ω : Ω, ENNReal.ofReal ⟪u ω, v ω⟫ =
          ENNReal.ofReal c * ENNReal.ofReal ⟪u ω, v' ω⟫ := by
        intro ω
        have heq : ⟪u ω, v ω⟫ = c * ⟪u ω, v' ω⟫ := by
          simp only [v', real_inner_smul_right]
          field_simp [hc_pos.ne']
        rw [heq, ENNReal.ofReal_mul hc_pos.le]
      simp_rw [hscale]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hc_coe]
      calc C * ∫⁻ ω, ENNReal.ofReal ⟪u ω, v' ω⟫ ∂μ
          ≤ C * 1 := mul_le_mul_right hint'_le _
        _ = C := mul_one _
    rw [hint_sum] at hint_le_C
    have hzero : ∫⁻ ω, L (u ω) ∂μ ≤ 0 :=
      (ENNReal.add_le_add_iff_right hC_top.ne).mp (by simpa using hint_le_C)
    exact hzero.trans zero_le_one

/-- **Proposition 9.2 (lower bound)** (`Orlicz-norms6-Revision2.tex`, lines 1276–1281, eq. (9.3)):
for an everywhere finite extended convex cost function $L$ on a finite-dimensional real inner
product space and a $\sigma$-finite measure $\mu$, $\|u\|_L \le |u|_L$. -/
theorem luxemburgPseudoNorm_le_orliczPseudoNorm {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (hL_fin : ∀ x : E, L x < ∞)
    (μ : Measure Ω) [SigmaFinite μ] {u : Ω → E} (hu : @Measurable Ω E _ (borel E) u) :
    luxemburgPseudoNorm L μ u ≤ orliczPseudoNorm L μ u := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hnot
  have hr_pos : 0 < r := ENNReal.coe_pos.mp ((zero_le).trans_lt hr_gt)
  let A : ℕ → Set Ω := fun k ↦ spanningSets μ k ∩ {ω : Ω | ‖u ω‖ ≤ (k : ℝ)}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (measurableSet_spanningSets μ k).inter (measurableSet_le hu.norm measurable_const)
  have hA_mono : Monotone A := by
    intro j k hjk
    refine inter_subset_inter (monotone_spanningSets μ hjk) fun ω (hω : ‖u ω‖ ≤ (j : ℝ)) ↦ ?_
    exact hω.trans (Nat.cast_le.mpr hjk)
  have hA_union : (⋃ k : ℕ, A k) = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true, A, mem_inter_iff, mem_ofPred_eq]
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.1
      (by rw [iUnion_spanningSets μ]; trivial : ω ∈ ⋃ k, spanningSets μ k)
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖u ω‖
    refine ⟨max k₁ k₂, monotone_spanningSets μ (le_max_left k₁ k₂) hk₁, ?_⟩
    exact hk₂.trans (Nat.cast_le.mpr (le_max_right k₁ k₂))
  let uk : ℕ → Ω → E := fun k ω ↦ if ω ∈ A k then u ω else 0
  have huk_meas : ∀ k : ℕ, Measurable (uk k) := fun k ↦
    Measurable.ite (hA_meas k) hu measurable_const
  have huk_bdd : ∀ k : ℕ, ∀ ω : Ω, ‖uk k ω‖ ≤ (k : ℝ) := by
    intro k ω
    dsimp only [uk]
    split_ifs with h
    · exact h.2
    · simp
  let μk : ℕ → Measure Ω := fun k ↦ μ.restrict (A k)
  have hμk_fin : ∀ k : ℕ, IsFiniteMeasure (μk k) := fun k ↦
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ k)⟩
  have huk_orl : ∀ k : ℕ, orliczPseudoNorm L (μk k) ((r : ℝ)⁻¹ • uk k) ≤ 1 := by
    intro k
    have horl_uk : orliczPseudoNorm L (μk k) (uk k) ≤ orliczPseudoNorm L μ u := by
      rw [orliczPseudoNorm_def, orliczPseudoNorm_def]
      refine iSup₂_le fun v hv ↦ iSup_le fun hv_norm ↦ ?_
      have hv_meas : Measurable v := by rwa [← BorelSpace.measurable_eq (α := E)] at hv
      let vk : Ω → E := fun ω ↦ if ω ∈ A k then v ω else 0
      have hvk_meas : Measurable vk := Measurable.ite (hA_meas k) hv_meas measurable_const
      have hvk_norm : luxemburgPseudoNorm (extLegendre L) μ vk ≤ 1 := by
        refine le_trans ?_ hv_norm
        rw [luxemburgPseudoNorm_def, luxemburgPseudoNorm_def]
        refine iInf_mono fun c ↦ iInf_mono fun _ ↦ le_iInf fun hint ↦ ?_
        refine iInf_le_of_le ?_ le_rfl
        have hint_eq : ∫⁻ ω, extLegendre L ((c : ℝ)⁻¹ • vk ω) ∂μ =
            ∫⁻ ω, extLegendre L ((c : ℝ)⁻¹ • v ω) ∂(μk k) := by
          have hpt : (fun ω ↦ extLegendre L ((c : ℝ)⁻¹ • vk ω)) =
              (A k).indicator (fun ω ↦ extLegendre L ((c : ℝ)⁻¹ • v ω)) := by
            ext ω
            dsimp only [vk, indicator]
            split_ifs with h
            · rfl
            · simp [extLegendre_zero hL.2.2.1]
          rw [hpt, lintegral_indicator (hA_meas k)]
        rw [hint_eq]
        exact hint
      have hint_eq : ∫⁻ ω, ENNReal.ofReal ⟪uk k ω, v ω⟫ ∂(μk k) =
          ∫⁻ ω, ENNReal.ofReal ⟪u ω, vk ω⟫ ∂μ := by
        have hpt : (fun ω ↦ ENNReal.ofReal ⟪u ω, vk ω⟫) =
            (A k).indicator (fun ω ↦ ENNReal.ofReal ⟪uk k ω, v ω⟫) := by
          ext ω
          dsimp only [uk, vk, indicator]
          split_ifs <;> simp
        rw [hpt, lintegral_indicator (hA_meas k)]
      rw [hint_eq]
      exact le_iSup₂_of_le vk hvk_meas (le_iSup_of_le hvk_norm le_rfl)
    have hsmul := orliczPseudoNorm_smul_of_nonneg hL.2.2.1 (μk k) (uk k) (inv_nonneg.mpr r.2)
    refine hsmul.trans_le ?_
    calc ENNReal.ofReal (r : ℝ)⁻¹ * orliczPseudoNorm L (μk k) (uk k)
        ≤ ENNReal.ofReal (r : ℝ)⁻¹ * (r : ℝ≥0∞) :=
          mul_le_mul_right (horl_uk.trans hr_gt.le) _
      _ = (r : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) := by
          rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hr_pos), ENNReal.ofReal_coe_nnreal]
      _ = 1 := ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hr_pos.ne') ENNReal.coe_ne_top
  have hint_k : ∀ k : ℕ, ∫⁻ ω, (A k).indicator (fun ω ↦ L ((r : ℝ)⁻¹ • u ω)) ω ∂μ ≤ 1 := by
    intro k
    have _ : IsFiniteMeasure (μk k) := hμk_fin k
    have hstep2 := step2_bounded_unit_orlicz_bound hL hL_fin
      (measurable_const.smul (huk_meas k))
      (fun ω ↦ by
        change ‖(r : ℝ)⁻¹ • uk k ω‖ ≤ (r : ℝ)⁻¹ * (k : ℝ)
        simp only [norm_smul, Real.norm_eq_abs, abs_inv, NNReal.abs_eq]
        exact mul_le_mul_of_nonneg_left (huk_bdd k ω) (inv_nonneg.mpr r.2))
      (huk_orl k)
    have h_ind_eq : (fun ω ↦ (A k).indicator (fun ω ↦ L ((r : ℝ)⁻¹ • u ω)) ω) =
        (A k).indicator (fun ω ↦ L ((r : ℝ)⁻¹ • uk k ω)) := by
      ext ω
      dsimp only [uk, indicator]
      split_ifs with h <;> rfl
    rw [h_ind_eq, lintegral_indicator (hA_meas k)]
    exact hstep2
  have hint_full : ∫⁻ ω, L ((r : ℝ)⁻¹ • u ω) ∂μ ≤ 1 := by
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (fun k ↦ ((hL.1.measurable.comp (hu.const_smul (r : ℝ)⁻¹)).indicator
        (hA_meas k)).aemeasurable)
      (Eventually.of_forall fun ω j k hjk ↦
        indicator_le_indicator_of_subset (hA_mono hjk) (fun _ ↦ zero_le) ω)
      (Eventually.of_forall fun ω ↦ by
        have hmem : ω ∈ ⋃ k : ℕ, A k := by rw [hA_union]; trivial
        obtain ⟨N, hN⟩ := mem_iUnion.1 hmem
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        exact indicator_of_mem (hA_mono hk hN) _)
    exact le_of_tendsto' hlim hint_k
  have hle_r : luxemburgPseudoNorm L μ u ≤ (r : ℝ≥0∞) := by
    rw [luxemburgPseudoNorm_def]
    exact iInf₂_le_of_le r hr_pos (iInf_le_of_le hint_full le_rfl)
  exact not_lt_of_ge hle_r hr_lt

/-- **Remark 9.3** (`Orlicz-norms6-Revision2.tex`, lines 1369–1371): sharpness of the factor $2$ in
eq. (9.3), realized in dimension $1$ for $L(x) = |x|^2$ ($p = q = 2$) on a Dirac measure. -/
theorem sharp_constant_two_remark :
    let L : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|x| ^ (2 : ℝ))
    let μ : Measure Unit := Measure.dirac ()
    let u : Unit → ℝ := fun _ ↦ 1
    0 < luxemburgPseudoNorm L μ u ∧
      luxemburgPseudoNorm L μ u < ∞ ∧
      orliczPseudoNorm L μ u = 2 * luxemburgPseudoNorm L μ u := by
  intro L μ u
  have hp : (1 : ℝ) < 2 := by norm_num
  have hu : Measurable u := measurable_const
  have hlux : luxemburgPseudoNorm L μ u = 1 := by
    rw [example_8_3_luxemburg hp μ hu,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hu.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, lintegral_dirac]
    simp [u]
  refine ⟨by rw [hlux]; exact zero_lt_one, by rw [hlux]; exact ENNReal.one_lt_top, ?_⟩
  rw [example_8_3_orlicz hp μ hu]
  have hconst : ENNReal.ofReal ((2 : ℝ) ^ (1 / (2 : ℝ)) *
      ((2 : ℝ) / ((2 : ℝ) - 1)) ^ (1 / ((2 : ℝ) / ((2 : ℝ) - 1)))) = 2 := by
    have hq : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num
    rw [hq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hconst]

/-- **Remark 9.3** (`Orlicz-norms6-Revision2.tex`, lines 1369–1371): for $1 < p < \infty$ and
$q = p / (p - 1)$, the constant $p^{1/p} q^{1/q}$ in eq. (8.4) satisfies
$1 < p^{1/p} q^{1/q} \le 2$ with equality $p^{1/p} q^{1/q} = 2 \iff p = 2$ ($p = q = 2$). -/
theorem power_orlicz_constant_bounds {p : ℝ} (hp : 1 < p) :
    let q := p / (p - 1)
    1 < p ^ (1 / p) * q ^ (1 / q) ∧
      p ^ (1 / p) * q ^ (1 / q) ≤ 2 ∧
      (p ^ (1 / p) * q ^ (1 / q) = 2 ↔ p = 2) := by
  intro q
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < q := (one_lt_div hp1_pos).mpr (by linarith)
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hw₁ : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have hw₂ : 0 < 1 / q := div_pos zero_lt_one hq_pos
  have hw : 1 / p + 1 / q = 1 := by
    dsimp only [q]
    field_simp [hp1_pos.ne']
    ring
  have hp_rpow : 1 < p ^ (1 / p) := Real.one_lt_rpow hp hw₁
  have hq_rpow : 1 < q ^ (1 / q) := Real.one_lt_rpow hq hw₂
  have harith : (1 / p) * p + (1 / q) * q = 2 := by
    rw [one_div_mul_cancel hp_pos.ne', one_div_mul_cancel hq_pos.ne']
    norm_num
  have hle : p ^ (1 / p) * q ^ (1 / q) ≤ 2 := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp_pos.le hq_pos.le hw
    linarith
  refine ⟨by nlinarith, hle, ?_⟩
  have heq : p ^ (1 / p) * q ^ (1 / q) = 2 ↔ p = q := by
    rw [← harith]
    exact Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂ hp_pos.le hq_pos.le hw
  rw [heq]
  constructor
  · intro hpq
    have hmul : p * (p - 1) = p := by
      calc p * (p - 1) = q * (p - 1) := by rw [hpq]
        _ = p := div_mul_cancel₀ p hp1_pos.ne'
    have hsub : p * (p - 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hp_pos.ne')
  · rintro rfl
    dsimp only [q]
    norm_num

end Section9

/-! ### 2. Superlinear Growth and Perturbations of the Luxemburg Pseudo-Norm (Section 10) -/

section Section10

/-- Super-linear growth condition at infinity (`Orlicz-norms6-Revision2.tex`, Section 2,
lines 218–220, and Section 10, lines 1388–1391): $L_0(x) / \|x\| \to \infty$ as
$\|x\| \to \infty$. -/
@[expose] def HasSuperlinearGrowth {E : Type*} [NormedAddCommGroup E]
    (L₀ : E → ℝ≥0∞) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ R : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → ENNReal.ofReal (M * ‖x‖) ≤ L₀ x

/-- Definitional unfolding of `HasSuperlinearGrowth`. -/
lemma hasSuperlinearGrowth_def {E : Type*} [NormedAddCommGroup E] (L₀ : E → ℝ≥0∞) :
    HasSuperlinearGrowth L₀ ↔
      ∀ M : ℝ, 0 < M → ∃ R : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → ENNReal.ofReal (M * ‖x‖) ≤ L₀ x :=
  Iff.rfl

/-- **Conjugate finiteness under super-linear growth** (`Orlicz-norms6-Revision2.tex`, Section 2,
line 222, and Section 10, line 1452): if $L : E \to [0, \infty]$ satisfies `HasSuperlinearGrowth`,
then $L^*(x) < \infty$ for every $x \in E$. -/
theorem extLegendre_lt_top_of_hasSuperlinearGrowth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : E → ℝ≥0∞} (hsup : HasSuperlinearGrowth L) (x : E) :
    extLegendre L x < ∞ := by
  obtain ⟨R, _, hR_bound⟩ := hsup (‖x‖ + 1) (by positivity)
  rw [extLegendre_def]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (‖x‖ * R)) (iSup_le fun y ↦ ?_)
    ENNReal.ofReal_lt_top
  rcases le_or_gt R ‖y‖ with hy | hy
  · have hle : ENNReal.ofReal ⟪x, y⟫ ≤ L y := by
      calc ENNReal.ofReal ⟪x, y⟫
          ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := ENNReal.ofReal_le_ofReal (real_inner_le_norm x y)
        _ ≤ ENNReal.ofReal ((‖x‖ + 1) * ‖y‖) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))
        _ ≤ L y := hR_bound y hy
    rw [tsub_eq_zero_of_le hle]
    exact zero_le
  · calc ENNReal.ofReal ⟪x, y⟫ - L y
        ≤ ENNReal.ofReal ⟪x, y⟫ := tsub_le_self
      _ ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := ENNReal.ofReal_le_ofReal (real_inner_le_norm x y)
      _ ≤ ENNReal.ofReal (‖x‖ * R) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hy.le (norm_nonneg x))

/-- Perturbed cost function $L_\varepsilon(x) = L(x) + \varepsilon L_0(x)$
(`Orlicz-norms6-Revision2.tex`, line 1396). -/
@[expose] noncomputable def costPerturb {E : Type*} (L L₀ : E → ℝ≥0∞) (ε : ℝ) (x : E) : ℝ≥0∞ :=
  L x + ENNReal.ofReal ε * L₀ x

/-- Definitional unfolding of `costPerturb`. -/
lemma costPerturb_def {E : Type*} (L L₀ : E → ℝ≥0∞) (ε : ℝ) (x : E) :
    costPerturb L L₀ ε x = L x + ENNReal.ofReal ε * L₀ x :=
  rfl

/-- If $L_0$ has super-linear growth, then $L_\varepsilon = L + \varepsilon L_0$ inherits
super-linear growth for every $\varepsilon > 0$ (`Orlicz-norms6-Revision2.tex`,
lines 1392–1406). -/
theorem hasSuperlinearGrowth_costPerturb {E : Type*} [NormedAddCommGroup E]
    (L : E → ℝ≥0∞) {L₀ : E → ℝ≥0∞} (hsup : HasSuperlinearGrowth L₀) {ε : ℝ} (hε : 0 < ε) :
    HasSuperlinearGrowth (costPerturb L L₀ ε) := by
  intro M hM
  obtain ⟨R, hR, hR_bound⟩ := hsup (M / ε) (div_pos hM hε)
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have hmul : ENNReal.ofReal (M * ‖x‖) ≤ ENNReal.ofReal ε * L₀ x := by
    have heq : M * ‖x‖ = ε * ((M / ε) * ‖x‖) := by field_simp [hε.ne']
    rw [heq, ENNReal.ofReal_mul hε.le]
    exact mul_le_mul_right (hR_bound x hx) _
  exact hmul.trans le_add_self

private lemma isExtConvexCost_costPerturb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L L₀ : E → ℝ≥0∞} (hL : IsExtConvexCost L) (hL₀ : IsExtConvexCost L₀)
    {ε : ℝ} (_hε : 0 < ε) :
    IsExtConvexCost (costPerturb L L₀ ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hmul : LowerSemicontinuous (fun x : E ↦ ENNReal.ofReal ε * L₀ x) :=
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous hL₀.1
        (fun _ _ h ↦ mul_le_mul_right h _)
    exact hL.1.add hmul
  · intro x y a b hab
    simp only [costPerturb_def]
    calc L (a • x + b • y) + ENNReal.ofReal ε * L₀ (a • x + b • y)
        ≤ ((a : ℝ≥0∞) * L x + (b : ℝ≥0∞) * L y) +
            ENNReal.ofReal ε * ((a : ℝ≥0∞) * L₀ x + (b : ℝ≥0∞) * L₀ y) :=
          add_le_add (hL.2.1 x y a b hab) (mul_le_mul_right (hL₀.2.1 x y a b hab) _)
      _ = (a : ℝ≥0∞) * (L x + ENNReal.ofReal ε * L₀ x) +
            (b : ℝ≥0∞) * (L y + ENNReal.ofReal ε * L₀ y) := by ring
  · simp [costPerturb_def, hL.2.2.1, hL₀.2.2.1]
  · intro x hx
    exact (hL.2.2.2.1 x hx).trans_le le_self_add
  · obtain ⟨δ, hδ, hδ_ball⟩ := hL.2.2.2.2
    obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := hL₀.2.2.2.2
    refine ⟨min δ δ₀, lt_min hδ hδ₀, fun x hx ↦ ?_⟩
    rw [mem_ball] at hx
    have hx₁ : x ∈ ball (0 : E) δ := by
      rw [mem_ball]; exact hx.trans_le (min_le_left δ δ₀)
    have hx₂ : x ∈ ball (0 : E) δ₀ := by
      rw [mem_ball]; exact hx.trans_le (min_le_right δ δ₀)
    exact ENNReal.add_lt_top.mpr
      ⟨hδ_ball x hx₁, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hδ₀_ball x hx₂)⟩

/-- **Proposition 10.1 (a), lower bound** (`Orlicz-norms6-Revision2.tex`, line 1410):
$L(x) \le L_\varepsilon(x)$ for $\varepsilon > 0$. -/
theorem costPerturb_ge {E : Type*} (L L₀ : E → ℝ≥0∞) {ε : ℝ} (_hε : 0 < ε) (x : E) :
    L x ≤ costPerturb L L₀ ε x :=
  le_self_add

/-- **Proposition 10.1 (a), monotonicity** (`Orlicz-norms6-Revision2.tex`, lines 1410 and 1429):
$L_{\varepsilon_1}(x) \le L_{\varepsilon_2}(x)$ for $0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem costPerturb_antitone {E : Type*} (L L₀ : E → ℝ≥0∞) {ε₁ ε₂ : ℝ} (_hε₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₂) (x : E) :
    costPerturb L L₀ ε₁ x ≤ costPerturb L L₀ ε₂ x :=
  add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hε) _) _

/-- **Proposition 10.1 (a), convergence** (`Orlicz-norms6-Revision2.tex`, line 1410):
$L_\varepsilon(x) \downarrow L(x)$ as $\varepsilon \downarrow 0$ whenever
$L_0(x) < \infty$. -/
theorem tendsto_costPerturb {E : Type*} (L : E → ℝ≥0∞) {L₀ : E → ℝ≥0∞}
    (hL₀_fin : ∀ x : E, L₀ x < ∞) (x : E) :
    Tendsto (fun ε : ℝ ↦ costPerturb L L₀ ε x) (𝓝[>] 0) (𝓝 (L x)) := by
  have hofReal : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))
    rw [ENNReal.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε * L₀ x) (𝓝[>] 0) (𝓝 (0 * L₀ x)) :=
    ENNReal.Tendsto.mul_const hofReal (Or.inr (hL₀_fin x).ne)
  rw [zero_mul] at hmul
  simpa [costPerturb_def] using tendsto_const_nhds.add hmul

/-- **Proposition 10.1 (b), upper bound** (`Orlicz-norms6-Revision2.tex`, line 1413):
$L_\varepsilon^*(x) \le L^*(x)$ for $\varepsilon > 0$. -/
theorem extLegendre_costPerturb_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L L₀ : E → ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (x : E) :
    extLegendre (costPerturb L L₀ ε) x ≤ extLegendre L x := by
  rw [extLegendre_def, extLegendre_def]
  exact iSup_mono fun y ↦ tsub_le_tsub_left (costPerturb_ge L L₀ hε y) _

/-- **Proposition 10.1 (b), monotonicity** (`Orlicz-norms6-Revision2.tex`, lines 1413 and 1429):
$L_{\varepsilon_2}^*(x) \le L_{\varepsilon_1}^*(x)$ for
$0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem extLegendre_costPerturb_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L L₀ : E → ℝ≥0∞) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (x : E) :
    extLegendre (costPerturb L L₀ ε₂) x ≤ extLegendre (costPerturb L L₀ ε₁) x := by
  rw [extLegendre_def, extLegendre_def]
  exact iSup_mono fun y ↦ tsub_le_tsub_left (costPerturb_antitone L L₀ hε₁ hε y) _

/-- **Proposition 10.1 (b), convergence** (`Orlicz-norms6-Revision2.tex`, lines 1413 and
1429–1453): $L_\varepsilon^*(x) \uparrow L^*(x)$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_extLegendre_costPerturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E → ℝ≥0∞) {L₀ : E → ℝ≥0∞} (hL₀_fin : ∀ x : E, L₀ x < ∞) (x : E) :
    Tendsto (fun ε : ℝ ↦ extLegendre (costPerturb L L₀ ε) x) (𝓝[>] 0) (𝓝 (extLegendre L x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [extLegendre_def, lt_iSup_iff] at ha
    obtain ⟨y₀, hy₀⟩ := ha
    have hpt_lim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ⟪x, y₀⟫ - costPerturb L L₀ ε y₀)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ⟪x, y₀⟫ - L y₀)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_costPerturb L hL₀_fin y₀)
        (Or.inl ENNReal.ofReal_ne_top)
    filter_upwards [hpt_lim.eventually (lt_mem_nhds hy₀)] with ε hε
    rw [extLegendre_def]
    exact hε.trans_le (le_iSup (fun y : E ↦ ENNReal.ofReal ⟪x, y⟫ - costPerturb L L₀ ε y) y₀)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (extLegendre_costPerturb_le L L₀ hε x).trans_lt hb

/-- **Proposition 10.1 (c), lower bound** (`Orlicz-norms6-Revision2.tex`, lines 1416–1418):
$\|u\|_L \le \|u\|_{L_\varepsilon}$ for $\varepsilon > 0$. -/
theorem luxemburgPseudoNorm_le_costPerturb {E Ω : Type*} [SMul ℝ E] [MeasurableSpace Ω]
    (L L₀ : E → ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (μ : Measure Ω) (u : Ω → E) :
    luxemburgPseudoNorm L μ u ≤ luxemburgPseudoNorm (costPerturb L L₀ ε) μ u := by
  rw [luxemburgPseudoNorm_def, luxemburgPseudoNorm_def]
  refine iInf_mono fun c ↦ iInf_mono fun _ ↦ le_iInf fun hint ↦ ?_
  refine iInf_le_of_le ?_ le_rfl
  exact (lintegral_mono fun ω ↦ costPerturb_ge L L₀ hε ((c : ℝ)⁻¹ • u ω)).trans hint

/-- **Proposition 10.1 (c), monotonicity** (`Orlicz-norms6-Revision2.tex`, lines 1455–1459):
$\|u\|_{L_{\varepsilon_1}} \le \|u\|_{L_{\varepsilon_2}}$ for
$0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem luxemburgPseudoNorm_costPerturb_antitone {E Ω : Type*} [SMul ℝ E] [MeasurableSpace Ω]
    (L L₀ : E → ℝ≥0∞) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (μ : Measure Ω) (u : Ω → E) :
    luxemburgPseudoNorm (costPerturb L L₀ ε₁) μ u ≤
      luxemburgPseudoNorm (costPerturb L L₀ ε₂) μ u := by
  rw [luxemburgPseudoNorm_def, luxemburgPseudoNorm_def]
  refine iInf_mono fun c ↦ iInf_mono fun _ ↦ le_iInf fun hint ↦ ?_
  refine iInf_le_of_le ?_ le_rfl
  exact (lintegral_mono fun ω ↦ costPerturb_antitone L L₀ hε₁ hε ((c : ℝ)⁻¹ • u ω)).trans hint

/-- **Proposition 10.1 (c), convergence** (`Orlicz-norms6-Revision2.tex`, lines 1416–1418 and
1461–1468): for a bounded measurable function $u$ on a finite measure space,
$\|u\|_{L_\varepsilon} \downarrow \|u\|_L$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_luxemburgPseudoNorm_costPerturb {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω]
    {L L₀ : E → ℝ≥0∞} (hL : IsExtConvexCost L) (hL₀ : IsExtConvexCost L₀)
    (hL₀_fin : ∀ x : E, L₀ x < ∞) (μ : Measure Ω) [IsFiniteMeasure μ]
    {u : Ω → E} (hu : @Measurable Ω E _ (borel E) u) (hbdd : ∃ M : ℝ, ∀ ω : Ω, ‖u ω‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ luxemburgPseudoNorm (costPerturb L L₀ ε) μ u) (𝓝[>] 0)
      (𝓝 (luxemburgPseudoNorm L μ u)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨M, hM⟩ := hbdd
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  set R : ℝ≥0∞ := luxemburgPseudoNorm L μ u
  have hR_top : R < ∞ := by
    obtain ⟨δ, hδ, hδ_ball⟩ := hL.2.2.2.2
    let L_ball : E → ℝ := fun x ↦ (L x).toReal
    have hL_ball_conv : ConvexOn ℝ (ball (0 : E) δ) L_ball :=
      convexOn_toReal hL.2.1 (convex_ball (0 : E) δ) hδ_ball
    have hcont_ball : ContinuousOn L_ball (ball (0 : E) δ) := by
      simpa [isOpen_ball.interior_eq] using hL_ball_conv.continuousOn_interior
    have hsub_ball : closedBall (0 : E) (δ / 2) ⊆ ball (0 : E) δ :=
      closedBall_subset_ball (half_lt_self hδ)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) (δ / 2)).exists_bound_of_continuousOn
      (hcont_ball.mono hsub_ball)
    set B₀ : ℝ := max B 0
    have hB₀_nonneg : 0 ≤ B₀ := le_max_right B 0
    set μ₀ : ℝ := (μ univ).toReal
    have hμ₀_nonneg : 0 ≤ μ₀ := ENNReal.toReal_nonneg
    set c_real : ℝ := (2 * M' / δ + 1) * (B₀ * μ₀ + 1)
    have hc_pos_real : 0 < c_real := by positivity
    set c : ℝ≥0 := ⟨c_real, hc_pos_real.le⟩
    have hc_pos : 0 < c := hc_pos_real
    have hR_le : R ≤ (c : ℝ≥0∞) := by
      dsimp only [R]
      rw [luxemburgPseudoNorm_def]
      refine iInf₂_le_of_le c hc_pos (iInf_le_of_le ?_ le_rfl)
      have hpt : ∀ ω : Ω, L ((c : ℝ)⁻¹ • u ω) ≤ ENNReal.ofReal ((B₀ * μ₀ + 1)⁻¹ * B₀) := by
        intro ω
        set k : ℝ := B₀ * μ₀ + 1
        have hk_gt1 : 1 ≤ k := by linarith [mul_nonneg hB₀_nonneg hμ₀_nonneg]
        have hk_pos : 0 < k := zero_lt_one.trans_le hk_gt1
        set d : ℝ := 2 * M' / δ + 1
        have hd_pos : 0 < d := by positivity
        have hdu_mem : d⁻¹ • u ω ∈ closedBall (0 : E) (δ / 2) := by
          rw [mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
          calc d⁻¹ * ‖u ω‖ ≤ d⁻¹ * M' :=
                mul_le_mul_of_nonneg_left ((hM ω).trans (le_max_left M 0))
                  (inv_nonneg.mpr hd_pos.le)
            _ ≤ δ / 2 := by
                rw [inv_mul_le_iff₀ hd_pos]
                dsimp only [d]
                have h2M : 2 * M' = (2 * M' / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
                nlinarith
        have hL_du : L (d⁻¹ • u ω) ≤ ENNReal.ofReal B₀ := by
          have hfin_du : L (d⁻¹ • u ω) < ∞ := hδ_ball _ (hsub_ball hdu_mem)
          rw [← ENNReal.ofReal_toReal hfin_du.ne]
          exact ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans ((hB _ hdu_mem).trans (le_max_left B 0)))
        set a : ℝ≥0 := ⟨k⁻¹, inv_nonneg.mpr hk_pos.le⟩
        set b : ℝ≥0 := ⟨1 - k⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hk_gt1)⟩
        have hab : a + b = 1 := NNReal.eq (by change k⁻¹ + (1 - k⁻¹) = 1; ring)
        have hdecomp : a • (d⁻¹ • u ω) + b • (0 : E) = (c : ℝ)⁻¹ • u ω := by
          simp only [NNReal.smul_def, smul_zero, add_zero, smul_smul]
          congr 1
          change k⁻¹ * d⁻¹ = (d * k)⁻¹
          rw [mul_inv, mul_comm]
        have hconv := hL.2.1 (d⁻¹ • u ω) 0 a b hab
        rw [hdecomp, hL.2.2.1, mul_zero, add_zero] at hconv
        have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal k⁻¹ := (ENNReal.ofReal_eq_coe_nnreal a.2).symm
        calc L ((c : ℝ)⁻¹ • u ω) ≤ (a : ℝ≥0∞) * L (d⁻¹ • u ω) := hconv
          _ ≤ ENNReal.ofReal k⁻¹ * ENNReal.ofReal B₀ := by
              rw [ha_coe]; exact mul_le_mul_right hL_du _
          _ = ENNReal.ofReal (k⁻¹ * B₀) := (ENNReal.ofReal_mul (inv_nonneg.mpr hk_pos.le)).symm
      calc ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal ((B₀ * μ₀ + 1)⁻¹ * B₀) ∂μ := lintegral_mono hpt
        _ = ENNReal.ofReal ((B₀ * μ₀ + 1)⁻¹ * B₀) * μ univ := lintegral_const _
        _ = ENNReal.ofReal ((B₀ * μ₀ + 1)⁻¹ * B₀ * μ₀) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal 1 := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hk_pos : 0 < B₀ * μ₀ + 1 := by positivity
            calc (B₀ * μ₀ + 1)⁻¹ * B₀ * μ₀ = (B₀ * μ₀) / (B₀ * μ₀ + 1) := by ring
              _ ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
        _ = 1 := ENNReal.ofReal_one
    exact hR_le.trans_lt ENNReal.coe_lt_top
  rcases eq_or_ne R 0 with hR0 | hR_ne0
  · have hae : u =ᵐ[μ] 0 := (luxemburgPseudoNorm_eq_zero_iff_ae_eq_zero hL hu).mp hR0
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, luxemburgPseudoNorm (costPerturb L L₀ ε) μ u = R := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [hR0]
      exact (luxemburgPseudoNorm_eq_zero_iff_ae_eq_zero
        (isExtConvexCost_costPerturb hL hL₀ hε) hu).mpr hae
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · set r : ℝ := R.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hR_ne0 hR_top.ne
    have hr_coe : ENNReal.ofReal r = R := ENNReal.ofReal_toReal hR_top.ne
    have hint_r : ∫⁻ ω, L (r⁻¹ • u ω) ∂μ ≤ 1 :=
      lintegral_div_luxemburgPseudoNorm_le_one hL hu (pos_iff_ne_zero.mpr hR_ne0) hR_top
    let L₀_real : E → ℝ := fun x ↦ (L₀ x).toReal
    have hL₀_conv : ConvexOn ℝ univ L₀_real :=
      convexOn_toReal hL₀.2.1 convex_univ (fun x _ ↦ hL₀_fin x)
    have hL₀_cont : Continuous L₀_real := continuous_of_convexOn_univ hL₀_conv
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : E) (r⁻¹ * M')).exists_bound_of_continuousOn
      hL₀_cont.continuousOn
    set B₀' : ℝ := max B₀ 0
    have hL₀_bdd : ∀ ω : Ω, L₀ (r⁻¹ • u ω) ≤ ENNReal.ofReal B₀' := by
      intro ω
      have hmem : r⁻¹ • u ω ∈ closedBall (0 : E) (r⁻¹ * M') := by
        rw [mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        exact mul_le_mul_of_nonneg_left ((hM ω).trans (le_max_left M 0)) (inv_nonneg.mpr hr_pos.le)
      rw [← ENNReal.ofReal_toReal (hL₀_fin _).ne]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hB₀ _ hmem).trans (le_max_left B₀ 0)))
    set C : ℝ≥0∞ := ∫⁻ ω, L₀ (r⁻¹ • u ω) ∂μ
    have hC_top : C < ∞ := by
      calc C ≤ ∫⁻ _, ENNReal.ofReal B₀' ∂μ := lintegral_mono hL₀_bdd
        _ = ENNReal.ofReal B₀' * μ univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    set c₀ : ℝ := C.toReal
    have hc₀_nonneg : 0 ≤ c₀ := ENNReal.toReal_nonneg
    have hc₀_coe : ENNReal.ofReal c₀ = C := ENNReal.ofReal_toReal hC_top.ne
    have hupper : ∀ ε : ℝ, 0 < ε →
        luxemburgPseudoNorm (costPerturb L L₀ ε) μ u ≤ ENNReal.ofReal (r * (1 + ε * c₀)) := by
      intro ε hε
      set α : ℝ := 1 + ε * c₀
      have hα_ge1 : 1 ≤ α := by linarith [mul_nonneg hε.le hc₀_nonneg]
      have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
      set c_nn : ℝ≥0 := ⟨r * α, mul_nonneg hr_pos.le hα_pos.le⟩
      have hc_nn_pos : 0 < c_nn := mul_pos hr_pos hα_pos
      have hc_nn_coe : (c_nn : ℝ≥0∞) = ENNReal.ofReal (r * α) :=
        (ENNReal.ofReal_eq_coe_nnreal c_nn.2).symm
      rw [← hc_nn_coe, luxemburgPseudoNorm_def]
      refine iInf₂_le_of_le c_nn hc_nn_pos (iInf_le_of_le ?_ le_rfl)
      have hLε := isExtConvexCost_costPerturb hL hL₀ hε
      have hint_base : ∫⁻ ω, costPerturb L L₀ ε (r⁻¹ • u ω) ∂μ ≤ ENNReal.ofReal α := by
        simp only [costPerturb_def]
        rw [lintegral_add_left' (f := fun ω ↦ L (r⁻¹ • u ω))
            (g := fun ω ↦ ENNReal.ofReal ε * L₀ (r⁻¹ • u ω))
            ((hL.1.measurable.comp (measurable_const.smul hu)).aemeasurable),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ∫⁻ ω, L (r⁻¹ • u ω) ∂μ + ENNReal.ofReal ε * C
            ≤ 1 + ENNReal.ofReal ε * ENNReal.ofReal c₀ := by
              rw [hc₀_coe]; exact add_le_add hint_r le_rfl
          _ = ENNReal.ofReal α := by
              rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add zero_le_one (mul_nonneg hε.le hc₀_nonneg)]
      have hpt_scale : ∀ ω : Ω, costPerturb L L₀ ε ((c_nn : ℝ)⁻¹ • u ω) ≤
          ENNReal.ofReal α⁻¹ * costPerturb L L₀ ε (r⁻¹ • u ω) := by
        intro ω
        set a : ℝ≥0 := ⟨α⁻¹, inv_nonneg.mpr hα_pos.le⟩
        set b : ℝ≥0 := ⟨1 - α⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hα_ge1)⟩
        have hab : a + b = 1 := NNReal.eq (by change α⁻¹ + (1 - α⁻¹) = 1; ring)
        have hdecomp : a • (r⁻¹ • u ω) + b • (0 : E) = (c_nn : ℝ)⁻¹ • u ω := by
          simp only [NNReal.smul_def, smul_zero, add_zero, smul_smul]
          congr 1
          change α⁻¹ * r⁻¹ = (r * α)⁻¹
          rw [mul_inv, mul_comm]
        have hconv := hLε.2.1 (r⁻¹ • u ω) 0 a b hab
        rw [hdecomp, hLε.2.2.1, mul_zero, add_zero] at hconv
        have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal α⁻¹ := (ENNReal.ofReal_eq_coe_nnreal a.2).symm
        rwa [ha_coe] at hconv
      calc ∫⁻ ω, costPerturb L L₀ ε ((c_nn : ℝ)⁻¹ • u ω) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal α⁻¹ * costPerturb L L₀ ε (r⁻¹ • u ω) ∂μ := lintegral_mono hpt_scale
        _ = ENNReal.ofReal α⁻¹ * ∫⁻ ω, costPerturb L L₀ ε (r⁻¹ • u ω) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal α⁻¹ * ENNReal.ofReal α := mul_le_mul_right hint_base _
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le),
              inv_mul_cancel₀ hα_pos.ne', ENNReal.ofReal_one]
    have hlim_upper : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (r * (1 + ε * c₀))) (𝓝[>] 0) (𝓝 R) := by
      have hcont : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (r * (1 + ε * c₀))) :=
        ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
      have h0 := hcont.continuousAt.tendsto (x := (0 : ℝ))
      rw [zero_mul, add_zero, mul_one, hr_coe] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact luxemburgPseudoNorm_le_costPerturb L L₀ hε μ u
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hupper ε hε

/-- **Proposition 10.1 (d), upper bound** (`Orlicz-norms6-Revision2.tex`, lines 1421–1425):
$\|u\|_{L_\varepsilon^*} \le \|u\|_{L^*}$ for $\varepsilon > 0$. -/
theorem luxemburgPseudoNorm_extLegendre_costPerturb_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] (L L₀ : E → ℝ≥0∞) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure Ω) (u : Ω → E) :
    luxemburgPseudoNorm (extLegendre (costPerturb L L₀ ε)) μ u ≤
      luxemburgPseudoNorm (extLegendre L) μ u := by
  rw [luxemburgPseudoNorm_def, luxemburgPseudoNorm_def]
  refine iInf_mono fun c ↦ iInf_mono fun _ ↦ le_iInf fun hint ↦ ?_
  refine iInf_le_of_le ?_ le_rfl
  exact (lintegral_mono fun ω ↦ extLegendre_costPerturb_le L L₀ hε ((c : ℝ)⁻¹ • u ω)).trans hint

/-- **Proposition 10.1 (d), monotonicity** (`Orlicz-norms6-Revision2.tex`, lines 1474–1475):
$\|u\|_{L_{\varepsilon_2}^*} \le \|u\|_{L_{\varepsilon_1}^*}$ for
$0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem luxemburgPseudoNorm_extLegendre_costPerturb_antitone {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] (L L₀ : E → ℝ≥0∞) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₂) (μ : Measure Ω) (u : Ω → E) :
    luxemburgPseudoNorm (extLegendre (costPerturb L L₀ ε₂)) μ u ≤
      luxemburgPseudoNorm (extLegendre (costPerturb L L₀ ε₁)) μ u := by
  rw [luxemburgPseudoNorm_def, luxemburgPseudoNorm_def]
  refine iInf_mono fun c ↦ iInf_mono fun _ ↦ le_iInf fun hint ↦ ?_
  refine iInf_le_of_le ?_ le_rfl
  exact (lintegral_mono fun ω ↦
    extLegendre_costPerturb_antitone L L₀ hε₁ hε ((c : ℝ)⁻¹ • u ω)).trans hint

/-- **Proposition 10.1 (d), convergence** (`Orlicz-norms6-Revision2.tex`, lines 1421–1425 and
1477–1500): $\|u\|_{L_\varepsilon^*} \uparrow \|u\|_{L^*}$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_luxemburgPseudoNorm_extLegendre_costPerturb {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] (L : E → ℝ≥0∞) {L₀ : E → ℝ≥0∞}
    (hL0 : L 0 = 0) (hL₀0 : L₀ 0 = 0) (hL₀_fin : ∀ x : E, L₀ x < ∞)
    (μ : Measure Ω) {u : Ω → E} (hu : @Measurable Ω E _ (borel E) u) :
    Tendsto (fun ε : ℝ ↦ luxemburgPseudoNorm (extLegendre (costPerturb L L₀ ε)) μ u)
      (𝓝[>] 0) (𝓝 (luxemburgPseudoNorm (extLegendre L) μ u)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r', ha_lt, hr'_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
    have hr'_pos : 0 < r' := ENNReal.coe_pos.mp ((zero_le).trans_lt ha_lt)
    have hint_gt1 : 1 < ∫⁻ ω, extLegendre L ((r' : ℝ)⁻¹ • u ω) ∂μ := by
      by_contra hle1
      push Not at hle1
      have hR_le : luxemburgPseudoNorm (extLegendre L) μ u ≤ (r' : ℝ≥0∞) := by
        rw [luxemburgPseudoNorm_def]
        exact iInf₂_le_of_le r' hr'_pos (iInf_le_of_le hle1 le_rfl)
      exact not_lt_of_ge hR_le hr'_lt
    let εn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hεn_pos : ∀ n : ℕ, 0 < εn n := fun n ↦ by dsimp [εn]; positivity
    have hεn_anti : Antitone εn := fun m n hmn ↦ by
      dsimp [εn]
      gcongr
    have hεn_tendsto : Tendsto εn atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall hεn_pos)
    have hlim_int : Tendsto
        (fun n : ℕ ↦ ∫⁻ ω, extLegendre (costPerturb L L₀ (εn n)) ((r' : ℝ)⁻¹ • u ω) ∂μ)
        atTop (𝓝 (∫⁻ ω, extLegendre L ((r' : ℝ)⁻¹ • u ω) ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
        (fun n ↦ ((lowerSemicontinuous_extLegendre (costPerturb L L₀ (εn n))).measurable.comp
          (measurable_const.smul hu)).aemeasurable)
        (Eventually.of_forall fun ω m n hmn ↦
          extLegendre_costPerturb_antitone L L₀ (hεn_pos n) (hεn_anti hmn) _)
        (Eventually.of_forall fun ω ↦
          (tendsto_extLegendre_costPerturb L hL₀_fin ((r' : ℝ)⁻¹ • u ω)).comp hεn_tendsto)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_int.eventually (lt_mem_nhds hint_gt1))
    have hN_gt1 := hN N le_rfl
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (hεn_pos N))] with ε (hε_pos : 0 < ε) (hε_lt : ε < εn N)
    have hint_ε_gt1 : 1 < ∫⁻ ω, extLegendre (costPerturb L L₀ ε) ((r' : ℝ)⁻¹ • u ω) ∂μ :=
      hN_gt1.trans_le (lintegral_mono fun ω ↦
        extLegendre_costPerturb_antitone L L₀ hε_pos hε_lt.le _)
    have hr'_le : (r' : ℝ≥0∞) ≤ luxemburgPseudoNorm (extLegendre (costPerturb L L₀ ε)) μ u := by
      by_contra hlt_r'
      push Not at hlt_r'
      rw [luxemburgPseudoNorm_def] at hlt_r'
      simp only [iInf_lt_iff] at hlt_r'
      obtain ⟨c, hc_pos, hc_int, hc_lt⟩ := hlt_r'
      have hc_le_r' : (c : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hc_lt.le
      have h0 : costPerturb L L₀ ε 0 = 0 := by simp [costPerturb_def, hL0, hL₀0]
      have hint_le1 : ∫⁻ ω, extLegendre (costPerturb L L₀ ε) ((r' : ℝ)⁻¹ • u ω) ∂μ ≤ 1 := by
        refine (lintegral_mono fun ω ↦ ?_).trans hc_int
        exact radial_monotone_of_convex (extLegendre_convex (costPerturb L L₀ ε))
          (extLegendre_zero h0) (u ω) (inv_nonneg.mpr r'.2) (inv_nonneg.mpr c.2)
          (inv_anti₀ (by exact_mod_cast hc_pos) hc_le_r')
      exact not_lt_of_ge hint_le1 hint_ε_gt1
    exact ha_lt.trans_le hr'_le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (luxemburgPseudoNorm_extLegendre_costPerturb_le L L₀ hε μ u).trans_lt hb

/-- **Counterexample to the conjugate lower bound in Proposition 10.1 (b)**
(`Orlicz-norms6-Revision2.tex`, Section 10, lines 1440–1451): for the quadratic superlinear cost
$L_0(y) = |y|^2 / 2$ on $\mathbb{R}$, $x = 0$, and $\varepsilon = 1$, we have
$\inf_{y \in \mathbb{R}} (\langle 0, y \rangle - L_0(y)) = -\infty < 0 = -L_0^*(0)$. -/
theorem eq_10_3_inf_conj_counterexample :
    let L₀ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (y ^ 2 / 2)
    IsExtConvexCost L₀ ∧ HasSuperlinearGrowth L₀ ∧ (∀ y : ℝ, L₀ y < ∞) ∧
      sInf (Set.range fun y : ℝ ↦ ((⟪(0 : ℝ), y⟫ : EReal) - (y ^ 2 / 2 : ℝ))) <
        -(1 : EReal) * (extLegendre L₀ 0 : EReal) := by
  dsimp only
  refine ⟨?_, ?_, fun _ ↦ ENNReal.ofReal_lt_top, ?_⟩
  · refine ⟨ENNReal.continuous_ofReal.lowerSemicontinuous.comp (by fun_prop), ?_,
      by simp, fun x hx ↦ ENNReal.ofReal_pos.mpr (by positivity),
      ⟨1, zero_lt_one, fun _ _ ↦ ENNReal.ofReal_lt_top⟩⟩
    intro x y a b hab
    have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    calc ENNReal.ofReal ((a • x + b • y) ^ 2 / 2)
        ≤ ENNReal.ofReal ((a : ℝ) * (x ^ 2 / 2) + (b : ℝ) * (y ^ 2 / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [NNReal.smul_def, smul_eq_mul]
          have hsq : 0 ≤ (a : ℝ) * (b : ℝ) * (x - y) ^ 2 := by positivity
          nlinarith
      _ = ENNReal.ofReal ((a : ℝ) * (x ^ 2 / 2)) + ENNReal.ofReal ((b : ℝ) * (y ^ 2 / 2)) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ = (a : ℝ≥0∞) * ENNReal.ofReal (x ^ 2 / 2) +
            (b : ℝ≥0∞) * ENNReal.ofReal (y ^ 2 / 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · intro M hM
    refine ⟨2 * M, by positivity, fun x hx ↦ ?_⟩
    rw [Real.norm_eq_abs] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x]
  · have hleg0 : extLegendre (fun y : ℝ ↦ ENNReal.ofReal (y ^ 2 / 2)) 0 = 0 := by
      rw [extLegendre_def]
      simp
    have hinf_bot :
        sInf (Set.range fun y : ℝ ↦ ((⟪(0 : ℝ), y⟫ : EReal) - (y ^ 2 / 2 : ℝ))) = ⊥ := by
      rw [EReal.eq_bot_iff_forall_lt]
      intro r
      set y : ℝ := |r| + 2
      have hle : sInf (Set.range fun z : ℝ ↦ ((⟪(0 : ℝ), z⟫ : EReal) - (z ^ 2 / 2 : ℝ))) ≤
          ((⟪(0 : ℝ), y⟫ : EReal) - (y ^ 2 / 2 : ℝ)) :=
        sInf_le ⟨y, rfl⟩
      refine hle.trans_lt ?_
      simp only [inner_zero_left, EReal.coe_zero, zero_sub]
      rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
      have hy2 : 2 ≤ y := by
        dsimp only [y]
        linarith [abs_nonneg r]
      have habs : -r ≤ |r| := neg_le_abs r
      dsimp only [y] at hy2 ⊢
      nlinarith [abs_nonneg r]
    rw [hleg0, hinf_bot]
    simp

end Section10

end Papers.arxiv_2512_00184
