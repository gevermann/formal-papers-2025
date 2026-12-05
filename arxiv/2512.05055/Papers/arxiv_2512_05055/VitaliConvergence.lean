module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Section 1: Vitali's Convergence Theorem on Bounded Open Domains

This module formalizes Vitali's convergence theorem from Section 1 of Radu Precup and Andrei Stan,
*A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`), proved under standard
Lean axioms on bounded open subsets $\Omega \subseteq \mathbb{R}^N$ for vector-valued
$L^q(\Omega; \mathbb{R}^n)$ sequences ($1 \le q < \infty$), both at the function level
(`MeasureTheory.MemLp` / `MeasureTheory.eLpNorm`) and directly on the Banach space
`MeasureTheory.Lp`.

## Main declarations

- `Papers.«arxiv-2512.05055».vitali_memLp_tendsto_iff`: Vitali's convergence theorem (`MemLp` /
  `eLpNorm` formulation) on bounded open subsets of $\mathbb{R}^N$.
- `Papers.«arxiv-2512.05055».vitali_lp_tendsto_iff`: Vitali's convergence theorem (`Lp`
  Banach-space formulation) on bounded open subsets of $\mathbb{R}^N$.

## Source correspondence

- `sn-article.tex`, lines 294–306 (unlabelled Vitali theorem):
  `vitali_memLp_tendsto_iff`, `vitali_lp_tendsto_iff`.

-/

public section

namespace Papers.arxiv_2512_05055

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- Exact bridge between `eLpNorm` and the $L^q$ norm-power Bochner integral for `MemLp`
functions when $1 \le q < \infty$. -/
private lemma integral_norm_rpow_eq_toReal_eLpNorm_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f : α → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    ∫ x, ‖f x‖ ^ q ∂μ = (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q := by
  have hq_pos : 0 < q := by linarith
  have hlp := lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable
  rw [← toReal_eLpNorm, ENNReal.toReal_ofReal hq_pos.le] at hlp
  have hint_nn : 0 ≤ ∫ x, ‖f x‖ ^ q ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hlp, ← Real.rpow_mul hint_nn, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]

/-- Integrability of `x ↦ ‖f x‖ ^ q` for `f` in $L^q(\mu)$ ($1 \le q < \infty$). -/
private lemma integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f : α → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ ‖f x‖ ^ q) μ := by
  have hq_pos : 0 < q := by linarith
  have hmem := hf.norm_rpow (by positivity) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hq_pos.le, memLp_one_iff_integrable] at hmem

/-- Equivalence between `MeasureTheory.UnifIntegrable` on `volume.restrict Ω` and uniform smallness
of `∫ x in D, ‖u k x‖ ^ q` over small-measure subsets `D ⊆ Ω`. -/
private lemma unifIntegrable_iff_forall_subset_integral_lt {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {q : ℝ} (hq : 1 ≤ q) {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k, MemLp (u k) (ENNReal.ofReal q) (volume.restrict Ω)) :
    UnifIntegrable u (ENNReal.ofReal q) (volume.restrict Ω) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (D : Set (EuclideanSpace ℝ (Fin N))),
        D ⊆ Ω → (volume D).toReal < δ → ∫ x in D, ‖u k x‖ ^ q < ε := by
  have hq_pos : 0 < q := by linarith
  have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
  have hΩ_lt_top : volume Ω < ∞ := hΩ_bdd.measure_lt_top
  constructor
  · intro hui ε hε
    have hε' : 0 < ENNReal.ofReal ((ε / 2) ^ q⁻¹) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hε) _)
    obtain ⟨δe, hδe_pos, hδe⟩ := unifIntegrable_iff.mp hui _ hε'
    have hmin_pos : 0 < min δe 1 := lt_min hδe_pos zero_lt_one
    have hmin_lt_top : min δe 1 < ∞ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    refine ⟨(min δe 1).toReal, ENNReal.toReal_pos hmin_pos.ne' hmin_lt_top.ne,
      fun k D hDΩ hDδ ↦ ?_⟩
    have hD_lt_top : volume D < ∞ := lt_of_le_of_lt (measure_mono hDΩ) hΩ_lt_top
    have hμD : (volume.restrict Ω) D ≤ δe := by
      rw [Measure.restrict_eq_self volume hDΩ, ← ENNReal.ofReal_toReal hD_lt_top.ne]
      exact (ENNReal.ofReal_le_ofReal hDδ.le).trans
        ((ENNReal.ofReal_toReal hmin_lt_top.ne).le.trans (min_le_left _ _))
    have hle := hδe k D hμD
    rw [Measure.restrict_restrict_of_subset hDΩ] at hle
    have hmemD : MemLp (u k) (ENNReal.ofReal q) (volume.restrict D) :=
      Measure.restrict_restrict_of_subset hDΩ ▸ (hu k).restrict D
    rw [integral_norm_rpow_eq_toReal_eLpNorm_rpow hq hmemD]
    have hto_le :
        (eLpNorm (u k) (ENNReal.ofReal q) (volume.restrict D)).toReal ≤ (ε / 2) ^ q⁻¹ := by
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (ε / 2) ^ q⁻¹)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    calc
      (eLpNorm (u k) (ENNReal.ofReal q) (volume.restrict D)).toReal ^ q
          ≤ ((ε / 2) ^ q⁻¹) ^ q := Real.rpow_le_rpow ENNReal.toReal_nonneg hto_le hq_pos.le
      _ = ε / 2 := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
      _ < ε := half_lt_self hε
  · intro h
    rw [unifIntegrable_iff']
    intro ε hε
    let r : ℝ := (min ε 1).toReal
    have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hmin_lt_top : min ε 1 < ∞ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    have hr_pos : 0 < r := ENNReal.toReal_pos hmin_pos.ne' hmin_lt_top.ne
    obtain ⟨δr, hδr_pos, hδr⟩ := h (r ^ q) (Real.rpow_pos_of_pos hr_pos _)
    refine ⟨ENNReal.ofReal (δr / 2), ENNReal.ofReal_pos.mpr (half_pos hδr_pos),
      fun k s hs hμs ↦ ?_⟩
    let D : Set (EuclideanSpace ℝ (Fin N)) := s ∩ Ω
    have hvolD : volume D ≤ ENNReal.ofReal (δr / 2) := by
      simpa only [D, Measure.restrict_apply hs] using hμs
    have hD_toReal : (volume D).toReal < δr := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolD
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      linarith
    have hint_lt : ∫ x in D, ‖u k x‖ ^ q < r ^ q := hδr k D inter_subset_right hD_toReal
    have hrest : (volume.restrict Ω).restrict s = volume.restrict D :=
      Measure.restrict_restrict' hΩ_open.measurableSet
    have hmemD : MemLp (u k) (ENNReal.ofReal q) (volume.restrict D) := hrest ▸ (hu k).restrict s
    rw [hrest, ← ofReal_lpNorm hmemD, ← toReal_eLpNorm]
    have hpow := integral_norm_rpow_eq_toReal_eLpNorm_rpow hq hmemD
    have hint_nn : 0 ≤ ∫ x in D, ‖u k x‖ ^ q :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hto_le : (eLpNorm (u k) (ENNReal.ofReal q) (volume.restrict D)).toReal ≤ r := by
      have h1 := Real.rpow_le_rpow hint_nn hint_lt.le hq_inv_pos.le
      rwa [hpow, ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hr_pos.le,
        mul_inv_cancel₀ hq_pos.ne', Real.rpow_one, Real.rpow_one] at h1
    exact (ENNReal.ofReal_le_ofReal hto_le).trans
      ((ENNReal.ofReal_toReal hmin_lt_top.ne).le.trans (min_le_left _ _))

/-- Uniform $L^q$ norm bound on a positive-dimensional bounded open domain $\Omega \subseteq
\mathbb{R}^N$ from the Vitali uniform-smallness condition, obtained by slicing $\Omega$ into
coordinate slabs of small Lebesgue measure. -/
private lemma uniform_eLpNorm_bound_of_pos_dim {N n : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {q : ℝ} (hq : 1 ≤ q) {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k, MemLp (u k) (ENNReal.ofReal q) (volume.restrict Ω))
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (D : Set (EuclideanSpace ℝ (Fin N))),
      D ⊆ Ω → (volume D).toReal < δ → ∫ x in D, ‖u k x‖ ^ q < ε) :
    ∃ C : ℝ≥0, ∀ k, eLpNorm (u k) (ENNReal.ofReal q) (volume.restrict Ω) ≤ C := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hsmall 1 one_pos
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΩ_ball : Ω ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let i₀ : Fin N := ⟨0, hN⟩
  have hcoord : ∀ x ∈ Ω, ∀ i : Fin N, x.ofLp i ∈ Set.Ico (-R) R := fun x hx i ↦ by
    have hnorm : ‖x‖ < R := by simpa [dist_zero_right] using hΩ_ball hx
    have hi : |x.ofLp i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact ⟨by linarith [neg_abs_le (x.ofLp i)], lt_of_le_of_lt (le_abs_self _) (hi.trans_lt hnorm)⟩
  let M : ℕ := Nat.ceil ((2 * R) ^ N / δ) + 1
  have hM_pos_real : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos _)
  let w : ℝ := 2 * R / M
  have hw_pos : 0 < w := div_pos (by positivity) hM_pos_real
  let a : ℕ → ℝ := fun j ↦ -R + (j : ℝ) * w
  let S : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun j ↦ Ω ∩ {x | a j ≤ x.ofLp i₀ ∧ x.ofLp i₀ < a (j + 1)}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦ by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i₀) :=
      (continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _)
    exact hΩ_open.measurableSet.inter (measurableSet_Ico.preimage hcont.measurable)
  have hS_disj : PairwiseDisjoint (↑(Finset.range M)) S := fun j₁ _ j₂ _ hne ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      have hle : a (j₁ + 1) ≤ a j₂ := by dsimp [a]; nlinarith
      linarith [hx₁.2.2, hx₂.2.1]
    · have hj : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      have hle : a (j₂ + 1) ≤ a j₁ := by dsimp [a]; nlinarith
      linarith [hx₂.2.2, hx₁.2.1]
  have hS_union : (⋃ j ∈ Finset.range M, S j) = Ω := by
    ext x
    rw [mem_iUnion₂]
    refine ⟨fun ⟨j, _, hxj⟩ ↦ hxj.1, fun hxΩ ↦ ?_⟩
    have hxI := hcoord x hxΩ i₀
    let t : ℝ := (x.ofLp i₀ + R) / w
    have ht_nn : 0 ≤ t := div_nonneg (by linarith [hxI.1]) hw_pos.le
    have ht_lt : t < M := by
      dsimp [t, w]; rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hxI.2]
    refine ⟨Nat.floor t, Finset.mem_range.mpr ((Nat.floor_lt ht_nn).mpr ht_lt), hxΩ, ?_, ?_⟩
    · dsimp [a]; linarith [(le_div_iff₀ hw_pos).mp (Nat.floor_le ht_nn)]
    · dsimp [a]; push_cast; linarith [(div_lt_iff₀ hw_pos).mp (Nat.lt_floor_add_one t)]
  have hS_vol : ∀ j, (volume (S j)).toReal < δ := fun j ↦ by
    let B : Fin N → Set ℝ := fun i ↦ if i = i₀ then Set.Ico (a j) (a (j + 1)) else Set.Icc (-R) R
    have hB_meas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi fun i ↦ by
      dsimp [B]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]
    have hsub : S j ⊆ (@WithLp.ofLp 2 (Fin N → ℝ)) ⁻¹' (Set.univ.pi B) := fun x hx i _ ↦ by
      dsimp [B]; split_ifs with hi
      · exact hi ▸ hx.2
      · exact Ico_subset_Icc_self (hcoord x hx.1 i)
    have hvol_le : volume (S j) ≤ volume (Set.univ.pi B) :=
      (measure_mono hsub).trans_eq
        ((PiLp.volume_preserving_ofLp (Fin N)).measure_preimage hB_meas.nullMeasurableSet)
    have hvol_B : volume (Set.univ.pi B) = ENNReal.ofReal ((2 * R) ^ N / M) := by
      rw [volume_pi_pi]
      have hterm : ∀ i : Fin N, volume (B i) =
          if i = i₀ then ENNReal.ofReal w else ENNReal.ofReal (2 * R) := fun i ↦ by
        dsimp [B]; split_ifs
        · rw [Real.volume_Ico]; congr 1; dsimp [a]; push_cast; ring
        · rw [Real.volume_Icc]; congr 1; ring
      simp_rw [hterm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      have hcongr : (∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then ENNReal.ofReal w else ENNReal.ofReal (2 * R))) =
            ∏ _i ∈ Finset.univ.erase i₀, ENNReal.ofReal (2 * R) :=
        Finset.prod_congr rfl fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hw_pos.le]
      congr 1
      dsimp [w]
      calc
        2 * R / (M : ℝ) * (2 * R) ^ (N - 1) = (2 * R) ^ (N - 1) * (2 * R) / (M : ℝ) := by ring
        _ = (2 * R) ^ ((N - 1) + 1) / (M : ℝ) := by rw [pow_succ]
        _ = (2 * R) ^ N / (M : ℝ) := by rw [Nat.sub_add_cancel hN]
    rw [hvol_B] at hvol_le
    have hto : (volume (S j)).toReal ≤ (2 * R) ^ N / M := by
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * R) ^ N / (M : ℝ))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    have hceil : (2 * R) ^ N / δ < (M : ℝ) := by
      dsimp [M]; push_cast; linarith [Nat.le_ceil ((2 * R) ^ N / δ)]
    exact hto.trans_lt ((div_lt_iff₀ hM_pos_real).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hceil]))
  let C : ℝ≥0 := ⟨(M : ℝ) ^ q⁻¹, by positivity⟩
  refine ⟨C, fun k ↦ ?_⟩
  have hint_Ω : IntegrableOn (fun x ↦ ‖u k x‖ ^ q) Ω volume :=
    integrable_norm_rpow_of_memLp hq (hu k)
  have hint_le : ∫ x in Ω, ‖u k x‖ ^ q ≤ M := by
    rw [← hS_union, integral_biUnion_finset (Finset.range M) (fun j _ ↦ hS_meas j) hS_disj
      fun j _ ↦ hint_Ω.mono_set inter_subset_left]
    exact (Finset.sum_le_sum fun j _ ↦ (hδ k (S j) inter_subset_left (hS_vol j)).le).trans_eq
      (by simp)
  rw [← ofReal_lpNorm (hu k), ← toReal_eLpNorm]
  have hpow := integral_norm_rpow_eq_toReal_eLpNorm_rpow hq (hu k)
  have hint_nn : 0 ≤ ∫ x in Ω, ‖u k x‖ ^ q :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hto_le : (eLpNorm (u k) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ (M : ℝ) ^ q⁻¹ := by
    have h1 := Real.rpow_le_rpow hint_nn hint_le (inv_pos.mpr hq_pos).le
    rwa [hpow, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hq_pos.ne',
      Real.rpow_one] at h1
  exact (ENNReal.ofReal_le_ofReal hto_le).trans_eq (ENNReal.ofReal_eq_coe_nnreal (by positivity))

/-- **Vitali's convergence theorem** (`MemLp` / `eLpNorm` form): let $\Omega \subseteq \mathbb{R}^N$
be a bounded open set, $1 \le q < \infty$, and $(u_k)$ a sequence in $L^q(\Omega; \mathbb{R}^n)$
converging almost everywhere on $\Omega$ to $u_0$. Then $u_0 \in L^q(\Omega; \mathbb{R}^n)$ and
$\|u_k - u_0\|_{L^q(\Omega)} \to 0$ if and only if the integrals $\int_D |u_k|^q\,dx$ are uniformly
small over subsets $D \subseteq \Omega$ of sufficiently small Lebesgue measure. -/
theorem vitali_memLp_tendsto_iff {N n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {q : ℝ} (hq : 1 ≤ q)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k, MemLp (u k) (ENNReal.ofReal q) (volume.restrict Ω))
    {u₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (u₀ x))) :
    (MemLp u₀ (ENNReal.ofReal q) (volume.restrict Ω) ∧
      Tendsto (fun k ↦ eLpNorm (u k - u₀) (ENNReal.ofReal q) (volume.restrict Ω))
        atTop (𝓝 0)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (D : Set (EuclideanSpace ℝ (Fin N))),
        D ⊆ Ω → (volume D).toReal < δ → ∫ x in D, ‖u k x‖ ^ q < ε := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp_one : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq
  have hp_ne_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hΩ_bdd.measure_lt_top⟩
  rw [← unifIntegrable_iff_forall_subset_integral_lt hΩ_open hΩ_bdd hq hu]
  constructor
  · rintro ⟨hu₀, htend⟩
    exact unifIntegrable_of_tendsto_Lp hp_one hp_ne_top hu hu₀ htend
  · intro hui
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · by_cases hμ0 : (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin 0))) = 0
      · rw [hμ0]
        exact ⟨by simp [MemLp], by simp⟩
      · have : NeBot (ae (volume.restrict Ω)) := ae_neBot.mpr hμ0
        obtain ⟨x₀, _⟩ := hae.exists
        have hu₀_eq : u₀ = fun _ ↦ u₀ x₀ := funext fun x ↦ congrArg u₀ (Subsingleton.elim x x₀)
        have hu₀ : MemLp u₀ p (volume.restrict Ω) := hu₀_eq ▸ memLp_const (u₀ x₀)
        exact ⟨hu₀, tendsto_Lp_finite_of_tendsto_ae hp_one hp_ne_top
          (fun k ↦ (hu k).aestronglyMeasurable) hu₀ hui hae⟩
    · have hsmall := (unifIntegrable_iff_forall_subset_integral_lt hΩ_open hΩ_bdd hq hu).mp hui
      obtain ⟨C, hC⟩ := uniform_eLpNorm_bound_of_pos_dim hN hΩ_open hΩ_bdd hq hu hsmall
      have hUI : UniformIntegrable u p (volume.restrict Ω) :=
        ⟨hui, (iSup_le hC).trans_lt ENNReal.coe_lt_top⟩
      have hu₀ : MemLp u₀ p (volume.restrict Ω) := hUI.memLp_of_ae_tendsto hae
      exact ⟨hu₀, tendsto_Lp_finite_of_tendsto_ae hp_one hp_ne_top
        (fun k ↦ (hu k).aestronglyMeasurable) hu₀ hui hae⟩

/-- **Vitali's convergence theorem** (`Lp` Banach-space form): for a sequence `uLp` in
$L^q(\Omega; \mathbb{R}^n)$ ($1 \le q < \infty$) on a bounded open set $\Omega \subseteq
\mathbb{R}^N$ converging almost everywhere on $\Omega$ to $u_0$, `uLp` converges in the Banach
space `MeasureTheory.Lp` to an element representing $u_0$ almost everywhere if and only if the
set integrals $\int_D \|u_k(x)\|^q\,dx$ are uniformly small on subsets $D \subseteq \Omega$ of
small Lebesgue measure. -/
theorem vitali_lp_tendsto_iff {N n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)]
    (uLp : ℕ → Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal q) (volume.restrict Ω))
    {u₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k ↦ uLp k x) atTop (𝓝 (u₀ x))) :
    (∃ v : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal q) (volume.restrict Ω),
      (v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω] u₀ ∧
        Tendsto uLp atTop (𝓝 v)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (D : Set (EuclideanSpace ℝ (Fin N))),
        D ⊆ Ω → (volume D).toReal < δ → ∫ x in D, ‖uLp k x‖ ^ q < ε := by
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
  rw [← vitali_memLp_tendsto_iff hΩ_open hΩ_bdd hq (fun k ↦ Lp.memLp (uLp k)) hae]
  constructor
  · rintro ⟨v, hv_ae, hv_tend⟩
    have hu₀ : MemLp u₀ (ENNReal.ofReal q) (volume.restrict Ω) := (Lp.memLp v).ae_eq hv_ae
    have htend₀ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' uLp v).mp hv_tend
    refine ⟨hu₀, htend₀.congr fun k ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hv_ae)⟩
  · rintro ⟨hu₀, htend⟩
    exact ⟨hu₀.toLp u₀, hu₀.coeFn_toLp, Lp.tendsto_Lp_of_tendsto_eLpNorm u₀ hu₀ htend⟩

end Papers.arxiv_2512_05055
