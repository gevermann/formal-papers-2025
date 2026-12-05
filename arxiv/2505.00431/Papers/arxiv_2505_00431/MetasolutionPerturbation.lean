module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2505_00431.SymmetricComponent

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Connected.Basic
import Papers.arxiv_2505_00431.BlowUp
import TauCeti.Topology.Order.ProjIcc

/-!
# Limiting Linear Component at `h = 1` and Perturbation of Metasolutions

Characterizes the vertical bifurcation ray $\mathscr{C}_1^+ = \{(\pi^2, \alpha \sin(\pi \cdot)) :
\alpha \ge 0\}$ of the limiting linear Dirichlet problem at $h = 1$, and proves that every linear
eigenmode $(\pi^2, \alpha \sin(\pi \cdot)) \in \mathscr{C}_1^+$ ($\alpha > 0$) perturbs into a
sequence of symmetric positive solutions $(\lambda_n, u_{\lambda_n}) \in \mathscr{C}_{h_n,s}^+$
with strictly increasing $h_n \uparrow 1$ and $\lambda_n \uparrow \pi^2$, $\|u_{\lambda_n}\|_\infty
= \alpha$, and $u_{\lambda_n} \to \alpha \sin(\pi \cdot)$ in $\mathcal{C}^1([0, 1]; \mathbb{R})$
under standard Lean axioms.

## Main declarations

* **Principal Dirichlet eigenmode**: `sinPiC0`, `sinPiC0_def`, `sinPiC0_apply`, `sinPiC1`,
  `sinPiC1_def`, `sinPiC1_fst`, `toC0CLM_sinPiC1`, `norm_sinPiC0`.
* **Limiting linear component at `h = 1`**: `posSolClosure_one_eq`, `posSolComponent_one_eq`,
  `fst_image_posSolComponent_one`.
* **Perturbation from the limiting linear ray**: `exists_metasolution_perturbation_sequences`,
  `exists_metasolution_perturbation_witness`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`):
- Section 3 (`\mathscr{C}_1^+` and `\mathcal{P}_\lambda(\mathscr{C}_1^+) = \{\pi^2\}`):
  `sinPiC0`, `sinPiC1`, `posSolClosure_one_eq`, `posSolComponent_one_eq`,
  `fst_image_posSolComponent_one`.
- Finding `(F5)`, `\label{c.20}`:
  `exists_metasolution_perturbation_sequences`, `exists_metasolution_perturbation_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2505_00431

/-! ### 1. Principal Eigenmode and Limiting Linear Component `𝒞_1^+` (`h = 1`) -/

/-- Principal Dirichlet eigenfunction `x ↦ sin (π x)` in `C([0, 1], ℝ)`. -/
@[expose] def sinPiC0 : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ Real.sin (Real.pi * x.1),
    Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩

/-- Definitional unfolding of `sinPiC0`. -/
theorem sinPiC0_def :
    sinPiC0 =
      ⟨fun x ↦ Real.sin (Real.pi * x.1),
        Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩ := rfl

@[simp, grind =]
theorem sinPiC0_apply (x : Set.Icc (0 : ℝ) 1) :
    sinPiC0 x = Real.sin (Real.pi * x.1) := rfl

/-- `C¹` regularity of `x ↦ sin (π x)` on `[0, 1]`. -/
lemma contDiffOn_one_sin_pi :
    ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.sin (Real.pi * x)) (Set.Icc 0 1) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn

/-- Principal Dirichlet eigenfunction `x ↦ sin (π x)` in `C1UnitInterval`. -/
@[expose] def sinPiC1 : C1UnitInterval :=
  toC1UnitInterval (fun x ↦ Real.sin (Real.pi * x)) contDiffOn_one_sin_pi

/-- Definitional unfolding of `sinPiC1`. -/
theorem sinPiC1_def :
    sinPiC1 = toC1UnitInterval (fun x ↦ Real.sin (Real.pi * x)) contDiffOn_one_sin_pi := rfl

@[simp, grind =]
theorem sinPiC1_fst : sinPiC1.1.1 = sinPiC0 := by
  ext x; rw [sinPiC1_def, toC1UnitInterval_fst_apply, sinPiC0_apply]

@[grind =]
theorem toC0CLM_sinPiC1 : toC0CLM sinPiC1 = sinPiC0 := by
  rw [toC0CLM_apply, sinPiC1_fst]

/-- The supremum norm of `sinPiC0` on `[0, 1]` equals `1`. -/
@[simp, grind =]
theorem norm_sinPiC0 : ‖sinPiC0‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
    rw [sinPiC0_apply, Real.norm_eq_abs, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le x.2.1)
        (by nlinarith [Real.pi_pos, x.2.2]))]
    exact Real.sin_le_one _
  · let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
    have hmid : sinPiC0 mid = 1 := by
      rw [sinPiC0_apply, show Real.pi * mid.1 = Real.pi / 2 by dsimp [mid]; ring,
        Real.sin_pi_div_two]
    calc (1 : ℝ) = ‖sinPiC0 mid‖ := by rw [hmid, Real.norm_of_nonneg zero_le_one]
      _ ≤ ‖sinPiC0‖ := ContinuousMap.norm_coe_le_norm sinPiC0 mid

/-- At `h = 1` (`1 < p`), the positive solution closure `posSolClosure p 1` equals the vertical
eigenfunction ray `{(π², α • sinPiC0) : α ≥ 0}`. -/
theorem posSolClosure_one_eq {p : ℝ} (hp : 1 < p) :
    posSolClosure p 1 =
      { q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) |
        q.1 = Real.pi ^ 2 ∧ ∃ α : ℝ, 0 ≤ α ∧ q.2 = α • sinPiC0 } := by
  rw [posSolClosure_def]
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hsin_mid : sinPiC0 mid = 1 := by
    rw [sinPiC0_apply, show Real.pi * mid.1 = Real.pi / 2 by dsimp [mid]; ring,
      Real.sin_pi_div_two]
  let Ray : Set (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    { q | q.1 = Real.pi ^ 2 ∧ ∃ α : ℝ, 0 ≤ α ∧ q.2 = α • sinPiC0 }
  have hRay_alt : Ray =
      { q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) | q.1 = Real.pi ^ 2 } ∩
        ({ q | 0 ≤ q.2 mid } ∩ { q | q.2 = (q.2 mid) • sinPiC0 }) := by
    ext q
    simp only [Ray, Set.mem_inter_iff, Set.mem_ofPred]
    refine ⟨fun ⟨hq1, α, hα_nn, hq2⟩ ↦ ⟨hq1, ?_, ?_⟩,
      fun ⟨hq1, hnn, heq⟩ ↦ ⟨hq1, q.2 mid, hnn, heq⟩⟩
    · rw [hq2, ContinuousMap.smul_apply, smul_eq_mul, hsin_mid, mul_one]
      exact hα_nn
    · have hmid_eq : q.2 mid = α := by
        rw [hq2, ContinuousMap.smul_apply, smul_eq_mul, hsin_mid, mul_one]
      rw [hmid_eq, hq2]
  have hRay_closed : IsClosed Ray := by
    rw [hRay_alt]
    exact (isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_le continuous_const ((continuous_eval_const mid).comp continuous_snd)).inter
        (isClosed_eq continuous_snd
          (continuous_smul.comp
            (((continuous_eval_const mid).comp continuous_snd).prodMk
              (continuous_const (y := sinPiC0))))))
  refine Subset.antisymm (closure_minimal ?_ hRay_closed) ?_
  · intro q hq
    obtain ⟨hq1, α, hα_pos, hq2⟩ := (isPosMooreNehariSolC0_one_iff hp).mp hq
    exact ⟨hq1, α, hα_pos.le, ContinuousMap.ext fun x ↦ by
      rw [hq2 x, ContinuousMap.smul_apply, smul_eq_mul, sinPiC0_apply]⟩
  · rintro ⟨lam, u⟩ hq
    rcases hq with ⟨rfl, α, hα_nn, rfl⟩
    rcases hα_nn.eq_or_lt with rfl | hα_pos
    · rw [zero_smul]
      let aseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have ha_tend : Tendsto aseq atTop (𝓝 0) := by
        simpa [aseq, one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hpt_tend : Tendsto (fun n ↦ ((Real.pi ^ 2 : ℝ), aseq n • sinPiC0)) atTop
          (𝓝 (Real.pi ^ 2, 0)) := by
        simpa using tendsto_const_nhds.prodMk_nhds (ha_tend.smul_const sinPiC0)
      refine mem_closure_of_tendsto hpt_tend (Eventually.of_forall fun n ↦ ?_)
      exact (isPosMooreNehariSolC0_one_iff hp).mpr
        ⟨rfl, aseq n, by dsimp [aseq]; positivity, fun x ↦ by simp⟩
    · exact subset_closure ((isPosMooreNehariSolC0_one_iff hp).mpr
        ⟨rfl, α, hα_pos, fun x ↦ by simp⟩)

/-- At `h = 1` (`1 < p`), the connected component `posSolComponent p 1` (`𝒞_1^+`) equals the
vertical bifurcation ray `{(π², α • sinPiC0) : α ≥ 0}`. -/
theorem posSolComponent_one_eq {p : ℝ} (hp : 1 < p) :
    posSolComponent p 1 =
      { q : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) |
        q.1 = Real.pi ^ 2 ∧ ∃ α : ℝ, 0 ≤ α ∧ q.2 = α • sinPiC0 } := by
  rw [posSolComponent_def, posSolClosure_one_eq hp]
  let Ray : Set (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    { q | q.1 = Real.pi ^ 2 ∧ ∃ α : ℝ, 0 ≤ α ∧ q.2 = α • sinPiC0 }
  have hRay_img : Ray = (fun α : ℝ ↦ (Real.pi ^ 2, α • sinPiC0)) '' Set.Ici 0 := by
    ext ⟨lam, u⟩
    simp only [Ray, Set.mem_ofPred, Set.mem_image, Set.mem_Ici, Prod.mk.injEq]
    exact ⟨fun ⟨hl, α, hα, hu⟩ ↦ ⟨α, hα, hl.symm, hu.symm⟩,
      fun ⟨α, hα, hl, hu⟩ ↦ ⟨hl.symm, α, hα, hu.symm⟩⟩
  have hpre : IsPreconnected Ray := by
    rw [hRay_img]
    exact isPreconnected_Ici.image _
      (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn
  have hpt : ((Real.pi ^ 2 : ℝ), (0 : C(Set.Icc (0 : ℝ) 1, ℝ))) ∈ Ray :=
    ⟨rfl, 0, le_rfl, (zero_smul ℝ sinPiC0).symm⟩
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (hpre.subset_connectedComponentIn hpt Subset.rfl)

/-- Spectral projection identity `𝒫_λ(𝒞_1^+) = {π²}` for the limiting linear component at
`h = 1`. -/
theorem fst_image_posSolComponent_one {p : ℝ} (hp : 1 < p) :
    Prod.fst '' posSolComponent p 1 = {Real.pi ^ 2} := by
  rw [posSolComponent_one_eq hp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(Real.pi ^ 2, 0), ⟨rfl, 0, le_rfl, (zero_smul ℝ sinPiC0).symm⟩, rfl⟩

/-! ### 2. Perturbation of Limiting Eigenmodes into Symmetric Positive Solutions -/

private lemma toC1UnitInterval_congr {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Set.Icc 0 1)) (hf₂ : ContDiffOn ℝ 1 f₂ (Set.Icc 0 1))
    (heq : EqOn f₁ f₂ (Set.Icc 0 1)) :
    toC1UnitInterval f₁ hf₁ = toC1UnitInterval f₂ hf₂ :=
  toC0CLM_injective (ContinuousMap.ext fun x ↦ heq x.2)

private lemma exists_step_metasolution {p α h₀ μ₀ : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hh₀ : h₀ ∈ Set.Ico (0 : ℝ) 1) (hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) (Real.pi ^ 2)) :
    ∃ h₁ ∈ Set.Ioo h₀ 1, ∃ lam₁ ∈ Set.Ioo μ₀ (Real.pi ^ 2),
      ‖symmPosSol p lam₁ h₁‖ = α := by
  let hcand : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hcand_tend : Tendsto hcand atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ sub_lt_self 1 (by positivity))
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [hcand] using tendsto_const_nhds.sub hinv
  have hev_blow := hcand_tend.eventually
    (eventually_norm_ge_of_isPosMooreNehariSolC0 hp hμ₀.2 (α + 1))
  have hev_gt : ∀ᶠ k in atTop, h₀ < hcand k :=
    hcand_tend.eventually (nhdsWithin_le_nhds (Ioi_mem_nhds hh₀.2))
  obtain ⟨k, hblow, hh₀_lt⟩ := (hev_blow.and hev_gt).exists
  let h₁ : ℝ := hcand k
  have hh₁_lt : h₁ < 1 := sub_lt_self 1 (by positivity)
  have hh₁_mem : h₁ ∈ Set.Ioo h₀ 1 := ⟨hh₀_lt, hh₁_lt⟩
  have hh₁_ico : h₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨hh₀.1.trans hh₀_lt.le, hh₁_lt⟩
  have hnorm_gt : α < ‖symmPosSol p μ₀ h₁‖ := by
    have hge := hblow (symmPosSol p μ₀ h₁) (isPosMooreNehariSolC0_symmPosSol hp hh₁_ico hμ₀.2)
    linarith
  let g : ℝ → ℝ := fun lam ↦ ‖symmPosSol p lam h₁‖
  have hg_cont : Continuous g := (continuous_symmPosSol p h₁).norm
  have hg_pi : g (Real.pi ^ 2) = 0 := by
    dsimp only [g]; rw [symmPosSol_of_ge_pi_sq le_rfl, norm_zero]
  obtain ⟨lam₁, hlam₁_mem, hlam₁_eq⟩ := intermediate_value_Icc' hμ₀.2.le hg_cont.continuousOn
    ⟨by rw [hg_pi]; exact hα.le, hnorm_gt.le⟩
  have hlam₁_gt : μ₀ < lam₁ := lt_of_le_of_ne hlam₁_mem.1 fun heq ↦ by
    rw [← heq] at hlam₁_eq; exact hnorm_gt.ne' hlam₁_eq
  have hlam₁_lt : lam₁ < Real.pi ^ 2 := lt_of_le_of_ne hlam₁_mem.2 fun heq ↦ by
    rw [heq, hg_pi] at hlam₁_eq; exact hα.ne hlam₁_eq
  exact ⟨h₁, hh₁_mem, lam₁, ⟨hlam₁_gt, hlam₁_lt⟩, hlam₁_eq⟩

private structure MetasolutionStep (p α : ℝ) (n : ℕ) where
  hVal : ℝ
  lamVal : ℝ
  h_mem : hVal ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 1)) 1 ∧ 0 < hVal
  lam_mem : lamVal ∈ Set.Ioo (Real.pi ^ 2 - 1 / ((n : ℝ) + 1)) (Real.pi ^ 2) ∧ 0 < lamVal
  norm_eq : ‖symmPosSol p lamVal hVal‖ = α

private def buildMetasolutionStep {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    ∀ n : ℕ, MetasolutionStep p α n
  | 0 =>
    let μ₀ : ℝ := Real.pi ^ 2 - 1
    have hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) (Real.pi ^ 2) :=
      ⟨by dsimp [μ₀]; nlinarith [Real.pi_gt_three], by dsimp [μ₀]; linarith⟩
    let hex := exists_step_metasolution hp hα (h₀ := 1 / 2) ⟨by norm_num, by norm_num⟩ hμ₀
    let h₁ := hex.choose
    let hh₁ := hex.choose_spec.1
    let lam₁ := hex.choose_spec.2.choose
    let hlam₁ := hex.choose_spec.2.choose_spec
    { hVal := h₁
      lamVal := lam₁
      h_mem := ⟨⟨by norm_num; linarith [hh₁.1], hh₁.2⟩, by linarith [hh₁.1]⟩
      lam_mem := ⟨⟨by simp only [Nat.cast_zero, zero_add, div_one]; exact hlam₁.1.1, hlam₁.1.2⟩,
        hμ₀.1.trans hlam₁.1.1⟩
      norm_eq := hlam₁.2 }
  | n + 1 =>
    let prev := buildMetasolutionStep hp hα n
    let h₀ : ℝ := max prev.hVal (1 - 1 / ((n + 1 : ℕ) + 1 : ℝ))
    let μ₀ : ℝ := max prev.lamVal (Real.pi ^ 2 - 1 / ((n + 1 : ℕ) + 1 : ℝ))
    have hh₀_pos : 0 < h₀ := prev.h_mem.2.trans_le (le_max_left _ _)
    have hh₀_lt : h₀ < 1 := max_lt prev.h_mem.1.2 (sub_lt_self 1 (by positivity))
    have hμ₀_pos : 0 < μ₀ := prev.lam_mem.2.trans_le (le_max_left _ _)
    have hμ₀_lt : μ₀ < Real.pi ^ 2 := max_lt prev.lam_mem.1.2 (sub_lt_self _ (by positivity))
    let hex := exists_step_metasolution hp hα ⟨hh₀_pos.le, hh₀_lt⟩ ⟨hμ₀_pos, hμ₀_lt⟩
    let h₁ := hex.choose
    let hh₁ := hex.choose_spec.1
    let lam₁ := hex.choose_spec.2.choose
    let hlam₁ := hex.choose_spec.2.choose_spec
    { hVal := h₁
      lamVal := lam₁
      h_mem := ⟨⟨(le_max_right _ _).trans_lt hh₁.1, hh₁.2⟩, hh₀_pos.trans hh₁.1⟩
      lam_mem := ⟨⟨(le_max_right _ _).trans_lt hlam₁.1.1, hlam₁.1.2⟩,
        hμ₀_pos.trans hlam₁.1.1⟩
      norm_eq := hlam₁.2 }

private lemma buildMetasolutionStep_lt_succ {p α : ℝ} (hp : 1 < p) (hα : 0 < α) (n : ℕ) :
    (buildMetasolutionStep hp hα n).hVal < (buildMetasolutionStep hp hα (n + 1)).hVal ∧
      (buildMetasolutionStep hp hα n).lamVal < (buildMetasolutionStep hp hα (n + 1)).lamVal := by
  dsimp only [buildMetasolutionStep]
  set prev := buildMetasolutionStep hp hα n
  set h₀ : ℝ := max prev.hVal (1 - 1 / ((n + 1 : ℕ) + 1 : ℝ))
  set μ₀ : ℝ := max prev.lamVal (Real.pi ^ 2 - 1 / ((n + 1 : ℕ) + 1 : ℝ))
  have hh₀_pos : 0 < h₀ := prev.h_mem.2.trans_le (le_max_left _ _)
  have hh₀_lt : h₀ < 1 := max_lt prev.h_mem.1.2 (sub_lt_self 1 (by positivity))
  have hμ₀_pos : 0 < μ₀ := prev.lam_mem.2.trans_le (le_max_left _ _)
  have hμ₀_lt : μ₀ < Real.pi ^ 2 := max_lt prev.lam_mem.1.2 (sub_lt_self _ (by positivity))
  let hex := exists_step_metasolution hp hα ⟨hh₀_pos.le, hh₀_lt⟩ ⟨hμ₀_pos, hμ₀_lt⟩
  exact ⟨(le_max_left _ _).trans_lt hex.choose_spec.1.1,
    (le_max_left _ _).trans_lt hex.choose_spec.2.choose_spec.1.1⟩

private lemma exists_subseq_tendsto_sinPiC1 {p α : ℝ} (hp : 1 < p) (hα : 0 < α)
    {hSeq lamSeq : ℕ → ℝ} (hh_mem : ∀ n, hSeq n ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_mem : ∀ n, lamSeq n ∈ Set.Ioo (0 : ℝ) (Real.pi ^ 2))
    (hh_tend : Tendsto hSeq atTop (𝓝 1))
    (hlam_tend : Tendsto lamSeq atTop (𝓝 (Real.pi ^ 2)))
    (hnorm : ∀ n, ‖symmPosSol p (lamSeq n) (hSeq n)‖ = α) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ symmPosSolC1 p (lamSeq (σ k)) (hSeq (σ k))) atTop
        (𝓝 (α • sinPiC1)) := by
  let u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦ symmPosSol p (lamSeq n) (hSeq n)
  let uext : ℕ → ℝ → ℝ := fun n x ↦ u n (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hh_ico : ∀ n, hSeq n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ ⟨(hh_mem n).1.le, (hh_mem n).2⟩
  have hu_pos : ∀ n, IsPosMooreNehariSol p (lamSeq n) (hSeq n) (uext n) := fun n ↦
    isPosMooreNehariSolC0_symmPosSol hp (hh_ico n) (hlam_mem n).2
  let w : ℕ → ℝ → ℝ := fun n x ↦ α⁻¹ * uext n x
  let g : ℕ → ℝ → ℝ := fun n x ↦ α⁻¹ * superlinearPow p (uext n x)
  have hw_c1 : ∀ n, ContDiffOn ℝ 1 (w n) (Set.Icc 0 1) := fun n ↦
    contDiffOn_const.mul (hu_pos n).isSol.contDiffOn
  have hw_nn : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w n x := fun n x hx ↦
    mul_nonneg (inv_nonneg.mpr hα.le) ((hu_pos n).nonneg hx)
  have hw_le_one : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |w n x| ≤ 1 := fun n x hx ↦ by
    rw [abs_of_nonneg (hw_nn n x hx)]
    have hev : uext n x = u n ⟨x, hx⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx]
    have hle : uext n x ≤ α :=
      hnorm n ▸ hev ▸ (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (u n) ⟨x, hx⟩)
    exact (inv_mul_le_iff₀ hα).mpr (by linarith)
  have hg_int : ∀ n, IntervalIntegrable (g n) volume 0 1 := fun n ↦
    (continuous_const.mul ((continuous_superlinearPow hp.le).comp
      ((u n).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)
        (h := zero_le_one))))).intervalIntegrable 0 1
  have hg_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g n x| ≤ α ^ (p - 1) := fun n x hx ↦ by
    have hev : uext n x = u n ⟨x, hx⟩ := by simp [uext, Set.projIcc_of_mem zero_le_one hx]
    have hu_le : |uext n x| ≤ α := by
      rw [hev, ← Real.norm_eq_abs, ← hnorm n]
      exact ContinuousMap.norm_coe_le_norm (u n) ⟨x, hx⟩
    calc |g n x| = |uext n x| ^ (p - 1) * (α⁻¹ * |uext n x|) := by
          dsimp only [g]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hα), abs_superlinearPow]; ring
      _ ≤ α ^ (p - 1) * 1 := mul_le_mul
          (Real.rpow_le_rpow (abs_nonneg _) hu_le (sub_pos.mpr hp).le)
          ((inv_mul_le_iff₀ hα).mpr (by linarith)) (by positivity)
          (Real.rpow_nonneg hα.le _)
      _ = α ^ (p - 1) := mul_one _
  let rhs : ℕ → ℝ → ℝ := fun n y ↦ lamSeq n * w n y + mooreNehariWeight (hSeq n) y * g n y
  have hrhs_int : ∀ n, IntervalIntegrable (rhs n) volume 0 1 := fun n ↦
    (((continuous_const.mul ((u n).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)
      (h := zero_le_one)))).const_mul (lamSeq n)).intervalIntegrable 0 1).add
      (intervalIntegrable_mooreNehariWeight_mul (hg_int n))
  let M_rhs : ℝ := Real.pi ^ 2 + α ^ (p - 1)
  have hrhs_le : ∀ n, ∀ y ∈ Set.Icc (0 : ℝ) 1, |rhs n y| ≤ M_rhs := fun n y hy ↦ by
    have h1 : |lamSeq n * w n y| ≤ Real.pi ^ 2 := by
      rw [abs_mul, abs_of_pos (hlam_mem n).1]
      exact (mul_le_of_le_one_right (hlam_mem n).1.le (hw_le_one n y hy)).trans (hlam_mem n).2.le
    have h2 : |mooreNehariWeight (hSeq n) y * g n y| ≤ α ^ (p - 1) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_mooreNehariWeight_le_one (hSeq n) y)).trans (hg_le n y hy)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hw_green : ∀ n, EqOn (w n) (dirichletGreen01 (rhs n)) (Set.Icc 0 1) := fun n x hx ↦ by
    have hsol := ((isMooreNehariSol_iff_dirichletGreen01 hp.le).mp (hu_pos n).isSol).2 x hx
    dsimp only [w]
    rw [hsol, ← dirichletGreen01_smul]
    congr 1; ext y; dsimp only [rhs, w, g]; ring
  have hw_deriv_le : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (w n) (Set.Icc 0 1) x| ≤ 2 * M_rhs := fun n x hx ↦ by
    rw [derivWithin_congr (hw_green n) (hw_green n hx)]
    exact abs_derivWithin_dirichletGreen01_le (hrhs_int n) (hrhs_le n) hx
  obtain ⟨σ, hσ, ψ, hunif, hgreen_tend⟩ :=
    exists_subseq_tendsto_toC1UnitInterval_dirichletGreen01 hw_c1 hw_le_one hw_deriv_le hg_int
      hg_le hlam_tend (fun n ↦ Ioo_subset_Icc_self (hh_mem n)) hh_tend
  let ψext : ℝ → ℝ := fun y ↦ ψ (Set.projIcc (0 : ℝ) 1 zero_le_one y)
  have hψext_cont : Continuous ψext :=
    ψ.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
  have hhu : ∀ n, ContDiffOn ℝ 1 (dirichletGreen01 (rhs n)) (Set.Icc 0 1) := fun n ↦
    contDiffOn_one_dirichletGreen01 (hrhs_int n)
  have hhψ : ContDiffOn ℝ 1 (dirichletGreen01 (fun y ↦ Real.pi ^ 2 * ψext y)) (Set.Icc 0 1) :=
    contDiffOn_one_dirichletGreen01 ((continuous_const.mul hψext_cont).intervalIntegrable 0 1)
  have hc1_sub := hgreen_tend hhu hhψ
  have h_unif_green := ((tendsto_toC1UnitInterval_iff (fun k ↦ hhu (σ k)) hhψ).mp hc1_sub).1
  have hψ_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψext x := fun x hx ↦ by
    have hev : ψext x = ψ ⟨x, hx⟩ := by simp [ψext, Set.projIcc_of_mem zero_le_one hx]
    exact hev ▸ ge_of_tendsto' (hunif.tendsto_at ⟨x, hx⟩) fun k ↦ hw_nn (σ k) x hx
  have hψ_le_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψext x ≤ 1 := fun x hx ↦ by
    have hev : ψext x = ψ ⟨x, hx⟩ := by simp [ψext, Set.projIcc_of_mem zero_le_one hx]
    rw [hev]
    exact le_of_tendsto (hunif.tendsto_at ⟨x, hx⟩)
      (Eventually.of_forall fun k ↦ (le_abs_self _).trans (hw_le_one (σ k) x hx))
  have hψ_attains_one : ∃ x ∈ Set.Icc (0 : ℝ) 1, ψext x = 1 := by
    let W : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k ↦ α⁻¹ • u (σ k)
    have hW_eq : (fun k (x : Set.Icc (0 : ℝ) 1) ↦ W k x) =
        fun k (x : Set.Icc (0 : ℝ) 1) ↦ w (σ k) x.1 := by
      ext k x; simp [W, w, uext, Set.projIcc_of_mem zero_le_one x.2]
    have hW_tend : Tendsto W atTop (𝓝 ψ) := by
      rw [ContinuousMap.tendsto_iff_tendstoUniformly, hW_eq]; exact hunif
    have hW_norm : ∀ k, ‖W k‖ = 1 := fun k ↦ by
      dsimp only [W]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα), hnorm (σ k),
        inv_mul_cancel₀ hα.ne']
    have hψ_norm : ‖ψ‖ = 1 :=
      tendsto_nhds_unique hW_tend.norm (by simpa only [hW_norm] using tendsto_const_nhds)
    obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_mem_Icc01⟩
      hψext_cont.continuousOn
    have hnorm_le_xm : 1 ≤ ψext xm := by
      rw [← hψ_norm]
      refine (ContinuousMap.norm_le _ (hψ_nn xm hxm)).mpr fun y ↦ ?_
      have hy : ψ y = ψext y.1 := by simp [ψext, Set.projIcc_of_mem zero_le_one y.2]
      rw [hy, Real.norm_eq_abs, abs_of_nonneg (hψ_nn y.1 y.2)]
      exact hmax y.2
    exact ⟨xm, hxm, le_antisymm (hψ_le_one xm hxm) hnorm_le_xm⟩
  have hψ_eq_green : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ψext x = dirichletGreen01 (fun y ↦ Real.pi ^ 2 * ψext y) x := fun x hx ↦ by
    have hev : ψext x = ψ ⟨x, hx⟩ := by simp [ψext, Set.projIcc_of_mem zero_le_one hx]
    exact tendsto_nhds_unique (hev ▸ hunif.tendsto_at ⟨x, hx⟩)
      ((h_unif_green.tendsto_at hx).congr fun k ↦ (hw_green (σ k) hx).symm)
  have hψ_sin : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψext x = Real.sin (Real.pi * x) :=
    eq_sin_of_linear_dirichletGreen01 hψext_cont.continuousOn hψ_le_one hψ_attains_one hψ_eq_green
  have hlim_eq : toC1UnitInterval (dirichletGreen01 (fun y ↦ Real.pi ^ 2 * ψext y)) hhψ =
      sinPiC1 := by
    rw [sinPiC1_def]
    exact toC1UnitInterval_congr hhψ _ fun x hx ↦ (hψ_eq_green x hx).symm.trans (hψ_sin x hx)
  have hseq_eq : ∀ k,
      α • toC1UnitInterval (dirichletGreen01 (rhs (σ k))) (hhu (σ k)) =
        symmPosSolC1 p (lamSeq (σ k)) (hSeq (σ k)) := fun k ↦ by
    apply toC0CLM_injective
    rw [map_smul, toC0CLM_symmPosSolC1]
    ext x
    rw [ContinuousMap.smul_apply, smul_eq_mul, toC0CLM_apply, toC1UnitInterval_fst_apply,
      ← hw_green (σ k) x.2]
    have hev : uext (σ k) x.1 = u (σ k) x := by simp [uext, Set.projIcc_of_mem zero_le_one x.2]
    dsimp only [w]
    rw [hev, mul_inv_cancel_left₀ hα.ne']
  refine ⟨σ, hσ, ?_⟩
  have hsmul := (continuous_const_smul α).tendsto _ |>.comp hc1_sub
  rw [hlim_eq] at hsmul
  exact hsmul.congr fun k ↦ hseq_eq k

/-- Every positive eigenmode `(π², α • sinPiC0) ∈ 𝒞_1^+` (`p > 1`, `α > 0`) perturbs into a
sequence of symmetric positive solutions `(λₙ, symmPosSol p λₙ hₙ) ∈ 𝒞_{hₙ, s}^+` along strictly
increasing sequences `hₙ ∈ (0, 1)` and `λₙ ∈ (0, π²)` with `hₙ → 1`, `λₙ → π²`,
`‖symmPosSol p λₙ hₙ‖ = α`, and `symmPosSolC1 p λₙ hₙ → α • sinPiC1` in `C1UnitInterval`. -/
theorem exists_metasolution_perturbation_sequences {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    ∃ (hSeq lamSeq : ℕ → ℝ),
      StrictMono hSeq ∧
      (∀ n, hSeq n ∈ Set.Ioo (0 : ℝ) 1) ∧
      StrictMono lamSeq ∧
      (∀ n, lamSeq n ∈ Set.Ioo (0 : ℝ) (Real.pi ^ 2)) ∧
      Tendsto hSeq atTop (𝓝 1) ∧
      Tendsto lamSeq atTop (𝓝 (Real.pi ^ 2)) ∧
      (∀ n, ‖symmPosSol p (lamSeq n) (hSeq n)‖ = α) ∧
      (∀ n, (lamSeq n, symmPosSol p (lamSeq n) (hSeq n)) ∈ symmPosSolComponent p (hSeq n)) ∧
      (Real.pi ^ 2, α • sinPiC0) ∈ posSolComponent p 1 ∧
      Tendsto (fun n ↦ symmPosSolC1 p (lamSeq n) (hSeq n)) atTop (𝓝 (α • sinPiC1)) ∧
      Tendsto (fun n ↦ symmPosSol p (lamSeq n) (hSeq n)) atTop (𝓝 (α • sinPiC0)) := by
  let step := buildMetasolutionStep hp hα
  let hSeq : ℕ → ℝ := fun n ↦ (step n).hVal
  let lamSeq : ℕ → ℝ := fun n ↦ (step n).lamVal
  have hh_strict : StrictMono hSeq :=
    strictMono_nat_of_lt_succ fun n ↦ (buildMetasolutionStep_lt_succ hp hα n).1
  have hlam_strict : StrictMono lamSeq :=
    strictMono_nat_of_lt_succ fun n ↦ (buildMetasolutionStep_lt_succ hp hα n).2
  have hh_ioo : ∀ n, hSeq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨(step n).h_mem.2, (step n).h_mem.1.2⟩
  have hlam_ioo : ∀ n, lamSeq n ∈ Set.Ioo (0 : ℝ) (Real.pi ^ 2) := fun n ↦
    ⟨(step n).lam_mem.2, (step n).lam_mem.1.2⟩
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hh_tend : Tendsto hSeq atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hinv_zero) tendsto_const_nhds
      (fun n ↦ (step n).h_mem.1.1.le) (fun n ↦ (step n).h_mem.1.2.le)
  have hlam_tend : Tendsto lamSeq atTop (𝓝 (Real.pi ^ 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hinv_zero) tendsto_const_nhds
      (fun n ↦ (step n).lam_mem.1.1.le) (fun n ↦ (step n).lam_mem.1.2.le)
  have hnorm : ∀ n, ‖symmPosSol p (lamSeq n) (hSeq n)‖ = α := fun n ↦ (step n).norm_eq
  have hmem_comp : ∀ n,
      (lamSeq n, symmPosSol p (lamSeq n) (hSeq n)) ∈ symmPosSolComponent p (hSeq n) := fun n ↦ by
    rw [symmPosSolComponent_eq_image_Iic hp ⟨(hh_ioo n).1.le, (hh_ioo n).2⟩]
    exact ⟨lamSeq n, (hlam_ioo n).2.le, rfl⟩
  have hmem_one : (Real.pi ^ 2, α • sinPiC0) ∈ posSolComponent p 1 := by
    rw [posSolComponent_one_eq hp]
    exact ⟨rfl, α, hα.le, rfl⟩
  have hc1_tend : Tendsto (fun n ↦ symmPosSolC1 p (lamSeq n) (hSeq n)) atTop
      (𝓝 (α • sinPiC1)) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    let τ : ℕ → ℕ := fun m ↦ Nat.recOn m (hbad 0).choose
      fun _ prev_idx ↦ (hbad (prev_idx + 1)).choose
    have hτ_strict : StrictMono τ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_succ_le (hbad (τ m + 1)).choose_spec.1
    have hτ_dist : ∀ m, ε ≤ dist (symmPosSolC1 p (lamSeq (τ m)) (hSeq (τ m))) (α • sinPiC1) := by
      intro m
      cases m with
      | zero => exact (hbad 0).choose_spec.2
      | succ m => exact (hbad (τ m + 1)).choose_spec.2
    obtain ⟨σ, _, hsub_tend⟩ := exists_subseq_tendsto_sinPiC1 hp hα
      (fun m ↦ hh_ioo (τ m)) (fun m ↦ hlam_ioo (τ m))
      (hh_tend.comp hτ_strict.tendsto_atTop) (hlam_tend.comp hτ_strict.tendsto_atTop)
      (fun m ↦ hnorm (τ m))
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub_tend ε hε
    exact lt_irrefl _ ((hτ_dist (σ K)).trans_lt (hK K le_rfl))
  have hc0_tend : Tendsto (fun n ↦ symmPosSol p (lamSeq n) (hSeq n)) atTop
      (𝓝 (α • sinPiC0)) := by
    have hmap := (toC0CLM.continuous.tendsto (α • sinPiC1)).comp hc1_tend
    rw [map_smul, toC0CLM_sinPiC1] at hmap
    exact hmap.congr fun n ↦ toC0CLM_symmPosSolC1 p (lamSeq n) (hSeq n)
  exact ⟨hSeq, lamSeq, hh_strict, hh_ioo, hlam_strict, hlam_ioo, hh_tend, hlam_tend, hnorm,
    hmem_comp, hmem_one, hc1_tend, hc0_tend⟩

/-- Concrete non-vacuity witness for metasolution perturbation at `p = 3` and `α = 2`. -/
theorem exists_metasolution_perturbation_witness :
    ((Real.pi ^ 2 : ℝ), (2 : ℝ) • sinPiC0) ∈ posSolComponent 3 1 ∧
      ∃ (hSeq lamSeq : ℕ → ℝ),
        StrictMono hSeq ∧
        (∀ n, hSeq n ∈ Set.Ioo (0 : ℝ) 1) ∧
        StrictMono lamSeq ∧
        (∀ n, lamSeq n ∈ Set.Ioo (0 : ℝ) (Real.pi ^ 2)) ∧
        Tendsto hSeq atTop (𝓝 1) ∧
        Tendsto lamSeq atTop (𝓝 (Real.pi ^ 2)) ∧
        (∀ n, ‖symmPosSol 3 (lamSeq n) (hSeq n)‖ = 2) ∧
        Tendsto (fun n ↦ symmPosSolC1 3 (lamSeq n) (hSeq n)) atTop (𝓝 ((2 : ℝ) • sinPiC1)) := by
  obtain ⟨hSeq, lamSeq, hh_s, hh_mem, hl_s, hl_mem, hh_t, hl_t, hnorm, _, hmem_one, hc1, _⟩ :=
    exists_metasolution_perturbation_sequences (p := 3) (α := 2) (by norm_num) (by norm_num)
  exact ⟨hmem_one, hSeq, lamSeq, hh_s, hh_mem, hl_s, hl_mem, hh_t, hl_t, hnorm, hc1⟩

end Papers.arxiv_2505_00431

end
