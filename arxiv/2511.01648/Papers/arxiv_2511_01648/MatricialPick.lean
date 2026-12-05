module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import «Papers».arxiv_2511_01648.«SchurLFT»

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positivity of the Matricial Szegő–Pick Kernel

This module proves under standard Lean axioms that for every matricial Schur function
$F \in \mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$, the Szegő-weighted defect kernel
$(p, q) \mapsto \left\langle v_q, \frac{I_k - F(\mu_q)^* F(\lambda_p)}{1 - \bar{\mu}_q \lambda_p}
v_p \right\rangle_{\mathbb{C}^k}$ is positive semidefinite (`matricialPick_quadratic_nonneg`), via
Hardy space reproducing kernels, Toeplitz multipliers, and Fatou radial boundary limits. This
positivity underlies Section 3 (`isAnalyticKernel_upperKernel3`) of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648v1`).

## Main declarations

- `matricialPick_quadratic_nonneg`: quadratic positivity of the matricial Szegő–Pick kernel for any
  $F \in \mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$.

## Source correspondence

- `Rich_Structure-2.tex`, Section 3 (`\label{eq9}`,
  Propositions 3.1–3.4).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

section MatricialPickKernel

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private def radialSeqAK (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeqAK_pos (n : ℕ) : 0 < radialSeqAK n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeqAK]; linarith

private lemma radialSeqAK_lt_one (n : ℕ) : radialSeqAK n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeqAK : Tendsto radialSeqAK atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeqAK_nhdsLT : Tendsto radialSeqAK atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeqAK
    (Eventually.of_forall radialSeqAK_lt_one)

private def matricialSchurConj {k : ℕ} (F : MatricialSchur k) : MatricialSchur k where
  toFun := fun w ↦ (F (starRingEnd ℂ w))ᴴ
  differentiableOn' := by
    have h : DifferentiableOn ℂ (fun (w : ℂ) (i j : Fin k) ↦
        starRingEnd ℂ (F (starRingEnd ℂ w) j i)) unitDisc := by
      rw [differentiableOn_pi]
      intro i
      rw [differentiableOn_pi]
      intro j w hw
      have hstar_w : star w ∈ unitDisc := by
        simpa [unitDisc, Complex.norm_conj] using hw
      have hF_at : DifferentiableAt ℂ (fun z ↦ F z j i) (star w) :=
        (F.entry_differentiableOn j i).differentiableAt (isOpen_unitDisc.mem_nhds hstar_w)
      have hslope : Tendsto (fun t : ℂ ↦
            t⁻¹ • (star (F (star (w + t)) j i) - star (F (star w) j i)))
          (𝓝[≠] 0) (𝓝 (star (deriv (fun z ↦ F z j i) (star w)))) := by
        have h0 := hF_at.hasDerivAt.tendsto_slope_zero
        have h1 : Tendsto (fun t : ℂ ↦
              star ((star t)⁻¹ • (F (star w + star t) j i - F (star w) j i)))
            (𝓝[≠] 0) (𝓝 (star (deriv (fun z ↦ F z j i) (star w)))) := by
          refine (Complex.continuous_conj.tendsto _).comp (h0.comp ?_)
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
              (by simp)) ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact fun h ↦ ht (by simpa using congrArg (starRingEnd ℂ) h)
        refine h1.congr fun t ↦ ?_
        simp only [smul_eq_mul, star_sub, star_mul', star_inv₀, map_add, RCLike.star_def,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hderiv : HasDerivAt (fun z ↦ star (F (star z) j i))
          (star (deriv (fun z ↦ F z j i) (star w))) w :=
        hasDerivAt_iff_tendsto_slope_zero.mpr hslope
      simpa [RCLike.star_def] using hderiv.differentiableAt.differentiableWithinAt
    exact h
  norm_le_one' := fun w hw ↦ by
    have hstar_w : starRingEnd ℂ w ∈ unitDisc := by
      simpa [unitDisc, Complex.norm_conj] using hw
    rw [Matrix.l2_opNorm_conjTranspose]
    exact F.norm_le_one hstar_w

private lemma exists_multiplier_of_hInfty_ak
    (F : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ∃ a : LinfT, a ∈ TauCeti.hardyMultiplierAlgebra ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction w =
          Complex.bcfZeroExtend F.1 w) ∧
      ((a : UnitAddCircle → ℂ) =ᵐ[μT] Complex.radialBoundaryValue F) := by
  have hmem : MemLp (Complex.radialBoundaryValue F) ∞ μT := memLp_top_of_bound
    (haar_vol ▸ (Complex.integrable_radialBoundaryValue_hInfty F).aestronglyMeasurable)
    ‖F‖ (Eventually.of_forall (Complex.norm_radialBoundaryValue_le_norm F))
  let a := hmem.toLp (Complex.radialBoundaryValue F)
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend F).1
    (fun w _ ↦ Complex.norm_bcfZeroExtend_le_norm F w)
    radialSeqAK_pos radialSeqAK_lt_one tendsto_radialSeqAK (a := a) (by
      filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty F, hmem.coeFn_toLp]
        with t ⟨L, hL⟩ ha
      rw [ha, hL.radialBoundaryValue_eq]
      exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp tendsto_radialSeqAK_nhdsLT)
  exact ⟨a, hspec.1, hspec.2, hmem.coeFn_toLp⟩

/-- Matricial Szegő–Pick kernel positivity: for any $k \in \mathbb{N}$, $F \in
\mathcal{S}_1(\mathbb{C}^k, \mathbb{C}^k)$, $n \in \mathbb{N}$, $\lambda : \mathrm{Fin}\, n \to
\mathbb{D}$, and $v : \mathrm{Fin}\, n \to \mathbb{C}^k$,
$$0 \le \mathrm{Re} \sum_{a, b = 1}^n
\left\langle v_a, \frac{I_k - F(\lambda_a)^* F(\lambda_b)}{1 - \bar{\lambda}_a \lambda_b}
v_b \right\rangle_{\mathbb{C}^k}.$$ -/
theorem matricialPick_quadratic_nonneg {k : ℕ} (F : MatricialSchur k) {n : ℕ}
    (lam : Fin n → unitDisc) (v : Fin n → Fin k → ℂ) :
    0 ≤ (∑ a : Fin n, ∑ b : Fin n,
      (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ *
        dotProduct (star (v a)) ((1 - (F (lam a).1)ᴴ * F (lam b).1) *ᵥ v b)).re := by
  let G : MatricialSchur k := matricialSchurConj F
  have h_mult : ∀ i j : Fin k, ∃ a : LinfT, a ∈ TauCeti.hardyMultiplierAlgebra ∧
      (∀ w ∈ unitDisc,
        (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction w = G w i j) ∧
      (∀ᵐ t : UnitAddCircle ∂μT,
        Tendsto (fun r : ℝ ↦ G ((r : ℂ) * toC t) i j) (𝓝[<] (1 : ℝ)) (𝓝 (a t))) := by
    intro i j
    let g_bh : Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (fun w ↦ G w i j) :=
      ⟨G.entry_differentiableOn i j, 1, zero_le_one, fun _ hw ↦ G.norm_entry_le_one hw i j⟩
    let g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg g_bh
    obtain ⟨a, ha_mem, ha_disk, ha_bd⟩ := exists_multiplier_of_hInfty_ak g
    refine ⟨a, ha_mem, fun w hw ↦ ?_, ?_⟩
    · have hw' : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitDisc_iff.mp hw)
      rw [ha_disk w hw', Complex.bcfZeroExtend_of_mem _ hw',
        Complex.coe_toHInftyBanachAlg_apply g_bh ⟨w, hw'⟩]
    · filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty g, ha_bd] with t ⟨L, hL⟩ ha
      rw [ha, hL.radialBoundaryValue_eq]
      refine (Complex.hasRadialBoundaryLimitAt_iff.mp hL).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hmem : (r : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr0.le]
        exact hr1
      rw [Complex.bcfZeroExtend_of_mem _ hmem, Complex.coe_toHInftyBanachAlg_apply g_bh ⟨_, hmem⟩]
  choose sym hsym_mem hsym_disk hsym_rad using h_mult
  let Hk := PiLp 2 (fun _ : Fin k ↦ TauCeti.HardySpace)
  let T_lin : Hk →ₗ[ℂ] Hk :=
    { toFun := fun f ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)
      map_add' := fun f g ↦ by
        apply PiLp.ext; intro i
        change ∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j + g j) =
          (∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)) +
            (∑ j : Fin k, TauCeti.toeplitz (sym i j) (g j))
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        apply PiLp.ext; intro i
        change ∑ j : Fin k, TauCeti.toeplitz (sym i j) (c • f j) =
          c • ∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)
        simp [map_smul, Finset.smul_sum] }
  have tendsto_sum_univ {α : Type} {l : Filter α} (g : Fin k → α → ℂ) (L : Fin k → ℂ)
      (hg : ∀ i, Tendsto (g i) l (𝓝 (L i))) :
      Tendsto (fun x ↦ ∑ i : Fin k, g i x) l (𝓝 (∑ i : Fin k, L i)) := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a).add ih
  have tendsto_sum_univ_real {α : Type} {l : Filter α} (g : Fin k → α → ℝ) (L : Fin k → ℝ)
      (hg : ∀ i, Tendsto (g i) l (𝓝 (L i))) :
      Tendsto (fun x ↦ ∑ i : Fin k, g i x) l (𝓝 (∑ i : Fin k, L i)) := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a).add ih
  have integrable_sum_univ {g : Fin k → UnitAddCircle → ℝ}
      (hg : ∀ i, Integrable (g i) μT) :
      Integrable (fun t ↦ ∑ i : Fin k, g i t) μT := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a).add ih
  have integral_sum_univ {g : Fin k → UnitAddCircle → ℝ}
      (hg : ∀ i, Integrable (g i) μT) :
      (∫ t, ∑ i : Fin k, g i t ∂μT) = ∑ i : Fin k, ∫ t, g i t ∂μT := by
    have hgen : ∀ s : Finset (Fin k), Integrable (fun t ↦ ∑ i ∈ s, g i t) μT ∧
        (∫ t, ∑ i ∈ s, g i t ∂μT) = ∑ i ∈ s, ∫ t, g i t ∂μT := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hg a).add ih.1, (integral_add (hg a) ih.1).trans (by rw [ih.2])⟩
    exact (hgen Finset.univ).2
  have hT_bound : ∀ f : Hk, ‖T_lin f‖ ≤ ‖f‖ := fun f ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hnorm_lhs : ‖T_lin f‖ ^ 2 =
        ∑ i : Fin k, ∫ t : UnitAddCircle,
          ‖(((∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)) : TauCeti.HardySpace) : L2T) t‖ ^ 2
            ∂μT := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)‖ ^ 2 = _
      rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
    have hnorm_rhs : ‖f‖ ^ 2 =
        ∑ j : Fin k, ∫ t : UnitAddCircle, ‖((f j : TauCeti.HardySpace) : L2T) t‖ ^ 2 ∂μT := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
    have h_ae_coord : ∀ i : Fin k, ∀ᵐ t : UnitAddCircle ∂μT,
        (((∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)) : TauCeti.HardySpace) : L2T) t =
          ∑ j : Fin k, sym i j t * ((f j : TauCeti.HardySpace) : L2T) t := by
      intro i
      have hsum_coe : (((∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)) : TauCeti.HardySpace) :
          L2T) = ∑ j : Fin k, ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) : L2T) := by
        simp only [Submodule.coe_sum]
      have h_each : ∀ j : Fin k, ∀ᵐ t : UnitAddCircle ∂μT,
          ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) : L2T) t =
            sym i j t * ((f j : TauCeti.HardySpace) : L2T) t := fun j ↦ by
        rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hsym_mem i j) (f j)]
        exact (Lp.multiplicationOperator_ae (sym i j) _).mono fun t ht ↦ by
          dsimp only at ht
          rw [ht, smul_eq_mul]
      have h_finset : ∀ᵐ t : UnitAddCircle ∂μT,
          (∑ j : Fin k, ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) : L2T) t) =
            ∑ j : Fin k, sym i j t * ((f j : TauCeti.HardySpace) : L2T) t :=
        (ae_all_iff.mpr h_each).mono fun t ht ↦ Finset.sum_congr rfl fun j _ ↦ ht j
      have hcoe_fn : ((∑ j : Fin k, ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) :
          L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ ∑ j : Fin k,
            ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) : L2T) t := by
        clear h_each h_finset
        have hgen : ∀ s : Finset (Fin k),
            ((∑ j ∈ s, ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) :
                L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
              fun t ↦ ∑ j ∈ s,
                ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) : L2T) t := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 μT
          | @insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            filter_upwards [Lp.coeFn_add
              ((TauCeti.toeplitz (sym i j) (f j) : TauCeti.HardySpace) : L2T)
              (∑ j' ∈ s, ((TauCeti.toeplitz (sym i j') (f j') : TauCeti.HardySpace) : L2T)),
              ih] with t hadd hih
            rw [hadd, Pi.add_apply, hih]
        exact hgen Finset.univ
      filter_upwards [hcoe_fn, h_finset] with t ht1 ht2
      rw [hsum_coe, ht1, ht2]
    have h_ae_rad : ∀ᵐ t : UnitAddCircle ∂μT,
        ∀ i j : Fin k,
          Tendsto (fun r : ℝ ↦ G ((r : ℂ) * toC t) i j) (𝓝[<] (1 : ℝ)) (𝓝 (sym i j t)) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsym_rad i j
    have h_ae_all : ∀ᵐ t : UnitAddCircle ∂μT,
        ∑ i : Fin k, ‖(((∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)) :
            TauCeti.HardySpace) : L2T) t‖ ^ 2 ≤
          ∑ j : Fin k, ‖((f j : TauCeti.HardySpace) : L2T) t‖ ^ 2 := by
      filter_upwards [ae_all_iff.mpr h_ae_coord, h_ae_rad] with t hcoord hrad
      have hcoord_eq : ∑ i : Fin k, ‖(((∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)) :
            TauCeti.HardySpace) : L2T) t‖ ^ 2 =
          ∑ i : Fin k, ‖∑ j : Fin k, sym i j t * ((f j : TauCeti.HardySpace) : L2T) t‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      rw [hcoord_eq]
      let u : EuclideanSpace ℂ (Fin k) :=
        WithLp.toLp 2 fun j ↦ ((f j : TauCeti.HardySpace) : L2T) t
      have hlim : Tendsto (fun r : ℝ ↦ ∑ i : Fin k, ‖∑ j : Fin k,
            G ((r : ℂ) * toC t) i j * u.ofLp j‖ ^ 2)
          (𝓝[<] (1 : ℝ))
          (𝓝 (∑ i : Fin k, ‖∑ j : Fin k, sym i j t * u.ofLp j‖ ^ 2)) :=
        tendsto_sum_univ_real
          (fun (i : Fin k) (r : ℝ) ↦ ‖∑ j : Fin k, G ((r : ℂ) * toC t) i j * u.ofLp j‖ ^ 2)
          (fun i ↦ ‖∑ j : Fin k, sym i j t * u.ofLp j‖ ^ 2)
          fun i ↦ ((tendsto_sum_univ (fun (j : Fin k) (r : ℝ) ↦ G ((r : ℂ) * toC t) i j * u.ofLp j)
            (fun j ↦ sym i j t * u.ofLp j)
            fun j ↦ (hrad i j).mul tendsto_const_nhds).norm).pow 2
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hmem : (r : ℂ) * toC t ∈ unitDisc := by
        rw [mem_unitDisc_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr0.le]
        exact hr1
      have hG := G.norm_le_one hmem
      rw [Matrix.cstar_norm_def] at hG
      have hAu : ‖(Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (G ((r : ℂ) * toC t))) u‖ ^ 2 ≤
          ‖u‖ ^ 2 := by
        calc ‖(Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (G ((r : ℂ) * toC t))) u‖ ^ 2
            ≤ (‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) (G ((r : ℂ) * toC t))‖ * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ u) 2
          _ ≤ (1 * ‖u‖) ^ 2 := by
              gcongr
          _ = ‖u‖ ^ 2 := by rw [one_mul]
      simpa only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
        dotProduct] using hAu
    have hint_lhs : Integrable (fun t : UnitAddCircle ↦
        ∑ i : Fin k, ‖(((∑ j : Fin k, TauCeti.toeplitz (sym i j) (f j)) :
          TauCeti.HardySpace) : L2T) t‖ ^ 2) μT :=
      integrable_sum_univ fun i ↦ (Lp.memLp _).norm.integrable_sq
    have hint_rhs : Integrable (fun t : UnitAddCircle ↦
        ∑ j : Fin k, ‖((f j : TauCeti.HardySpace) : L2T) t‖ ^ 2) μT :=
      integrable_sum_univ fun j ↦ (Lp.memLp _).norm.integrable_sq
    rw [hnorm_lhs, hnorm_rhs,
      ← integral_sum_univ fun i ↦ (Lp.memLp _).norm.integrable_sq,
      ← integral_sum_univ fun j ↦ (Lp.memLp _).norm.integrable_sq]
    exact integral_mono_ae hint_lhs hint_rhs h_ae_all
  let T : Hk →L[ℂ] Hk := T_lin.mkContinuous 1 fun f ↦ (hT_bound f).trans_eq (one_mul _).symm
  have hT_adj_norm : ‖ContinuousLinearMap.adjoint T‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  let basisKer (w : Metric.ball (0 : ℂ) 1) (i : Fin k) : Hk :=
    WithLp.toLp 2 (Pi.single i (TauCeti.HardySpace.reproducingKernel w))
  have hT_adj_apply : ∀ (w : Metric.ball (0 : ℂ) 1) (i : Fin k),
      ContinuousLinearMap.adjoint T (basisKer w i) =
        WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (G w.1 i j) •
          TauCeti.HardySpace.reproducingKernel w) := fun w i ↦ by
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hL : ⟪basisKer w i, T f⟫_ℂ = ∑ j : Fin k, G w.1 i j * (f j).diskFunction w.1 := by
      rw [PiLp.inner_apply]
      change ∑ r : Fin k, ⟪(basisKer w i).ofLp r,
          ∑ j : Fin k, TauCeti.toeplitz (sym r j) (f j)⟫_ℂ = _
      have hsingle : ∀ r : Fin k,
          ⟪(basisKer w i).ofLp r, ∑ j : Fin k, TauCeti.toeplitz (sym r j) (f j)⟫_ℂ =
            if r = i then ∑ j : Fin k, G w.1 i j * (f j).diskFunction w.1 else 0 := fun r ↦ by
        by_cases hri : r = i
        · subst hri
          simp only [basisKer, Pi.single_eq_same, ↓reduceIte, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TauCeti.HardySpace.inner_reproducingKernel w (TauCeti.toeplitz (sym r j) (f j)),
            TauCeti.diskFunction_toeplitz_apply (hsym_mem r j) (f j) (mem_ball_zero_iff.mp w.2),
            hsym_disk r j w.1 (mem_unitDisc_iff.mpr (mem_ball_zero_iff.mp w.2))]
        · simp only [basisKer, Pi.single_eq_of_ne hri, inner_zero_left, hri, ↓reduceIte]
      simp [hsingle]
    have hR : ⟪WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (G w.1 i j) •
          TauCeti.HardySpace.reproducingKernel w), f⟫_ℂ =
        ∑ j : Fin k, G w.1 i j * (f j).diskFunction w.1 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪starRingEnd ℂ (G w.1 i j) • TauCeti.HardySpace.reproducingKernel w, f j⟫_ℂ = _
      rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
        TauCeti.HardySpace.inner_reproducingKernel]
    exact hL.trans hR.symm
  have hstar_mem : ∀ a : Fin n, starRingEnd ℂ (lam a).1 ∈ Metric.ball (0 : ℂ) 1 := fun a ↦ by
    simpa [unitDisc, Complex.norm_conj] using (lam a).2
  let kerVec : Fin n → Hk := fun a ↦
    ∑ i : Fin k, v a i • basisKer ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩ i
  let Φ : Hk := ∑ a : Fin n, kerVec a
  have h_ineq : 0 ≤ ‖Φ‖ ^ 2 - ‖ContinuousLinearMap.adjoint T Φ‖ ^ 2 := by
    have hle : ‖ContinuousLinearMap.adjoint T Φ‖ ≤ ‖Φ‖ :=
      (ContinuousLinearMap.le_opNorm _ Φ).trans
        (by simpa using mul_le_mul_of_nonneg_right hT_adj_norm (norm_nonneg Φ))
    nlinarith [norm_nonneg Φ, norm_nonneg (ContinuousLinearMap.adjoint T Φ)]
  have hker_inner : ∀ a b : Fin n,
      ⟪kerVec a, kerVec b⟫_ℂ =
        (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ * dotProduct (star (v a)) (v b) := by
    intro a b
    have hker_ab :
        ⟪TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩,
          TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam b).1, hstar_mem b⟩⟫_ℂ =
          (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ := by
      have hka := TauCeti.HardySpace.diskFunction_reproducingKernel
        ⟨starRingEnd ℂ (lam b).1, hstar_mem b⟩ (mem_ball_zero_iff.mp (hstar_mem a))
      rw [TauCeti.HardySpace.inner_reproducingKernel]
      exact hka.trans (by simp [mul_comm])
    simp only [kerVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right, basisKer]
    have hcoord : ∀ i j : Fin k,
        ⟪WithLp.toLp 2 (Pi.single i (TauCeti.HardySpace.reproducingKernel
              ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩) : Fin k → TauCeti.HardySpace),
            WithLp.toLp 2 (Pi.single j (TauCeti.HardySpace.reproducingKernel
              ⟨starRingEnd ℂ (lam b).1, hstar_mem b⟩) : Fin k → TauCeti.HardySpace)⟫_ℂ =
          if i = j then (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ else 0 := fun i j ↦ by
      rw [PiLp.inner_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [Pi.single_eq_of_ne hri])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [Pi.single_eq_same, hker_ab]
      · rw [Finset.sum_eq_zero fun r _ ↦ by
          by_cases hri : r = i
          · subst hri; simp [Pi.single_eq_of_ne hij]
          · simp [Pi.single_eq_of_ne hri]]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hij).symm
    simp only [hcoord, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, RCLike.star_def]; ring
  have hTker_apply : ∀ a : Fin n,
      ContinuousLinearMap.adjoint T (kerVec a) =
        WithLp.toLp 2 (fun j ↦ (F (lam a).1 *ᵥ v a) j •
          TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩) := by
    intro a
    refine ext_inner_right ℂ fun f ↦ ?_
    have hL : ⟪ContinuousLinearMap.adjoint T (kerVec a), f⟫_ℂ =
        ∑ i : Fin k, ∑ j : Fin k, star (v a i) *
          (G (starRingEnd ℂ (lam a).1) i j *
            ⟪TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩,
              f.ofLp j⟫_ℂ) := by
      simp only [kerVec, map_sum, map_smul, hT_adj_apply, sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change star (v a i) * ⟪starRingEnd ℂ (G (starRingEnd ℂ (lam a).1) i j) •
          TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩,
          f.ofLp j⟫_ℂ = _
      rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hR : ⟪WithLp.toLp 2 (fun j ↦ (F (lam a).1 *ᵥ v a) j •
            TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩), f⟫_ℂ =
        ∑ j : Fin k, ∑ i : Fin k, star (v a i) *
          (G (starRingEnd ℂ (lam a).1) i j *
            ⟪TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩,
              f.ofLp j⟫_ℂ) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪(F (lam a).1 *ᵥ v a) j •
          TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩,
          f.ofLp j⟫_ℂ = _
      rw [inner_smul_left]
      simp only [Matrix.mulVec, dotProduct, G, matricialSchurConj, Matrix.conjTranspose_apply,
        map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.star_def]; ring
    rw [hL, hR, Finset.sum_comm]
  have hTker_inner : ∀ a b : Fin n,
      ⟪ContinuousLinearMap.adjoint T (kerVec a), ContinuousLinearMap.adjoint T (kerVec b)⟫_ℂ =
        (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ *
          dotProduct (star (v a)) (((F (lam a).1)ᴴ * F (lam b).1) *ᵥ v b) := by
    intro a b
    rw [hTker_apply a, hTker_apply b, PiLp.inner_apply]
    have hker_ab :
        ⟪TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩,
          TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam b).1, hstar_mem b⟩⟫_ℂ =
          (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ := by
      have hka := TauCeti.HardySpace.diskFunction_reproducingKernel
        ⟨starRingEnd ℂ (lam b).1, hstar_mem b⟩ (mem_ball_zero_iff.mp (hstar_mem a))
      rw [TauCeti.HardySpace.inner_reproducingKernel]
      exact hka.trans (by simp [mul_comm])
    have hsum : (∑ i : Fin k,
          ⟪(F (lam a).1 *ᵥ v a) i •
              TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam a).1, hstar_mem a⟩,
            (F (lam b).1 *ᵥ v b) i •
              TauCeti.HardySpace.reproducingKernel ⟨starRingEnd ℂ (lam b).1, hstar_mem b⟩⟫_ℂ) =
        (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ *
          dotProduct (star (F (lam a).1 *ᵥ v a)) (F (lam b).1 *ᵥ v b) := by
      simp_rw [inner_smul_left, inner_smul_right, hker_ab]
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, RCLike.star_def]; ring
    rw [hsum]
    congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  have hPhi_sq : ‖Φ‖ ^ 2 = (∑ a : Fin n, ∑ b : Fin n, ⟪kerVec a, kerVec b⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [Φ, sum_inner, inner_sum, RCLike.re_to_complex, Complex.re_sum]
    rw [Finset.sum_comm]
  have hTPhi_sq : ‖ContinuousLinearMap.adjoint T Φ‖ ^ 2 =
      (∑ a : Fin n, ∑ b : Fin n,
        ⟪ContinuousLinearMap.adjoint T (kerVec a),
          ContinuousLinearMap.adjoint T (kerVec b)⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [Φ, map_sum, sum_inner, inner_sum, RCLike.re_to_complex, Complex.re_sum]
    rw [Finset.sum_comm]
  have hdiff_eq : (∑ a : Fin n, ∑ b : Fin n,
        (1 - starRingEnd ℂ (lam a).1 * (lam b).1)⁻¹ *
          dotProduct (star (v a)) ((1 - (F (lam a).1)ᴴ * F (lam b).1) *ᵥ v b)).re =
      ‖Φ‖ ^ 2 - ‖ContinuousLinearMap.adjoint T Φ‖ ^ 2 := by
    rw [hPhi_sq, hTPhi_sq, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hker_inner a b, hTker_inner a b, ← mul_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub]
  rw [hdiff_eq]
  exact h_ineq

end MatricialPickKernel

end Papers.arxiv_2511_01648
