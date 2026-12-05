module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic
public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ConvexEntropySymmetrizer
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Local Well-Posedness of the Two-Layer Cauchy Problem in $H^s(\mathbb{R})$ (`s > 3/2`)

This module formalizes Section 4.3 (`arXiv:2502.17205v2`, `main.tex:1146–1147`) of Rahul Barthwal
and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a perfectly soluble
anti-surfactant* (`arXiv:2502.17205v2`, DOI `10.1137/25m1736992`).

Combining the strictly convex entropy pair $(\bar E, \bar Q^*)$ and Friedrichs symmetrizers
$(A_0, A_1)$ from `ConvexEntropySymmetrizer.lean` with the Kato–Majda quasilinear local
well-posedness theory (`TauCeti.katoMajda_quasilinear_symmetricHyperbolic` in dimension $d = 1$
with $M = 4$ components),
every initial perturbation in $H^s(\mathbb{R})$ ($s > 3/2$) around any background state
$\bar{\mathbf{U}} \in \mathcal{U}$ whose total profile lies in $\mathcal{U}$ admits a unique
maximal classical solution $\mathbf{U} \in C^1([0, T^*) \times \mathbb{R}, \mathcal{U})$ satisfying
both the quasilinear system $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ and the
conservative system $\mathbf{U}_t + \mathbf{F}(\mathbf{U})_x = 0$ pointwise, together with the
Kato–Majda blow-up/continuation criterion.

## Main declarations

* `xCoordCLM`, `reState`, `shiftedDomain`, `shiftedA0`, `shiftedA1`, `shiftedA`: canonical
  1D coordinate embedding $\mathbb{R} \hookrightarrow \mathbb{R}^1$ and shifted complexified
  Friedrichs symmetrizers around a background state $\bar{\mathbf{U}} \in \mathcal{U}$.
* `isSmoothQuasilinearSymmetricHyperbolic_twoLayer`: verification that
  `(shiftedDomain Ubar, shiftedA0 Ubar, shiftedA Ubar, 0)` satisfies
  `TauCeti.IsSmoothQuasilinearSymmetricHyperbolic`.
* `local_wellposedness_cauchy_Hs`: existence, uniqueness on `[0, T')`, Kato–Majda continuation
  alternative, $\mathcal{U}$-invariance, $C^1$ regularity, and pointwise quasilinear and
  conservative PDE verification for $H^s(\mathbb{R})$ ($s > 3/2$) initial data.
* `exists_cauchy_Hs_initial_data_witness`: concrete non-constant smooth compactly supported
  Schwartz initial datum in $H^s(\mathbb{R})$ satisfying all hypotheses of
  `local_wellposedness_cauchy_Hs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix Filter Set
open scoped Topology ContDiff SchwartzMap BesselPotentialSpace

/-! ### 1D coordinate embedding and shifted Friedrichs symmetrizers -/

/-- Canonical isometric linear embedding $\mathbb{R} \to \mathbb{R}^1$ sending $x$ to
$x e_0$ in `TauCeti.CoordinateSpace 1`. -/
def xCoordCLM : ℝ →L[ℝ] TauCeti.CoordinateSpace 1 :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

@[simp] lemma xCoordCLM_apply (x : ℝ) :
    xCoordCLM x = x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  simp [xCoordCLM, ContinuousLinearMap.toSpanSingleton_apply]

/-- Physical state vector $\bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}) \in \mathbb{R}^4$
associated with a background state $\bar{\mathbf{U}}$ and complex perturbation
$\mathbf{w} \in \mathbb{C}^4$. -/
def reState (Ubar : State) (w : Fin 4 → ℂ) : State :=
  fun i ↦ Ubar i + (w i).re

@[simp] lemma reState_apply (Ubar : State) (w : Fin 4 → ℂ) (i : Fin 4) :
    reState Ubar w i = Ubar i + (w i).re := by unfold reState; rfl

private def reStateLinCLM : (Fin 4 → ℂ) →L[ℝ] State :=
  ContinuousLinearMap.pi fun i : Fin 4 ↦
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) i)

private lemma reState_eq_add_reStateLinCLM (Ubar : State) (w : Fin 4 → ℂ) :
    reState Ubar w = Ubar + reStateLinCLM w := by
  ext i; simp [reState_apply, reStateLinCLM]

/-- Open perturbation domain $\mathcal{O}_{\bar{\mathbf{U}}} \subseteq \mathbb{C}^4$ of states
$\mathbf{w}$ with $\bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}) \in \mathcal{U}$. -/
def shiftedDomain (Ubar : State) : Set (Fin 4 → ℂ) :=
  {w : Fin 4 → ℂ | InStateSpace (reState Ubar w)}

@[simp] lemma mem_shiftedDomain_iff {Ubar : State} {w : Fin 4 → ℂ} :
    w ∈ shiftedDomain Ubar ↔ InStateSpace (reState Ubar w) := by
  unfold shiftedDomain; rfl

/-- Complexified zeroth-order Friedrichs symmetrizer
$\mathcal{A}_0(\mathbf{w}) = H_{\bar E}(\bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}))$. -/
def shiftedA0 (Ubar : State) (w : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (symmetrizerA0 (reState Ubar w)).map Complex.ofReal

/-- Complexified first-order Friedrichs symmetrizer
$\mathcal{A}_1(\mathbf{w}) =
(H_{\bar E} \mathbf{DF})(\bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}))$. -/
def shiftedA1 (Ubar : State) (w : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (symmetrizerA1 (reState Ubar w)).map Complex.ofReal

/-- Direction-indexed first-order matrix family $\mathcal{A} : \mathrm{Fin}\,1 \to \mathbb{C}^4 \to
\mathbb{C}^{4 \times 4}$ for the 1D system. -/
def shiftedA (Ubar : State) : Fin 1 → (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
  fun _ ↦ shiftedA1 Ubar

@[simp] lemma shiftedA0_apply (Ubar : State) (w : Fin 4 → ℂ) (i j : Fin 4) :
    shiftedA0 Ubar w i j = ((symmetrizerA0 (reState Ubar w) i j : ℝ) : ℂ) := by
  unfold shiftedA0; rfl

@[simp] lemma shiftedA1_apply (Ubar : State) (w : Fin 4 → ℂ) (i j : Fin 4) :
    shiftedA1 Ubar w i j = ((symmetrizerA1 (reState Ubar w) i j : ℝ) : ℂ) := by
  unfold shiftedA1; rfl

@[simp] lemma shiftedA_apply (Ubar : State) (j : Fin 1) (w : Fin 4 → ℂ) :
    shiftedA Ubar j w = shiftedA1 Ubar w := by
  unfold shiftedA; rfl

private lemma isHermitian_map_ofReal {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofReal).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, hM.apply j i]

private lemma re_dotProduct_star_map_ofReal (M : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℂ) :
    (dotProduct (star v) ((M.map Complex.ofReal).mulVec v)).re =
      dotProduct (fun i ↦ (v i).re) (M *ᵥ (fun i ↦ (v i).re)) +
      dotProduct (fun i ↦ (v i).im) (M *ᵥ (fun i ↦ (v i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.im_sum,
    Matrix.map_apply, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]

private lemma contDiffOn_comp_reState {Ubar : State} {f : State → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {U : State | InStateSpace U}) :
    ContDiffOn ℝ ∞ (fun w : Fin 4 → ℂ ↦ (f (reState Ubar w) : ℂ)) (shiftedDomain Ubar) := by
  have hre : ContDiff ℝ ∞ (fun w : Fin 4 → ℂ ↦ reState Ubar w) := by
    have heq : (fun w : Fin 4 → ℂ ↦ reState Ubar w) = fun w ↦ Ubar + reStateLinCLM w :=
      funext (reState_eq_add_reStateLinCLM Ubar)
    rw [heq]
    exact contDiff_const.add reStateLinCLM.contDiff
  have hf' : ContDiffOn ℝ ∞ f {U : State | InStateSpace U} := hf
  have hcomp : ContDiffOn ℝ ∞ (f ∘ fun w : Fin 4 → ℂ ↦ reState Ubar w) (shiftedDomain Ubar) :=
    hf'.comp hre.contDiffOn (fun _ hw ↦ hw)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hcomp

/-- **Section 4.3 (smooth Friedrichs symmetric hyperbolic structure)**: for any background state
$\bar{\mathbf{U}} \in \mathcal{U}$, the shifted symmetrized two-layer system
`(shiftedDomain Ubar, shiftedA0 Ubar, shiftedA Ubar, 0)` satisfies
`TauCeti.IsSmoothQuasilinearSymmetricHyperbolic`. -/
theorem isSmoothQuasilinearSymmetricHyperbolic_twoLayer {Ubar : State} (hUbar : InStateSpace Ubar) :
    TauCeti.IsSmoothQuasilinearSymmetricHyperbolic
      (shiftedDomain Ubar) (shiftedA0 Ubar) (shiftedA Ubar) 0 := by
  rw [TauCeti.isSmoothQuasilinearSymmetricHyperbolic_iff]
  have hre_cont : Continuous (fun w : Fin 4 → ℂ ↦ reState Ubar w) :=
    continuous_const.add reStateLinCLM.continuous |>.congr (fun w ↦
      (reState_eq_add_reStateLinCLM Ubar w).symm)
  refine ⟨isOpen_inStateSpace.preimage hre_cont, ?_, ?_, ?_, contDiffOn_const, rfl, ?_⟩
  · rw [mem_shiftedDomain_iff, show reState Ubar 0 = Ubar by ext i; simp [reState_apply]]
    exact hUbar
  · intro α β
    exact contDiffOn_comp_reState (contDiffOn_symmetrizerA0 α β)
  · intro _ α β
    exact contDiffOn_comp_reState (contDiffOn_symmetrizerA1 α β)
  · intro w hw
    have hre : InStateSpace (reState Ubar w) := hw
    refine ⟨isHermitian_map_ofReal (symmetrizerA0_isSymm _),
      fun _ ↦ isHermitian_map_ofReal (symmetrizerA1_isSymm hre), fun v hv ↦ ?_⟩
    unfold shiftedA0
    rw [re_dotProduct_star_map_ofReal]
    have hpos : ∀ x : Fin 4 → ℝ, x ≠ 0 → 0 < dotProduct x (symmetrizerA0 (reState Ubar w) *ᵥ x) :=
      fun x hx ↦ by simpa only [star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp (symmetrizerA0_posDef hre)).2 hx
    by_cases hre0 : (fun i ↦ (v i).re) = 0
    · have him0 : (fun i ↦ (v i).im) ≠ 0 := by
        intro him
        apply hv
        ext i
        exact Complex.ext (congrFun hre0 i) (congrFun him i)
      have h1 : dotProduct (fun i ↦ (v i).re) (symmetrizerA0 (reState Ubar w) *ᵥ
          (fun i ↦ (v i).re)) = 0 := by
        rw [hre0, zero_dotProduct]
      linarith [hpos _ him0]
    · have h2 : 0 ≤ dotProduct (fun i ↦ (v i).im) (symmetrizerA0 (reState Ubar w) *ᵥ
          (fun i ↦ (v i).im)) := by
        by_cases him0 : (fun i ↦ (v i).im) = 0
        · rw [him0, zero_dotProduct]
        · exact (hpos _ him0).le
      linarith [hpos _ hre0]

/-! ### Compact range extraction and classical conservative PDE deduction -/

private lemma exists_compact_range_of_mem_shiftedDomain {Ubar : State} (hUbar : InStateSpace Ubar)
    {s : ℝ} (hs0 : (1 : ℝ) / 2 < s) (w₀ : Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ))
    (hw₀ : ∀ x, InStateSpace (reState Ubar (TauCeti.sobolevVectorRep (by linarith) w₀ x))) :
    ∃ K₀ : Set (Fin 4 → ℂ), IsCompact K₀ ∧ K₀ ⊆ shiftedDomain Ubar ∧
      ∀ x, TauCeti.sobolevVectorRep (by linarith) w₀ x ∈ K₀ := by
  have hs' : Module.finrank ℝ (TauCeti.CoordinateSpace 1) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  let f : TauCeti.CoordinateSpace 1 → Fin 4 → ℂ := TauCeti.sobolevVectorRep (by linarith) w₀
  let K₀ : Set (Fin 4 → ℂ) := Set.range f ∪ {0}
  have hf_eq : f = fun x α ↦ BesselPotentialSpace.toZeroAtInftyCLM hs' (w₀ α) x :=
    funext fun x ↦ funext fun α ↦ TauCeti.sobolevVectorRep_apply _ _ _ _
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact continuous_pi fun α ↦ (BesselPotentialSpace.toZeroAtInftyCLM hs' (w₀ α)).continuous
  have hf_van : Tendsto f (cocompact (TauCeti.CoordinateSpace 1)) (𝓝 0) := by
    rw [hf_eq, tendsto_pi_nhds]
    intro α
    simpa only [Pi.zero_apply] using
      ZeroAtInftyContinuousMapClass.zero_at_infty (BesselPotentialSpace.toZeroAtInftyCLM hs' (w₀ α))
  refine ⟨K₀, ?_, ?_, fun x ↦ Or.inl ⟨x, rfl⟩⟩
  · rw [isCompact_iff_isSeqCompact]
    intro u hu
    by_cases hzero : ∃ᶠ n in atTop, u n = 0
    · obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hzero
      refine ⟨0, Or.inr rfl, φ, hφ_mono, tendsto_const_nhds.congr'
        (Eventually.of_forall fun k ↦ (hφ_eq k).symm)⟩
    · have hne0 : ∀ᶠ n in atTop, u n ≠ 0 := Filter.not_frequently.mp hzero
      have hmem : ∀ᶠ n in atTop, ∃ x : TauCeti.CoordinateSpace 1, f x = u n := by
        filter_upwards [hne0] with n hn
        exact (hu n).resolve_right hn
      choose N hN using (Filter.eventually_atTop.mp hmem)
      let xseq : ℕ → TauCeti.CoordinateSpace 1 := fun n ↦
        if h : N ≤ n then (hN n h).choose else 0
      have hxseq : ∀ n ≥ N, f (xseq n) = u n := fun n hn ↦ by
        dsimp only [xseq]
        split_ifs with h
        · exact (hN n h).choose_spec
        · exact absurd hn h
      by_cases hbd : ∃ B : ℝ, ∃ᶠ n in atTop, ‖xseq n‖ ≤ B
      · obtain ⟨B, hfreq⟩ := hbd
        obtain ⟨ψ, hψ_mono, hx_bd⟩ := Filter.extraction_of_frequently_atTop hfreq
        have hmem_cb : ∀ m, xseq (ψ m) ∈ Metric.closedBall (0 : TauCeti.CoordinateSpace 1) B :=
          fun m ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx_bd m
        obtain ⟨x₀, -, θ, hθ_mono, hx_lim⟩ :=
          (isCompact_closedBall (0 : TauCeti.CoordinateSpace 1) B).tendsto_subseq hmem_cb
        refine ⟨f x₀, Or.inl ⟨x₀, rfl⟩, ψ ∘ θ, hψ_mono.comp hθ_mono, ?_⟩
        have hflim : Tendsto (fun m ↦ f (xseq (ψ (θ m)))) atTop (𝓝 (f x₀)) :=
          (hf_cont.tendsto x₀).comp hx_lim
        have hev : ∀ᶠ m in atTop, f (xseq (ψ (θ m))) = u (ψ (θ m)) := by
          obtain ⟨M, hM⟩ := (hψ_mono.comp hθ_mono).tendsto_atTop.eventually (eventually_ge_atTop N)
            |>.exists_forall_of_atTop
          filter_upwards [eventually_ge_atTop M] with m hm
          exact hxseq _ (hM m hm)
        exact hflim.congr' hev
      · push Not at hbd
        have hcocomp : Tendsto xseq atTop (cocompact (TauCeti.CoordinateSpace 1)) := by
          rw [tendsto_iff_forall_eventually_mem]
          intro S hS
          obtain ⟨Kc, hKc, hKc_sub⟩ := Filter.mem_cocompact.mp hS
          obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : TauCeti.CoordinateSpace 1)
          filter_upwards [hbd B] with n hn
          exact hKc_sub fun hmem ↦
            not_le_of_gt hn (by simpa [Metric.mem_closedBall, dist_zero_right] using hB hmem)
        refine ⟨0, Or.inr rfl, id, strictMono_id, ?_⟩
        have hflim : Tendsto (fun n ↦ f (xseq n)) atTop (𝓝 0) := hf_van.comp hcocomp
        exact hflim.congr' (Filter.eventually_atTop.mpr ⟨N, hxseq⟩)
  · rintro w (⟨x, rfl⟩ | rfl)
    · exact hw₀ x
    · rw [mem_shiftedDomain_iff, show reState Ubar 0 = Ubar by ext i; simp [reState_apply]]
      exact hUbar

private lemma hasDerivWithinAt_reState_time {Ubar : State} {Tstar : WithTop ℝ} {s : ℝ}
    (hs : (3 / 2 : ℝ) < s) {w : ℝ → Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ)}
    {dtw : ℝ → Fin 4 → H^{s - 1}(TauCeti.CoordinateSpace 1, ℂ)}
    (hpt : ∀ t ∈ TauCeti.quasilinearTimeDom Tstar, ∀ x,
      TauCeti.sobolevVectorRep (by linarith) (w t) x ∈ shiftedDomain Ubar ∧
      DifferentiableAt ℝ (TauCeti.sobolevVectorRep (by linarith) (w t)) x ∧
      ∀ α, HasDerivWithinAt (fun τ ↦ TauCeti.sobolevVectorRep (by linarith) (w τ) x α)
        (TauCeti.sobolevVectorRep (by linarith) (dtw t) x α)
        (TauCeti.quasilinearTimeDom Tstar) t)
    {t : ℝ} (ht : t ∈ TauCeti.quasilinearTimeDom Tstar) (x : ℝ) :
    HasDerivWithinAt
      (fun τ ↦ reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w τ) (xCoordCLM x)))
      (fun α ↦ (TauCeti.sobolevVectorRep (by linarith) (dtw t) (xCoordCLM x) α).re)
      (TauCeti.quasilinearTimeDom Tstar) t := by
  have hpi : HasDerivWithinAt
      (fun τ ↦ fun α ↦ Ubar α +
        (TauCeti.sobolevVectorRep (by linarith) (w τ) (xCoordCLM x) α).re)
      (fun α ↦ (TauCeti.sobolevVectorRep (by linarith) (dtw t) (xCoordCLM x) α).re)
      (TauCeti.quasilinearTimeDom Tstar) t := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    have hcomp : HasFDerivWithinAt
        (fun τ : ℝ ↦ fun α : Fin 4 ↦
          Ubar α + (TauCeti.sobolevVectorRep (by linarith) (w τ) (xCoordCLM x) α).re)
        (ContinuousLinearMap.pi fun α : Fin 4 ↦
          ContinuousLinearMap.toSpanSingleton ℝ
            (TauCeti.sobolevVectorRep (by linarith) (dtw t) (xCoordCLM x) α).re)
        (TauCeti.quasilinearTimeDom Tstar) t := by
      rw [hasFDerivWithinAt_pi]
      intro α
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
        ((hpt t ht (xCoordCLM x)).2.2 α)
      have hadd :=
        (hasDerivWithinAt_const t (TauCeti.quasilinearTimeDom Tstar) (Ubar α)).fun_add hre
      simpa only [zero_add, Complex.reCLM_apply, Function.comp_def] using
        hadd.hasFDerivWithinAt
    exact hcomp.congr_fderiv (by ext α; simp [ContinuousLinearMap.toSpanSingleton_apply])
  have heq : (fun τ ↦ reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w τ)
      (xCoordCLM x))) = fun τ α ↦ Ubar α +
        (TauCeti.sobolevVectorRep (by linarith) (w τ) (xCoordCLM x) α).re := by
    ext τ α; simp [reState_apply]
  rw [heq]; exact hpi

private lemma hasDerivAt_reState_space {Ubar : State} {s : ℝ} (hs : (3 / 2 : ℝ) < s)
    {wt : Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ)}
    (hd : ∀ x : TauCeti.CoordinateSpace 1,
      DifferentiableAt ℝ (TauCeti.sobolevVectorRep (by linarith) wt) x) (x : ℝ) :
    HasDerivAt
      (fun y ↦ reState Ubar (TauCeti.sobolevVectorRep (by linarith) wt (xCoordCLM y)))
      (fun α ↦ (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by linarith) wt y α)
        (xCoordCLM x) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).re) x := by
  have heq : (fun y ↦ reState Ubar (TauCeti.sobolevVectorRep (by linarith) wt (xCoordCLM y))) =
      fun y α ↦ Ubar α + (TauCeti.sobolevVectorRep (by linarith) wt (xCoordCLM y) α).re := by
    ext y α; simp [reState_apply]
  rw [heq, hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt
      (fun y : ℝ ↦ fun α : Fin 4 ↦
        Ubar α + (TauCeti.sobolevVectorRep (by linarith) wt (xCoordCLM y) α).re)
      (ContinuousLinearMap.pi fun α : Fin 4 ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by linarith) wt y α)
            (xCoordCLM x) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).re) x := by
    rw [hasFDerivAt_pi]
    intro α
    have hα : DifferentiableAt ℝ
        (fun y ↦ TauCeti.sobolevVectorRep (by linarith) wt y α) (xCoordCLM x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) α).differentiableAt.comp
        (xCoordCLM x) (hd (xCoordCLM x))
    have hxderiv : HasDerivAt xCoordCLM (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
      simpa only [xCoordCLM_apply, one_smul] using xCoordCLM.hasFDerivAt.hasDerivAt
    have hcomp := (Complex.reCLM.hasFDerivAt.comp (xCoordCLM x)
      hα.hasFDerivAt).comp_hasDerivAt x hxderiv
    have hadd := (hasDerivAt_const x (Ubar α)).fun_add hcomp
    simpa only [zero_add, Complex.reCLM_apply, ContinuousLinearMap.comp_apply,
      Function.comp_def] using hadd.hasFDerivAt
  exact hpi.congr_fderiv (by ext α; simp [ContinuousLinearMap.toSpanSingleton_apply])

/-- **Section 4.3 (Kato–Majda $H^s(\mathbb{R})$ local well-posedness, `main.tex:1146–1147`)**:
for any background state $\bar{\mathbf{U}} \in \mathcal{U}$, any Sobolev exponent $s > 3/2$, and
any initial perturbation $\mathbf{w}_0 \in H^s(\mathbb{R}, \mathbb{C})^4$ whose real physical
profile $\mathbf{U}_0(x) = \bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}_0(x))$ takes values
in $\mathcal{U}$ everywhere:
1. There exist a maximal lifespan $T^* \in (0, \infty]$ and a maximal classical $H^s$ solution
   $\mathbf{w}$ on $[0, T^*)$ of the symmetrized quasilinear system (`symmetrizerA0`,
   `symmetrizerA1`), unique on every $[0, T') \subseteq [0, T^*)$, obeying the Kato–Majda
   continuation dichotomy (`T* = ⊤` or compact escape from $\mathcal{U}$ or spatial-gradient
   blow-up).
2. The recovered physical profile
   $\mathbf{U}(t, x) = \bar{\mathbf{U}} + \mathrm{Re}(\mathbf{w}(t, x e_0))$ remains in
   $\mathcal{U}$ on $[0, T^*) \times \mathbb{R}$, is $C^1([0, T^*) \times \mathbb{R})$, matches
   $\mathbf{U}_0$ at $t = 0$, and satisfies both
   $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ and the conservative law
   $\mathbf{U}_t + \mathbf{F}(\mathbf{U})_x = 0$ pointwise. -/
theorem local_wellposedness_cauchy_Hs {Ubar : State} (hUbar : InStateSpace Ubar) {s : ℝ}
    (hs : (3 / 2 : ℝ) < s) (w₀ : Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ))
    (hw₀ : ∀ x, InStateSpace (reState Ubar (TauCeti.sobolevVectorRep (by linarith) w₀ x))) :
    ∃ (Tstar : WithTop ℝ) (w : ℝ → Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ)),
      (0 : WithTop ℝ) < Tstar ∧
      TauCeti.IsQuasilinearSymmetricHyperbolicSolution Tstar s
        (shiftedDomain Ubar) (shiftedA0 Ubar) (shiftedA Ubar) 0 w₀ w ∧
      (∀ T' : ℝ, 0 < T' → (T' : WithTop ℝ) ≤ Tstar →
        ∀ v : ℝ → Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ),
          TauCeti.IsQuasilinearSymmetricHyperbolicSolution (T' : WithTop ℝ) s
            (shiftedDomain Ubar) (shiftedA0 Ubar) (shiftedA Ubar) 0 w₀ v →
          ∀ t ∈ Ico 0 T', v t = w t) ∧
      (Tstar = ⊤ ∨
        (∀ K : Set (Fin 4 → ℂ), IsCompact K → K ⊆ shiftedDomain Ubar →
          ∃ t ∈ TauCeti.quasilinearTimeDom Tstar, ∃ x,
            TauCeti.sobolevVectorRep (by linarith) (w t) x ∉ K) ∨
        (∀ M_grad : ℝ, ∃ t ∈ TauCeti.quasilinearTimeDom Tstar, ∃ x,
          M_grad < ‖fderiv ℝ (TauCeti.sobolevVectorRep (by linarith) (w t)) x‖)) ∧
      let U_sol : ℝ → ℝ → State := fun t x ↦
        reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w t) (xCoordCLM x))
      let U₀_real : ℝ → State := fun x ↦
        reState Ubar (TauCeti.sobolevVectorRep (by linarith) w₀ (xCoordCLM x))
      (∀ t ∈ TauCeti.quasilinearTimeDom Tstar, ∀ x : ℝ, InStateSpace (U_sol t x)) ∧
      ContDiffOn ℝ 1 (Function.uncurry U_sol) (TauCeti.quasilinearTimeDom Tstar ×ˢ Set.univ) ∧
      U_sol 0 = U₀_real ∧
      ∀ t ∈ TauCeti.quasilinearTimeDom Tstar, ∀ x : ℝ, ∃ Ut Ux : State,
        HasDerivWithinAt (fun τ ↦ U_sol τ x) Ut (TauCeti.quasilinearTimeDom Tstar) t ∧
        HasDerivAt (fun y ↦ U_sol t y) Ux x ∧
        Ut + fluxJacobian (U_sol t x) *ᵥ Ux = 0 ∧
        Ut + deriv (fun y ↦ fluxVec (U_sol t y)) x = 0 := by
  have hSys := isSmoothQuasilinearSymmetricHyperbolic_twoLayer hUbar
  have hs1 : ((1 : ℕ) : ℝ) / 2 + 1 < s := by norm_num; linarith
  obtain ⟨K₀, hK₀, hK₀_sub, hw₀_K₀⟩ :=
    exists_compact_range_of_mem_shiftedDomain hUbar (by linarith) w₀ hw₀
  obtain ⟨Tstar, w, hTpos, hSol, hUniq, hCont⟩ :=
    TauCeti.katoMajda_quasilinear_symmetricHyperbolic hSys hs1 w₀ hK₀ hK₀_sub hw₀_K₀
  refine ⟨Tstar, w, hTpos, hSol, hUniq, hCont, ?_⟩
  dsimp only
  obtain ⟨_, dtw, _, _, _, _, hw0, hC1, hpt, hpde⟩ :=
    (TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff).mp hSol
  refine ⟨fun t ht x ↦ (hpt t ht (xCoordCLM x)).1, ?_, funext fun x ↦ by simp [hw0], ?_⟩
  · have hcoord_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, xCoordCLM p.2)) :=
      contDiff_fst.prodMk (xCoordCLM.contDiff.comp contDiff_snd)
    have hcomp1 : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ TauCeti.sobolevVectorRep (by linarith) (w p.1) (xCoordCLM p.2))
        (TauCeti.quasilinearTimeDom Tstar ×ˢ Set.univ) := by
      refine hC1.comp hcoord_cd.contDiffOn (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    have heq : Function.uncurry
        (fun t x ↦ reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w t) (xCoordCLM x))) =
        fun p : ℝ × ℝ ↦
          Ubar + reStateLinCLM (TauCeti.sobolevVectorRep (by linarith) (w p.1) (xCoordCLM p.2)) :=
      funext fun p ↦ reState_eq_add_reStateLinCLM Ubar _
    rw [heq]
    exact contDiffOn_const.add (reStateLinCLM.contDiff.comp_contDiffOn hcomp1)
  · intro t ht x
    set U_sol_tx : State :=
      reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w t) (xCoordCLM x))
    set Ut : State :=
      fun α ↦ (TauCeti.sobolevVectorRep (by linarith) (dtw t) (xCoordCLM x) α).re
    set Ux : State := fun α ↦
      (fderiv ℝ (fun y ↦ TauCeti.sobolevVectorRep (by linarith) (w t) y α)
        (xCoordCLM x) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).re
    have hUt : HasDerivWithinAt
        (fun τ ↦ reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w τ) (xCoordCLM x)))
        Ut (TauCeti.quasilinearTimeDom Tstar) t :=
      hasDerivWithinAt_reState_time hs hpt ht x
    have hUx : HasDerivAt
        (fun y ↦ reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w t) (xCoordCLM y)))
        Ux x :=
      hasDerivAt_reState_space hs (fun y ↦ (hpt t ht y).2.1) x
    have hsymm : symmetrizerA0 U_sol_tx *ᵥ Ut + symmetrizerA1 U_sol_tx *ᵥ Ux = 0 := by
      ext α
      have hpα := congrArg Complex.re (hpde t ht (xCoordCLM x) α)
      simp only [Fin.sum_univ_one, shiftedA0_apply, shiftedA_apply, shiftedA1_apply,
        Pi.zero_apply, Complex.zero_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpα
      simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.zero_apply, U_sol_tx, Ut, Ux]
        using hpα
    have hqline : Ut + fluxJacobian U_sol_tx *ᵥ Ux = 0 :=
      (symmetrized_pde_iff (hpt t ht (xCoordCLM x)).1 Ut Ux).mpr hsymm
    have hflux_deriv : deriv
        (fun y ↦ fluxVec (reState Ubar (TauCeti.sobolevVectorRep (by linarith) (w t)
          (xCoordCLM y)))) x = fluxJacobian U_sol_tx *ᵥ Ux := by
      have hcomp := (hasFDerivAt_fluxVec U_sol_tx).comp_hasDerivAt x hUx
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
        using hcomp.deriv
    exact ⟨Ut, Ux, hUt, hUx, hqline, by rwa [hflux_deriv]⟩

/-- **Joint non-vacuity witness for `local_wellposedness_cauchy_Hs`**: around
$\bar{\mathbf{U}} = (1, 1, 2, 2)^\top \in \mathcal{U}$, there exists a smooth, compactly supported,
non-constant $H^s(\mathbb{R}, \mathbb{C})^4$ initial perturbation $\mathbf{w}_0$ satisfying every
hypothesis of `local_wellposedness_cauchy_Hs` (yielding $U_0(0) \ne U_0(2)$). -/
theorem exists_cauchy_Hs_initial_data_witness {s : ℝ} (hs : (3 / 2 : ℝ) < s) :
    ∃ (Ubar : State) (w₀ : Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ)),
      InStateSpace Ubar ∧
      (∀ x, InStateSpace (reState Ubar (TauCeti.sobolevVectorRep (by linarith) w₀ x))) ∧
      reState Ubar (TauCeti.sobolevVectorRep (by linarith) w₀ (xCoordCLM 0)) 0 ≠
        reState Ubar (TauCeti.sobolevVectorRep (by linarith) w₀ (xCoordCLM 2)) 0 := by
  let Ubar := mkState 1 1 2 2
  let b : ContDiffBump (0 : TauCeti.CoordinateSpace 1) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(TauCeti.CoordinateSpace 1, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let w₀ : Fin 4 → H^{s}(TauCeti.CoordinateSpace 1, ℂ) := fun α ↦
    if α = 0 then (1 / 4 : ℂ) • SchwartzMap.toBesselPotentialSpaceCLM s 2 φ else 0
  have hrep : ∀ x α, TauCeti.sobolevVectorRep (by linarith) w₀ x α =
      if α = 0 then (1 / 4 : ℂ) * (b x : ℂ) else 0 := by
    intro x α
    by_cases hα : α = 0
    · simp only [w₀, hα, ↓reduceIte, TauCeti.sobolevVectorRep_apply, map_smul,
        smul_apply, smul_eq_mul]
      rw [BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM]
      rfl
    · simp only [w₀, hα, ↓reduceIte, TauCeti.sobolevVectorRep_apply, map_zero]
      rfl
  refine ⟨Ubar, w₀, witness_inStateSpace, fun x ↦ ?_, ?_⟩
  · rw [inStateSpace_iff]
    have h0 : 0 ≤ b x := b.nonneg
    have h1 : b x ≤ 1 := b.le_one
    have hre04 : (1 / 4 : ℂ).re = 1 / 4 := by norm_num
    simp only [reState_apply, hrep, ↓reduceIte, Fin.reduceEq, Ubar, mkState_zero, mkState_one,
      mkState_two, mkState_three, Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, hre04]
    exact ⟨by linarith, by norm_num, by norm_num, by norm_num, by linarith⟩
  · have hb0 : b (xCoordCLM 0) = 1 := by
      simp only [map_zero]
      exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hb2 : b (xCoordCLM 2) = 0 := by
      refine b.zero_of_le_dist ?_
      have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      have hdist : dist (xCoordCLM 2) 0 = 2 := by
        rw [dist_zero_right, xCoordCLM_apply, norm_smul, hsingle, Real.norm_of_nonneg (by norm_num)]
        norm_num
      rw [hdist]
    have hre04 : (1 / 4 : ℂ).re = 1 / 4 := by norm_num
    simp only [reState_apply, hrep, ↓reduceIte, Ubar, mkState_zero, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hb0, hb2, hre04]
    norm_num

end Papers.arxiv_2502_17205
