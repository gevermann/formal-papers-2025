module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponentially Weighted Càdlàg Phase Space and Delay Integral Bounds

Formalizes the phase space $D_r$ on $(-\infty, 0]$ (`ExpCadlagPath`), its Banach structure,
embeddings (`ofBoundedContinuous`, `embedOfLe`), cylindrical $\sigma$-algebra, path splicing and
history segments, exponential-moment measures $M_\kappa$, and Tonelli–Fubini delay integral bounds
from `8-31.tex` Sections 2–3 under standard Lean axioms.
`integral_exp_mul_delay_H_le` gives a singularity-free bound valid for all $q_1 > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2509_01519

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Basic types and exponentially weighted càdlàg paths -/

/-- The finite-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The nonpositive half-line $(-\infty, 0] \subseteq \mathbb{R}$. -/
abbrev NonposReal := Set.Iic (0 : ℝ)

private lemma tendsto_mul_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun θ : NonposReal ↦ c * (θ : ℝ)) atBot atBot := by
  rw [tendsto_atBot]; intro b; rw [eventually_atBot]
  exact ⟨⟨min 0 (b / c), min_le_left _ _⟩, fun θ hθ ↦
    (le_div_iff₀' hc).mp (le_trans hθ (min_le_right _ _))⟩

private lemma isCadlag_exp_smul {n : ℕ} (c : ℝ) {f : NonposReal → Euc n} (hf : IsCadlag f) :
    IsCadlag fun θ : NonposReal ↦ Real.exp (c * (θ : ℝ)) • f θ :=
  ((Real.continuous_exp.comp
    (continuous_const.mul continuous_subtype_val)).isCadlag).continuous_comp₂ hf continuous_smul

/-- Exponentially weighted càdlàg paths $\varphi : (-\infty, 0] \to \mathbb{R}^n$ with
$\lim_{\theta \to -\infty} e^{r\theta}\varphi(\theta)$ existing in $\mathbb{R}^n$. -/
structure ExpCadlagPath (n : ℕ) (r : ℝ) where
  /-- The underlying function on $(-\infty, 0]$. -/
  toFun : NonposReal → Euc n
  /-- Right-continuity with left limits on $(-\infty, 0]$. -/
  isCadlag' : IsCadlag toFun
  /-- Existence of the weighted limit as $\theta \to -\infty$. -/
  exists_tendsto_atBot' : ∃ l : Euc n,
    Tendsto (fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) • toFun θ) atBot (𝓝 l)

namespace ExpCadlagPath

variable {n : ℕ} {r : ℝ}

instance : FunLike (ExpCadlagPath n r) NonposReal (Euc n) where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext] theorem ext {φ ψ : ExpCadlagPath n r} (h : ∀ θ : NonposReal, φ θ = ψ θ) : φ = ψ :=
  DFunLike.ext φ ψ h
@[simp] theorem toFun_eq_coe (φ : ExpCadlagPath n r) : φ.toFun = φ := rfl
@[simp] theorem coe_mk (f : NonposReal → Euc n) (hf : IsCadlag f)
    (hl : ∃ l : Euc n, Tendsto (fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) • f θ) atBot (𝓝 l)) :
    ⇑(ExpCadlagPath.mk f hf hl) = f := rfl

theorem isCadlag (φ : ExpCadlagPath n r) : IsCadlag (φ : NonposReal → Euc n) := φ.isCadlag'
theorem exists_tendsto_atBot (φ : ExpCadlagPath n r) :
    ∃ l : Euc n, Tendsto (fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) • φ θ) atBot (𝓝 l) :=
  φ.exists_tendsto_atBot'

/-- Evaluate an `ExpCadlagPath` on $\mathbb{R}$ by clamping positive arguments at $0$. -/
noncomputable def eval (φ : ExpCadlagPath n r) (θ : ℝ) : Euc n :=
  if h : θ ≤ 0 then φ ⟨θ, h⟩ else φ ⟨0, le_rfl⟩

@[simp] theorem eval_of_nonpos (φ : ExpCadlagPath n r) {θ : ℝ} (h : θ ≤ 0) :
    φ.eval θ = φ ⟨θ, h⟩ := by simp [eval, h]
@[simp] theorem eval_of_pos (φ : ExpCadlagPath n r) {θ : ℝ} (h : 0 < θ) :
    φ.eval θ = φ ⟨0, le_rfl⟩ := by simp [eval, not_le.mpr h]
@[simp] theorem eval_coe (φ : ExpCadlagPath n r) (θ : NonposReal) :
    φ.eval (θ : ℝ) = φ θ := eval_of_nonpos φ θ.2

/-- Exponentially weighted supremum norm $\sup_{\theta \le 0} e^{r\theta}\|\varphi(\theta)\|$. -/
noncomputable def weightedNorm (φ : ExpCadlagPath n r) : ℝ :=
  sSup (Set.range fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) * ‖φ θ‖)

theorem bddAbove_range_weightedNorm (φ : ExpCadlagPath n r) :
    BddAbove (Set.range fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) * ‖φ θ‖) := by
  obtain ⟨l, hl⟩ := φ.exists_tendsto_atBot
  have hnorm : Tendsto (fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) * ‖φ θ‖) atBot (𝓝 ‖l‖) := by
    simpa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using hl.norm
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hnorm.eventually (Metric.ball_mem_nhds ‖l‖ one_pos))
  have hc : IsCompact (Set.Icc M (⟨0, le_rfl⟩ : NonposReal)) := Subtype.isCompact_iff.mpr <| by
    rw [show Subtype.val '' Set.Icc M (⟨0, le_rfl⟩ : NonposReal) = Set.Icc (M : ℝ) 0 from by
      ext x; exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hx.2⟩, hx, rfl⟩⟩]; exact isCompact_Icc
  have hcad : IsCadlag (fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) * ‖φ θ‖) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).isCadlag).mul
      (φ.isCadlag.continuous_comp continuous_norm)
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad hc).bddAbove
  refine ⟨max (‖l‖ + 1) C, ?_⟩; rintro _ ⟨θ, rfl⟩
  by_cases hθ : θ ≤ M
  · have hdist := hM θ hθ; rw [Real.dist_eq] at hdist
    exact le_trans (by linarith [(abs_lt.mp hdist).2]) (le_max_left _ _)
  · exact le_trans (hC ⟨θ, ⟨(not_le.mp hθ).le, θ.2⟩, rfl⟩) (le_max_right _ _)

theorem exp_mul_norm_le_weightedNorm (φ : ExpCadlagPath n r) (θ : NonposReal) :
    Real.exp (r * (θ : ℝ)) * ‖φ θ‖ ≤ weightedNorm φ :=
  le_csSup (bddAbove_range_weightedNorm φ) ⟨θ, rfl⟩
theorem weightedNorm_nonneg (φ : ExpCadlagPath n r) : 0 ≤ weightedNorm φ :=
  le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (exp_mul_norm_le_weightedNorm φ ⟨0, le_rfl⟩)
theorem norm_eval_zero_le_weightedNorm (φ : ExpCadlagPath n r) :
    ‖φ ⟨0, le_rfl⟩‖ ≤ weightedNorm φ := by simpa using exp_mul_norm_le_weightedNorm φ ⟨0, le_rfl⟩

instance : Zero (ExpCadlagPath n r) := ⟨⟨0, IsCadlag.const, ⟨0, by simp⟩⟩⟩
instance : Add (ExpCadlagPath n r) := ⟨fun φ ψ ↦ ⟨φ + ψ, φ.isCadlag.add ψ.isCadlag,
  let ⟨l₁, hl₁⟩ := φ.exists_tendsto_atBot; let ⟨l₂, hl₂⟩ := ψ.exists_tendsto_atBot
  ⟨l₁ + l₂, by simpa [Pi.add_apply, smul_add] using hl₁.add hl₂⟩⟩⟩
instance : Neg (ExpCadlagPath n r) := ⟨fun φ ↦ ⟨-φ, φ.isCadlag.continuous_comp continuous_neg,
  let ⟨l, hl⟩ := φ.exists_tendsto_atBot; ⟨-l, by simpa [Pi.neg_apply, smul_neg] using hl.neg⟩⟩⟩
instance : Sub (ExpCadlagPath n r) := ⟨fun φ ψ ↦ ⟨φ - ψ, φ.isCadlag.sub ψ.isCadlag,
  let ⟨l₁, hl₁⟩ := φ.exists_tendsto_atBot; let ⟨l₂, hl₂⟩ := ψ.exists_tendsto_atBot
  ⟨l₁ - l₂, by simpa [Pi.sub_apply, smul_sub] using hl₁.sub hl₂⟩⟩⟩
instance : SMul ℕ (ExpCadlagPath n r) := ⟨fun k φ ↦ ⟨k • ⇑φ, φ.isCadlag.const_smul k,
  let ⟨l, hl⟩ := φ.exists_tendsto_atBot
  ⟨k • l, by simpa [Pi.smul_apply, smul_comm (Real.exp _)] using hl.const_smul k⟩⟩⟩
instance : SMul ℤ (ExpCadlagPath n r) := ⟨fun k φ ↦ ⟨k • ⇑φ, φ.isCadlag.const_smul k,
  let ⟨l, hl⟩ := φ.exists_tendsto_atBot
  ⟨k • l, by simpa [Pi.smul_apply, smul_comm (Real.exp _)] using hl.const_smul k⟩⟩⟩
instance : SMul ℝ (ExpCadlagPath n r) := ⟨fun c φ ↦ ⟨c • ⇑φ, φ.isCadlag.const_smul c,
  let ⟨l, hl⟩ := φ.exists_tendsto_atBot
  ⟨c • l, by simpa [Pi.smul_apply, smul_comm (Real.exp _)] using hl.const_smul c⟩⟩⟩

@[simp] theorem coe_zero : ⇑(0 : ExpCadlagPath n r) = 0 := rfl
@[simp] theorem coe_add (φ ψ : ExpCadlagPath n r) : ⇑(φ + ψ) = ⇑φ + ⇑ψ := rfl
@[simp] theorem coe_neg (φ : ExpCadlagPath n r) : ⇑(-φ) = -⇑φ := rfl
@[simp] theorem coe_sub (φ ψ : ExpCadlagPath n r) : ⇑(φ - ψ) = ⇑φ - ⇑ψ := rfl
@[simp] theorem coe_smul (c : ℝ) (φ : ExpCadlagPath n r) : ⇑(c • φ) = c • ⇑φ := rfl

instance : AddCommGroup (ExpCadlagPath n r) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ (ExpCadlagPath n r) := Function.Injective.module ℝ
  { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  DFunLike.coe_injective (fun _ _ ↦ rfl)

section Normed

/-- Local `Norm` instance on `ExpCadlagPath` induced by `weightedNorm`. -/
noncomputable local instance instLocalNorm : Norm (ExpCadlagPath n r) := ⟨weightedNorm⟩

theorem normedSpaceCore : NormedSpace.Core ℝ (ExpCadlagPath n r) where
  norm_nonneg := weightedNorm_nonneg
  norm_smul c φ := by
    change weightedNorm (c • φ) = ‖c‖ * weightedNorm φ
    refine le_antisymm (csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨θ, rfl⟩
      calc Real.exp (r * (θ : ℝ)) * ‖(c • φ) θ‖
          = ‖c‖ * (Real.exp (r * (θ : ℝ)) * ‖φ θ‖) := by simp [norm_smul]; ring
        _ ≤ ‖c‖ * weightedNorm φ := by gcongr; exact exp_mul_norm_le_weightedNorm φ θ)) ?_
    by_cases hc : c = 0
    · simp [hc, weightedNorm_nonneg]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos]; refine csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨θ, rfl⟩; rw [le_div_iff₀' hpos]
        simpa [norm_smul, mul_left_comm, mul_assoc] using exp_mul_norm_le_weightedNorm (c • φ) θ)
  norm_triangle φ ψ := csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩
    calc Real.exp (r * (θ : ℝ)) * ‖(φ + ψ) θ‖
        ≤ Real.exp (r * (θ : ℝ)) * ‖φ θ‖ + Real.exp (r * (θ : ℝ)) * ‖ψ θ‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
      _ ≤ weightedNorm φ + weightedNorm ψ :=
          add_le_add (exp_mul_norm_le_weightedNorm φ θ) (exp_mul_norm_le_weightedNorm ψ θ))
  norm_eq_zero_iff φ := ⟨fun h ↦ ext fun θ ↦ by
    have h0 : Real.exp (r * (θ : ℝ)) * ‖φ θ‖ ≤ 0 := (exp_mul_norm_le_weightedNorm φ θ).trans_eq h
    rcases mul_eq_zero.mp (le_antisymm h0 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))) with
      hexp | hnorm
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact norm_eq_zero.mp hnorm,
    fun h ↦ by subst h; exact le_antisymm (csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨θ, rfl⟩; simp)) (weightedNorm_nonneg 0)⟩

noncomputable instance : NormedAddCommGroup (ExpCadlagPath n r) :=
  NormedAddCommGroup.ofCore normedSpaceCore
noncomputable instance : NormedSpace ℝ (ExpCadlagPath n r) := NormedSpace.ofCore normedSpaceCore

end Normed

theorem norm_def (φ : ExpCadlagPath n r) : ‖φ‖ = weightedNorm φ := rfl
theorem exp_mul_norm_le_norm (φ : ExpCadlagPath n r) (θ : NonposReal) :
    Real.exp (r * (θ : ℝ)) * ‖φ θ‖ ≤ ‖φ‖ := exp_mul_norm_le_weightedNorm φ θ
theorem norm_eval_zero_le_norm (φ : ExpCadlagPath n r) :
    ‖φ ⟨0, le_rfl⟩‖ ≤ ‖φ‖ := norm_eval_zero_le_weightedNorm φ

private lemma nhdsLT_nonpos_neBot (θ : NonposReal) : (𝓝[<] θ).NeBot := by
  let s : ℕ → NonposReal := fun m ↦ ⟨(θ : ℝ) - 1 / ((m : ℝ) + 1), Set.mem_Iic.mpr (by
    have hθ : (θ : ℝ) ≤ 0 := θ.2
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith)⟩
  have htend : Tendsto s atTop (𝓝 θ) := by
    rw [tendsto_subtype_rng]; simpa [s, one_div] using (tendsto_const_nhds (x := (θ : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s htend
    (Eventually.of_forall fun m ↦ Subtype.coe_lt_coe.mp (sub_lt_self _ (by positivity)))).neBot

private lemma isCadlag_of_tendstoUniformly {ψ : ℕ → NonposReal → Euc n} {g : NonposReal → Euc n}
    (hcad : ∀ k, IsCadlag (ψ k)) (hunif : TendstoUniformly ψ g atTop) : IsCadlag g := by
  have hunif' : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ s, dist (g s) (ψ k s) < ε := fun ε hε ↦
    eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) ε hε)
  refine ⟨fun θ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_, fun θ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hunif' (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hcad k).isRightContinuous θ) (ε / 3) (by positivity)
    exact ⟨δ, hδ, fun {s} hs hds ↦ by
      have h3 : dist (ψ k θ) (g θ) < ε / 3 := by simpa [dist_comm] using hk k le_rfl θ
      linarith [dist_triangle4 (g s) (ψ k s) (ψ k θ) (g θ), hk k le_rfl s, hδ_lt hs hds]⟩
  · have : (𝓝[<] θ).NeBot := nhdsLT_nonpos_neBot θ
    choose L hL using fun k ↦ (hcad k).tendsto_nhdsLT θ
    have hL_cauchy : CauchySeq L := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hunif' (ε / 3) (by positivity)
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      have hdist : ∀ s, dist (ψ k s) (ψ m s) ≤ 2 * (ε / 3) := fun s ↦ by
        linarith [dist_triangle (ψ k s) (g s) (ψ m s),
          (by simpa [dist_comm] using (hN k hk s).le : dist (ψ k s) (g s) ≤ ε / 3), (hN m hm s).le]
      linarith [le_of_tendsto ((hL k).dist (hL m)) (Eventually.of_forall hdist)]
    obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hL_cauchy
    refine ⟨L₀, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hunif' (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL₀ (ε / 3) (by positivity)
    let k := max N₁ N₂
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hL k) (ε / 3) (by positivity)
    exact ⟨δ, hδ, fun {s} hs hds ↦ by
      linarith [dist_triangle4 (g s) (ψ k s) (L k) L₀, hN₁ k (le_max_left _ _) s,
        hδ_lt hs hds, hN₂ k (le_max_right _ _)]⟩

instance : CompleteSpace (ExpCadlagPath n r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let ψ : ℕ → NonposReal → Euc n := fun k θ ↦ Real.exp (r * (θ : ℝ)) • u k θ
  have hbound : ∀ k m θ, dist (ψ k θ) (ψ m θ) ≤ dist (u k) (u m) := fun k m θ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show ψ k θ - ψ m θ = Real.exp (r * (θ : ℝ)) • (u k - u m) θ
      by simp [ψ, smul_sub], norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_mul_norm_le_norm (u k - u m) θ
  choose g hg using fun θ ↦ cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    ⟨N, fun k hk m hm ↦ (hbound k m θ).trans_lt (hN k hk m hm)⟩)
  have hunif : TendstoUniformly ψ g atTop := Metric.tendstoUniformly_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
    eventually_atTop.mpr ⟨N, fun k hk θ ↦ by
      have hle : dist (ψ k θ) (g θ) ≤ ε / 2 := le_of_tendsto (tendsto_const_nhds.dist (hg θ))
        (eventually_ge_atTop N |>.mono fun m hm ↦ (hbound k m θ).trans (hN k hk m hm).le)
      rw [dist_comm]; linarith⟩
  let φfun : NonposReal → Euc n := fun θ ↦ Real.exp (-r * (θ : ℝ)) • g θ
  have hφ_cad : IsCadlag φfun := isCadlag_exp_smul (-r)
    (isCadlag_of_tendstoUniformly (fun k ↦ isCadlag_exp_smul r (u k).isCadlag) hunif)
  have hφ_exp : ∀ θ : NonposReal, Real.exp (r * (θ : ℝ)) • φfun θ = g θ := fun θ ↦ by
    simp only [φfun, smul_smul, ← Real.exp_add, show r * (θ : ℝ) + -r * (θ : ℝ) = 0 by ring]; simp
  have hφ_bot : ∃ l : Euc n,
      Tendsto (fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) • φfun θ) atBot (𝓝 l) := by
    simp_rw [hφ_exp]; choose l hl using fun k ↦ (u k).exists_tendsto_atBot
    obtain ⟨l₀, hl₀⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun k hk m hm ↦ (le_of_tendsto ((hl k).dist (hl m))
        (Eventually.of_forall (hbound k m))).trans_lt (hN k hk m hm)⟩)
    refine ⟨l₀, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) (ε / 3) (by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hl₀ (ε / 3) (by positivity)
    let k := max N₁ N₂
    filter_upwards [(hl k) (Metric.ball_mem_nhds _ (div_pos hε three_pos))] with θ hθ
    linarith [dist_triangle4 (g θ) (ψ k θ) (l k) l₀, hN₁ k (le_max_left _ _) θ,
      show dist (ψ k θ) (l k) < ε / 3 from hθ, hN₂ k (le_max_right _ _)]
  refine ⟨⟨φfun, hφ_cad, hφ_bot⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) (ε / 2) (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
  have hle : ‖u k - ⟨φfun, hφ_cad, hφ_bot⟩‖ ≤ ε / 2 := csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩
    have h1 := (hN k hk θ).le; rw [dist_comm, dist_eq_norm] at h1
    simpa only [coe_sub, Pi.sub_apply, coe_mk, ← hφ_exp θ, ψ, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le] using h1)
  linarith

/-- Bounded continuous functions on $(-\infty, 0]$ belong to $D_r$ for every $r > 0$. -/
noncomputable def ofBoundedContinuous {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (NonposReal →ᵇ Euc n) →ₗ[ℝ] ExpCadlagPath n r where
  toFun f :=
    { toFun := f, isCadlag' := f.continuous.isCadlag
      exists_tendsto_atBot' := ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (g := fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) * ‖f‖)
          (fun _ ↦ norm_nonneg _) (fun θ : NonposReal ↦ by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm θ) (Real.exp_pos _).le)
          (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_mul_atBot hr)).mul_const ‖f‖)⟩ }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp] theorem ofBoundedContinuous_apply {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : NonposReal →ᵇ Euc n) (θ : NonposReal) : ofBoundedContinuous hr f θ = f θ := rfl
theorem norm_ofBoundedContinuous_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : NonposReal →ᵇ Euc n) : ‖ofBoundedContinuous hr f‖ ≤ ‖f‖ :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le θ.2))
      (f.norm_coe_le_norm θ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Continuous linear inclusion $D_{r_1} \hookrightarrow D_{r_2}$ for $0 < r_1 \le r_2$. -/
def embedOfLe {n : ℕ} {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    ExpCadlagPath n r₁ →ₗ[ℝ] ExpCadlagPath n r₂ where
  toFun φ :=
    { toFun := φ, isCadlag' := φ.isCadlag
      exists_tendsto_atBot' := by
        obtain ⟨l, hl⟩ := φ.exists_tendsto_atBot; rcases eq_or_lt_of_le hle with rfl | hlt
        · exact ⟨l, hl⟩
        · refine ⟨0, ?_⟩
          have hmul : ∀ θ : NonposReal, Real.exp (r₂ * (θ : ℝ)) • φ θ =
              Real.exp ((r₂ - r₁) * (θ : ℝ)) • (Real.exp (r₁ * (θ : ℝ)) • φ θ) := fun θ ↦ by
            rw [smul_smul, ← Real.exp_add]; congr 2; ring
          simp_rw [hmul]
          simpa using (Real.tendsto_exp_atBot.comp (tendsto_mul_atBot (sub_pos.mpr hlt))).smul hl }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp] theorem embedOfLe_apply {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (φ : ExpCadlagPath n r₁) (θ : NonposReal) : embedOfLe hr₁ hle φ θ = φ θ := rfl
theorem injective_embedOfLe {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    Function.Injective (embedOfLe (n := n) hr₁ hle) :=
  fun _ _ h ↦ ext fun θ ↦ congrArg (fun ψ ↦ ψ θ) h
theorem norm_embedOfLe_le {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (φ : ExpCadlagPath n r₁) : ‖embedOfLe hr₁ hle φ‖ ≤ ‖φ‖ :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hle θ.2))
      (norm_nonneg _)).trans (exp_mul_norm_le_norm φ θ))

end ExpCadlagPath

/-! ### Cylindrical $\sigma$-algebra on $D_r$ -/

section Cylindrical

/-- The cylindrical $\sigma$-algebra on `ExpCadlagPath n r` generated by coordinate evaluations. -/
@[instance_reducible]
def cylindricalMeasurableSpace (n : ℕ) (r : ℝ) : MeasurableSpace (ExpCadlagPath n r) :=
  ⨆ θ : NonposReal, MeasurableSpace.comap (fun φ : ExpCadlagPath n r ↦ φ θ) inferInstance

theorem measurable_eval_cylindrical {n : ℕ} {r : ℝ} (θ : NonposReal) :
    Measurable[cylindricalMeasurableSpace n r] (fun φ : ExpCadlagPath n r ↦ φ θ) :=
  Measurable.iSup' θ (comap_measurable _)

/-- A map into `ExpCadlagPath n r` is measurable with respect to `cylindricalMeasurableSpace n r`
if and only if every coordinate evaluation `a ↦ g a θ` is Borel measurable. -/
theorem measurable_cylindrical_iff {α : Type*} [MeasurableSpace α] {n : ℕ} {r : ℝ}
    {g : α → ExpCadlagPath n r} :
    Measurable[‹MeasurableSpace α›, cylindricalMeasurableSpace n r] g ↔
      ∀ θ : NonposReal, Measurable fun a ↦ g a θ := by
  constructor
  · exact fun hg θ ↦ (measurable_eval_cylindrical θ).comp hg
  · intro h
    rw [measurable_iff_comap_le]
    dsimp only [cylindricalMeasurableSpace]
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun θ ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact (h θ).comap_le

/-- The weighted norm on $D_r$ is the supremum over nonpositive rationals. -/
theorem norm_eq_iSup_rat {n : ℕ} {r : ℝ} (φ : ExpCadlagPath n r) :
    ‖φ‖ = ⨆ q : {q : ℚ // q ≤ 0},
      Real.exp (r * (q : ℝ)) * ‖φ ⟨(q : ℝ), Rat.cast_nonpos.mpr q.2⟩‖ := by
  have : Nonempty {q : ℚ // q ≤ 0} := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨C, hC⟩ := ExpCadlagPath.bddAbove_range_weightedNorm φ
  have hbdd : BddAbove (Set.range fun q : {q : ℚ // q ≤ 0} ↦
      Real.exp (r * (q : ℝ)) * ‖φ ⟨(q : ℝ), Rat.cast_nonpos.mpr q.2⟩‖) :=
    ⟨C, by rintro _ ⟨q, rfl⟩; exact hC ⟨⟨(q : ℝ), Rat.cast_nonpos.mpr q.2⟩, rfl⟩⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩; rcases eq_or_lt_of_le θ.2 with h0 | hlt
    · have hθ0 : θ = ⟨((⟨(0 : ℚ), le_rfl⟩ : {q : ℚ // q ≤ 0}) : ℝ),
          Rat.cast_nonpos.mpr (le_rfl : (0 : ℚ) ≤ 0)⟩ := Subtype.ext (by simp [h0])
      rw [hθ0]; exact le_ciSup hbdd ⟨(0 : ℚ), le_rfl⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hrc : ContinuousWithinAt
          (fun s : NonposReal ↦ Real.exp (r * (s : ℝ)) * ‖φ s‖) (Set.Ioi θ) θ :=
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_subtype_val)).continuousWithinAt).mul
          ((continuous_norm.tendsto _).comp (φ.isCadlag.isRightContinuous θ))
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrc ε hε
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right (θ : ℝ) hδ) hlt)
      let q' : {q : ℚ // q ≤ 0} := ⟨q, by exact_mod_cast (hq_lt.trans_le (min_le_right _ _)).le⟩
      have hds : dist (⟨(q : ℝ), Rat.cast_nonpos.mpr q'.2⟩ : NonposReal) θ < δ := by
        change |(q : ℝ) - (θ : ℝ)| < δ; rw [abs_of_pos (sub_pos.mpr hq_gt)]
        linarith [hq_lt.trans_le (min_le_left _ _)]
      have hclose := hδ_lt (Subtype.coe_lt_coe.mp hq_gt) hds; rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1, le_ciSup hbdd q'])) (ciSup_le fun q ↦
    ExpCadlagPath.exp_mul_norm_le_norm φ ⟨(q : ℝ), Rat.cast_nonpos.mpr q.2⟩)

theorem measurable_norm_cylindrical {n : ℕ} {r : ℝ} :
    Measurable[cylindricalMeasurableSpace n r] (fun φ : ExpCadlagPath n r ↦ ‖φ‖) := by
  simp_rw [norm_eq_iSup_rat]
  exact Measurable.iSup fun _ ↦ measurable_const.mul
    (continuous_norm.measurable.comp (measurable_eval_cylindrical _))

private theorem measurable_sub_const_cylindrical {n : ℕ} {r : ℝ} (ψ : ExpCadlagPath n r) :
    Measurable[cylindricalMeasurableSpace n r, cylindricalMeasurableSpace n r]
      (fun φ : ExpCadlagPath n r ↦ φ - ψ) := by
  rw [measurable_iff_comap_le]; dsimp only [cylindricalMeasurableSpace]
  rw [MeasurableSpace.comap_iSup]; refine iSup_le fun θ ↦ ?_
  rw [MeasurableSpace.comap_comp]; exact ((measurable_eval_cylindrical θ).sub_const (ψ θ)).comap_le

theorem measurableSet_ball_cylindrical {n : ℕ} {r : ℝ} (ψ : ExpCadlagPath n r) (ρ : ℝ) :
    MeasurableSet[cylindricalMeasurableSpace n r] (Metric.ball ψ ρ) := by
  rw [show Metric.ball ψ ρ = (fun φ : ExpCadlagPath n r ↦ ‖φ - ψ‖) ⁻¹' Set.Iio ρ by
    ext φ; simp [Metric.mem_ball, dist_eq_norm]]
  exact measurableSet_Iio.preimage
    (measurable_norm_cylindrical.comp (measurable_sub_const_cylindrical ψ))

theorem measurableSet_closedBall_cylindrical {n : ℕ} {r : ℝ} (ψ : ExpCadlagPath n r) (ρ : ℝ) :
    MeasurableSet[cylindricalMeasurableSpace n r] (Metric.closedBall ψ ρ) := by
  rw [show Metric.closedBall ψ ρ = (fun φ : ExpCadlagPath n r ↦ ‖φ - ψ‖) ⁻¹' Set.Iic ρ by
    ext φ; simp [Metric.mem_closedBall, dist_eq_norm]]
  exact measurableSet_Iic.preimage
    (measurable_norm_cylindrical.comp (measurable_sub_const_cylindrical ψ))

end Cylindrical

/-! ### Path splicing, history segments, and norm bounds -/

section Segment

/-- Splice $\xi \in D_r$ on $(-\infty, 0]$ with $x : \mathbb{R}_{\ge 0} \to \mathbb{R}^n$ on
$(0, \infty)$. -/
noncomputable def splicePath {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r) (x : ℝ≥0 → Euc n)
    (t : ℝ) : Euc n :=
  if h : t ≤ 0 then ξ ⟨t, h⟩ else x ⟨t, (not_le.mp h).le⟩

@[simp] theorem splicePath_of_nonpos {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r) (x : ℝ≥0 → Euc n)
    {t : ℝ} (ht : t ≤ 0) : splicePath ξ x t = ξ ⟨t, ht⟩ := by simp [splicePath, ht]
@[simp] theorem splicePath_of_pos {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r) (x : ℝ≥0 → Euc n)
    {t : ℝ} (ht : 0 < t) : splicePath ξ x t = x ⟨t, ht.le⟩ := by
  simp [splicePath, not_le.mpr ht]

theorem splicePath_of_nonneg {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r) {x : ℝ≥0 → Euc n}
    (hx0 : x 0 = ξ ⟨0, le_rfl⟩) {t : ℝ} (ht : 0 ≤ t) : splicePath ξ x t = x ⟨t, ht⟩ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [splicePath_of_nonpos _ _ le_rfl, ← hx0]; rfl
  · exact splicePath_of_pos ξ x hlt

private lemma tendsto_clampNonpos (t : ℝ) (hle : t ≤ 0) :
    Tendsto (fun s : ℝ ↦ (⟨min 0 s, min_le_left _ _⟩ : NonposReal)) (𝓝 t) (𝓝 ⟨t, hle⟩) := by
  have hg : Continuous (fun s : ℝ ↦ (⟨min 0 s, min_le_left 0 s⟩ : NonposReal)) :=
    Continuous.subtype_mk (continuous_const.min continuous_id) _
  simpa [min_eq_right hle] using (hg.continuousAt (x := t)).tendsto

private lemma tendsto_toNNReal {t : ℝ} (hge : 0 ≤ t) :
    Tendsto Real.toNNReal (𝓝 t) (𝓝 ⟨t, hge⟩) := by
  have ht : t.toNNReal = ⟨t, hge⟩ := Subtype.ext (Real.coe_toNNReal t hge)
  rw [← ht]; exact (continuous_real_toNNReal.continuousAt (x := t)).tendsto

theorem isCadlag_splicePath {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r) {x : ℝ≥0 → Euc n}
    (hx : IsCadlag x) (hx0 : x 0 = ξ ⟨0, le_rfl⟩) : IsCadlag (splicePath ξ x) where
  isRightContinuous t := by
    rcases lt_or_ge t 0 with hlt | hge
    · let g : ℝ → NonposReal := fun s ↦ ⟨min 0 s, min_le_left _ _⟩
      rw [ContinuousWithinAt, splicePath_of_nonpos _ _ hlt.le]
      exact ((ξ.isCadlag.isRightContinuous ⟨t, hlt.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
          ((tendsto_clampNonpos t hlt.le).mono_left nhdsWithin_le_nhds) (by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s _ h
            exact Subtype.coe_lt_coe.mp (lt_min hlt h)))).congr'
        (Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun s hs ↦ by
          rw [splicePath_of_nonpos _ _ hs.le]
          exact congrArg ξ (Subtype.ext (min_eq_right hs.le)))
    · rw [ContinuousWithinAt, splicePath_of_nonneg ξ hx0 hge]
      exact ((hx.isRightContinuous ⟨t, hge⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.toNNReal
          ((tendsto_toNNReal hge).mono_left nhdsWithin_le_nhds)
          (Eventually.mono self_mem_nhdsWithin fun _ hs ↦
            Real.lt_toNNReal_iff_coe_lt.mpr hs))).congr'
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
          rw [splicePath_of_pos _ _ (hge.trans_lt hs)]
          exact congrArg x (Subtype.ext (Real.coe_toNNReal s (hge.trans hs.le))))
  tendsto_nhdsLT t := by
    rcases le_or_gt t 0 with hle | hgt
    · obtain ⟨l, hl⟩ := ξ.isCadlag.tendsto_nhdsLT ⟨t, hle⟩
      let g : ℝ → NonposReal := fun s ↦ ⟨min 0 s, min_le_left _ _⟩
      refine ⟨l, (hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
        ((tendsto_clampNonpos t hle).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hs ↦
          Subtype.coe_lt_coe.mp ((min_le_right 0 _).trans_lt hs)))).congr'
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
          rw [splicePath_of_nonpos _ _ (hs.le.trans hle)]
          exact congrArg ξ (Subtype.ext (min_eq_right (hs.le.trans hle))))⟩
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT ⟨t, hgt.le⟩
      refine ⟨l, (hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.toNNReal
        ((tendsto_toNNReal hgt.le).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          by_cases hs0 : 0 ≤ s
          · exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal s hs0]; exact hs)
          · exact NNReal.coe_lt_coe.mp
              (by rw [Real.toNNReal_of_nonpos (not_le.mp hs0).le]; exact hgt)))).congr'
        (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun s hs ↦ by
          rw [splicePath_of_pos _ _ hs]
          exact congrArg x (Subtype.ext (Real.coe_toNNReal s hs.le)))⟩

theorem isCadlag_comp_continuous_strictMono {α β γ : Type*}
    [LinearOrder α] [TopologicalSpace α]
    [LinearOrder β] [TopologicalSpace β] [TopologicalSpace γ]
    {f : β → γ} (hf : IsCadlag f) {φ : α → β} (hφ_cont : Continuous φ) (hφ_mono : StrictMono φ) :
    IsCadlag (f ∘ φ) where
  isRightContinuous a := (hf.isRightContinuous (φ a)).comp
    hφ_cont.continuousAt.continuousWithinAt fun _ hs ↦ hφ_mono hs
  tendsto_nhdsLT a := let ⟨l, hl⟩ := hf.tendsto_nhdsLT (φ a)
    ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hφ_cont.continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun _ h ↦ hφ_mono h))⟩

/-- History segment $x_t(\theta) := x(t + \theta)$ in $D_r$ when $x$ is càdlàg with $x(0) = \xi(0)$,
and defaulting to $\xi$ otherwise so no proof arguments appear in the signature. -/
noncomputable def segment {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r) (x : ℝ≥0 → Euc n)
    (t : ℝ≥0) : ExpCadlagPath n r := by
  classical
  exact if h : IsCadlag x ∧ x 0 = ξ ⟨0, le_rfl⟩ then
    { toFun := fun θ : NonposReal ↦ splicePath ξ x ((t : ℝ) + (θ : ℝ))
      isCadlag' := isCadlag_comp_continuous_strictMono (isCadlag_splicePath ξ h.1 h.2)
        (continuous_const.add continuous_subtype_val)
        (fun _ _ hθ ↦ add_lt_add_right (Subtype.coe_lt_coe.mpr hθ) _)
      exists_tendsto_atBot' := by
        obtain ⟨l, hl⟩ := ξ.exists_tendsto_atBot
        let shift : NonposReal → NonposReal := fun θ ↦ ⟨min 0 ((t : ℝ) + (θ : ℝ)), min_le_left _ _⟩
        have hshift : Tendsto shift atBot atBot := tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr
          ⟨⟨min 0 ((b : ℝ) - (t : ℝ)), min_le_left _ _⟩, fun θ hθ ↦ Subtype.coe_le_coe.mp
            (min_le_of_right_le (by
              have : (θ : ℝ) ≤ (b : ℝ) - (t : ℝ) := le_trans hθ (min_le_right _ _); linarith))⟩
        have hev : ∀ᶠ θ : NonposReal in atBot,
            Real.exp (-r * (t : ℝ)) • (Real.exp (r * (shift θ : ℝ)) • ξ (shift θ)) =
              Real.exp (r * (θ : ℝ)) • splicePath ξ x ((t : ℝ) + (θ : ℝ)) := by
          rw [eventually_atBot]; refine ⟨⟨-(t : ℝ), neg_nonpos.mpr t.2⟩, fun θ hθ ↦ ?_⟩
          have hle : (t : ℝ) + (θ : ℝ) ≤ 0 := by have : (θ : ℝ) ≤ -(t : ℝ) := hθ; linarith
          rw [splicePath_of_nonpos _ _ hle,
            show shift θ = ⟨(t : ℝ) + (θ : ℝ), hle⟩ from Subtype.ext (min_eq_right hle),
            smul_smul, ← Real.exp_add]; congr 2; ring
        exact ⟨Real.exp (-r * (t : ℝ)) • l,
          ((hl.comp hshift).const_smul (Real.exp (-r * (t : ℝ)))).congr' hev⟩ }
  else ξ

theorem segment_apply {n : ℕ} {r : ℝ} {ξ : ExpCadlagPath n r} {x : ℝ≥0 → Euc n}
    (hx : IsCadlag x) (hx0 : x 0 = ξ ⟨0, le_rfl⟩) (t : ℝ≥0) (θ : NonposReal) :
    segment ξ x t θ = splicePath ξ x ((t : ℝ) + (θ : ℝ)) := by
  dsimp only [segment]; split_ifs with h; exacts [rfl, absurd ⟨hx, hx0⟩ h]

@[simp] theorem segment_zero {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r) (x : ℝ≥0 → Euc n) :
    segment ξ x 0 = ξ := by
  dsimp only [segment]; split_ifs with h
  · refine ExpCadlagPath.ext fun θ ↦ ?_
    change splicePath ξ x (((0 : ℝ≥0) : ℝ) + (θ : ℝ)) = ξ θ
    have hθ0 : ((0 : ℝ≥0) : ℝ) + (θ : ℝ) ≤ 0 := by
      simp only [NNReal.coe_zero, zero_add]; exact θ.2
    rw [splicePath_of_nonpos _ _ hθ0]
    congr 1; ext; simp
  · rfl

private lemma norm_eval_le_exp_neg_mul {n : ℕ} {r : ℝ} (ξ : ExpCadlagPath n r)
    {u : ℝ} (hu : u ≤ 0) : ‖ξ ⟨u, hu⟩‖ ≤ Real.exp (-r * u) * ‖ξ‖ := by
  calc ‖ξ ⟨u, hu⟩‖ = Real.exp (-r * u) * (Real.exp (r * u) * ‖ξ ⟨u, hu⟩‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-r * u) * ‖ξ‖ := mul_le_mul_of_nonneg_left
        (ExpCadlagPath.exp_mul_norm_le_norm ξ ⟨u, hu⟩) (Real.exp_pos (-r * u)).le

private lemma bddAbove_exp_mul_image_Icc {n : ℕ} (c : ℝ) {g : ℝ≥0 → Euc n} (hg : IsCadlag g)
    (t : ℝ≥0) : BddAbove ((fun s : ℝ≥0 ↦ Real.exp (c * (s : ℝ)) * ‖g s‖) '' Set.Icc 0 t) :=
  (isBounded_image_of_isCadlag_of_isCompact
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).isCadlag).mul
      (hg.continuous_comp continuous_norm)) isCompact_Icc).bddAbove

private lemma bddAbove_exp_mul_sq_image_Icc {n : ℕ} (c : ℝ) {g : ℝ≥0 → Euc n} (hg : IsCadlag g)
    (t : ℝ≥0) : BddAbove ((fun s : ℝ≥0 ↦ Real.exp (c * (s : ℝ)) * ‖g s‖ ^ 2) '' Set.Icc 0 t) :=
  (isBounded_image_of_isCadlag_of_isCompact
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).isCadlag).mul
      (hg.continuous_comp (continuous_norm.pow 2))) isCompact_Icc).bddAbove

private lemma add_nonpos_mem_Icc {t : ℝ≥0} {θ : NonposReal} (hpos : 0 < (t : ℝ) + (θ : ℝ)) :
    (⟨(t : ℝ) + (θ : ℝ), hpos.le⟩ : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) t :=
  ⟨bot_le, NNReal.coe_le_coe.mp (by
    change (t : ℝ) + (θ : ℝ) ≤ (t : ℝ); linarith [show (θ : ℝ) ≤ 0 from θ.2])⟩

theorem norm_segment_le {n : ℕ} {r : ℝ} {ξ : ExpCadlagPath n r} {x : ℝ≥0 → Euc n}
    (_hr : 0 < r) (hx : IsCadlag x) (hx0 : x 0 = ξ ⟨0, le_rfl⟩) (t : ℝ≥0) :
    ‖segment ξ x t‖ ≤ Real.exp (-r * (t : ℝ)) * ‖ξ‖ +
      Real.exp (-r * (t : ℝ)) * sSup ((fun s : ℝ≥0 ↦ Real.exp (r * (s : ℝ)) * ‖x s‖) ''
        Set.Icc 0 t) := by
  have hbdd := bddAbove_exp_mul_image_Icc r hx t
  have hsSup_nonneg :
      0 ≤ sSup ((fun s : ℝ≥0 ↦ Real.exp (r * (s : ℝ)) * ‖x s‖) '' Set.Icc 0 t) :=
    le_trans (by positivity) (le_csSup hbdd ⟨0, ⟨le_rfl, t.2⟩, rfl⟩)
  refine csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩; dsimp only; rw [segment_apply hx hx0 t θ]
    by_cases hle : (t : ℝ) + (θ : ℝ) ≤ 0
    · rw [splicePath_of_nonpos _ _ hle]
      have hmul : Real.exp (r * (θ : ℝ)) * ‖ξ ⟨(t : ℝ) + (θ : ℝ), hle⟩‖ =
          Real.exp (-r * (t : ℝ)) * (Real.exp (r * ((t : ℝ) + (θ : ℝ))) *
            ‖ξ ⟨(t : ℝ) + (θ : ℝ), hle⟩‖) := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have h1 := mul_le_mul_of_nonneg_left
        (ExpCadlagPath.exp_mul_norm_le_norm ξ ⟨(t : ℝ) + (θ : ℝ), hle⟩)
        (Real.exp_pos (-r * (t : ℝ))).le
      linarith [hmul, mul_nonneg (Real.exp_pos (-r * (t : ℝ))).le hsSup_nonneg]
    · have hpos : 0 < (t : ℝ) + (θ : ℝ) := not_le.mp hle
      let s : ℝ≥0 := ⟨(t : ℝ) + (θ : ℝ), hpos.le⟩
      rw [splicePath_of_pos _ _ hpos]
      have hmul : Real.exp (r * (θ : ℝ)) * ‖x s‖ =
          Real.exp (-r * (t : ℝ)) * (Real.exp (r * (s : ℝ)) * ‖x s‖) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2
        dsimp only [s]; change r * (θ : ℝ) = -r * (t : ℝ) + r * ((t : ℝ) + (θ : ℝ)); ring
      have h1 := mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, add_nonpos_mem_Icc hpos, rfl⟩)
        (Real.exp_pos (-r * (t : ℝ))).le
      linarith [hmul, mul_nonneg (Real.exp_pos (-r * (t : ℝ))).le (norm_nonneg ξ)])

theorem norm_segment_sub_sq_le {n : ℕ} {r : ℝ} {ξ : ExpCadlagPath n r} {x y : ℝ≥0 → Euc n}
    (hx : IsCadlag x) (hy : IsCadlag y) (hx0 : x 0 = ξ ⟨0, le_rfl⟩) (hy0 : y 0 = ξ ⟨0, le_rfl⟩)
    (t : ℝ≥0) :
    ‖segment ξ x t - segment ξ y t‖ ^ 2 ≤ Real.exp (-2 * r * (t : ℝ)) *
      sSup ((fun s : ℝ≥0 ↦ Real.exp (2 * r * (s : ℝ)) * ‖x s - y s‖ ^ 2) '' Set.Icc 0 t) := by
  have hbdd := bddAbove_exp_mul_sq_image_Icc (2 * r) (hx.sub hy) t
  set B := Real.exp (-2 * r * (t : ℝ)) *
      sSup ((fun s : ℝ≥0 ↦ Real.exp (2 * r * (s : ℝ)) * ‖x s - y s‖ ^ 2) '' Set.Icc 0 t)
  have hB_nonneg : 0 ≤ B := mul_nonneg (Real.exp_pos _).le
    (le_trans (by positivity) (le_csSup hbdd ⟨0, ⟨le_rfl, t.2⟩, rfl⟩))
  have hnorm_le : ‖segment ξ x t - segment ξ y t‖ ≤ Real.sqrt B :=
    csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩; refine Real.le_sqrt_of_sq_le ?_; dsimp only
    simp only [ExpCadlagPath.coe_sub, Pi.sub_apply, segment_apply hx hx0 t θ,
      segment_apply hy hy0 t θ]
    by_cases hle : (t : ℝ) + (θ : ℝ) ≤ 0
    · simp [splicePath_of_nonpos _ _ hle, hB_nonneg]
    · have hpos : 0 < (t : ℝ) + (θ : ℝ) := not_le.mp hle
      let s : ℝ≥0 := ⟨(t : ℝ) + (θ : ℝ), hpos.le⟩
      rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos, mul_pow, ← Real.exp_nat_mul]
      have hexp : Real.exp (↑(2 : ℕ) * (r * (θ : ℝ))) =
          Real.exp (-2 * r * (t : ℝ)) * Real.exp (2 * r * (s : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [s]
        change ↑(2 : ℕ) * (r * (θ : ℝ)) = -2 * r * (t : ℝ) + 2 * r * ((t : ℝ) + (θ : ℝ)); ring
      rw [hexp, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, add_nonpos_mem_Icc hpos, rfl⟩)
        (Real.exp_pos _).le)
  simpa [Real.sq_sqrt hB_nonneg] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

theorem measurable_segment_cylindrical {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {r : ℝ}
    (ξ : ExpCadlagPath n r) {X : ℝ≥0 → Ω → Euc n}
    (hX : ∀ ω, IsCadlag (fun s ↦ X s ω)) (hX0 : ∀ ω, X 0 ω = ξ ⟨0, le_rfl⟩)
    (hm : ∀ s, Measurable (X s)) (t : ℝ≥0) :
    Measurable[‹MeasurableSpace Ω›, cylindricalMeasurableSpace n r]
      (fun ω ↦ segment ξ (fun s ↦ X s ω) t) := by
  rw [measurable_iff_comap_le]; dsimp only [cylindricalMeasurableSpace]
  rw [MeasurableSpace.comap_iSup]; refine iSup_le fun θ ↦ ?_
  rw [MeasurableSpace.comap_comp]; refine Measurable.comap_le ?_
  have heq : ((fun φ : ExpCadlagPath n r ↦ φ θ) ∘ fun ω ↦ segment ξ (fun s ↦ X s ω) t) =
      fun ω ↦ splicePath ξ (fun s ↦ X s ω) ((t : ℝ) + (θ : ℝ)) :=
    funext fun ω ↦ segment_apply (hX ω) (hX0 ω) t θ
  rw [heq]; by_cases hle : (t : ℝ) + (θ : ℝ) ≤ 0
  · simp_rw [splicePath_of_nonpos _ _ hle]; exact measurable_const
  · simp_rw [splicePath_of_pos _ _ (not_le.mp hle)]; exact hm _

end Segment

/-! ### Exponential-moment probability measures and Tonelli–Fubini delay bounds -/

section DelayBounds

/-- The exponential moment $\mu^{(\kappa)} := \int_{-\infty}^0 e^{-\kappa\theta}\,d\mu(\theta)$. -/
noncomputable def expMoment (μ : Measure NonposReal) (κ : ℝ) : ℝ :=
  ∫ θ : NonposReal, Real.exp (-κ * (θ : ℝ)) ∂μ

/-- Definitional unfolding of `expMoment`. -/
theorem expMoment_def (μ : Measure NonposReal) (κ : ℝ) :
    expMoment μ κ = ∫ θ : NonposReal, Real.exp (-κ * (θ : ℝ)) ∂μ := rfl

/-- Membership of $\mu$ in the exponential-moment class $M_\kappa$. -/
def HasExpMoment (μ : Measure NonposReal) (κ : ℝ) : Prop :=
  Integrable (fun θ : NonposReal ↦ Real.exp (-κ * (θ : ℝ))) μ

theorem hasExpMoment_mono {μ : Measure NonposReal} {κ₁ κ₂ : ℝ}
    (h : κ₁ ≤ κ₂) (hμ : HasExpMoment μ κ₂) : HasExpMoment μ κ₁ := by
  refine hμ.mono' (Continuous.measurable (Real.continuous_exp.comp
    (continuous_const.mul continuous_subtype_val))).aestronglyMeasurable ?_
  filter_upwards with θ; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonpos_right h θ.2; linarith)

theorem one_le_expMoment {μ : Measure NonposReal} [IsProbabilityMeasure μ]
    {κ : ℝ} (hκ : 0 ≤ κ) (hμ : HasExpMoment μ κ) : 1 ≤ expMoment μ κ := by
  have h1 : ∫ _ : NonposReal, (1 : ℝ) ∂μ = 1 := by simp
  rw [← h1]
  exact integral_mono (integrable_const 1) hμ fun θ ↦
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hκ) θ.2)

theorem measureReal_singleton_zero_le_expMoment {μ : Measure NonposReal}
    {κ : ℝ} (hμ : HasExpMoment μ κ) :
    μ.real {(⟨0, le_rfl⟩ : NonposReal)} ≤ expMoment μ κ := by
  rw [show μ.real {(⟨0, le_rfl⟩ : NonposReal)} =
      ∫ θ in ({(⟨0, le_rfl⟩ : NonposReal)} : Set NonposReal), Real.exp (-κ * (θ : ℝ)) ∂μ by
    rw [MeasureTheory.integral_singleton]; simp]
  exact setIntegral_le_integral hμ (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma stronglyMeasurable_of_isRightContinuous_real {n : ℕ} {f : ℝ → Euc n}
    (hf : IsRightContinuous f) : StronglyMeasurable f := by
  let g : ℕ → ℤ → Euc n := fun m k ↦ f (((k : ℝ) + 1) / (2 : ℝ) ^ m)
  let approx : ℕ → ℝ → ℝ := fun m u ↦ ((⌊u * (2 : ℝ) ^ m⌋ : ℤ) + 1 : ℝ) / (2 : ℝ) ^ m
  refine stronglyMeasurable_of_tendsto atTop (f := fun m u ↦ f (approx m u)) (fun m ↦ ?_)
    (tendsto_pi_nhds.mpr fun u ↦ (hf u).tendsto.comp ?_)
  · have hg : Measurable (g m) := Measurable.of_discrete
    exact hg.stronglyMeasurable.comp_measurable
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  · have hgt : ∀ m, u < approx m u := fun m ↦ by
      dsimp only [approx]; rw [lt_div_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) (Eventually.of_forall hgt)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hdiv : (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m ≤ u :=
      (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
    have h2 : approx m u = (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by
      dsimp only [approx]; rw [add_div, one_div_pow]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgt m).le)]; linarith

private lemma stronglyMeasurable_expCadlagPath {n : ℕ} {r : ℝ} (φ : ExpCadlagPath n r) :
    StronglyMeasurable (φ : NonposReal → Euc n) := by
  have hcad := isCadlag_splicePath φ (IsCadlag.const : IsCadlag fun _ : ℝ≥0 ↦ φ ⟨0, le_rfl⟩) rfl
  rw [show (φ : NonposReal → Euc n) = fun θ : NonposReal ↦
      splicePath φ (fun _ ↦ φ ⟨0, le_rfl⟩) (θ : ℝ) by
    funext θ; exact (splicePath_of_nonpos _ _ θ.2).symm]
  exact (stronglyMeasurable_of_isRightContinuous_real hcad.isRightContinuous).comp_measurable
    measurable_subtype_coe

private lemma stronglyMeasurable_nnreal_of_isCadlag {n : ℕ} {x : ℝ≥0 → Euc n} (hx : IsCadlag x) :
    StronglyMeasurable x := by
  let ξ₀ : ExpCadlagPath n 1 := ⟨fun _ ↦ x 0, IsCadlag.const, ⟨0, by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_mul_atBot one_pos)).smul_const (x 0)⟩⟩
  have hcad := isCadlag_splicePath ξ₀ hx rfl
  rw [show x = fun s : ℝ≥0 ↦ splicePath ξ₀ x (s : ℝ) by
    funext s; exact (splicePath_of_nonneg ξ₀ rfl s.2).symm]
  exact (stronglyMeasurable_of_isRightContinuous_real hcad.isRightContinuous).comp_measurable
    measurable_subtype_coe

theorem integrable_exp_mul_norm_rpow {n : ℕ} {r q : ℝ} (hq : 0 < q)
    {μ : Measure NonposReal} (hμ : HasExpMoment μ (q * r)) (φ : ExpCadlagPath n r) :
    Integrable (fun θ : NonposReal ↦ ‖φ θ‖ ^ q) μ := by
  have hsm : StronglyMeasurable (fun θ : NonposReal ↦ ‖φ θ‖ ^ q) :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hq.le).measurable.comp
      (stronglyMeasurable_expCadlagPath φ).measurable).stronglyMeasurable
  refine (hμ.mul_const (‖φ‖ ^ q)).mono' hsm.aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖φ θ‖ ^ q ≤ (Real.exp (-r * (θ : ℝ)) * ‖φ‖) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_eval_le_exp_neg_mul φ θ.2) hq.le
    _ = Real.exp (-(q * r) * (θ : ℝ)) * ‖φ‖ ^ q := by
        rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]; congr 2; ring

private lemma exp_two_mul_le_abs (r t s : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (2 * r * s) ≤ Real.exp (|2 * r| * t) :=
  Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (le_abs_self (2 * r)) hs0).trans
    (mul_le_mul_of_nonneg_left hst (abs_nonneg (2 * r)))

private lemma integral_exp_mul_delay_master {μ : Measure NonposReal} [IsProbabilityMeasure μ]
    {r t κ : ℝ} (ht : 0 ≤ t) (hμ2 : HasExpMoment μ (2 * r)) (hμκ : HasExpMoment μ κ)
    {F : ℝ → NonposReal → ℝ} (hF_sm : StronglyMeasurable (Function.uncurry F))
    (hF_nonneg : ∀ s θ, 0 ≤ F s θ)
    {Φ : ℝ≥0 → ℝ} (hΦ_sm : StronglyMeasurable Φ) (hΦ_nonneg : ∀ u, 0 ≤ Φ u)
    {M : ℝ} (hM : ∀ u ∈ Set.Icc (0 : ℝ≥0) t.toNNReal, Φ u ≤ M)
    (b : ℝ → ℝ) (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : IntervalIntegrable b volume 0 t)
    (h_neg : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal, s + (θ : ℝ) ≤ 0 →
      Real.exp (2 * r * s) * F s θ ≤ b s * Real.exp (-κ * (θ : ℝ)))
    (h_pos : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal, 0 < s + (θ : ℝ) →
      F s θ = Φ (s + (θ : ℝ)).toNNReal) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * (∫ θ : NonposReal, F s θ ∂μ) ≤
      expMoment μ κ * (∫ s in (0 : ℝ)..t, b s) +
        expMoment μ (2 * r) * ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * Φ s.toNNReal := by
  have hadd : Measurable (fun p : ℝ × NonposReal ↦ p.1 + (p.2 : ℝ)) :=
    (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable
  let P : ℝ → NonposReal → ℝ := fun s θ ↦
    if 0 < s + (θ : ℝ) then Real.exp (2 * r * s) * Φ (s + (θ : ℝ)).toNNReal else 0
  have hP_sm : StronglyMeasurable (Function.uncurry P) := StronglyMeasurable.ite
    (measurableSet_Ioi.preimage hadd)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
      (hΦ_sm.comp_measurable (continuous_real_toNNReal.measurable.comp hadd)))
    stronglyMeasurable_const
  have hP_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal,
      ‖P s θ‖ ≤ Real.exp (|2 * r| * t) * max M 0 := fun s hs θ ↦ by
    dsimp only [P]; split_ifs with hpos
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΦ_nonneg _))]
      exact mul_le_mul (exp_two_mul_le_abs r t s hs.1.le hs.2)
        ((hM _ ⟨bot_le, Real.toNNReal_le_toNNReal
          (by linarith [hs.2, show (θ : ℝ) ≤ 0 from θ.2])⟩).trans (le_max_left _ _))
        (hΦ_nonneg _) (Real.exp_pos _).le
    · rw [norm_zero]; positivity
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hP_int : Integrable (Function.uncurry P) (ν.prod μ) :=
    (integrable_const (Real.exp (|2 * r| * t) * max M 0)).mono' hP_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
        fun p hp ↦ hP_bdd p.1 hp p.2)
  have hint_rhs_Φ : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * Φ s.toNNReal) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine (integrable_const (Real.exp (|2 * r| * t) * max M 0)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable.mul
        (hΦ_sm.comp_measurable continuous_real_toNNReal.measurable)).aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΦ_nonneg _))]
    exact mul_le_mul (exp_two_mul_le_abs r t s hs.1.le hs.2)
      ((hM _ ⟨bot_le, Real.toNNReal_le_toNNReal hs.2⟩).trans (le_max_left _ _))
      (hΦ_nonneg _) (Real.exp_pos _).le
  have hP_tonelli : (∫ s, ∫ θ : NonposReal, P s θ ∂μ ∂ν) ≤
      expMoment μ (2 * r) * ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * Φ s.toNNReal := by
    rw [MeasureTheory.integral_integral_swap hP_int]
    have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * Φ s.toNNReal :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hΦ_nonneg _)
    calc ∫ θ : NonposReal, ∫ s, P s θ ∂ν ∂μ
        ≤ ∫ θ : NonposReal, Real.exp (-(2 * r) * (θ : ℝ)) *
            (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * Φ s.toNNReal) ∂μ := by
          refine integral_mono hP_int.integral_prod_right (hμ2.mul_const _) fun θ ↦ ?_
          by_cases hθt : t + (θ : ℝ) ≤ 0
          · rw [setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              simp [P, not_lt.mpr (by linarith [hs.2] : s + (θ : ℝ) ≤ 0)]]
            exact mul_nonneg (Real.exp_pos _).le hI_nn
          · have hθ_pos : 0 < t + (θ : ℝ) := not_le.mp hθt
            let T : Set ℝ := {s : ℝ | 0 < s + (θ : ℝ)}
            have hT : MeasurableSet T := measurableSet_Ioi.preimage (measurable_id.add_const _)
            have hP_ind : (fun s ↦ P s θ) = T.indicator
                (fun s ↦ Real.exp (2 * r * s) * Φ (s + (θ : ℝ)).toNNReal) := by
              ext s; simp [P, T, Set.indicator_apply]
            have hI : Set.Ioc 0 t ∩ T = Set.Ioc (-(θ : ℝ)) t := by
              ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, T, Set.mem_ofPred_eq]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1.2⟩,
                fun h ↦ ⟨⟨by linarith [show (θ : ℝ) ≤ 0 from θ.2], h.2⟩, by linarith⟩⟩
            have h_eq1 : ∫ s in Set.Ioc 0 t, P s θ =
                ∫ s in (-(θ : ℝ))..t, Real.exp (2 * r * s) * Φ (s + (θ : ℝ)).toNNReal := by
              rw [hP_ind, setIntegral_indicator hT, hI,
                ← intervalIntegral.integral_of_le (by linarith)]
            have h_eq2 : (∫ s in (-(θ : ℝ))..t, Real.exp (2 * r * s) * Φ (s + (θ : ℝ)).toNNReal) =
                Real.exp (-(2 * r) * (θ : ℝ)) *
                  ∫ u in (0 : ℝ)..(t + (θ : ℝ)), Real.exp (2 * r * u) * Φ u.toNNReal := by
              have hexp : ∀ s : ℝ, Real.exp (2 * r * s) * Φ (s + (θ : ℝ)).toNNReal =
                  Real.exp (-(2 * r) * (θ : ℝ)) * (Real.exp (2 * r * (s + (θ : ℝ))) *
                    Φ (s + (θ : ℝ)).toNNReal) := fun s ↦ by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
              simp_rw [hexp]; rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_comp_add_right
                  (fun u ↦ Real.exp (2 * r * u) * Φ u.toNNReal) (θ : ℝ)]; simp
            rw [h_eq1, h_eq2]
            exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl
              hθ_pos.le (by linarith [show (θ : ℝ) ≤ 0 from θ.2]) (Eventually.of_forall fun u ↦
                mul_nonneg (Real.exp_pos _).le (hΦ_nonneg _)) hint_rhs_Φ) (Real.exp_pos _).le
      _ = expMoment μ (2 * r) * ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * Φ s.toNNReal := by
          rw [integral_mul_const]; rfl
  have h_pt : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) * (∫ θ : NonposReal, F s θ ∂μ) ≤
      b s * expMoment μ κ + ∫ θ : NonposReal, P s θ ∂μ := fun s hs ↦ by
    have hint_P : Integrable (fun θ : NonposReal ↦ P s θ) μ :=
      (integrable_const (Real.exp (|2 * r| * t) * max M 0)).mono'
        (hP_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ hP_bdd s hs θ)
    have hint_neg : Integrable (fun θ : NonposReal ↦ b s * Real.exp (-κ * (θ : ℝ))) μ :=
      hμκ.const_mul (b s)
    have hF_s : StronglyMeasurable (fun θ : NonposReal ↦ Real.exp (2 * r * s) * F s θ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
        hF_sm).comp_measurable (measurable_const.prodMk measurable_id)
    have h_ub : ∀ θ : NonposReal,
        Real.exp (2 * r * s) * F s θ ≤ b s * Real.exp (-κ * (θ : ℝ)) + P s θ := fun θ ↦ by
      by_cases hle : s + (θ : ℝ) ≤ 0
      · have hP0 : 0 ≤ P s θ := by
          dsimp only [P]; split_ifs; exacts [mul_nonneg (Real.exp_pos _).le (hΦ_nonneg _), le_rfl]
        linarith [h_neg s hs θ hle]
      · have hpos := not_le.mp hle
        have hPeq : P s θ = Real.exp (2 * r * s) * F s θ := by
          dsimp only [P]; simp only [hpos, ↓reduceIte, h_pos s hs θ hpos]
        linarith [mul_nonneg (hb_nonneg s) (Real.exp_pos (-κ * (θ : ℝ))).le]
    have hint_F : Integrable (fun θ : NonposReal ↦ Real.exp (2 * r * s) * F s θ) μ :=
      (hint_neg.add hint_P).mono' hF_s.aestronglyMeasurable (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF_nonneg s θ))]; exact h_ub θ)
    rw [← integral_const_mul]
    calc ∫ θ : NonposReal, Real.exp (2 * r * s) * F s θ ∂μ
        ≤ ∫ θ : NonposReal, (b s * Real.exp (-κ * (θ : ℝ)) + P s θ) ∂μ :=
          integral_mono hint_F (hint_neg.add hint_P) h_ub
      _ = b s * expMoment μ κ + ∫ θ : NonposReal, P s θ ∂μ := by
          rw [integral_add hint_neg hint_P, integral_const_mul]; rfl
  have hb_ν : Integrable (fun s : ℝ ↦ b s * expMoment μ κ) ν :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hb_int).mul_const _
  have hint_rhs : Integrable (fun s : ℝ ↦ b s * expMoment μ κ + ∫ θ : NonposReal, P s θ ∂μ) ν :=
    hb_ν.add hP_int.integral_prod_left
  have hG_sm : StronglyMeasurable
      (Function.uncurry fun s (θ : NonposReal) ↦ Real.exp (2 * r * s) * F s θ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul hF_sm
  have hint_G : Integrable (fun s : ℝ ↦ ∫ θ : NonposReal, Real.exp (2 * r * s) * F s θ ∂μ) ν :=
    hint_rhs.mono' (hG_sm.integral_prod_right (ν := μ)).aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun θ ↦
          mul_nonneg (Real.exp_pos _).le (hF_nonneg s θ))]
        exact (integral_const_mul _ _).trans_le (h_pt s hs))
  have hint_lhs : Integrable (fun s : ℝ ↦ Real.exp (2 * r * s) * (∫ θ : NonposReal, F s θ ∂μ)) ν :=
    hint_G.congr (Eventually.of_forall fun s ↦ by
      dsimp only; exact integral_const_mul (μ := μ) (Real.exp (2 * r * s)) (F s))
  have h_mono : (∫ s, Real.exp (2 * r * s) * ∫ θ : NonposReal, F s θ ∂μ ∂ν) ≤
      ∫ s, (b s * expMoment μ κ + ∫ θ : NonposReal, P s θ ∂μ) ∂ν :=
    integral_mono_ae hint_lhs hint_rhs (ae_restrict_mem measurableSet_Ioc |>.mono h_pt)
  have hP_int' : Integrable (fun s : ℝ ↦ ∫ θ : NonposReal, P s θ ∂μ) ν := hP_int.integral_prod_left
  rw [integral_add hb_ν hP_int', integral_mul_const] at h_mono
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  change (∫ s, Real.exp (2 * r * s) * ∫ θ : NonposReal, F s θ ∂μ ∂ν) ≤ _
  linarith

private lemma measurable_splice_add {n : ℕ} {r : ℝ} {ξ : ExpCadlagPath n r}
    {x : ℝ≥0 → Euc n} (hx : IsCadlag x) (hx0 : x 0 = ξ ⟨0, le_rfl⟩) :
    Measurable (fun p : ℝ × NonposReal ↦ splicePath ξ x (p.1 + (p.2 : ℝ))) :=
  (stronglyMeasurable_of_isRightContinuous_real
    (isCadlag_splicePath ξ hx hx0).isRightContinuous).measurable.comp
    (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable

private lemma delay_integral_segment_eq {n : ℕ} {r t : ℝ} (ht : 0 ≤ t)
    {ξ : ExpCadlagPath n r} {x y : ℝ≥0 → Euc n} (hx : IsCadlag x) (hy : IsCadlag y)
    (hx0 : x 0 = ξ ⟨0, le_rfl⟩) (hy0 : y 0 = ξ ⟨0, le_rfl⟩)
    (μ : Measure NonposReal) (G : Euc n × Euc n → ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal, G (segment ξ x s.toNNReal θ, segment ξ y s.toNNReal θ) ∂μ)) =
      ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * (∫ θ : NonposReal,
        G (splicePath ξ x (s + (θ : ℝ)), splicePath ξ y (s + (θ : ℝ))) ∂μ) := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
  rw [segment_apply hx hx0 s.toNNReal θ, segment_apply hy hy0 s.toNNReal θ,
    Real.coe_toNNReal s hs.1.le]

theorem integral_exp_mul_delay_sq_le {n : ℕ} {r t : ℝ} (_hr : 0 < r)
    {μ₂ : Measure NonposReal} [IsProbabilityMeasure μ₂] (hμ₂ : HasExpMoment μ₂ (2 * r))
    {ξ : ExpCadlagPath n r} {x : ℝ≥0 → Euc n} (hx : IsCadlag x) (hx0 : x 0 = ξ ⟨0, le_rfl⟩)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal, ‖segment ξ x s.toNNReal θ‖ ^ 2 ∂μ₂) ≤
      t * ‖ξ‖ ^ 2 * expMoment μ₂ (2 * r) +
        expMoment μ₂ (2 * r) * ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * ‖x s.toNNReal‖ ^ 2 := by
  let F : ℝ → NonposReal → ℝ := fun s θ ↦ ‖splicePath ξ x (s + (θ : ℝ))‖ ^ 2
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    ((continuous_norm.pow 2).measurable.comp (measurable_splice_add hx hx0)).stronglyMeasurable
  have hx_sm : StronglyMeasurable (fun u : ℝ≥0 ↦ ‖x u‖ ^ 2) :=
    ((continuous_norm.pow 2).measurable.comp
      (stronglyMeasurable_nnreal_of_isCadlag hx).measurable).stronglyMeasurable
  obtain ⟨M, hM⟩ := bddAbove_exp_mul_sq_image_Icc 0 hx t.toNNReal
  have h_master := integral_exp_mul_delay_master (μ := μ₂) (κ := 2 * r) ht hμ₂ hμ₂ hF_sm
    (fun _ _ ↦ sq_nonneg _) hx_sm (fun _ ↦ sq_nonneg _) (fun u hu ↦ by simpa using hM ⟨u, hu, rfl⟩)
    (fun _ ↦ ‖ξ‖ ^ 2) (fun _ ↦ sq_nonneg _) intervalIntegrable_const
    (fun s _ θ hle ↦ by
      dsimp only [F]; rw [splicePath_of_nonpos _ _ hle]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_eval_le_exp_neg_mul ξ hle) 2
      have hexp2 : Real.exp (-r * (s + (θ : ℝ))) ^ 2 = Real.exp (-2 * r * (s + (θ : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h1 : Real.exp (2 * r * s) * (Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖) ^ 2 =
          ‖ξ‖ ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
        calc Real.exp (2 * r * s) * (Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖) ^ 2
            = ‖ξ‖ ^ 2 * (Real.exp (2 * r * s) * Real.exp (-2 * r * (s + (θ : ℝ)))) := by
              rw [mul_pow, hexp2]; ring
          _ = ‖ξ‖ ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
      exact (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans_eq h1)
    (fun _ _ _ hpos ↦ by
      dsimp only [F]; rw [splicePath_of_pos _ _ hpos, Real.toNNReal_of_nonneg hpos.le]; rfl)
  rw [delay_integral_segment_eq ht hx IsCadlag.const hx0 rfl μ₂ (fun p ↦ ‖p.1‖ ^ 2)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_master; linarith

theorem integral_exp_mul_delay_H_le {n : ℕ} {r q₁ q₂ K t : ℝ} (hr : 0 < r)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hK : 0 ≤ K)
    {μ₁ : Measure NonposReal} [IsProbabilityMeasure μ₁]
    (hμ₁ : HasExpMoment μ₁ (max (2 * r) (max (q₁ * r) (q₂ * r))))
    {H : Euc n × Euc n → ℝ} (hH_cont : Continuous H) (hH_nonneg : ∀ p, 0 ≤ H p)
    (_hH_diag : ∀ v, H (v, v) = 0) (hH_bdd : ∀ a b, H (a, b) ≤ K * (‖a‖ ^ q₁ + ‖b‖ ^ q₂))
    {ξ : ExpCadlagPath n r} {x : ℝ≥0 → Euc n} (hx : IsCadlag x) (hx0 : x 0 = ξ ⟨0, le_rfl⟩)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal, H (segment ξ x s.toNNReal θ, 0) ∂μ₁) ≤
      K * ‖ξ‖ ^ q₁ * expMoment μ₁ (q₁ * r) * ((Real.exp (2 * r * t) - 1) / (2 * r)) +
        expMoment μ₁ (2 * r) *
          ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (x s.toNNReal, 0) := by
  have hμ2 : HasExpMoment μ₁ (2 * r) := hasExpMoment_mono (le_max_left _ _) hμ₁
  have hμq : HasExpMoment μ₁ (q₁ * r) :=
    hasExpMoment_mono ((le_max_left _ _).trans (le_max_right _ _)) hμ₁
  let F : ℝ → NonposReal → ℝ := fun s θ ↦ H (splicePath ξ x (s + (θ : ℝ)), 0)
  have hF_sm : StronglyMeasurable (Function.uncurry F) := (hH_cont.measurable.comp
    ((measurable_splice_add hx hx0).prodMk measurable_const)).stronglyMeasurable
  have hx_sm : StronglyMeasurable (fun u : ℝ≥0 ↦ H (x u, 0)) := (hH_cont.measurable.comp
    ((stronglyMeasurable_nnreal_of_isCadlag hx).measurable.prodMk
      measurable_const)).stronglyMeasurable
  obtain ⟨M, hM⟩ := bddAbove_exp_mul_image_Icc 0 hx t.toNNReal
  have hM' : ∀ u ∈ Set.Icc (0 : ℝ≥0) t.toNNReal, H (x u, 0) ≤ K * (max M 0) ^ q₁ := fun u hu ↦ by
    have hnorm : ‖x u‖ ≤ max M 0 := le_trans (by simpa using hM ⟨u, hu, rfl⟩) (le_max_left _ _)
    calc H (x u, 0) ≤ K * (‖x u‖ ^ q₁ + ‖(0 : Euc n)‖ ^ q₂) := hH_bdd _ _
      _ = K * ‖x u‖ ^ q₁ := by simp [Real.zero_rpow hq₂.ne']
      _ ≤ K * (max M 0) ^ q₁ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hnorm hq₁.le) hK
  have h_master := integral_exp_mul_delay_master (μ := μ₁) (κ := q₁ * r) ht hμ2 hμq hF_sm
    (fun _ _ ↦ hH_nonneg _) hx_sm (fun _ ↦ hH_nonneg _) hM'
    (fun s ↦ K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s)) (fun _ ↦ by positivity)
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
    (fun s hs θ hle ↦ by
      dsimp only [F]; rw [splicePath_of_nonpos _ _ hle]
      have hH0 : H (ξ ⟨s + (θ : ℝ), hle⟩, 0) ≤ K * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ := by
        simpa [Real.zero_rpow hq₂.ne'] using hH_bdd (ξ ⟨s + (θ : ℝ), hle⟩) 0
      have hrp : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ ≤
          Real.exp (-(q₁ * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ q₁ := by
        calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ ≤ (Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖) ^ q₁ :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_eval_le_exp_neg_mul ξ hle) hq₁.le
          _ = Real.exp (-(q₁ * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ q₁ := by
              rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]; congr 2; ring
      have hqrs : 0 ≤ q₁ * r * s := mul_nonneg (mul_nonneg hq₁.le hr.le) hs.1.le
      have hexp_s : Real.exp (-(q₁ * r) * (s + (θ : ℝ))) ≤ Real.exp (-(q₁ * r) * (θ : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (2 * r * s) * H (ξ ⟨s + (θ : ℝ), hle⟩, 0)
          ≤ Real.exp (2 * r * s) * (K * (Real.exp (-(q₁ * r) * (θ : ℝ)) * ‖ξ‖ ^ q₁)) := by
            gcongr; exact hH0.trans (mul_le_mul_of_nonneg_left
              (hrp.trans (mul_le_mul_of_nonneg_right hexp_s (by positivity))) hK)
        _ = K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s) * Real.exp (-(q₁ * r) * (θ : ℝ)) := by ring)
    (fun _ _ _ hpos ↦ by
      dsimp only [F]; rw [splicePath_of_pos _ _ hpos, Real.toNNReal_of_nonneg hpos.le]; rfl)
  have hexp_int : ∫ s in (0 : ℝ)..t, K * ‖ξ‖ ^ q₁ * Real.exp (2 * r * s) =
      K * ‖ξ‖ ^ q₁ * ((Real.exp (2 * r * t) - 1) / (2 * r)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp u) (show 2 * r ≠ 0 by positivity)]
    simp [integral_exp, smul_eq_mul, div_eq_inv_mul]
  rw [delay_integral_segment_eq ht hx IsCadlag.const hx0 rfl μ₁ (fun p ↦ H (p.1, 0))]
  rw [hexp_int] at h_master; linarith

theorem integral_exp_mul_delay_sub_sq_le {n : ℕ} {r t : ℝ} (_hr : 0 < r)
    {μ₂ : Measure NonposReal} [IsProbabilityMeasure μ₂] (hμ₂ : HasExpMoment μ₂ (2 * r))
    {ξ : ExpCadlagPath n r} {x y : ℝ≥0 → Euc n}
    (hx : IsCadlag x) (hy : IsCadlag y) (hx0 : x 0 = ξ ⟨0, le_rfl⟩) (hy0 : y 0 = ξ ⟨0, le_rfl⟩)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal, ‖segment ξ x s.toNNReal θ - segment ξ y s.toNNReal θ‖ ^ 2 ∂μ₂) ≤
      expMoment μ₂ (2 * r) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * ‖x s.toNNReal - y s.toNNReal‖ ^ 2 := by
  let F : ℝ → NonposReal → ℝ := fun s θ ↦
    ‖splicePath ξ x (s + (θ : ℝ)) - splicePath ξ y (s + (θ : ℝ))‖ ^ 2
  have hF_sm : StronglyMeasurable (Function.uncurry F) := ((continuous_norm.pow 2).measurable.comp
    ((measurable_splice_add hx hx0).sub (measurable_splice_add hy hy0))).stronglyMeasurable
  have hxy_sm : StronglyMeasurable (fun u : ℝ≥0 ↦ ‖x u - y u‖ ^ 2) :=
    ((continuous_norm.pow 2).measurable.comp
      ((stronglyMeasurable_nnreal_of_isCadlag hx).measurable.sub
        (stronglyMeasurable_nnreal_of_isCadlag hy).measurable)).stronglyMeasurable
  obtain ⟨M, hM⟩ := bddAbove_exp_mul_sq_image_Icc 0 (hx.sub hy) t.toNNReal
  have h_master := integral_exp_mul_delay_master (μ := μ₂) (κ := 2 * r) ht hμ₂ hμ₂ hF_sm
    (fun _ _ ↦ sq_nonneg _) hxy_sm (fun _ ↦ sq_nonneg _) (fun u hu ↦ by simpa using hM ⟨u, hu, rfl⟩)
    (fun _ ↦ 0) (fun _ ↦ le_rfl) intervalIntegrable_const
    (fun s _ θ hle ↦ by simp [F, splicePath_of_nonpos _ _ hle])
    (fun _ _ _ hpos ↦ by
      dsimp only [F]; rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos,
        Real.toNNReal_of_nonneg hpos.le]; rfl)
  rw [delay_integral_segment_eq ht hx hy hx0 hy0 μ₂ (fun p ↦ ‖p.1 - p.2‖ ^ 2)]
  simpa using h_master

theorem integral_exp_mul_delay_sub_H_le {n : ℕ} {r t : ℝ} (_hr : 0 < r)
    {μ₁ : Measure NonposReal} [IsProbabilityMeasure μ₁] (hμ₁ : HasExpMoment μ₁ (2 * r))
    {H : Euc n × Euc n → ℝ} (hH_cont : Continuous H) (hH_nonneg : ∀ p, 0 ≤ H p)
    (hH_diag : ∀ v, H (v, v) = 0)
    {ξ : ExpCadlagPath n r} {x y : ℝ≥0 → Euc n}
    (hx : IsCadlag x) (hy : IsCadlag y) (hx0 : x 0 = ξ ⟨0, le_rfl⟩) (hy0 : y 0 = ξ ⟨0, le_rfl⟩)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal, H (segment ξ x s.toNNReal θ, segment ξ y s.toNNReal θ) ∂μ₁) ≤
      expMoment μ₁ (2 * r) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (x s.toNNReal, y s.toNNReal) := by
  let F : ℝ → NonposReal → ℝ := fun s θ ↦
    H (splicePath ξ x (s + (θ : ℝ)), splicePath ξ y (s + (θ : ℝ)))
  have hF_sm : StronglyMeasurable (Function.uncurry F) := (hH_cont.measurable.comp
    ((measurable_splice_add hx hx0).prodMk (measurable_splice_add hy hy0))).stronglyMeasurable
  have hxy_sm : StronglyMeasurable (fun u : ℝ≥0 ↦ H (x u, y u)) :=
    (hH_cont.measurable.comp ((stronglyMeasurable_nnreal_of_isCadlag hx).measurable.prodMk
      (stronglyMeasurable_nnreal_of_isCadlag hy).measurable)).stronglyMeasurable
  obtain ⟨Mx, hMx⟩ := bddAbove_exp_mul_image_Icc 0 hx t.toNNReal
  obtain ⟨My, hMy⟩ := bddAbove_exp_mul_image_Icc 0 hy t.toNNReal
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Euc n) (max Mx 0) |>.prod
    (isCompact_closedBall (0 : Euc n) (max My 0))).image hH_cont |>.isBounded).bddAbove
  have hM' : ∀ u ∈ Set.Icc (0 : ℝ≥0) t.toNNReal, H (x u, y u) ≤ M := fun u hu ↦ by
    have hxu : ‖x u‖ ≤ Mx := by simpa using hMx ⟨u, hu, rfl⟩
    have hyu : ‖y u‖ ≤ My := by simpa using hMy ⟨u, hu, rfl⟩
    exact hM ⟨(x u, y u), ⟨mem_closedBall_zero_iff.mpr (hxu.trans (le_max_left _ _)),
      mem_closedBall_zero_iff.mpr (hyu.trans (le_max_left _ _))⟩, rfl⟩
  have h_master := integral_exp_mul_delay_master (μ := μ₁) (κ := 2 * r) ht hμ₁ hμ₁ hF_sm
    (fun _ _ ↦ hH_nonneg _) hxy_sm (fun _ ↦ hH_nonneg _) hM'
    (fun _ ↦ 0) (fun _ ↦ le_rfl) intervalIntegrable_const
    (fun s _ θ hle ↦ by simp [F, splicePath_of_nonpos _ _ hle, hH_diag])
    (fun _ _ _ hpos ↦ by
      dsimp only [F]; rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos,
        Real.toNNReal_of_nonneg hpos.le]; rfl)
  rw [delay_integral_segment_eq ht hx hy hx0 hy0 μ₁ H]
  simpa using h_master

end DelayBounds

end Papers.arxiv_2509_01519
