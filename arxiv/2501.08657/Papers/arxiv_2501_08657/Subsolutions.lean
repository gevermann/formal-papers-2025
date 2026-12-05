module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.RadialRepresentation
public import Papers.arxiv_2501_08657.CharacteristicExponents
public import Papers.arxiv_2501_08657.Preliminaries
public import Papers.arxiv_2501_08657.OperatorCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Subsolution Barriers and Half-Space Decay Estimates

Formalizes the strict exterior subsolution barriers and polynomial lower decay bounds for
nonnegative half-space viscosity supersolutions in Galise–Ishii (`arXiv:2501.08657`):

* `Papers.«arxiv-2501.08657».lower_bound_of_subsol_exterior`: shared exterior viscosity
  comparison lemma yielding `c * ψ ≤ u` from a bounded $C^2$ strict subsolution outside $B_{R_0}$.
* `Papers.«arxiv-2501.08657».subsolBarrierPos`, `Papers.«arxiv-2501.08657».propSubsol`,
  `Papers.«arxiv-2501.08657».decayestimate`: strict subsolution barrier and decay estimate
  $u(x) \ge c x_N / |x|^{\bar\gamma + 2}$ for $\mathcal{I}^+_k$ when $k \ge 2$ or $s < 1/2$.
* `Papers.«arxiv-2501.08657».subsolBarrierHalf`, `Papers.«arxiv-2501.08657».propSubsol2`,
  `Papers.«arxiv-2501.08657».decayestimate2`: subsolution barrier and decay estimate
  $u(x) \ge c x_N / |x|^{\gamma + 2}$ for $\mathcal{I}^+_1$ with $1/2 \le s < 1$ and
  $\gamma \in (0, 1)$.
* `Papers.«arxiv-2501.08657».subsolBarrierNeg`, `Papers.«arxiv-2501.08657».propSubsol3`,
  `Papers.«arxiv-2501.08657».decayestimate3`: negative-power subsolution barrier and sharp decay
  estimate $u(x) \ge c x_N / |x|^{3 - 2s}$ for $\mathcal{I}^+_1$ when $1/2 < s < 1$.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`): Section 3.3, Proposition `\ref{propSubsol}`
(`\eqref{3012eq1}`–`\eqref{3012eq4}`), Proposition `\ref{decayestimate}` (`\eqref{3eq1}`,
`\eqref{3eq8}`), Proposition `\ref{propSubsol2}`, Proposition `\ref{decayestimate2}`, Proposition
`\ref{propSubsol3}` (`\eqref{0601eq5}`–`\eqref{0601eq7}`), and Proposition `\ref{decayestimate3}`
(`\eqref{0701eq1}`).

All results are proved under standard Lean axioms. Source discrepancies: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Shared exterior comparison principle -/

section ExteriorComparison

private lemma truncFracOpMax_add_const {k N : ℕ} (s c : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOpMax k s (fun y ↦ u y + c) x = truncFracOpMax k s u x := by
  simp only [truncFracOpMax_def, frameSumOp_def, dirFracOp_add_const]

/-- Exterior viscosity comparison helper: if `ψ ∈ C^2 ∩ L^∞` satisfies
$\mathcal{I}^+_k \psi > 0$ on $\mathbb{R}^N_+ \setminus \overline{B_{R_0}(0)}$, vanishes on
$\partial \mathbb{R}^N_+$, has the sign of $x_N$, and decays uniformly to $\le 0$ at infinity in
$\mathbb{R}^N_+$, then every nonnegative viscosity supersolution `u` of $\mathcal{I}^+_k u = 0$ in
$\mathbb{R}^N_+$ that is strictly positive and lower semicontinuous on $\overline{\mathbb{R}^N_+}$
dominates a positive multiple `c * ψ` everywhere on $\mathbb{R}^N$. -/
theorem lower_bound_of_subsol_exterior {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {R₀ : ℝ} (hR₀ : 1 < R₀)
    {ψ u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_bd : ∃ M, ∀ x, |ψ x| ≤ M)
    (hψ_sub : ∀ x ∈ halfSpacePos N, R₀ < ‖x‖ → 0 < truncFracOpMax k s ψ x)
    (hψ_neg : ∀ x, lastCoord x < 0 → ψ x < 0)
    (hψ_zero : ∀ x, lastCoord x = 0 → ψ x = 0)
    (hψ_pos : ∀ x, 0 < lastCoord x → 0 < ψ x)
    (hψ_decay : ∀ ε > 0, ∃ R₁ > R₀, ∀ x ∈ halfSpacePos N, R₁ ≤ ‖x‖ → ψ x ≤ ε)
    (hu_sup : IsViscositySupersol (.max k) s (halfSpacePos N) (fun _ _ ↦ 0) u)
    (hu_lsc : LowerSemicontinuousOn u (closure (halfSpacePos N)))
    (hu_pos : ∀ x ∈ closure (halfSpacePos N), 0 < u x)
    (hu_nn : ∀ x, 0 ≤ u x) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin N), c * ψ x ≤ u x := by
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (hk₀.trans hkN)
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  let K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 R₀ ∩ closure (halfSpacePos N)
  have hK_ne : K.Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR₀_pos.le, closure_halfSpacePos hN ▸ by simp⟩
  have hK_cp : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_closure
  obtain ⟨x_min, hx_minK, hx_min⟩ :=
    (hu_lsc.mono Set.inter_subset_right).exists_isMinOn hK_ne hK_cp
  set m : ℝ := u x_min
  have hm : 0 < m := hu_pos x_min hx_minK.2
  obtain ⟨M, hM⟩ := hψ_bd
  have hM_pos : 0 < M :=
    (hψ_pos (eLast N) (by simp [hN])).trans_le ((le_abs_self _).trans (hM (eLast N)))
  set c : ℝ := m / M
  have hc : 0 < c := div_pos hm hM_pos
  have h_on_K : ∀ x ∈ K, c * ψ x ≤ u x := fun x hx ↦
    ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) hc.le).trans_eq
      (div_mul_cancel₀ m hM_pos.ne')).trans (hx_min hx)
  have h_half_eps : ∀ ε > 0, ∀ x ∈ halfSpacePos N, c * ψ x ≤ u x + ε := by
    intro ε hε
    obtain ⟨R₁, _, hR₁⟩ := hψ_decay (ε / c) (div_pos hε hc)
    have h_far : ∀ z ∈ halfSpacePos N, R₁ ≤ ‖z‖ → c * ψ z ≤ ε := fun z hz hzr ↦
      (mul_le_mul_of_nonneg_left (hR₁ z hz hzr) hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')
    by_contra! hbad
    obtain ⟨y, hy_pos, hy_lt⟩ := hbad
    have hy_norm : ‖y‖ < R₁ := by
      by_contra hge; linarith [h_far y hy_pos (not_lt.1 hge), hu_nn y]
    let K₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 R₁ ∩ closure (halfSpacePos N)
    have hyK₁ : y ∈ K₁ :=
      ⟨Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hy_norm.le), subset_closure hy_pos⟩
    have h_lsc : LowerSemicontinuousOn (fun z ↦ u z + ε - c * ψ z) K₁ := by
      have h_sub : Continuous (fun z ↦ ε - c * ψ z) :=
        continuous_const.sub (continuous_const.mul hψ_cd.continuous)
      simpa [sub_eq_add_neg, add_assoc] using
        (hu_lsc.mono Set.inter_subset_right).add h_sub.continuousOn.lowerSemicontinuousOn
    obtain ⟨x_ε, hx_εK₁, hx_ε_min⟩ :=
      h_lsc.exists_isMinOn ⟨y, hyK₁⟩ ((isCompact_closedBall _ _).inter_right isClosed_closure)
    have hx_ε_lt : u x_ε + ε - c * ψ x_ε < 0 :=
      lt_of_le_of_lt (hx_ε_min hyK₁) (sub_neg.2 hy_lt)
    have hx_ε_pos : x_ε ∈ halfSpacePos N := by
      have hlc_nn : 0 ≤ lastCoord x_ε := by simpa [closure_halfSpacePos hN] using hx_εK₁.2
      rcases eq_or_lt_of_le hlc_nn with h0 | hpos
      · rw [hψ_zero x_ε h0.symm, mul_zero, sub_zero] at hx_ε_lt; linarith [hu_nn x_ε]
      · exact hpos
    have hx_ε_lt_R₁ : ‖x_ε‖ < R₁ := by
      have hle : ‖x_ε‖ ≤ R₁ := by simpa [dist_zero_right] using hx_εK₁.1
      rcases eq_or_lt_of_le hle with heq | hlt
      · linarith [h_far x_ε hx_ε_pos heq.symm.le, hu_nn x_ε]
      · exact hlt
    have hR₀_lt : R₀ < ‖x_ε‖ := by
      by_contra hle
      have hxK : x_ε ∈ K :=
        ⟨Metric.mem_closedBall.2 (by simpa [dist_zero_right] using not_lt.1 hle), hx_εK₁.2⟩
      linarith [h_on_K x_ε hxK]
    have h_global_min : ∀ z : EuclideanSpace ℝ (Fin N),
        u x_ε + ε - c * ψ x_ε ≤ u z + ε - c * ψ z := fun z ↦ by
      by_cases hz_cl : z ∈ closure (halfSpacePos N)
      · by_cases hz_ball : ‖z‖ ≤ R₁
        · exact hx_ε_min
            ⟨Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hz_ball), hz_cl⟩
        · have hlc_nn : 0 ≤ lastCoord z := by simpa [closure_halfSpacePos hN] using hz_cl
          rcases eq_or_lt_of_le hlc_nn with h0 | hpos
          · rw [hψ_zero z h0.symm, mul_zero, sub_zero]; linarith [hu_nn z, hx_ε_lt]
          · linarith [h_far z hpos (not_le.1 hz_ball).le, hu_nn z]
      · have hlc_neg : lastCoord z < 0 :=
          not_le.1 (by simpa [closure_halfSpacePos hN] using hz_cl)
        linarith [mul_neg_of_pos_of_neg hc (hψ_neg z hlc_neg), hu_nn z]
    let d : ℝ := u x_ε - c * ψ x_ε
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ c * ψ z + d
    have hφ_le : ∀ z, φ z ≤ u z := fun z ↦ by linarith [h_global_min z]
    have hφ_cd : ContDiff ℝ 2 φ := (hψ_cd.const_smul c).add contDiff_const
    let r : ℝ := lastCoord x_ε
    have hr : 0 < r := hx_ε_pos
    have hu_visc : truncFracOp (.max k) s (patchOnBall u φ x_ε r) x_ε + 0 ≤ 0 :=
      hu_sup.2.2 x_ε hx_ε_pos r hr (ball_subset_halfSpacePos le_rfl) φ hφ_cd.contDiffOn
        (by dsimp [φ, d]; ring) fun z _ ↦ hφ_le z
    have hφ_bd : ∀ z, |φ z| ≤ c * M + |d| := fun z ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_of_pos hc]; exact add_le_add (mul_le_mul_of_nonneg_left (hM z) hc.le) le_rfl
    have hφ_mem : MemGrowthSpace s φ :=
      MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hφ_cd.continuous.measurable hφ_bd
    have hpatch_mem : MemGrowthSpace s (patchOnBall u φ x_ε r) :=
      hu_sup.1.patchOnBall hr hφ_cd.continuous.continuousOn
    obtain ⟨r₁, M₁, hqφ⟩ := hasQuadDiffAt_of_contDiffAt (hφ_cd.contDiffAt (x := x_ε))
    have hpatch_cd : ContDiffAt ℝ 2 (patchOnBall u φ x_ε r) x_ε :=
      (hφ_cd.contDiffAt (x := x_ε)).congr_of_eventuallyEq <|
        Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr)) fun _ hz ↦
          patchOnBall_of_mem u φ hz
    obtain ⟨r₂, M₂, hqp⟩ := hasQuadDiffAt_of_contDiffAt hpatch_cd
    have h_patch_ge : ∀ z, φ z ≤ patchOnBall u φ x_ε r z := fun z ↦ by
      by_cases hz : z ∈ Metric.ball x_ε r
      · rw [patchOnBall_of_mem u φ hz]
      · rw [patchOnBall_of_notMem u φ hz]; exact hφ_le z
    have hmono := truncFracOp_mono_at (.max k) hkN hs₀ hs₁ hφ_mem hpatch_mem hx_ε_pos hqφ hqp
      h_patch_ge (patchOnBall_of_mem u φ (mem_ball_self hr)).symm
    have h_op_φ : truncFracOp (.max k) s φ x_ε = c * truncFracOpMax k s ψ x_ε := by
      rw [truncFracOp_max]
      change truncFracOpMax k s (fun z ↦ c * ψ z + d) x_ε = c * truncFracOpMax k s ψ x_ε
      rw [truncFracOpMax_add_const]
      simpa [truncFracOp_max] using truncFracOp_smul_nonneg (.max k) hkN hc.le ψ x_ε
    linarith [mul_pos hc (hψ_sub x_ε hx_ε_pos hR₀_lt)]
  refine ⟨c, hc, fun x ↦ ?_⟩
  by_cases hx : x ∈ halfSpacePos N
  · exact le_of_forall_pos_le_add fun ε hε ↦ h_half_eps ε hε x hx
  · rcases eq_or_lt_of_le (not_lt.1 (mem_halfSpacePos_iff.not.1 hx)) with h0 | hneg
    · rw [hψ_zero x h0, mul_zero]; exact hu_nn x
    · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (hψ_neg x hneg).le).trans (hu_nn x)

end ExteriorComparison

/-! ### Change-of-variables tails `f_γ`, `f_{-γ}` and radial derivatives -/

section TailIntegrals

private lemma rpow_sq_mul_half {a b p : ℝ} (ha : 0 ≤ a) :
    (a ^ 2 * b ^ 2) ^ (p / 2) = a ^ p * |b| ^ p := by
  have hsq : a ^ 2 * b ^ 2 = (a * |b|) ^ 2 := by rw [mul_pow, sq_abs]
  rw [hsq, ← Real.rpow_natCast (a * |b|) 2, ← Real.rpow_mul (mul_nonneg ha (abs_nonneg b))]
  have hexp : (2 : ℕ) * (p / 2) = p := by push_cast; ring
  rw [hexp, Real.mul_rpow ha (abs_nonneg b)]

private lemma radialPosProfile_bounded_Ioi {s γ : ℝ} (hs₀ : 0 < s) (hγ : 0 < γ) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * s), ∃ C > 0,
      ∀ t ≥ 0, |radialPosProfile 1 γ t| ≤ C * (1 + Real.sqrt t) ^ α := by
  obtain ⟨M, hM⟩ := exists_bound_radialPosFun (N := 1) one_pos hγ
  refine ⟨0, ⟨le_rfl, by linarith⟩, max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun t ht ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := Real.sqrt t • EuclideanSpace.single 0 (1 : ℝ)
  have hnorm : ‖x‖ ^ 2 = t := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0, mul_one, Real.sq_sqrt ht]
  have hx := hM x
  rw [radialPosFun_def, hnorm] at hx
  simpa using hx.trans (le_max_left _ _)

private lemma radialNegProfile_growth {s γ : ℝ} (hs : 1 / 2 < s) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * s), ∃ C > 0,
      ∀ t ≥ 0, |radialNegProfile γ t| ≤ C * (1 + Real.sqrt t) ^ α :=
  growth_of_memGrowthSpaceOn_radial (N := 1) le_rfl
    (memGrowthSpace_radialNegFun (N := 1) hs hγ₀ hγ₁)

private lemma integrableOn_abs_rpow_neg_Ioo {γ : ℝ} (hγ : γ < 1) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ (-γ)) (Set.Ioo (-1) 1) := by
  have hpos : IntegrableOn (fun y : ℝ ↦ y ^ (-γ)) (Set.Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have hpos_Ioo : IntegrableOn (fun y : ℝ ↦ |y| ^ (-γ)) (Set.Ioo 0 1) :=
    (hpos.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy.1]) measurableSet_Ioo
  have hneg_Ioo : IntegrableOn (fun y : ℝ ↦ |y| ^ (-γ)) (Set.Ioo (-1) 0) := by
    have himg : (fun x : ℝ ↦ -x) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1) 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      exact ⟨fun ⟨x, _, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hy ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
    rw [← himg]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
      (f := fun x : ℝ ↦ -x) (f' := fun _ ↦ -1) measurableSet_Ioo
      (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
      (fun y : ℝ ↦ |y| ^ (-γ))).2 ?_
    simpa [abs_neg] using hpos_Ioo
  have hsplit : Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1) 0 ∪ {0} ∪ Set.Ioo 0 1 := by
    ext y; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · exact Or.inl (Or.inl ⟨h1, hy⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hy, h2⟩
    · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hsplit]
  exact (hneg_Ioo.union (integrableOn_singleton (x := (0 : ℝ)) (hx := by simp))).union hpos_Ioo

private lemma radialDirIntegral_one_split_tail {s r : ℝ} (hr : 1 < r) {g φ : ℝ → ℝ}
    (hg_eq : ∀ t : ℝ, 1 ≤ t → g t = φ t)
    (hF_int : IntegrableOn (fun u : ℝ ↦
      (g (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + g (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) -
        2 * g (r ^ 2)) / u ^ (1 + 2 * s)) (Set.Ioi 0))
    (hG_int : IntegrableOn (fun u : ℝ ↦
      (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) -
        2 * φ (r ^ 2)) / u ^ (1 + 2 * s)) (Set.Ioi 0)) :
    radialDirIntegral s g r 1 =
      fracConst s * r ^ (-2 * s) * (∫ u in Set.Ioi (0 : ℝ),
        (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) -
          2 * φ (r ^ 2)) / u ^ (1 + 2 * s)) +
        fracConst s * ∫ y in Set.Ioo (-1 : ℝ) 1,
          (g (y ^ 2) - φ (y ^ 2)) / (r + y) ^ (1 + 2 * s) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have h1r : 1 / r < 1 := (div_lt_one hr0).2 hr
  let F : ℝ → ℝ := fun u ↦
    (g (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + g (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) - 2 * g (r ^ 2)) /
      u ^ (1 + 2 * s)
  let G : ℝ → ℝ := fun u ↦
    (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) - 2 * φ (r ^ 2)) /
      u ^ (1 + 2 * s)
  let T : ℝ := ∫ y in Set.Ioo (-1 : ℝ) 1, (g (y ^ 2) - φ (y ^ 2)) / (r + y) ^ (1 + 2 * s)
  have h_sub_eq : ∫ u in Set.Ioi (0 : ℝ), (F u - G u) =
      ∫ u in Set.Ioo (1 - 1 / r) (1 + 1 / r), (F u - G u) := by
    have hsub_set : Set.Ioo (1 - 1 / r) (1 + 1 / r) ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦
      mem_Ioi.2 (by linarith [hu.1, h1r])
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu_mem : u ∈ Set.Ioo (1 - 1 / r) (1 + 1 / r)
    · rw [Set.indicator_of_mem (hsub_set hu_mem), Set.indicator_of_mem hu_mem]
    · by_cases hu_pos : u ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hu_pos, Set.indicator_of_notMem hu_mem]
        have hu_abs : 1 / r ≤ |1 - u| := by
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu_mem
          rcases hu_mem with h | h
          · exact (le_abs_self _).trans' (by linarith)
          · rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)
        have hm1 : 1 ≤ r ^ 2 * (1 + u ^ 2 - 2 * u * 1) := by
          rw [show r ^ 2 * (1 + u ^ 2 - 2 * u * 1) = (r * |1 - u|) ^ 2 by
            rw [mul_pow, sq_abs]; ring]
          exact one_le_pow₀ ((mul_one_div_cancel hr0.ne').symm.trans_le
            (mul_le_mul_of_nonneg_left hu_abs hr0.le))
        have hp1 : 1 ≤ r ^ 2 * (1 + u ^ 2 + 2 * u * 1) := by
          nlinarith [sq_nonneg u, hr2, mem_Ioi.1 hu_pos]
        simp only [F, G, hg_eq _ hp1, hg_eq _ hm1, hg_eq _ hr2, sub_self]
      · rw [Set.indicator_of_notMem hu_pos, Set.indicator_of_notMem hu_mem]
  have h_fg_Ioo : Set.EqOn (fun u ↦ F u - G u)
      (fun u : ℝ ↦ (g (r ^ 2 * (1 - u) ^ 2) - φ (r ^ 2 * (1 - u) ^ 2)) / u ^ (1 + 2 * s))
      (Set.Ioo (1 - 1 / r) (1 + 1 / r)) := fun u hu ↦ by
    have hp1 : 1 ≤ r ^ 2 * (1 + u ^ 2 + 2 * u * 1) := by
      nlinarith [sq_nonneg u, hr2, show 0 < u by linarith [hu.1, h1r]]
    simp only [F, G, hg_eq _ hp1, hg_eq _ hr2, show 1 + u ^ 2 - 2 * u * 1 = (1 - u) ^ 2 by ring]
    ring
  have himg : (fun y : ℝ ↦ 1 + y / r) '' Set.Ioo (-1) 1 = Set.Ioo (1 - 1 / r) (1 + 1 / r) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have h_neg : -(1 / r) < y / r := by rw [← neg_div]; exact div_lt_div_of_pos_right hy1 hr0
      exact ⟨by linarith, by linarith [div_lt_div_of_pos_right hy2 hr0]⟩
    · intro ⟨hu1, hu2⟩
      refine ⟨r * (u - 1), ⟨?_, ?_⟩, by field_simp [hr0.ne']; ring⟩
      · have h1 : r * (-(1 / r)) = -1 := by field_simp [hr0.ne']
        linarith [mul_lt_mul_of_pos_left (by linarith : -(1 / r) < u - 1) hr0]
      · linarith [mul_one_div_cancel hr0.ne',
          mul_lt_mul_of_pos_left (by linarith : u - 1 < 1 / r) hr0]
  have hcov : ∫ u in Set.Ioo (1 - 1 / r) (1 + 1 / r),
        (g (r ^ 2 * (1 - u) ^ 2) - φ (r ^ 2 * (1 - u) ^ 2)) / u ^ (1 + 2 * s) =
      r ^ (2 * s) * T := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul (f' := fun _ ↦ r⁻¹) measurableSet_Ioo
      (fun y _ ↦ (((hasDerivAt_id' y).div_const r).const_add 1).congr_deriv
        (by ring) |>.hasDerivWithinAt)
      (fun _ _ _ _ h ↦ (div_left_inj₀ hr0.ne').1 (add_left_cancel h)),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < r + y := by linarith [hy.1]
    have hsq_y : r ^ 2 * (1 - (1 + y / r)) ^ 2 = y ^ 2 := by
      rw [show 1 - (1 + y / r) = -y / r by ring, div_pow, neg_sq]; field_simp [hr0.ne']
    have hpow_den : (1 + y / r) ^ (1 + 2 * s) = (r + y) ^ (1 + 2 * s) / r ^ (1 + 2 * s) := by
      rw [show 1 + y / r = (r + y) / r by field_simp [hr0.ne']]; exact Real.div_rpow hy0.le hr0.le _
    have hrp : r ^ (1 + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
    have hyp : (r + y) ^ (1 + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    rw [smul_eq_mul, abs_of_pos (inv_pos.2 hr0), hsq_y, hpow_den,
      show r⁻¹ * ((g (y ^ 2) - φ (y ^ 2)) / ((r + y) ^ (1 + 2 * s) / r ^ (1 + 2 * s))) =
        (r⁻¹ * r ^ (1 + 2 * s)) * ((g (y ^ 2) - φ (y ^ 2)) / (r + y) ^ (1 + 2 * s)) by
        field_simp [hr0.ne', hrp, hyp],
      ← Real.rpow_neg_one, ← Real.rpow_add hr0, show (-1 : ℝ) + (1 + 2 * s) = 2 * s by ring]
  have hF_int' : IntegrableOn F (Set.Ioi 0) := hF_int
  have hG_int' : IntegrableOn G (Set.Ioi 0) := hG_int
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), F u =
      (∫ u in Set.Ioi (0 : ℝ), G u) + ∫ u in Set.Ioi (0 : ℝ), (F u - G u) := by
    rw [integral_sub hF_int' hG_int']; ring
  rw [radialDirIntegral_def]
  change fracConst s * r ^ (-2 * s) * (∫ u in Set.Ioi (0 : ℝ), F u) = _
  rw [hsplit, h_sub_eq, setIntegral_congr_fun measurableSet_Ioo h_fg_Ioo, hcov, mul_add]
  have hmul : r ^ (-2 * s) * r ^ (2 * s) = 1 := by
    rw [← Real.rpow_add hr0, show -2 * s + 2 * s = 0 by ring, Real.rpow_zero]
  congr 1; calc fracConst s * r ^ (-2 * s) * (r ^ (2 * s) * T)
      = fracConst s * ((r ^ (-2 * s) * r ^ (2 * s)) * T) := by ring
    _ = fracConst s * T := by rw [hmul, one_mul]

private lemma radialDirIntegral_radialPosProfile_zero {s γ r : ℝ} (hr : 1 < r) :
    radialDirIntegral s (radialPosProfile 1 γ) r 0 = cPerp s γ * r ^ (-γ - 2 * s) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [radialDirIntegral_def]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ (radialPosProfile 1 γ (r ^ 2 * (1 + u ^ 2 + 2 * u * 0)) +
        radialPosProfile 1 γ (r ^ 2 * (1 + u ^ 2 - 2 * u * 0)) -
        2 * radialPosProfile 1 γ (r ^ 2)) / u ^ (1 + 2 * s))
      (fun u : ℝ ↦ ((r ^ 2 * (1 + u ^ 2 + 2 * u * 0)) ^ (-γ / 2) +
        (r ^ 2 * (1 + u ^ 2 - 2 * u * 0)) ^ (-γ / 2) -
        2 * (r ^ 2) ^ (-γ / 2)) / u ^ (1 + 2 * s)) (Set.Ioi 0) := by
    intro u (_ : 0 < u)
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hu2 : 1 ≤ r ^ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg u]
    simp only [mul_zero, add_zero, sub_zero, radialPosProfile_of_ge hr2, radialPosProfile_of_ge hu2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact radialIntegral_rpow_zero_eq_cPerp hr0 γ

private def radialPosTail (s γ r : ℝ) : ℝ :=
  ∫ y in Set.Ioo (-1 : ℝ) 1, (radialPosProfile 1 γ (y ^ 2) - |y| ^ (-γ)) / (r + y) ^ (1 + 2 * s)

private lemma radialDirIntegral_radialPosProfile_one {s γ r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hr : 1 < r) :
    radialDirIntegral s (radialPosProfile 1 γ) r 1 =
      cHatPos s γ * r ^ (-γ - 2 * s) + fracConst s * radialPosTail s γ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let φ : ℝ → ℝ := fun t ↦ t ^ (-γ / 2)
  have hF_int := integrableOn_radialDirIntegral hs₀ hs₁ hr0 (θ := 1) (by simp)
    ((contDiff_radialPosProfile one_pos).of_le (by norm_num))
    (radialPosProfile_bounded_Ioi hs₀ hγ₀)
  have hG_eq : Set.EqOn
      (fun u : ℝ ↦ (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) +
        φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) - 2 * φ (r ^ 2)) / u ^ (1 + 2 * s))
      (fun u : ℝ ↦ r ^ (-γ) * (((1 + u) ^ (-γ) + |1 - u| ^ (-γ) - 2) / u ^ (1 + 2 * s)))
      (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
    dsimp only [φ]
    rw [show 1 + u ^ 2 + 2 * u * 1 = (1 + u) ^ 2 by ring,
      show 1 + u ^ 2 - 2 * u * 1 = (1 - u) ^ 2 by ring,
      rpow_sq_mul_half hr0.le, rpow_sq_mul_half hr0.le,
      show (r ^ 2) ^ (-γ / 2) = r ^ (-γ) by
        simpa using rpow_sq_mul_half (a := r) (b := 1) (p := -γ) hr0.le,
      abs_of_pos (by linarith)]
    ring
  have hG_int : IntegrableOn (fun u : ℝ ↦
      (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) -
        2 * φ (r ^ 2)) / u ^ (1 + 2 * s)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_cHatPos hs₀ hs₁ (by linarith) hγ₁).const_mul (r ^ (-γ)))
      (fun u hu ↦ (hG_eq hu).symm) measurableSet_Ioi
  rw [radialDirIntegral_one_split_tail hr (fun _ ht ↦ radialPosProfile_of_ge ht) hF_int hG_int,
    radialIntegral_rpow_one_eq_cHatPos hr0 γ]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  rw [show (y ^ 2) ^ (-γ / 2) = |y| ^ (-γ) by
    simpa [one_pow, one_mul, Real.one_rpow] using
      rpow_sq_mul_half (a := 1) (b := y) (p := -γ) zero_le_one]

private def radialNegTail (s γ r : ℝ) : ℝ :=
  ∫ y in Set.Ioo (-1 : ℝ) 1, (radialNegProfile γ (y ^ 2) + |y| ^ γ) / (r + y) ^ (1 + 2 * s)

private lemma radialDirIntegral_radialNegProfile_one {s γ r : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 2 * s - 1) (hr : 1 < r) :
    radialDirIntegral s (radialNegProfile γ) r 1 =
      cHatNeg s γ * r ^ (γ - 2 * s) + fracConst s * radialNegTail s γ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let φ : ℝ → ℝ := fun t ↦ -(t ^ (γ / 2))
  have hF_int := integrableOn_radialDirIntegral (by linarith : 0 < s) hs₁ hr0 (θ := 1) (by simp)
    ((contDiff_radialNegProfile γ).of_le (by norm_num))
    (radialNegProfile_growth hs₀ hγ₀ (by linarith))
  have hG_eq : Set.EqOn
      (fun u : ℝ ↦ (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) +
        φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) - 2 * φ (r ^ 2)) / u ^ (1 + 2 * s))
      (fun u : ℝ ↦ r ^ γ * ((2 - (1 + u) ^ γ - |1 - u| ^ γ) / u ^ (1 + 2 * s)))
      (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
    dsimp only [φ]
    rw [show 1 + u ^ 2 + 2 * u * 1 = (1 + u) ^ 2 by ring,
      show 1 + u ^ 2 - 2 * u * 1 = (1 - u) ^ 2 by ring,
      rpow_sq_mul_half hr0.le, rpow_sq_mul_half hr0.le,
      show (r ^ 2) ^ (γ / 2) = r ^ γ by
        simpa using rpow_sq_mul_half (a := r) (b := 1) (p := γ) hr0.le,
      abs_of_pos (by linarith)]
    ring
  have hG_int : IntegrableOn (fun u : ℝ ↦
      (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) -
        2 * φ (r ^ 2)) / u ^ (1 + 2 * s)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_cHatNeg hs₀ hs₁ hγ₀.le hγ₁).const_mul (r ^ γ))
      (fun u hu ↦ (hG_eq hu).symm) measurableSet_Ioi
  rw [radialDirIntegral_one_split_tail hr (fun _ ht ↦ radialNegProfile_of_ge ht) hF_int hG_int]
  have hG_norm : (∫ u in Set.Ioi (0 : ℝ),
      (φ (r ^ 2 * (1 + u ^ 2 + 2 * u * 1)) + φ (r ^ 2 * (1 + u ^ 2 - 2 * u * 1)) -
        2 * φ (r ^ 2)) / u ^ (1 + 2 * s)) =
      ∫ τ in Set.Ioi (0 : ℝ), (2 * (r ^ 2) ^ (γ / 2) -
        (r ^ 2 * (1 + τ ^ 2 + 2 * τ * 1)) ^ (γ / 2) -
        (r ^ 2 * (1 + τ ^ 2 - 2 * τ * 1)) ^ (γ / 2)) / τ ^ (1 + 2 * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by dsimp [φ]; ring
  rw [hG_norm, radialIntegral_neg_rpow_one_eq_cHatNeg hr0 γ]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  rw [show -((y ^ 2) ^ (γ / 2)) = -(|y| ^ γ) by
    simpa [one_pow, one_mul, Real.one_rpow] using
      congrArg Neg.neg (rpow_sq_mul_half (a := 1) (b := y) (p := γ) zero_le_one), sub_neg_eq_add]

private lemma exists_deriv_tail_bound {φ g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hφ_int : IntegrableOn φ (Set.Ioo (-1) 1)) (hg_int : IntegrableOn g (Set.Ioo (-1) 1))
    (hg_nn : ∀ y ∈ Set.Ioo (-1) 1, 0 ≤ g y) (hφ_ge : ∀ y ∈ Set.Ioo (-1) 1, -g y ≤ φ y) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 < r → ∃ d : ℝ,
      HasDerivAt (fun t : ℝ ↦ ∫ y in Set.Ioo (-1) 1, φ y / (t + y) ^ (1 + 2 * s)) d r ∧
        -(C / (r - 1) ^ (2 + 2 * s)) ≤ -d := by
  have h12 : 0 < 1 + 2 * s := by linarith
  refine ⟨(1 + 2 * s) * ∫ y in Set.Ioo (-1) 1, g y,
    mul_nonneg h12.le (setIntegral_nonneg measurableSet_Ioo hg_nn), fun r₀ hr₀ ↦ ?_⟩
  let a : ℝ := (1 + r₀) / 2
  have ha1 : 1 < a := by dsimp [a]; linarith
  have har₀ : a < r₀ := by dsimp [a]; linarith
  have ha1_pos : 0 < a - 1 := sub_pos.2 ha1
  let U : Set ℝ := Set.Ioi a
  have hU : U ∈ 𝓝 r₀ := isOpen_Ioi.mem_nhds har₀
  let F : ℝ → ℝ → ℝ := fun r y ↦ φ y * (r + y) ^ (-(1 + 2 * s))
  let F' : ℝ → ℝ → ℝ := fun r y ↦ -(1 + 2 * s) * φ y * (r + y) ^ (-(2 + 2 * s))
  let bnd : ℝ → ℝ := fun y ↦ (1 + 2 * s) * (a - 1) ^ (-(2 + 2 * s)) * |φ y|
  have hcont_pow : ∀ r : ℝ, a < r → ∀ e : ℝ,
      AEStronglyMeasurable (fun y : ℝ ↦ (r + y) ^ e) (volume.restrict (Set.Ioo (-1) 1)) :=
    fun r hr e ↦
      (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
        dsimp; exact Or.inl (by linarith [hy.1, ha1, hr])).aestronglyMeasurable measurableSet_Ioo
  have hF_int : Integrable (F r₀) (volume.restrict (Set.Ioo (-1) 1)) := by
    refine (hφ_int.norm.const_mul ((a - 1) ^ (-(1 + 2 * s)))).mono'
      (hφ_int.aestronglyMeasurable.mul (hcont_pow r₀ har₀ _)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
    have hry : a - 1 ≤ r₀ + y := by linarith [hy.1]
    have hinv : (r₀ + y) ^ (-(1 + 2 * s)) ≤ (a - 1) ^ (-(1 + 2 * s)) :=
      Real.rpow_le_rpow_of_nonpos ha1_pos hry (by linarith)
    simp only [F, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (ha1_pos.trans_le hry).le _)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hinv (abs_nonneg (φ y))
  have h_bound : ∀ᵐ y ∂volume.restrict (Set.Ioo (-1) 1), ∀ r ∈ U, ‖F' r y‖ ≤ bnd y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy r (hr : a < r) ↦ ?_
    have hry : a - 1 ≤ r + y := by linarith [hy.1]
    have hinv : (r + y) ^ (-(2 + 2 * s)) ≤ (a - 1) ^ (-(2 + 2 * s)) :=
      Real.rpow_le_rpow_of_nonpos ha1_pos hry (by linarith)
    simp only [F', bnd, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos h12,
      abs_of_nonneg (Real.rpow_nonneg (ha1_pos.trans_le hry).le _)]
    calc (1 + 2 * s) * |φ y| * (r + y) ^ (-(2 + 2 * s))
        ≤ (1 + 2 * s) * |φ y| * (a - 1) ^ (-(2 + 2 * s)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (1 + 2 * s) * (a - 1) ^ (-(2 + 2 * s)) * |φ y| := by ring
  have h_diff : ∀ᵐ y ∂volume.restrict (Set.Ioo (-1) 1),
      ∀ r ∈ U, HasDerivAt (fun t ↦ F t y) (F' r y) r := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy r (hr : a < r) ↦ ?_
    have hd := (((hasDerivAt_id' r).add_const y).rpow_const (p := -(1 + 2 * s))
      (Or.inl (by linarith [hy.1] : 0 < r + y).ne')).const_mul (φ y)
    refine hd.congr_deriv ?_
    simp only [F', show -(1 + 2 * s) - 1 = -(2 + 2 * s) by ring]; ring
  have hderiv : HasDerivAt
      (fun r : ℝ ↦ ∫ y in Set.Ioo (-1) 1, φ y / (r + y) ^ (1 + 2 * s))
      (-(1 + 2 * s) * ∫ y in Set.Ioo (-1) 1, φ y / (r₀ + y) ^ (2 + 2 * s)) r₀ := by
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
      (Filter.eventually_of_mem hU fun r (hr : a < r) ↦
        hφ_int.aestronglyMeasurable.mul (hcont_pow r hr _))
      hF_int ((hφ_int.aestronglyMeasurable.const_mul _).mul (hcont_pow r₀ har₀ _))
      h_bound (hφ_int.norm.const_mul _) h_diff).2
    refine (hmain.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hU] with r (hr : a < r)
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      simp only [Pi.mul_apply, div_eq_mul_inv, Real.rpow_neg (by linarith [hy.1] : 0 ≤ r + y)]
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      simp only [F', div_eq_mul_inv, Real.rpow_neg (by linarith [hy.1] : 0 ≤ r₀ + y)]; ring
  refine ⟨_, hderiv, ?_⟩
  have hr1 : 0 < r₀ - 1 := sub_pos.2 hr₀
  have hright_int : IntegrableOn (fun y ↦ φ y / (r₀ + y) ^ (2 + 2 * s)) (Set.Ioo (-1) 1) := by
    refine (hφ_int.norm.const_mul ((r₀ - 1) ^ (-(2 + 2 * s)))).mono'
      ((hφ_int.aestronglyMeasurable.mul (hcont_pow r₀ har₀ (-(2 + 2 * s)))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
          rw [Pi.mul_apply, Real.rpow_neg (by linarith [hy.1] : 0 ≤ r₀ + y), ← div_eq_mul_inv])) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
    have hry : r₀ - 1 ≤ r₀ + y := by linarith [hy.1]
    have hry_pos : 0 < r₀ + y := hr1.trans_le hry
    have hinv : ((r₀ + y) ^ (2 + 2 * s))⁻¹ ≤ (r₀ - 1) ^ (-(2 + 2 * s)) := by
      rw [← Real.rpow_neg hry_pos.le]; exact Real.rpow_le_rpow_of_nonpos hr1 hry (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hry_pos _), div_eq_mul_inv]
    simpa [mul_comm, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hinv (abs_nonneg (φ y))
  have hmono : -((∫ y in Set.Ioo (-1) 1, g y) / (r₀ - 1) ^ (2 + 2 * s)) ≤
      ∫ y in Set.Ioo (-1) 1, φ y / (r₀ + y) ^ (2 + 2 * s) := by
    have hleft_int : IntegrableOn (fun y ↦ -g y / (r₀ - 1) ^ (2 + 2 * s)) (Set.Ioo (-1) 1) :=
      hg_int.neg.div_const ((r₀ - 1) ^ (2 + 2 * s))
    have h1 := setIntegral_mono_on hleft_int hright_int measurableSet_Ioo fun y hy ↦ ?_
    · rw [show (fun y ↦ -g y / (r₀ - 1) ^ (2 + 2 * s)) =
          fun y ↦ -((r₀ - 1) ^ (2 + 2 * s))⁻¹ * g y from funext fun y ↦ by ring,
        integral_const_mul] at h1
      simpa [div_eq_mul_inv, mul_comm, neg_mul] using h1
    · have hry : r₀ - 1 ≤ r₀ + y := by linarith [hy.1]
      have hry_pos : 0 < r₀ + y := hr1.trans_le hry
      have hinv : ((r₀ + y) ^ (2 + 2 * s))⁻¹ ≤ ((r₀ - 1) ^ (2 + 2 * s))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hr1 _) (Real.rpow_le_rpow hr1.le hry (by linarith))
      calc -g y / (r₀ - 1) ^ (2 + 2 * s) = -(g y * ((r₀ - 1) ^ (2 + 2 * s))⁻¹) := by ring
        _ ≤ -(g y * ((r₀ + y) ^ (2 + 2 * s))⁻¹) := by gcongr; exact hg_nn y hy
        _ = -g y / (r₀ + y) ^ (2 + 2 * s) := by ring
        _ ≤ φ y / (r₀ + y) ^ (2 + 2 * s) :=
            div_le_div_of_nonneg_right (hφ_ge y hy) (Real.rpow_nonneg hry_pos.le _)
  have hmul := mul_le_mul_of_nonneg_left hmono h12.le
  linarith [show -(-(1 + 2 * s) * ∫ y in Set.Ioo (-1) 1, φ y / (r₀ + y) ^ (2 + 2 * s)) =
    (1 + 2 * s) * ∫ y in Set.Ioo (-1) 1, φ y / (r₀ + y) ^ (2 + 2 * s) by ring,
    show -((1 + 2 * s) * (∫ y in Set.Ioo (-1) 1, g y) / (r₀ - 1) ^ (2 + 2 * s)) =
    (1 + 2 * s) * -((∫ y in Set.Ioo (-1) 1, g y) / (r₀ - 1) ^ (2 + 2 * s)) by ring]

private lemma exists_deriv_radialPosTail_bound {s γ : ℝ} (hs₀ : 0 < s) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 < r → ∃ d : ℝ, HasDerivAt (radialPosTail s γ) d r ∧
      -(C / (r - 1) ^ (2 + 2 * s)) ≤ -d := by
  let φ : ℝ → ℝ := fun y ↦ radialPosProfile 1 γ (y ^ 2) - |y| ^ (-γ)
  have hφ_int : IntegrableOn φ (Set.Ioo (-1) 1) :=
    (((contDiff_radialPosProfile one_pos).continuous.comp (continuous_pow 2)).continuousOn
      |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub (integrableOn_abs_rpow_neg_Ioo hγ₁)
  exact exists_deriv_tail_bound hs₀ hφ_int (integrableOn_abs_rpow_neg_Ioo hγ₁)
    (fun y _ ↦ Real.rpow_nonneg (abs_nonneg y) _)
    (fun y _ ↦ by linarith [radialPosProfile_pos one_pos hγ₀ (y ^ 2)])

private lemma exists_deriv_radialNegTail_bound {s γ : ℝ} (hs₀ : 0 < s) (hγ₀ : 0 < γ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 < r → ∃ d : ℝ, HasDerivAt (radialNegTail s γ) d r ∧
      -(C / (r - 1) ^ (2 + 2 * s)) ≤ -d := by
  let φ : ℝ → ℝ := fun y ↦ radialNegProfile γ (y ^ 2) + |y| ^ γ
  have hφ_int : IntegrableOn φ (Set.Ioo (-1) 1) :=
    ((((contDiff_radialNegProfile γ).continuous.comp (continuous_pow 2)).add
      (continuous_abs.rpow_const fun _ ↦ Or.inr hγ₀.le)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
  exact exists_deriv_tail_bound hs₀ hφ_int hφ_int.norm (fun y _ ↦ abs_nonneg _)
    (fun y _ ↦ neg_abs_le _)

end TailIntegrals

/-! ### Directional derivative bridge and frame-sum estimates -/

section FrameSumBridge

private lemma fderiv_radialFun_eLast {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun z ↦ g (‖z‖ ^ 2)) x (eLast N) = 2 * deriv g (‖x‖ ^ 2) * lastCoord x := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
    by simpa using (hasFDerivAt_id x).norm_sq
  have hg_at : HasDerivAt g (deriv g (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    (hg.differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt
  have hcomp : HasFDerivAt (fun z ↦ g (‖z‖ ^ 2))
      (deriv g (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x := hg_at.comp_hasFDerivAt x hsq
  rw [hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change deriv g (‖x‖ ^ 2) * (2 * ⟪x, eLast N⟫_ℝ) = 2 * deriv g (‖x‖ ^ 2) * lastCoord x
  rw [inner_eLast hN]
  ring

private lemma fderiv_radialPosFun_eLast_of_one_lt {N : ℕ} (hN : 1 ≤ N) {γ : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 < ‖x‖) :
    fderiv ℝ (radialPosFun (N := N) 1 γ) x (eLast N) = -γ * lastCoord x / ‖x‖ ^ (γ + 2) := by
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx2 : 1 < ‖x‖ ^ 2 := by nlinarith
  have hd_eq : radialPosProfile 1 γ =ᶠ[𝓝 (‖x‖ ^ 2)] fun t : ℝ ↦ t ^ (-γ / 2) :=
    Eventually.mono (isOpen_Ioi.mem_nhds hx2) fun _ (ht : 1 < _) ↦ radialPosProfile_of_ge ht.le
  have hd : deriv (radialPosProfile 1 γ) (‖x‖ ^ 2) = (-γ / 2) * (‖x‖ ^ 2) ^ (-γ / 2 - 1) := by
    rw [hd_eq.deriv_eq]
    exact (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hx2).ne')).deriv
  have hfun : radialPosFun (N := N) 1 γ = fun z ↦ radialPosProfile 1 γ (‖z‖ ^ 2) :=
    funext fun z ↦ radialPosFun_def 1 γ z
  rw [hfun, fderiv_radialFun_eLast hN
    ((contDiff_radialPosProfile one_pos).of_le (by norm_num)) x, hd]
  have hpow : (‖x‖ ^ 2) ^ (-γ / 2 - 1) = (‖x‖ ^ (γ + 2))⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx0.le, ← Real.rpow_neg hx0.le]
    congr 1; push_cast; ring
  rw [hpow, div_eq_mul_inv]; ring

private lemma fderiv_radialNegFun_eLast_of_one_lt {N : ℕ} (hN : 1 ≤ N) {γ : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 < ‖x‖) :
    fderiv ℝ (radialNegFun (N := N) γ) x (eLast N) = -γ * lastCoord x / ‖x‖ ^ (2 - γ) := by
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx2 : 1 < ‖x‖ ^ 2 := by nlinarith
  have hd_eq : radialNegProfile γ =ᶠ[𝓝 (‖x‖ ^ 2)] fun t : ℝ ↦ -(t ^ (γ / 2)) :=
    Eventually.mono (isOpen_Ioi.mem_nhds hx2) fun _ (ht : 1 < _) ↦ radialNegProfile_of_ge ht.le
  have hd : deriv (radialNegProfile γ) (‖x‖ ^ 2) = -(γ / 2) * (‖x‖ ^ 2) ^ (γ / 2 - 1) := by
    rw [hd_eq.deriv_eq]
    simpa using ((Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hx2).ne')).neg).deriv
  have hfun : radialNegFun (N := N) γ = fun z ↦ radialNegProfile γ (‖z‖ ^ 2) :=
    funext fun z ↦ radialNegFun_def γ z
  rw [hfun, fderiv_radialFun_eLast hN ((contDiff_radialNegProfile γ).of_le (by norm_num)) x, hd]
  have hpow : (‖x‖ ^ 2) ^ (γ / 2 - 1) = (‖x‖ ^ (2 - γ))⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx0.le, ← Real.rpow_neg hx0.le]
    congr 1; push_cast; ring
  rw [hpow, div_eq_mul_inv]; ring

private lemma tendsto_neg_slope_right {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun t : ℝ ↦ (f 0 - f t) / t) (𝓝[>] 0) (𝓝 (-d)) := by
  have hs1 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono 0 fun _ hm ↦ (Set.mem_Ioi.1 hm).ne')
  refine hs1.neg.congr' (Eventually.mono self_mem_nhdsWithin fun t _ ↦ ?_)
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul]; ring

private lemma frameSumOp_neg_fderiv_eLast_ge_of_radial {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hv_mem : MemGrowthSpace s (fun z : EuclideanSpace ℝ (Fin N) ↦ g (‖z‖ ^ 2)))
    (hbd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∃ M : ℝ,
      ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m (fun z ↦ g (‖z‖ ^ 2)) x‖ ≤ M)
    (hcase : (∃ M₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), |g (‖x‖ ^ 2)| ≤ M₀) ∨ 1 / 2 < s)
    {H : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hx_pos : x ∈ halfSpacePos N) (hx1 : 1 < ‖x‖)
    {H' : ℝ} (hH : ∀ r : ℝ, 1 < r →
      radialDirIntegral s g r 1 + (k - 1 : ℝ) * radialDirIntegral s g r 0 = H r)
    (hH_deriv : HasDerivAt H H' ‖x‖)
    (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) (hξ0 : frameVec ξ ⟨0, hk₀⟩ = ‖x‖⁻¹ • x) :
    -(H' * (lastCoord x / ‖x‖)) ≤
      frameSumOp s ξ (fun z ↦ -fderiv ℝ (fun w ↦ g (‖w‖ ^ 2)) z (eLast N)) x := by
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (hk₀.trans hkN)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (zero_lt_one.trans hx1).ne'
  have hx_norm_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ g (‖z‖ ^ 2)
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ frameSumOp s ξ v z
  have hv_cd3 : ContDiff ℝ 3 v := hg.comp (contDiff_norm_sq ℝ)
  have hv_cd2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hdiff_dir := fun i ↦ hasFDerivAt_dirFracOp hs₀ hs₁ (norm_frameVec ξ i) hv_cd3 hbd hcase x
  have ht : HasDerivAt (fun t : ℝ ↦ x + t • eLast N) (eLast N) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (eLast N)).const_add x).congr_deriv (one_smul _ _)
  have hF_line : HasDerivAt (fun t : ℝ ↦ F (x + t • eLast N)) (fderiv ℝ F x (eLast N)) 0 := by
    have hF_at : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • eLast N) := by
      rw [show x + (0 : ℝ) • eLast N = x by simp]
      exact (HasFDerivAt.fun_sum fun i _ ↦ hdiff_dir i).differentiableAt.hasFDerivAt
    exact hF_at.comp_hasDerivAt 0 ht
  have hfderiv_F_eq : fderiv ℝ F x (eLast N) =
      frameSumOp s ξ (fun z ↦ fderiv ℝ v z (eLast N)) x := by
    have h_fderiv_sum : fderiv ℝ F x =
        ∑ i : Fin k, fderiv ℝ (fun z ↦ dirFracOp s (frameVec ξ i) v z) x :=
      fderiv_fun_sum fun i _ ↦ (hdiff_dir i).differentiableAt
    rw [h_fderiv_sum, FunLike.coe_sum, Finset.sum_apply, frameSumOp_def]
    exact Finset.sum_congr rfl fun i _ ↦
      fderiv_dirFracOp_apply hs₀ hs₁ (norm_frameVec ξ i) hv_cd3 hbd hcase x (eLast N)
  have h_norm_line : HasDerivAt (fun t : ℝ ↦ ‖x + t • eLast N‖) (lastCoord x / ‖x‖) 0 := by
    have hsq := ht.norm_sq
    simp only [zero_smul, add_zero] at hsq
    have hsqrt0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x + (0 : ℝ) • eLast N‖ ^ 2)))
        (‖x + (0 : ℝ) • eLast N‖ ^ 2) := by
      rw [show ‖x + (0 : ℝ) • eLast N‖ ^ 2 = ‖x‖ ^ 2 by simp]
      exact Real.hasDerivAt_sqrt (sq_pos_of_pos hx_norm_pos).ne'
    refine ((hsqrt0.comp 0 hsq).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (Real.sqrt_sq (norm_nonneg _)).symm)).congr_deriv ?_
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg x), inner_eLast hN]
    field_simp [hx_norm_pos.ne']
  have hH_line : HasDerivAt (fun t : ℝ ↦ H ‖x + t • eLast N‖) (H' * (lastCoord x / ‖x‖)) 0 := by
    have hH_at : HasDerivAt H H' ‖x + (0 : ℝ) • eLast N‖ := by
      rwa [show ‖x + (0 : ℝ) • eLast N‖ = ‖x‖ by simp]
    exact hH_at.comp 0 h_norm_line
  have h_ineq_t : ∀ t : ℝ, 0 < t →
      (H ‖x‖ - H ‖x + t • eLast N‖) / t ≤ (F x - F (x + t • eLast N)) / t := by
    intro t ht_pos
    have hxt_pos : x + t • eLast N ∈ halfSpacePos N :=
      add_smul_eLast_mem_halfSpacePos hN hx_pos ht_pos.le
    have hxt_norm : 1 < ‖x + t • eLast N‖ := by
      have hsq : ‖x‖ ^ 2 < ‖x + t • eLast N‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_eLast hN, mul_one,
          real_inner_smul_right, inner_eLast hN]
        have hlc : 0 < lastCoord x := hx_pos
        nlinarith [sq_pos_of_pos ht_pos]
      exact hx1.trans (by nlinarith [norm_nonneg x, norm_nonneg (x + t • eLast N)])
    have hxt_ne : x + t • eLast N ≠ 0 := norm_ne_zero_iff.1 (zero_lt_one.trans hxt_norm).ne'
    have hFx : F x = H ‖x‖ := by
      dsimp only [F]
      rw [frameSumOp_radial_of_first_eq hk₀ hkN hs₀ hs₁ hv_cd2 hg_conv hg2_conv hv_mem hx_pos
        hx0 ξ hξ0, truncFracOpMax_radial hk₀ hkN hs₀ hs₁ hv_cd2 hg_conv hg2_conv hv_mem hx_pos hx0,
        hH ‖x‖ hx1]
    have hFt_le : F (x + t • eLast N) ≤ H ‖x + t • eLast N‖ := by
      obtain ⟨_, _, hq⟩ := hasQuadDiffAt_of_contDiffAt
        ((hv_cd3.of_le (by norm_num)).contDiffAt (x := x + t • eLast N))
      calc F (x + t • eLast N) ≤ truncFracOpMax k s v (x + t • eLast N) :=
            frameSumOp_le_truncFracOpMax hs₀ hs₁ hv_mem hxt_pos hq ξ
        _ = radialDirIntegral s g ‖x + t • eLast N‖ 1 +
              (k - 1 : ℝ) * radialDirIntegral s g ‖x + t • eLast N‖ 0 :=
            truncFracOpMax_radial hk₀ hkN hs₀ hs₁ hv_cd2 hg_conv hg2_conv hv_mem hxt_pos hxt_ne
        _ = H ‖x + t • eLast N‖ := hH _ hxt_norm
    rw [hFx]; exact div_le_div_of_nonneg_right (sub_le_sub_left hFt_le _) ht_pos.le
  have hlim_F := by simpa only [zero_smul, add_zero] using tendsto_neg_slope_right hF_line
  have hlim_H := by simpa only [zero_smul, add_zero] using tendsto_neg_slope_right hH_line
  have hle := le_of_tendsto_of_tendsto hlim_H hlim_F
    (Eventually.mono self_mem_nhdsWithin fun t (ht_p : 0 < t) ↦ h_ineq_t t ht_p)
  have h_neg_F : -fderiv ℝ F x (eLast N) =
      frameSumOp s ξ (fun z ↦ -fderiv ℝ v z (eLast N)) x := by
    rw [hfderiv_F_eq, frameSumOp_def, frameSumOp_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [neg_one_mul] using (dirFracOp_smul s (frameVec ξ i) (-1)
        (fun z ↦ fderiv ℝ v z (eLast N)) x).symm
  rwa [← h_neg_F]

private lemma frameSumOp_neg_fderiv_radial_lower {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {g tail : ℝ → ℝ} (c_main p C₀ : ℝ)
    (hg : ContDiff ℝ 3 g) (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hv_mem : MemGrowthSpace s (fun z : EuclideanSpace ℝ (Fin N) ↦ g (‖z‖ ^ 2)))
    (hbd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∃ M : ℝ,
      ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m (fun z ↦ g (‖z‖ ^ 2)) x‖ ≤ M)
    (hcase : (∃ M₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), |g (‖x‖ ^ 2)| ≤ M₀) ∨ 1 / 2 < s)
    (h_rad : ∀ r : ℝ, 1 < r →
      radialDirIntegral s g r 1 + (k - 1 : ℝ) * radialDirIntegral s g r 0 =
        c_main * r ^ p + fracConst s * tail r)
    (hC₀ : 0 ≤ C₀)
    (htail : ∀ r : ℝ, 1 < r → ∃ d : ℝ, HasDerivAt tail d r ∧ -(C₀ / (r - 1) ^ (2 + 2 * s)) ≤ -d) :
    ∃ C ≥ 0, ∀ x ∈ halfSpacePos N, 2 < ‖x‖ →
      ∀ ξ : TauCeti.finiteOrthonormalFrame ℝ k N, frameVec ξ ⟨0, hk₀⟩ = ‖x‖⁻¹ • x →
        (-p) * c_main * lastCoord x * ‖x‖ ^ (p - 2) -
          C * lastCoord x * ‖x‖ ^ (-(3 + 2 * s)) ≤
          frameSumOp s ξ (fun z ↦ -fderiv ℝ (fun w ↦ g (‖w‖ ^ 2)) z (eLast N)) x := by
  have hfc : 0 ≤ fracConst s := (fracConst_pos hs₀ hs₁).le
  refine ⟨fracConst s * C₀ * (2 : ℝ) ^ (2 + 2 * s),
    mul_nonneg (mul_nonneg hfc hC₀) (by positivity), fun x hx_pos hx2 ξ hξ0 ↦ ?_⟩
  have hx1 : 1 < ‖x‖ := by linarith
  have hxn : 0 < ‖x‖ := by linarith
  obtain ⟨d, hd_deriv, hd_bound⟩ := htail ‖x‖ hx1
  let H' : ℝ := p * c_main * ‖x‖ ^ (p - 1) + fracConst s * d
  have hH_deriv : HasDerivAt (fun r ↦ c_main * r ^ p + fracConst s * tail r) H' ‖x‖ :=
    (((Real.hasDerivAt_rpow_const (Or.inl hxn.ne') (p := p)).const_mul c_main).congr_deriv
      (by ring)).add (hd_deriv.const_mul (fracConst s))
  refine le_trans ?_ (frameSumOp_neg_fderiv_eLast_ge_of_radial hk₀ hkN hs₀ hs₁ hg hg_conv hg2_conv
    hv_mem hbd hcase hx_pos hx1 h_rad hH_deriv ξ hξ0)
  have h_inv_r : (‖x‖ - 1) ^ (-(2 + 2 * s)) ≤ (2 : ℝ) ^ (2 + 2 * s) * ‖x‖ ^ (-(2 + 2 * s)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : ‖x‖ / 2 ≤ ‖x‖ - 1)
      (by linarith)).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hxn.le (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
  have hd_ge : -(C₀ * (2 : ℝ) ^ (2 + 2 * s) * ‖x‖ ^ (-(2 + 2 * s))) ≤ -d := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (sub_pos.2 hx1).le] at hd_bound
    linarith [(mul_le_mul_of_nonneg_left h_inv_r hC₀).trans_eq (mul_assoc _ _ _).symm, hd_bound]
  have hlc : 0 ≤ lastCoord x / ‖x‖ := div_nonneg (mem_halfSpacePos_iff.1 hx_pos).le hxn.le
  have hpow_lead : ‖x‖ ^ (p - 1) * (lastCoord x / ‖x‖) = lastCoord x * ‖x‖ ^ (p - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add hxn]; congr 2; ring
  have hpow_err : ‖x‖ ^ (-(2 + 2 * s)) * (lastCoord x / ‖x‖) =
      lastCoord x * ‖x‖ ^ (-(3 + 2 * s)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add hxn]; congr 2; ring
  calc (-p) * c_main * lastCoord x * ‖x‖ ^ (p - 2) -
        (fracConst s * C₀ * (2 : ℝ) ^ (2 + 2 * s)) * lastCoord x * ‖x‖ ^ (-(3 + 2 * s))
      = -(p * c_main * (lastCoord x * ‖x‖ ^ (p - 2))) +
          fracConst s * (-(C₀ * (2 : ℝ) ^ (2 + 2 * s) *
            (lastCoord x * ‖x‖ ^ (-(3 + 2 * s))))) := by ring
    _ = -(p * c_main * (‖x‖ ^ (p - 1) * (lastCoord x / ‖x‖))) +
          fracConst s * (-(C₀ * (2 : ℝ) ^ (2 + 2 * s) * ‖x‖ ^ (-(2 + 2 * s)))) *
            (lastCoord x / ‖x‖) := by rw [hpow_lead, ← hpow_err]; ring
    _ ≤ -(p * c_main * (‖x‖ ^ (p - 1) * (lastCoord x / ‖x‖))) +
          fracConst s * (-d) * (lastCoord x / ‖x‖) := by gcongr
    _ = -(H' * (lastCoord x / ‖x‖)) := by dsimp [H']; ring

private lemma frameSumOp_neg_fderiv_radialPosFun_ge {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s γ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ C ≥ 0, ∀ x ∈ halfSpacePos N, 2 < ‖x‖ →
      ∀ ξ : TauCeti.finiteOrthonormalFrame ℝ k N, frameVec ξ ⟨0, hk₀⟩ = ‖x‖⁻¹ • x →
        (γ + 2 * s) * cTrunc k s γ * lastCoord x * ‖x‖ ^ (-(γ + 2 * s + 2)) -
          C * lastCoord x * ‖x‖ ^ (-(3 + 2 * s)) ≤
          frameSumOp s ξ (fun z ↦ -fderiv ℝ (radialPosFun 1 γ) z (eLast N)) x := by
  obtain ⟨C₀, hC₀_nn, htail⟩ := exists_deriv_radialPosTail_bound hs₀ hγ₀ hγ₁
  obtain ⟨C, hC_nn, hbd⟩ := frameSumOp_neg_fderiv_radial_lower hk₀ hkN hs₀ hs₁
    (cTrunc k s γ) (-γ - 2 * s) C₀ (contDiff_radialPosProfile one_pos)
    (convexOn_radialPosProfile one_pos hγ₀) (convexOn_deriv_deriv_radialPosProfile one_pos hγ₀)
    (memGrowthSpace_radialPosFun hs₀ one_pos hγ₀)
    (fun m _ hm₃ ↦ exists_bound_iteratedFDeriv_radialPosFun one_pos hγ₀ hm₃)
    (Or.inl (exists_bound_radialPosFun one_pos hγ₀))
    (fun r hr ↦ by
      rw [radialDirIntegral_radialPosProfile_one hs₀ hs₁ hγ₀ hγ₁ hr,
        radialDirIntegral_radialPosProfile_zero hr, cTrunc_def]; ring)
    hC₀_nn htail
  refine ⟨C, hC_nn, fun x hx_pos hx2 ξ hξ0 ↦ ?_⟩
  have h1 := hbd x hx_pos hx2 ξ hξ0
  rw [show -(-γ - 2 * s) = γ + 2 * s by ring,
    show (-γ - 2 * s) - 2 = -(γ + 2 * s + 2) by ring] at h1
  exact h1

private lemma frameSumOp_neg_fderiv_radialNegFun_ge {N : ℕ} (hN : 1 ≤ N)
    {s γ : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 2 * s - 1) :
    ∃ C ≥ 0, ∀ x ∈ halfSpacePos N, 2 < ‖x‖ →
      ∀ ξ : TauCeti.finiteOrthonormalFrame ℝ 1 N,
        frameVec ξ ⟨0, Nat.zero_lt_one⟩ = ‖x‖⁻¹ • x →
        (2 * s - γ) * cHatNeg s γ * lastCoord x * ‖x‖ ^ (γ - 2 * s - 2) -
          C * lastCoord x * ‖x‖ ^ (-(3 + 2 * s)) ≤
          frameSumOp s ξ (fun z ↦ -fderiv ℝ (radialNegFun γ) z (eLast N)) x := by
  have hs_pos : 0 < s := by linarith
  have hγ_lt1 : γ < 1 := by linarith
  obtain ⟨C₀, hC₀_nn, htail⟩ := exists_deriv_radialNegTail_bound hs_pos hγ₀
  obtain ⟨C, hC_nn, hbd⟩ := frameSumOp_neg_fderiv_radial_lower (k := 1) le_rfl hN hs_pos hs₁
    (cHatNeg s γ) (γ - 2 * s) C₀ (contDiff_radialNegProfile γ)
    (convexOn_radialNegProfile hγ₀ hγ_lt1) (convexOn_deriv_deriv_radialNegProfile hγ₀ hγ_lt1)
    (memGrowthSpace_radialNegFun hs₀ hγ₀ hγ_lt1)
    (fun m hm₁ hm₃ ↦ exists_bound_iteratedFDeriv_radialNegFun hγ₀ hγ_lt1 hm₁ hm₃)
    (Or.inr hs₀)
    (fun r hr ↦ by
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
      exact radialDirIntegral_radialNegProfile_one hs₀ hs₁ hγ₀ hγ₁ hr)
    hC₀_nn htail
  refine ⟨C, hC_nn, fun x hx_pos hx2 ξ hξ0 ↦ ?_⟩
  have h1 := hbd x hx_pos hx2 ξ hξ0
  rw [show -(γ - 2 * s) = 2 * s - γ by ring] at h1
  exact h1

private lemma frameSumOp_lin_comb {k N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hw₁_cd : ContDiff ℝ 2 w₁) (hw₂_cd : ContDiff ℝ 2 w₂)
    (hw₁_bd : ∃ M₁, ∀ x, |w₁ x| ≤ M₁) (hw₂_bd : ∃ M₂, ∀ x, |w₂ x| ≤ M₂)
    (c : ℝ) (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ halfSpacePos N) :
    frameSumOp s ξ (fun z ↦ c * (w₁ z + w₂ z)) x =
      c * (frameSumOp s ξ w₁ x + frameSumOp s ξ w₂ x) := by
  obtain ⟨r₁, M₁, hq₁⟩ := hasQuadDiffAt_of_contDiffAt (hw₁_cd.contDiffAt (x := x))
  obtain ⟨r₂, M₂, hq₂⟩ := hasQuadDiffAt_of_contDiffAt (hw₂_cd.contDiffAt (x := x))
  have hm₁ : MemGrowthSpace s w₁ :=
    MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hw₁_cd.continuous.measurable hw₁_bd.choose_spec
  have hm₂ : MemGrowthSpace s w₂ :=
    MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hw₂_cd.continuous.measurable hw₂_bd.choose_spec
  rw [frameSumOp_def, frameSumOp_def, frameSumOp_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs_mul := dirFracOp_smul s (frameVec ξ i) c (w₁ + w₂) x
  have hs_add := dirFracOp_add hs₀ hs₁ hm₁ hm₂ hx hq₁ hq₂ (norm_frameVec ξ i)
  simpa only [Pi.add_apply] using hs_mul.trans (congrArg (c * ·) hs_add)

private lemma exists_bound_neg_fderiv_eLast {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hbd : ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 1 f x‖ ≤ M) :
    ∃ M' : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), |-fderiv ℝ f x (eLast N)| ≤ M' := by
  refine ⟨max M 0 * ‖eLast N‖, fun x ↦ ?_⟩
  rw [abs_neg]
  have h1 : ‖fderiv ℝ f x‖ ≤ max M 0 := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) f (x := x)]
    exact (hbd x).trans (le_max_left _ _)
  exact (ContinuousLinearMap.le_opNorm _ (eLast N)).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

private lemma exists_R0_rpow_le_half {A B q : ℝ} (hA : 0 < A) (hq : 0 < q) :
    ∃ R₀ > (2 : ℝ), B * R₀ ^ (-q) ≤ A / 2 := by
  have hlim : Tendsto (fun r : ℝ ↦ B * r ^ (-q)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hq).const_mul B
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (Iic_mem_nhds (half_pos hA)))
  exact ⟨max R 3, by linarith [le_max_right R 3], hR (max R 3) (le_max_left R 3)⟩

private lemma frameSumOp_barrier_pos {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s A B q : ℝ} (p : ℝ) {R₀ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hA : 0 < A) (hB : 0 ≤ B)
    (hq : 0 < q) (hR₀ : 2 < R₀) (hR₀_small : B * R₀ ^ (-q) ≤ A / 2)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_bd : ∃ M, ∀ x, |ψ x| ≤ M)
    {x : EuclideanSpace ℝ (Fin N)} (hx_pos : x ∈ halfSpacePos N) (hxR₀ : R₀ < ‖x‖)
    (h_est : ∀ ξ : TauCeti.finiteOrthonormalFrame ℝ k N,
      frameVec ξ ⟨0, hk₀⟩ = ‖x‖⁻¹ • x →
      (lastCoord x * ‖x‖ ^ p) * (A - B * ‖x‖ ^ (-q)) ≤ frameSumOp s ξ ψ x) :
    0 < truncFracOpMax k s ψ x := by
  have hxn : 0 < ‖x‖ := by linarith
  have hxhat : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
  obtain ⟨ξ, hξ0⟩ := exists_frame_first_eq_unit hk₀ hkN hxhat
  have hr_mono : ‖x‖ ^ (-q) ≤ R₀ ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hxR₀.le (by linarith)
  have hAB : A / 2 ≤ A - B * ‖x‖ ^ (-q) := by
    linarith [mul_le_mul_of_nonneg_left hr_mono hB]
  have h_pos_term : 0 < (lastCoord x * ‖x‖ ^ p) * (A / 2) :=
    mul_pos (mul_pos hx_pos (Real.rpow_pos_of_pos hxn _)) (half_pos hA)
  have h_prod : (lastCoord x * ‖x‖ ^ p) * (A / 2) ≤
      (lastCoord x * ‖x‖ ^ p) * (A - B * ‖x‖ ^ (-q)) :=
    mul_le_mul_of_nonneg_left hAB (mul_pos hx_pos (Real.rpow_pos_of_pos hxn _)).le
  have h_frame_pos : 0 < frameSumOp s ξ ψ x := h_pos_term.trans_le (h_prod.trans (h_est ξ hξ0))
  have hmem : MemGrowthSpace s ψ :=
    MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hψ_cd.continuous.measurable hψ_bd.choose_spec
  obtain ⟨r, M, hqψ⟩ := hasQuadDiffAt_of_contDiffAt (hψ_cd.contDiffAt (x := x))
  exact h_frame_pos.trans_le (frameSumOp_le_truncFracOpMax hs₀ hs₁ hmem hx_pos hqψ ξ)

private lemma radialFun_eLast_sign {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ∀ z, f z = g (‖z‖ ^ 2)) {x : EuclideanSpace ℝ (Fin N)} (hd : deriv g (‖x‖ ^ 2) < 0) :
    (0 < lastCoord x → 0 < -c * fderiv ℝ f x (eLast N)) ∧
    (lastCoord x = 0 → -c * fderiv ℝ f x (eLast N) = 0) ∧
    (lastCoord x < 0 → -c * fderiv ℝ f x (eLast N) < 0) := by
  rw [show f = fun z ↦ g (‖z‖ ^ 2) from funext hf, fderiv_radialFun_eLast hN hg x]
  have hpos : 0 < -(2 * c * deriv g (‖x‖ ^ 2)) :=
    neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos two_pos hc) hd)
  rw [show -c * (2 * deriv g (‖x‖ ^ 2) * lastCoord x) =
    (-(2 * c * deriv g (‖x‖ ^ 2))) * lastCoord x by ring]
  exact ⟨fun h ↦ mul_pos hpos h, fun h ↦ by rw [h, mul_zero], fun h ↦ mul_neg_of_pos_of_neg hpos h⟩

private lemma radialFun_eLast_comb_sign {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf₁ : ∀ z, f₁ z = g₁ (‖z‖ ^ 2)) (hf₂ : ∀ z, f₂ z = g₂ (‖z‖ ^ 2))
    {x : EuclideanSpace ℝ (Fin N)} (hd₁ : deriv g₁ (‖x‖ ^ 2) < 0)
    (hd₂ : deriv g₂ (‖x‖ ^ 2) < 0) :
    (0 < lastCoord x → 0 < -c * (fderiv ℝ f₁ x (eLast N) + fderiv ℝ f₂ x (eLast N))) ∧
    (lastCoord x = 0 → -c * (fderiv ℝ f₁ x (eLast N) + fderiv ℝ f₂ x (eLast N)) = 0) ∧
    (lastCoord x < 0 → -c * (fderiv ℝ f₁ x (eLast N) + fderiv ℝ f₂ x (eLast N)) < 0) := by
  rw [show f₁ = fun z ↦ g₁ (‖z‖ ^ 2) from funext hf₁,
    show f₂ = fun z ↦ g₂ (‖z‖ ^ 2) from funext hf₂,
    fderiv_radialFun_eLast hN hg₁ x, fderiv_radialFun_eLast hN hg₂ x]
  have hpos : 0 < -(2 * c) * (deriv g₁ (‖x‖ ^ 2) + deriv g₂ (‖x‖ ^ 2)) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [show -c * (2 * deriv g₁ (‖x‖ ^ 2) * lastCoord x + 2 * deriv g₂ (‖x‖ ^ 2) * lastCoord x) =
    (-(2 * c) * (deriv g₁ (‖x‖ ^ 2) + deriv g₂ (‖x‖ ^ 2))) * lastCoord x by ring]
  exact ⟨fun h ↦ mul_pos hpos h, fun h ↦ by rw [h, mul_zero], fun h ↦ mul_neg_of_pos_of_neg hpos h⟩

private lemma decay_of_asymptotic_rpow {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {p : ℝ} (R₀ : ℝ) (hp : 0 < p + 1)
    (hlim : Tendsto (fun x ↦ ψ x / (lastCoord x / ‖x‖ ^ (p + 2)))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 1)) :
    ∀ ε > 0, ∃ R₁ > R₀, ∀ x ∈ halfSpacePos N, R₁ ≤ ‖x‖ → ψ x ≤ ε := by
  intro ε hε
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 <|
    (eventually_comap.1 (eventually_inf_principal.1
      (hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))))
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.1
    (((by simpa using (tendsto_rpow_neg_atTop hp).const_mul 2 :
      Tendsto (fun r : ℝ ↦ 2 * r ^ (-(p + 1))) atTop (𝓝 0))).eventually (Iic_mem_nhds hε))
  refine ⟨max (max R₀ R₂) (max R₃ 1) + 1,
    by linarith [le_max_left R₀ R₂, le_max_left (max R₀ R₂) (max R₃ 1)], fun x hx_pos hxr ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le
    (by linarith [le_max_right R₃ 1, le_max_right (max R₀ R₂) (max R₃ 1)])
  have hR₂_x : ψ x / (lastCoord x / ‖x‖ ^ (p + 2)) < 2 :=
    hR₂ ‖x‖ (by linarith [le_max_right R₀ R₂, le_max_left (max R₀ R₂) (max R₃ 1)]) x rfl hx_pos
  have hψ_le1 : ψ x ≤ 2 * (lastCoord x / ‖x‖ ^ (p + 2)) :=
    ((div_lt_iff₀ (div_pos hx_pos (Real.rpow_pos_of_pos hx0 _))).1 hR₂_x).le
  have hlc_le : lastCoord x ≤ ‖x‖ := (le_abs_self _).trans (abs_lastCoord_le_norm x)
  have hpow : ‖x‖ / ‖x‖ ^ (p + 2) = ‖x‖ ^ (-(p + 1)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    nth_rw 1 [← Real.rpow_one ‖x‖]
    rw [← Real.rpow_add hx0]; congr 1; ring
  calc ψ x ≤ 2 * (lastCoord x / ‖x‖ ^ (p + 2)) := hψ_le1
    _ ≤ 2 * (‖x‖ / ‖x‖ ^ (p + 2)) := by gcongr
    _ = 2 * ‖x‖ ^ (-(p + 1)) := by rw [hpow]
    _ ≤ ε := hR₃ ‖x‖ (by linarith [le_max_left R₃ 1, le_max_right (max R₀ R₂) (max R₃ 1)])

private lemma tendsto_barrier_div_asymptotic {N : ℕ} {a b c₀ : ℝ} (hab : a < b)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (heq : ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
      ψ x = lastCoord x / ‖x‖ ^ (a + 2) + c₀ * (lastCoord x / ‖x‖ ^ (b + 2))) :
    Tendsto (fun x ↦ ψ x / (lastCoord x / ‖x‖ ^ (a + 2)))
      (comap norm atTop ⊓ 𝓟 {x | lastCoord x ≠ 0}) (𝓝 1) := by
  have ht_norm : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖)
      (comap norm atTop ⊓ 𝓟 {x | lastCoord x ≠ 0}) atTop := tendsto_comap.mono_left inf_le_left
  have ht_pow : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ 1 + c₀ * ‖x‖ ^ (-(b - a)))
      (comap norm atTop ⊓ 𝓟 {x | lastCoord x ≠ 0}) (𝓝 (1 + c₀ * 0)) :=
    tendsto_const_nhds.add ((tendsto_rpow_neg_atTop (sub_pos.2 hab)).comp ht_norm |>.const_mul c₀)
  rw [mul_zero, add_zero] at ht_pow
  refine ht_pow.congr' ?_
  filter_upwards [ht_norm.eventually (eventually_gt_atTop 1),
    mem_inf_of_right (mem_principal_self _)] with x hx1 (hlc : lastCoord x ≠ 0)
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx1
  rw [heq x hx1]
  have h1 : (lastCoord x / ‖x‖ ^ (a + 2) + c₀ * (lastCoord x / ‖x‖ ^ (b + 2))) /
      (lastCoord x / ‖x‖ ^ (a + 2)) = 1 + c₀ * (‖x‖ ^ (a + 2) / ‖x‖ ^ (b + 2)) := by
    field_simp [hlc, (Real.rpow_pos_of_pos hx0 (a + 2)).ne', (Real.rpow_pos_of_pos hx0 (b + 2)).ne']
  rw [h1, div_eq_mul_inv, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; congr 3; ring

end FrameSumBridge

/-! ### Case I: $\mathcal{I}^+_k$ with $k \ge 2$ or $s < 1/2$ (`propSubsol`, `decayestimate`) -/

section SubsolMain

/-- Exterior strict subsolution barrier $\psi$ for $\mathcal{I}^+_k$ when $k \ge 2$ or $s < 1/2$. -/
@[expose] def subsolBarrierPos (k N : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(1 / gammaBar k s) *
    (fderiv ℝ (radialPosFun (N := N) 1 (gammaBar k s)) x (eLast N) +
      fderiv ℝ (radialPosFun (N := N) 1 ((gammaBar k s + 1) / 2)) x (eLast N))

theorem subsolBarrierPos_def (k N : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    subsolBarrierPos k N s x =
      -(1 / gammaBar k s) *
        (fderiv ℝ (radialPosFun (N := N) 1 (gammaBar k s)) x (eLast N) +
          fderiv ℝ (radialPosFun (N := N) 1 ((gammaBar k s + 1) / 2)) x (eLast N)) := rfl

private lemma contDiff_fderiv_radialPosFun (N : ℕ) (γ : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (radialPosFun 1 γ) x (eLast N)) :=
  ((contDiff_radialPosFun one_pos).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

private lemma exists_bound_neg_fderiv_radialPosFun (N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N),
      |-fderiv ℝ (radialPosFun 1 γ) x (eLast N)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_radialPosFun (N := N) one_pos hγ (m := 1) (by omega)
  exact exists_bound_neg_fderiv_eLast hM

theorem contDiff_subsolBarrierPos (k N : ℕ) (s : ℝ) :
    ContDiff ℝ 2 (subsolBarrierPos k N s) :=
  contDiff_const.mul ((contDiff_fderiv_radialPosFun N _).add (contDiff_fderiv_radialPosFun N _))

theorem exists_bound_subsolBarrierPos {k N : ℕ} (hk₀ : 1 ≤ k) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hk1 : k = 1 → s < 1 / 2) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), |subsolBarrierPos k N s x| ≤ M := by
  have hgb := (gammaBar_spec hk₀ hs₀ hs₁ hk1).1
  obtain ⟨M₁, hM₁⟩ := exists_bound_neg_fderiv_radialPosFun N hgb.1
  obtain ⟨M₂, hM₂⟩ := exists_bound_neg_fderiv_radialPosFun N (γ := (gammaBar k s + 1) / 2)
    (by linarith [hgb.1])
  refine ⟨|1 / gammaBar k s| * (M₁ + M₂), fun x ↦ ?_⟩
  rw [subsolBarrierPos_def, neg_mul, abs_neg, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · simpa [abs_neg] using hM₁ x
  · simpa [abs_neg] using hM₂ x

theorem subsolBarrierPos_eq_of_one_lt_norm {k N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hgb : 0 < gammaBar k s) {x : EuclideanSpace ℝ (Fin N)} (hx : 1 < ‖x‖) :
    subsolBarrierPos k N s x =
      lastCoord x / ‖x‖ ^ (gammaBar k s + 2) +
        ((gammaBar k s + 1) / 2 / gammaBar k s) *
          (lastCoord x / ‖x‖ ^ ((gammaBar k s + 1) / 2 + 2)) := by
  rw [subsolBarrierPos_def, fderiv_radialPosFun_eLast_of_one_lt hN hx,
    fderiv_radialPosFun_eLast_of_one_lt hN hx]
  field_simp [hgb.ne']; ring

theorem subsolBarrierPos_sign {k N : ℕ} (hk₀ : 1 ≤ k) (hN : 1 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2) (x : EuclideanSpace ℝ (Fin N)) :
    (0 < lastCoord x → 0 < subsolBarrierPos k N s x) ∧
    (lastCoord x = 0 → subsolBarrierPos k N s x = 0) ∧
    (lastCoord x < 0 → subsolBarrierPos k N s x < 0) := by
  have hgb := (gammaBar_spec hk₀ hs₀ hs₁ hk1).1
  simp only [subsolBarrierPos_def]
  exact radialFun_eLast_comb_sign hN (div_pos one_pos hgb.1)
    ((contDiff_radialPosProfile one_pos).of_le (by norm_num))
    ((contDiff_radialPosProfile one_pos).of_le (by norm_num))
    (radialPosFun_def 1 _) (radialPosFun_def 1 _)
    (deriv_radialPosProfile_neg one_pos hgb.1 (‖x‖ ^ 2))
    (deriv_radialPosProfile_neg one_pos (by linarith [hgb.1]) (‖x‖ ^ 2))

/-- Existence of a strict exterior subsolution barrier for $\mathcal{I}^+_k$ when $k \ge 2$ or
$s < 1/2$. -/
theorem propSubsol {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hk1 : k = 1 → s < 1 / 2) :
    ∃ R₀ > 1, ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 ψ ∧
      (∃ M, ∀ x, |ψ x| ≤ M) ∧
      (∀ x ∈ halfSpacePos N, R₀ < ‖x‖ → 0 < truncFracOpMax k s ψ x) ∧
      (∀ x ∈ halfSpacePos N, 1 < ‖x‖ → lastCoord x / ‖x‖ ^ (gammaBar k s + 2) ≤ ψ x) ∧
      Tendsto (fun x ↦ ψ x / (lastCoord x / ‖x‖ ^ (gammaBar k s + 2)))
        (comap norm atTop ⊓ 𝓟 {x | lastCoord x ≠ 0}) (𝓝 1) ∧
      (∀ x, 0 < lastCoord x → 0 < ψ x) ∧
      (∀ x, lastCoord x = 0 → ψ x = 0) ∧
      (∀ x, lastCoord x < 0 → ψ x < 0) := by
  have hN : 1 ≤ N := hk₀.trans hkN
  obtain ⟨hgb_mem, hgb_zero, _, hgb_pos⟩ := gammaBar_spec hk₀ hs₀ hs₁ hk1
  set gb : ℝ := gammaBar k s
  set γ : ℝ := (gb + 1) / 2
  have hγ_mem : γ ∈ Set.Ioo gb 1 :=
    ⟨by dsimp [γ]; linarith [hgb_mem.2], by dsimp [γ]; linarith [hgb_mem.2]⟩
  have hγ₀ : 0 < γ := hgb_mem.1.trans hγ_mem.1
  obtain ⟨C₁, hC₁_nn, hbd₁⟩ :=
    frameSumOp_neg_fderiv_radialPosFun_ge hk₀ hkN hs₀ hs₁ hgb_mem.1 hgb_mem.2
  obtain ⟨C₂, hC₂_nn, hbd₂⟩ :=
    frameSumOp_neg_fderiv_radialPosFun_ge hk₀ hkN hs₀ hs₁ hγ₀ hγ_mem.2
  let A : ℝ := (γ + 2 * s) * cTrunc k s γ / gb
  let B : ℝ := (C₁ + C₂) / gb
  have hA : 0 < A := div_pos (mul_pos (by linarith) (hgb_pos γ hγ_mem)) hgb_mem.1
  have hB : 0 ≤ B := div_nonneg (add_nonneg hC₁_nn hC₂_nn) hgb_mem.1.le
  obtain ⟨R₀, hR₀_gt, hR₀_small⟩ := exists_R0_rpow_le_half (B := B) hA (sub_pos.2 hγ_mem.2)
  refine ⟨R₀, by linarith, subsolBarrierPos k N s, contDiff_subsolBarrierPos k N s,
    exists_bound_subsolBarrierPos hk₀ hs₀ hs₁ hk1, ?_, ?_,
    tendsto_barrier_div_asymptotic hγ_mem.1
      (fun _ hx1 ↦ subsolBarrierPos_eq_of_one_lt_norm hN hgb_mem.1 hx1),
    fun x ↦ (subsolBarrierPos_sign hk₀ hN hs₀ hs₁ hk1 x).1,
    fun x ↦ (subsolBarrierPos_sign hk₀ hN hs₀ hs₁ hk1 x).2.1,
    fun x ↦ (subsolBarrierPos_sign hk₀ hN hs₀ hs₁ hk1 x).2.2⟩
  · intro x hx_pos hxR₀
    have hx2 : 2 < ‖x‖ := by linarith
    have hxn : 0 < ‖x‖ := by linarith
    refine frameSumOp_barrier_pos hk₀ hkN (-(γ + 2 * s + 2)) hs₀ hs₁ hA hB (sub_pos.2 hγ_mem.2)
      hR₀_gt (by simpa [neg_sub] using hR₀_small) (contDiff_subsolBarrierPos k N s)
      (exists_bound_subsolBarrierPos hk₀ hs₀ hs₁ hk1) hx_pos hxR₀ fun ξ hξ0 ↦ ?_
    have h1 := hbd₁ x hx_pos hx2 ξ hξ0
    rw [hgb_zero, mul_zero, zero_mul, zero_mul, zero_sub] at h1
    have h2 := hbd₂ x hx_pos hx2 ξ hξ0
    have hsum_comb := frameSumOp_lin_comb (k := k) (N := N) hs₀ hs₁
      (contDiff_fderiv_radialPosFun N gb).neg (contDiff_fderiv_radialPosFun N γ).neg
      (exists_bound_neg_fderiv_radialPosFun N hgb_mem.1)
      (exists_bound_neg_fderiv_radialPosFun N hγ₀) (1 / gb) ξ hx_pos
    have hψ_eq : subsolBarrierPos k N s = fun z ↦
        (1 / gb) * ((-fderiv ℝ (radialPosFun 1 gb) z (eLast N)) +
          (-fderiv ℝ (radialPosFun 1 γ) z (eLast N))) := by
      ext z; rw [subsolBarrierPos_def]; ring
    have hpow_split : ‖x‖ ^ (-(3 + 2 * s)) = ‖x‖ ^ (-(γ + 2 * s + 2)) * ‖x‖ ^ (-(1 - γ)) := by
      rw [← Real.rpow_add hxn]; congr 1; ring
    have h_ge : (1 / gb) * ((γ + 2 * s) * cTrunc k s γ * lastCoord x * ‖x‖ ^ (-(γ + 2 * s + 2)) -
        (C₁ + C₂) * lastCoord x * ‖x‖ ^ (-(3 + 2 * s))) ≤
        frameSumOp s ξ (subsolBarrierPos k N s) x := by
      rw [hψ_eq, hsum_comb]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_pos one_pos hgb_mem.1).le
    rw [hpow_split] at h_ge
    exact le_trans (le_of_eq (by dsimp [A, B]; ring)) h_ge
  · intro x hx_pos hx1
    rw [subsolBarrierPos_eq_of_one_lt_norm hN hgb_mem.1 hx1]
    have hrem : 0 ≤ (γ / gb) * (lastCoord x / ‖x‖ ^ (γ + 2)) :=
      mul_nonneg (div_nonneg hγ₀.le hgb_mem.1.le)
        (div_nonneg (mem_halfSpacePos_iff.1 hx_pos).le
          (Real.rpow_nonneg (zero_lt_one.trans hx1).le _))
    dsimp [γ, gb] at hrem ⊢; linarith

/-- Polynomial lower decay bound $u(x) \ge c x_N / |x|^{\bar\gamma + 2}$ for nonnegative
half-space supersolutions of $\mathcal{I}^+_k u = 0$ when $k \ge 2$ or $s < 1/2$. -/
theorem decayestimate {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hk1 : k = 1 → s < 1 / 2) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_sup : IsViscositySupersol (.max k) s (halfSpacePos N) (fun _ _ ↦ 0) u)
    (hu_lsc : LowerSemicontinuousOn u (closure (halfSpacePos N)))
    (hu_pos : ∀ x ∈ closure (halfSpacePos N), 0 < u x) (hu_nn : ∀ x, 0 ≤ u x) :
    ∃ c > 0, ∀ x ∈ halfSpacePos N, 1 < ‖x‖ →
      c * (lastCoord x / ‖x‖ ^ (gammaBar k s + 2)) ≤ u x := by
  obtain ⟨R₀, hR₀, ψ, hψ_cd, hψ_bd, hψ_sub, hψ_ge, hψ_lim, hψ_pos, hψ_zero, hψ_neg⟩ :=
    propSubsol hk₀ hkN hs₀ hs₁ hk1
  have hgb := (gammaBar_spec hk₀ hs₀ hs₁ hk1).1
  have hψ_decay := decay_of_asymptotic_rpow R₀ (by linarith [hgb.1])
    (hψ_lim.mono_left (inf_le_inf_left _ (principal_mono.2 fun x hx ↦ hx.ne')))
  obtain ⟨c, hc, hcu⟩ := lower_bound_of_subsol_exterior hk₀ hkN hs₀ hs₁ hR₀ hψ_cd hψ_bd
    hψ_sub hψ_neg hψ_zero hψ_pos hψ_decay hu_sup hu_lsc hu_pos hu_nn
  exact ⟨c, hc, fun x hx_pos hx1 ↦ (mul_le_mul_of_nonneg_left (hψ_ge x hx_pos hx1) hc.le).trans
    (hcu x)⟩

end SubsolMain

/-! ### Case II: $\mathcal{I}^+_1$ with $1/2 \le s < 1$ (`propSubsol2`, `decayestimate2`) -/

section SubsolHalf

/-- Exterior strict subsolution barrier $\psi$ for $\mathcal{I}^+_1$ with $1/2 \le s < 1$ and
$\gamma \in (0, 1)$. -/
@[expose] def subsolBarrierHalf (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(1 / γ) * fderiv ℝ (radialPosFun (N := N) 1 γ) x (eLast N)

theorem subsolBarrierHalf_def (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    subsolBarrierHalf N γ x = -(1 / γ) * fderiv ℝ (radialPosFun (N := N) 1 γ) x (eLast N) := rfl

theorem contDiff_subsolBarrierHalf (N : ℕ) (γ : ℝ) : ContDiff ℝ 2 (subsolBarrierHalf N γ) :=
  contDiff_const.mul (contDiff_fderiv_radialPosFun N γ)

theorem exists_bound_subsolBarrierHalf (N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), |subsolBarrierHalf N γ x| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_neg_fderiv_radialPosFun N hγ
  refine ⟨|1 / γ| * M, fun x ↦ ?_⟩
  rw [subsolBarrierHalf_def, neg_mul, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [abs_neg] using hM x) (abs_nonneg _)

theorem subsolBarrierHalf_eq_of_one_lt_norm {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 < ‖x‖) :
    subsolBarrierHalf N γ x = lastCoord x / ‖x‖ ^ (γ + 2) := by
  rw [subsolBarrierHalf_def, fderiv_radialPosFun_eLast_of_one_lt hN hx]; field_simp [hγ.ne']

theorem subsolBarrierHalf_sign {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (0 < lastCoord x → 0 < subsolBarrierHalf N γ x) ∧
    (lastCoord x = 0 → subsolBarrierHalf N γ x = 0) ∧
    (lastCoord x < 0 → subsolBarrierHalf N γ x < 0) := by
  simp only [subsolBarrierHalf_def]
  exact radialFun_eLast_sign hN (div_pos one_pos hγ)
    ((contDiff_radialPosProfile one_pos).of_le (by norm_num)) (radialPosFun_def 1 γ)
    (deriv_radialPosProfile_neg one_pos hγ (‖x‖ ^ 2))

/-- Existence of a strict exterior subsolution barrier for $\mathcal{I}^+_1$ when $1/2 \le s < 1$
and $\gamma \in (0, 1)$. -/
theorem propSubsol2 {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s < 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ R₀ > 1, ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 ψ ∧
      (∃ M, ∀ x, |ψ x| ≤ M) ∧
      (∀ x ∈ halfSpacePos N, R₀ < ‖x‖ → 0 < truncFracOpMax 1 s ψ x) ∧
      (∀ x ∈ halfSpacePos N, 1 < ‖x‖ → ψ x = lastCoord x / ‖x‖ ^ (γ + 2)) ∧
      (∀ x, 0 < lastCoord x → 0 < ψ x) ∧
      (∀ x, lastCoord x = 0 → ψ x = 0) ∧
      (∀ x, lastCoord x < 0 → ψ x < 0) := by
  have hs_pos : 0 < s := by linarith
  have hc_pos : 0 < cHatPos s γ := cHatPos_pos_of_half_le hs₀ hs₁ γ ⟨hγ₀, hγ₁⟩
  obtain ⟨C, hC_nn, hbd⟩ := frameSumOp_neg_fderiv_radialPosFun_ge (k := 1) le_rfl hN hs_pos hs₁
    hγ₀ hγ₁
  let A : ℝ := (γ + 2 * s) * cHatPos s γ / γ
  let B : ℝ := C / γ
  have hA : 0 < A := div_pos (mul_pos (by linarith) hc_pos) hγ₀
  have hB : 0 ≤ B := div_nonneg hC_nn hγ₀.le
  obtain ⟨R₀, hR₀_gt, hR₀_small⟩ := exists_R0_rpow_le_half (B := B) hA (sub_pos.2 hγ₁)
  refine ⟨R₀, by linarith, subsolBarrierHalf N γ, contDiff_subsolBarrierHalf N γ,
    exists_bound_subsolBarrierHalf N hγ₀, ?_,
    fun x _ hx1 ↦ subsolBarrierHalf_eq_of_one_lt_norm hN hγ₀ hx1,
    fun x ↦ (subsolBarrierHalf_sign hN hγ₀ x).1,
    fun x ↦ (subsolBarrierHalf_sign hN hγ₀ x).2.1,
    fun x ↦ (subsolBarrierHalf_sign hN hγ₀ x).2.2⟩
  intro x hx_pos hxR₀
  have hx2 : 2 < ‖x‖ := by linarith
  have hxn : 0 < ‖x‖ := by linarith
  refine frameSumOp_barrier_pos (k := 1) le_rfl hN (-(γ + 2 * s + 2)) hs_pos hs₁ hA hB
    (sub_pos.2 hγ₁) hR₀_gt (by simpa [neg_sub] using hR₀_small) (contDiff_subsolBarrierHalf N γ)
    (exists_bound_subsolBarrierHalf N hγ₀) hx_pos hxR₀ fun ξ hξ0 ↦ ?_
  have h1 := hbd x hx_pos hx2 ξ hξ0
  simp only [cTrunc_def, Nat.cast_one, sub_self, zero_mul, add_zero] at h1
  have h_frame_smul : frameSumOp s ξ (subsolBarrierHalf N γ) x =
      (1 / γ) * frameSumOp s ξ (fun z ↦ -fderiv ℝ (radialPosFun 1 γ) z (eLast N)) x := by
    rw [show subsolBarrierHalf N γ = fun z ↦ (1 / γ) * (-fderiv ℝ (radialPosFun 1 γ) z (eLast N))
      from funext fun z ↦ by rw [subsolBarrierHalf_def]; ring,
      frameSumOp_def, frameSumOp_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ dirFracOp_smul s (frameVec ξ i) (1 / γ) _ x
  have hpow_split : ‖x‖ ^ (-(3 + 2 * s)) = ‖x‖ ^ (-(γ + 2 * s + 2)) * ‖x‖ ^ (-(1 - γ)) := by
    rw [← Real.rpow_add hxn]; congr 1; ring
  have h_ge : (1 / γ) * ((γ + 2 * s) * cHatPos s γ * lastCoord x * ‖x‖ ^ (-(γ + 2 * s + 2)) -
      C * lastCoord x * ‖x‖ ^ (-(3 + 2 * s))) ≤ frameSumOp s ξ (subsolBarrierHalf N γ) x := by
    rw [h_frame_smul]; exact mul_le_mul_of_nonneg_left h1 (div_pos one_pos hγ₀).le
  rw [hpow_split] at h_ge
  exact le_trans (le_of_eq (by dsimp [A, B]; ring)) h_ge

/-- Polynomial lower decay bound $u(x) \ge c x_N / |x|^{\gamma + 2}$ for every
$\gamma \in (0, 1)$ when $1/2 \le s < 1$ and $u$ is a nonnegative half-space supersolution of
$\mathcal{I}^+_1 u = 0$. -/
theorem decayestimate2 {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_sup : IsViscositySupersol (.max 1) s (halfSpacePos N) (fun _ _ ↦ 0) u)
    (hu_lsc : LowerSemicontinuousOn u (closure (halfSpacePos N)))
    (hu_pos : ∀ x ∈ closure (halfSpacePos N), 0 < u x) (hu_nn : ∀ x, 0 ≤ u x) :
    ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∀ x ∈ halfSpacePos N, 1 < ‖x‖ →
      c * (lastCoord x / ‖x‖ ^ (γ + 2)) ≤ u x := by
  intro γ ⟨hγ₀, hγ₁⟩
  obtain ⟨R₀, hR₀, ψ, hψ_cd, hψ_bd, hψ_sub, hψ_eq, hψ_pos, hψ_zero, hψ_neg⟩ :=
    propSubsol2 hN hs₀ hs₁ hγ₀ hγ₁
  have hlim : Tendsto (fun x ↦ ψ x / (lastCoord x / ‖x‖ ^ (γ + 2)))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually (eventually_gt_atTop 1),
      mem_inf_of_right (mem_principal_self _)] with x hx1 hx_pos
    rw [hψ_eq x hx_pos hx1, div_self]
    exact (div_pos hx_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _)).ne'
  obtain ⟨c, hc, hcu⟩ := lower_bound_of_subsol_exterior (k := 1) le_rfl hN (by linarith) hs₁ hR₀
    hψ_cd hψ_bd hψ_sub hψ_neg hψ_zero hψ_pos (decay_of_asymptotic_rpow R₀ (by linarith) hlim)
    hu_sup hu_lsc hu_pos hu_nn
  exact ⟨c, hc, fun x hx_pos hx1 ↦ by simpa [hψ_eq x hx_pos hx1] using hcu x⟩

end SubsolHalf

/-! ### Case III: $\mathcal{I}^+_1$ with $1/2 < s < 1$ (`propSubsol3`, `decayestimate3`) -/

section SubsolNeg

/-- Exterior strict subsolution barrier $\psi$ for $\mathcal{I}^+_1$ when $1/2 < s < 1$. -/
@[expose] def subsolBarrierNeg (N : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(1 / (2 * s - 1)) *
    (fderiv ℝ (radialNegFun (N := N) (2 * s - 1)) x (eLast N) +
      fderiv ℝ (radialNegFun (N := N) (s - 1 / 2)) x (eLast N))

theorem subsolBarrierNeg_def (N : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    subsolBarrierNeg N s x =
      -(1 / (2 * s - 1)) *
        (fderiv ℝ (radialNegFun (N := N) (2 * s - 1)) x (eLast N) +
          fderiv ℝ (radialNegFun (N := N) (s - 1 / 2)) x (eLast N)) := rfl

private lemma contDiff_fderiv_radialNegFun (N : ℕ) (γ : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (radialNegFun γ) x (eLast N)) :=
  ((contDiff_radialNegFun γ).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

private lemma exists_bound_neg_fderiv_radialNegFun (N : ℕ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N),
      |-fderiv ℝ (radialNegFun γ) x (eLast N)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_radialNegFun (N := N) hγ₀ hγ₁ (m := 1) le_rfl
    (by omega)
  exact exists_bound_neg_fderiv_eLast hM

theorem contDiff_subsolBarrierNeg (N : ℕ) (s : ℝ) :
    ContDiff ℝ 2 (subsolBarrierNeg N s) :=
  contDiff_const.mul ((contDiff_fderiv_radialNegFun N _).add (contDiff_fderiv_radialNegFun N _))

theorem exists_bound_subsolBarrierNeg (N : ℕ) {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), |subsolBarrierNeg N s x| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := exists_bound_neg_fderiv_radialNegFun N (γ := 2 * s - 1) (by linarith)
    (by linarith)
  obtain ⟨M₂, hM₂⟩ := exists_bound_neg_fderiv_radialNegFun N (γ := s - 1 / 2) (by linarith)
    (by linarith)
  refine ⟨|1 / (2 * s - 1)| * (M₁ + M₂), fun x ↦ ?_⟩
  rw [subsolBarrierNeg_def, neg_mul, abs_neg, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · simpa [abs_neg] using hM₁ x
  · simpa [abs_neg] using hM₂ x

theorem subsolBarrierNeg_eq_of_one_lt_norm {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs₀ : 1 / 2 < s)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 < ‖x‖) :
    subsolBarrierNeg N s x =
      lastCoord x / ‖x‖ ^ (3 - 2 * s) +
        ((s - 1 / 2) / (2 * s - 1)) * (lastCoord x / ‖x‖ ^ (2 - (s - 1 / 2))) := by
  have hgb : 0 < 2 * s - 1 := by linarith
  rw [subsolBarrierNeg_def, fderiv_radialNegFun_eLast_of_one_lt hN hx,
    fderiv_radialNegFun_eLast_of_one_lt hN hx, show 2 - (2 * s - 1) = 3 - 2 * s by ring]
  field_simp [hgb.ne']; ring

theorem subsolBarrierNeg_sign {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    (0 < lastCoord x → 0 < subsolBarrierNeg N s x) ∧
    (lastCoord x = 0 → subsolBarrierNeg N s x = 0) ∧
    (lastCoord x < 0 → subsolBarrierNeg N s x < 0) := by
  simp only [subsolBarrierNeg_def]
  exact radialFun_eLast_comb_sign hN (div_pos one_pos (by linarith : 0 < 2 * s - 1))
    ((contDiff_radialNegProfile (2 * s - 1)).of_le (by norm_num))
    ((contDiff_radialNegProfile (s - 1 / 2)).of_le (by norm_num))
    (radialNegFun_def _) (radialNegFun_def _)
    (deriv_radialNegProfile_neg (by linarith) (by linarith) (‖x‖ ^ 2))
    (deriv_radialNegProfile_neg (by linarith) (by linarith) (‖x‖ ^ 2))

/-- Existence of a strict exterior subsolution barrier for $\mathcal{I}^+_1$ when
$1/2 < s < 1$. -/
theorem propSubsol3 {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) :
    ∃ R₀ > 1, ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 ψ ∧
      (∃ M, ∀ x, |ψ x| ≤ M) ∧
      (∀ x ∈ halfSpacePos N, R₀ < ‖x‖ → 0 < truncFracOpMax 1 s ψ x) ∧
      (∀ x ∈ halfSpacePos N, 1 < ‖x‖ → lastCoord x / ‖x‖ ^ (3 - 2 * s) ≤ ψ x) ∧
      Tendsto (fun x ↦ ψ x / (lastCoord x / ‖x‖ ^ (3 - 2 * s)))
        (comap norm atTop ⊓ 𝓟 {x | lastCoord x ≠ 0}) (𝓝 1) ∧
      (∀ x, 0 < lastCoord x → 0 < ψ x) ∧
      (∀ x, lastCoord x = 0 → ψ x = 0) ∧
      (∀ x, lastCoord x < 0 → ψ x < 0) := by
  have hs_pos : 0 < s := by linarith
  set gb : ℝ := 2 * s - 1
  set γ : ℝ := s - 1 / 2
  have hgb_pos : 0 < gb := by dsimp [gb]; linarith
  have hgb_lt1 : gb < 1 := by dsimp [gb]; linarith
  have hγ₀ : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt_gb : γ < gb := by dsimp [γ, gb]; linarith
  have hγ_lt1 : γ < 1 := hγ_lt_gb.trans hgb_lt1
  have hc_zero : cHatNeg s gb = 0 := cHatNeg_eq_zero_at_two_s_sub_one hs₀ hs₁
  obtain ⟨C₁, hC₁_nn, hbd₁⟩ := frameSumOp_neg_fderiv_radialNegFun_ge hN hs₀ hs₁ hgb_pos le_rfl
  obtain ⟨C₂, hC₂_nn, hbd₂⟩ :=
    frameSumOp_neg_fderiv_radialNegFun_ge hN hs₀ hs₁ hγ₀ hγ_lt_gb.le
  let A : ℝ := (2 * s - γ) * cHatNeg s γ / gb
  let B : ℝ := (C₁ + C₂) / gb
  have hA : 0 < A :=
    div_pos (mul_pos (by dsimp [γ]; linarith) (cHatNeg_pos hs₀ hs₁ γ ⟨hγ₀, hγ_lt_gb⟩)) hgb_pos
  have hB : 0 ≤ B := div_nonneg (add_nonneg hC₁_nn hC₂_nn) hgb_pos.le
  obtain ⟨R₀, hR₀_gt, hR₀_small⟩ := exists_R0_rpow_le_half (B := B) hA (by linarith : 0 < 1 + γ)
  refine ⟨R₀, by linarith, subsolBarrierNeg N s, contDiff_subsolBarrierNeg N s,
    exists_bound_subsolBarrierNeg N hs₀ hs₁, ?_, ?_, ?_,
    fun x ↦ (subsolBarrierNeg_sign hN hs₀ hs₁ x).1,
    fun x ↦ (subsolBarrierNeg_sign hN hs₀ hs₁ x).2.1,
    fun x ↦ (subsolBarrierNeg_sign hN hs₀ hs₁ x).2.2⟩
  · intro x hx_pos hxR₀
    have hx2 : 2 < ‖x‖ := by linarith
    have hxn : 0 < ‖x‖ := by linarith
    refine frameSumOp_barrier_pos (k := 1) le_rfl hN (γ - 2 * s - 2) hs_pos hs₁ hA hB
      (by linarith : 0 < 1 + γ) hR₀_gt hR₀_small (contDiff_subsolBarrierNeg N s)
      (exists_bound_subsolBarrierNeg N hs₀ hs₁) hx_pos hxR₀ fun ξ hξ0 ↦ ?_
    have h1 := hbd₁ x hx_pos hx2 ξ hξ0
    rw [hc_zero, mul_zero, zero_mul, zero_mul, zero_sub] at h1
    have h2 := hbd₂ x hx_pos hx2 ξ hξ0
    have hsum_comb := frameSumOp_lin_comb (k := 1) (N := N) hs_pos hs₁
      (contDiff_fderiv_radialNegFun N gb).neg (contDiff_fderiv_radialNegFun N γ).neg
      (exists_bound_neg_fderiv_radialNegFun N hgb_pos hgb_lt1)
      (exists_bound_neg_fderiv_radialNegFun N hγ₀ hγ_lt1) (1 / gb) ξ hx_pos
    have hψ_eq : subsolBarrierNeg N s = fun z ↦
        (1 / gb) * ((-fderiv ℝ (radialNegFun gb) z (eLast N)) +
          (-fderiv ℝ (radialNegFun γ) z (eLast N))) := by
      ext z; rw [subsolBarrierNeg_def]; ring
    have hpow_split : ‖x‖ ^ (-(3 + 2 * s)) = ‖x‖ ^ (γ - 2 * s - 2) * ‖x‖ ^ (-(1 + γ)) := by
      rw [← Real.rpow_add hxn]; congr 1; ring
    have h_ge : (1 / gb) * ((2 * s - γ) * cHatNeg s γ * lastCoord x * ‖x‖ ^ (γ - 2 * s - 2) -
        (C₁ + C₂) * lastCoord x * ‖x‖ ^ (-(3 + 2 * s))) ≤
        frameSumOp s ξ (subsolBarrierNeg N s) x := by
      rw [hψ_eq, hsum_comb]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_pos one_pos hgb_pos).le
    rw [hpow_split] at h_ge
    exact le_trans (le_of_eq (by dsimp [A, B]; ring)) h_ge
  · intro x hx_pos hx1
    rw [subsolBarrierNeg_eq_of_one_lt_norm hN hs₀ hx1]
    have hrem : 0 ≤ ((s - 1 / 2) / (2 * s - 1)) * (lastCoord x / ‖x‖ ^ (2 - (s - 1 / 2))) :=
      mul_nonneg (div_nonneg hγ₀.le hgb_pos.le)
        (div_nonneg (mem_halfSpacePos_iff.1 hx_pos).le
          (Real.rpow_nonneg (zero_lt_one.trans hx1).le _))
    linarith
  · have hlim := tendsto_barrier_div_asymptotic (a := 1 - 2 * s) (b := -γ) (c₀ := γ / gb)
      (by dsimp [γ]; linarith) (ψ := subsolBarrierNeg N s) fun x hx1 ↦ by
      rw [subsolBarrierNeg_eq_of_one_lt_norm hN hs₀ hx1,
        show (1 - 2 * s) + 2 = 3 - 2 * s by ring,
        show -γ + 2 = 2 - (s - 1 / 2) by dsimp [γ]; ring]
    simpa only [show (1 - 2 * s) + 2 = 3 - 2 * s by ring] using hlim

/-- Sharp polynomial lower decay bound $u(x) \ge c x_N / |x|^{3 - 2s}$ for nonnegative half-space
supersolutions of $\mathcal{I}^+_1 u = 0$ when $1/2 < s < 1$. -/
theorem decayestimate3 {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_sup : IsViscositySupersol (.max 1) s (halfSpacePos N) (fun _ _ ↦ 0) u)
    (hu_lsc : LowerSemicontinuousOn u (closure (halfSpacePos N)))
    (hu_pos : ∀ x ∈ closure (halfSpacePos N), 0 < u x) (hu_nn : ∀ x, 0 ≤ u x) :
    ∃ c > 0, ∀ x ∈ halfSpacePos N, 1 < ‖x‖ →
      c * (lastCoord x / ‖x‖ ^ (3 - 2 * s)) ≤ u x := by
  obtain ⟨R₀, hR₀, ψ, hψ_cd, hψ_bd, hψ_sub, hψ_ge, hψ_lim, hψ_pos, hψ_zero, hψ_neg⟩ :=
    propSubsol3 hN hs₀ hs₁
  have hψ_lim' : Tendsto (fun x ↦ ψ x / (lastCoord x / ‖x‖ ^ ((1 - 2 * s) + 2)))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos N)) (𝓝 1) := by
    simpa only [show (1 - 2 * s) + 2 = 3 - 2 * s by ring] using hψ_lim.mono_left
      (inf_le_inf_left _ (principal_mono.2 fun _ hx ↦ (mem_halfSpacePos_iff.1 hx).ne'))
  obtain ⟨c, hc, hcu⟩ := lower_bound_of_subsol_exterior (k := 1) le_rfl hN (by linarith) hs₁ hR₀
    hψ_cd hψ_bd hψ_sub hψ_neg hψ_zero hψ_pos (decay_of_asymptotic_rpow R₀ (p := 1 - 2 * s)
      (by linarith) hψ_lim') hu_sup hu_lsc hu_pos hu_nn
  exact ⟨c, hc, fun x hx_pos hx1 ↦ (mul_le_mul_of_nonneg_left (hψ_ge x hx_pos hx1) hc.le).trans
    (hcu x)⟩

end SubsolNeg

end Papers.arxiv_2501_08657
