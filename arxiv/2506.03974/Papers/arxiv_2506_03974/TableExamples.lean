module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03974.PenaltyInstances

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Remaining Penalty Examples of Table 1 (Rows 3–7)

Formalization of Rows 3–7 of Table 1 in Elvira, Guyard, and
Herzet (`arXiv:2506.03974`, formalized under standard Lean axioms): the power penalty
$\frac{\sigma}{p} |x|^p$ ($p > 1$), the elastic-net penalty
$\sigma |x| + \frac{\sigma'}{2} x^2$, the box-constrained $\ell_1$ penalty
$\sigma |x| + \iota_{[-M, M]}(x)$, and both regimes ($\lambda < \frac{\sigma}{2} M^2$ and
$\lambda \ge \frac{\sigma}{2} M^2$) of the box-constrained quadratic penalty
$\frac{\sigma}{2} x^2 + \iota_{[-M, M]}(x)$, proving `(H1)–(H5)`, their Fenchel conjugates, and
their closed-form $(\tau, \mu, \kappa)$ parameters.

## Main declarations

- **Power penalty (Row 3)**: `powerPenalty`, `powerPenalty_def`, `powerPenalty_apply`,
  `isZeroMinimized_powerPenalty`, `lowerSemicontinuous_powerPenalty`,
  `convex_epigraph_powerPenalty`, `isCoercive_powerPenalty`, `even_powerPenalty`,
  `fenchelConjugate_powerPenalty`, `pertSlope_powerPenalty`, `pertLimit_powerPenalty`,
  `pertRightSlope_powerPenalty`.
- **Elastic-net penalty (Row 4)**: `elasticNetPenalty`, `elasticNetPenalty_def`,
  `elasticNetPenalty_apply`, `isZeroMinimized_elasticNetPenalty`,
  `lowerSemicontinuous_elasticNetPenalty`, `convex_epigraph_elasticNetPenalty`,
  `isCoercive_elasticNetPenalty`, `even_elasticNetPenalty`,
  `fenchelConjugate_elasticNetPenalty`, `pertSlope_elasticNetPenalty`,
  `pertLimit_elasticNetPenalty`, `pertRightSlope_elasticNetPenalty`.
- **Box-constrained $\ell_1$ penalty (Row 5)**: `boxAbsPenalty`, `boxAbsPenalty_def`,
  `boxAbsPenalty_apply`, `isZeroMinimized_boxAbsPenalty`, `lowerSemicontinuous_boxAbsPenalty`,
  `convex_epigraph_boxAbsPenalty`, `isCoercive_boxAbsPenalty`, `even_boxAbsPenalty`,
  `fenchelConjugate_boxAbsPenalty`, `pertSlope_boxAbsPenalty`, `pertLimit_boxAbsPenalty`,
  `pertRightSlope_boxAbsPenalty`.
- **Box-constrained quadratic penalty (Rows 6 & 7)**: `boxQuadPenalty`, `boxQuadPenalty_def`,
  `boxQuadPenalty_apply`, `isZeroMinimized_boxQuadPenalty`,
  `lowerSemicontinuous_boxQuadPenalty`, `convex_epigraph_boxQuadPenalty`,
  `isCoercive_boxQuadPenalty`, `even_boxQuadPenalty`, `fenchelConjugate_boxQuadPenalty`,
  `pertSlope_boxQuadPenalty_of_lt`, `pertLimit_boxQuadPenalty_of_lt`,
  `pertRightSlope_boxQuadPenalty_of_lt`, `pertSlope_boxQuadPenalty_of_le`,
  `pertLimit_boxQuadPenalty_of_le`, `pertRightSlope_boxQuadPenalty_of_le`.

## Source correspondence

- `sections/introduction.tex`:
  `\label{table:examples:intro}` (Rows 3, 4, 5, 6, and 7).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2506_03974

/-! ### Private 1D convex calculus and box-penalty helpers -/

section PrivateHelpers

private lemma le_iSup_mem {P : ℝ → Prop} {v : ℝ} (hv : P v) :
    (v : EReal) ≤ ⨆ (u : ℝ) (_ : P u), (u : EReal) :=
  (le_iSup (fun _ : P v ↦ (v : EReal)) hv).trans (le_iSup (fun u : ℝ ↦ ⨆ (_ : P u), (u : EReal)) v)

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ x) :
    x = ⊤ := by
  by_contra hne; rcases eq_or_ne x ⊥ with rfl | hbot
  · exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  · have hlt : x < ((x.toReal + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hne hbot, EReal.coe_lt_coe_iff]; exact lt_add_one x.toReal
    exact not_le_of_gt hlt (h (x.toReal + 1))

private lemma iSup_eq_coe_of_iff_le {P : ℝ → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hiff : ∀ v : ℝ, 0 ≤ v → (P v ↔ v ≤ c)) :
    (⨆ (v : ℝ) (_ : 0 ≤ v ∧ P v), (v : EReal)) = (c : EReal) :=
  le_antisymm (iSup_le fun v ↦ iSup_le fun ⟨hv, hPv⟩ ↦ EReal.coe_le_coe_iff.2 ((hiff v hv).1 hPv))
    (le_iSup_mem ⟨hc, (hiff c hc).2 le_rfl⟩)

private lemma iSup_eq_coe_of_singleton {S : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (hS : S = {c}) :
    (⨆ (v : ℝ) (_ : 0 ≤ v ∧ v ∈ S), (v : EReal)) = (c : EReal) := by
  subst hS; refine le_antisymm ?_ (le_iSup_mem ⟨hc, Set.mem_singleton c⟩)
  exact iSup_le fun v ↦ iSup_le fun ⟨_, hv⟩ ↦ by rw [Set.mem_singleton_iff.1 hv]

private lemma iSup_eq_top_of_Ici_subset {S : Set ℝ} {a : ℝ} (hsub : Set.Ici a ⊆ S) :
    (⨆ (v : ℝ) (_ : 0 ≤ v ∧ v ∈ S), (v : EReal)) = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
  have hv0 : 0 ≤ max (max 0 a) r := (le_max_left 0 a).trans (le_max_left _ r)
  have hva : a ≤ max (max 0 a) r := (le_max_right 0 a).trans (le_max_left _ r)
  exact (EReal.coe_le_coe_iff.2 (le_max_right _ r)).trans (le_iSup_mem ⟨hv0, hsub hva⟩)

private noncomputable def signedVal (v t : ℝ) : ℝ := if 0 ≤ v then t else -t

private lemma abs_signedVal {t : ℝ} (ht : 0 ≤ t) (v : ℝ) : |signedVal v t| = t := by
  dsimp only [signedVal]; split_ifs <;> simp [abs_of_nonneg ht]

private lemma mul_signedVal (v t : ℝ) : v * signedVal v t = |v| * t := by
  dsimp only [signedVal]; split_ifs with hv
  · rw [abs_of_nonneg hv]
  · rw [abs_of_neg (lt_of_not_ge hv)]; ring

private lemma sq_signedVal (v t : ℝ) : (signedVal v t) ^ 2 = t ^ 2 := by
  dsimp only [signedVal]; split_ifs <;> ring

private lemma one_div_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (1 / b) * Real.sqrt (a * b) = Real.sqrt (a / b) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / b) * Real.sqrt (a * b))]; congr 1
  rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb.le)]; field_simp [hb.ne']

private lemma mul_sqrt_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b * Real.sqrt (a / b) = Real.sqrt (a * b) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ b * Real.sqrt (a / b))]; congr 1
  rw [mul_pow, Real.sq_sqrt (div_nonneg ha hb.le)]; field_simp [hb.ne']

private lemma sq_le_iff_le_sqrt {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    u ^ 2 ≤ r ↔ u ≤ Real.sqrt r := by
  refine ⟨fun h ↦ by rw [← Real.sqrt_sq hu]; exact Real.sqrt_le_sqrt h, fun h ↦ ?_⟩
  have hsq := pow_le_pow_left₀ hu h 2; rwa [Real.sq_sqrt hr] at hsq

private lemma hasDerivAt_sub_sq (c x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (w - c) ^ 2) (2 * (x - c)) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : ContinuousAt (fun t : ℝ ↦ 2 * (x - c) + t) 0 :=
    (continuous_const.add continuous_id).continuousAt
  rw [ContinuousAt, add_zero] at hc; refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.1 ht
  simp only [smul_eq_mul]; field_simp [ht_ne]; ring

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * x) x := by
  simpa using hasDerivAt_sub_sq 0 x

private lemma lowerSemicontinuous_ite_abs_le {u : ℝ → ℝ} (hu : Continuous u) (M : ℝ) :
    LowerSemicontinuous (fun x : ℝ ↦ if |x| ≤ M then (u x : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a; induction a with
  | bot =>
    have hpre : (fun x : ℝ ↦ if |x| ≤ M then (u x : EReal) else ⊤) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      split_ifs <;> simp [EReal.bot_lt_coe]
    rw [hpre]; exact isClosed_empty
  | coe r =>
    have hpre : (fun x : ℝ ↦ if |x| ≤ M then (u x : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal) =
        ((fun x : ℝ ↦ |x|) ⁻¹' Set.Iic M) ∩ (u ⁻¹' Set.Iic r) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
      split_ifs with hx <;> simp [hx]
    rw [hpre]; exact (isClosed_Iic.preimage continuous_abs).inter (isClosed_Iic.preimage hu)
  | top => simp [isClosed_univ]

private lemma convex_epigraph_ite_abs_le {Φ : ℝ → EReal}
    (hΦ : Convex ℝ {p : ℝ × ℝ | Φ p.1 ≤ (p.2 : EReal)}) (M : ℝ) :
    Convex ℝ {p : ℝ × ℝ | (if |p.1| ≤ M then Φ p.1 else ⊤) ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change (if |p₁.1| ≤ M then Φ p₁.1 else ⊤) ≤ (p₁.2 : EReal) at hp₁
  change (if |p₂.1| ≤ M then Φ p₂.1 else ⊤) ≤ (p₂.2 : EReal) at hp₂
  change (if |a * p₁.1 + b * p₂.1| ≤ M then Φ (a * p₁.1 + b * p₂.1) else ⊤) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  have hx₁ : |p₁.1| ≤ M := by by_contra hnot; simp [hnot] at hp₁
  have hx₂ : |p₂.1| ≤ M := by by_contra hnot; simp [hnot] at hp₂
  simp only [hx₁, ↓reduceIte] at hp₁; simp only [hx₂, ↓reduceIte] at hp₂
  have hx : |a * p₁.1 + b * p₂.1| ≤ M := by
    calc |a * p₁.1 + b * p₂.1|
      _ ≤ a * |p₁.1| + b * |p₂.1| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  simp only [hx, ↓reduceIte]; exact hΦ hp₁ hp₂ ha hb hab

private lemma isCoercive_ite_abs_le (u : ℝ → ℝ) (M : ℝ) :
    VariationalAnalysis.IsCoercive (fun x : ℝ ↦ if |x| ≤ M then (u x : EReal) else ⊤) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  refine fun C ↦ ⟨max M 0 + 1, fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx; simp [show ¬ |x| ≤ M by linarith [le_max_left M 0]]

private lemma subdifferential_eq_singleton_of_hasDerivAt_nhds {Φ : ℝ → EReal}
    (hbot : ∀ y, Φ y ≠ ⊥) (hconv : Convex ℝ {p : ℝ × ℝ | Φ p.1 ≤ (p.2 : EReal)})
    {ψ : ℝ → ℝ} {x d : ℝ} (heq : ∀ᶠ y in 𝓝 x, Φ y = (ψ y : EReal))
    (hderiv : HasDerivAt ψ d x) :
    TauCeti.subdifferential (innerₗ ℝ) Φ x = {d} := by
  have hx_eq : Φ x = (ψ x : EReal) := heq.self_of_nhds
  have hx_top : Φ x ≠ ⊤ := by rw [hx_eq]; exact EReal.coe_ne_top _
  ext z; rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hbot hx_top,
    Set.mem_singleton_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]; constructor
  · intro hz
    have hmin : IsLocalMin (fun y : ℝ ↦ ψ y - z * y) x := by
      filter_upwards [heq] with y hy
      have hzy := hz y (by rw [hy]; exact EReal.coe_ne_top _)
      rw [hx_eq, hy, EReal.toReal_coe, EReal.toReal_coe] at hzy; linarith
    linarith [hmin.hasDerivAt_eq_zero (hderiv.sub ((hasDerivAt_id x).const_mul z))]
  · rintro rfl y hy_top
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · rw [hx_eq, EReal.toReal_coe]
      have hsub_ne : y - x ≠ 0 := sub_ne_zero.2 hyx
      obtain ⟨r, hr_pos, hr_eq⟩ := Metric.eventually_nhds_iff.1 heq
      have ht_arg : Tendsto (fun t : ℝ ↦ t * (y - x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun t : ℝ ↦ t * (y - x)) 0 :=
            (continuous_id.mul_const (y - x)).continuousAt
          rw [ContinuousAt, zero_mul] at hc; exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht0
          exact Set.mem_compl_singleton_iff.2 (mul_ne_zero ht0.ne' hsub_ne)
      have hslope := ((hasDerivAt_iff_tendsto_slope_zero.1 hderiv).comp ht_arg).mul_const (y - x)
      have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (ψ (x + t * (y - x)) - ψ x))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (z * (y - x))) := by
        refine hslope.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht0
        simp only [Function.comp_apply, smul_eq_mul]; field_simp [ht0.ne', hsub_ne]
      have hev_le : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          t⁻¹ * (ψ (x + t * (y - x)) - ψ x) ≤ (Φ y).toReal - ψ x := by
        set δ : ℝ := min 1 (r / (|y - x| + 1))
        have hmem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          mem_nhdsWithin_iff_exists_mem_nhds_inter.2
            ⟨Set.Iio δ, Iio_mem_nhds (by positivity), fun t ht ↦ ⟨ht.2, ht.1⟩⟩
        filter_upwards [hmem] with t ⟨ht0, htδ⟩
        have ht1 : t < 1 := htδ.trans_le (min_le_left _ _)
        have hdist : dist (x + t * (y - x)) x < r := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos ht0]
          have hlt_r := (lt_div_iff₀ (by positivity : 0 < |y - x| + 1)).1
            (htδ.trans_le (min_le_right _ _))
          nlinarith [abs_nonneg (y - x)]
        have hwt_eq : Φ ((1 - t) • x + t • y) = (ψ (x + t * (y - x)) : EReal) := by
          rw [show (1 - t) • x + t • y = x + t * (y - x) by simp [smul_eq_mul]; ring]
          exact hr_eq hdist
        have hconv_le := TauCeti.le_coe_of_convex_epigraph hconv hx_top hy_top
          (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
        rw [hwt_eq, hx_eq, EReal.toReal_coe, EReal.coe_le_coe_iff] at hconv_le
        calc t⁻¹ * (ψ (x + t * (y - x)) - ψ x)
          _ ≤ t⁻¹ * (t * ((Φ y).toReal - ψ x)) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 ht0.le)
          _ = (Φ y).toReal - ψ x := inv_mul_cancel_left₀ ht0.ne' _
      linarith [le_of_tendsto htend hev_le]

private lemma pertLimit_eq_coe_of_hasDerivAt {h : ℝ → EReal} {lam τ₀ d : ℝ} (hh0 : h 0 ≠ ⊤)
    (hslope : pertSlope h lam = τ₀) (hd : 0 ≤ d) {ψ : ℝ → ℝ}
    (heq : ∀ᶠ w in 𝓝 τ₀, TauCeti.fenchelConjugate (innerₗ ℝ) h w = (ψ w : EReal))
    (hderiv : HasDerivAt ψ d τ₀) : pertLimit h lam = (d : EReal) := by
  have hsub : TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam) = {d} := by
    rw [hslope]; exact subdifferential_eq_singleton_of_hasDerivAt_nhds
      (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hh0)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h) heq hderiv
  rw [pertLimit_eq_iSup (hsub ▸ Set.singleton_nonempty d)]
  exact iSup_eq_coe_of_singleton hd hsub

private lemma pertRightSlope_eq_coe_of_hasDerivAt {h : ℝ → EReal} {lam μ₀ d : ℝ}
    (hbot : ∀ y, h y ≠ ⊥) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hlim : pertLimit h lam = (μ₀ : EReal)) (hd : 0 ≤ d) {ψ : ℝ → ℝ}
    (heq : ∀ᶠ y in 𝓝 μ₀, h y = (ψ y : EReal)) (hderiv : HasDerivAt ψ d μ₀) :
    pertRightSlope h lam = (d : EReal) := by
  rw [pertRightSlope_eq_iSup (by rw [hlim]; exact EReal.coe_lt_top μ₀), hlim, EReal.toReal_coe]
  exact iSup_eq_coe_of_singleton hd
    (subdifferential_eq_singleton_of_hasDerivAt_nhds hbot hconv heq hderiv)

end PrivateHelpers

/-! ### Row 3: Power penalty $\frac{\sigma}{p} |x|^p$ ($p > 1$) -/

section PowerPenalty

/-- Power scalar penalty $h(x) = \frac{\sigma}{p} |x|^p$. -/
noncomputable def powerPenalty (σ p x : ℝ) : EReal := (((σ / p) * |x| ^ p : ℝ) : EReal)

/-- Unapplied function unfolding of `powerPenalty`. -/
theorem powerPenalty_def (σ p : ℝ) :
    powerPenalty σ p = fun x ↦ (((σ / p) * |x| ^ p : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `powerPenalty`. -/
@[simp, grind =] theorem powerPenalty_apply (σ p x : ℝ) :
    powerPenalty σ p x = (((σ / p) * |x| ^ p : ℝ) : EReal) := by rfl

/-- For $\sigma \ge 0$ and $p > 1$, `powerPenalty σ p` satisfies `(H1)`. -/
theorem isZeroMinimized_powerPenalty {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 1 < p) :
    IsZeroMinimized (powerPenalty σ p) := by
  rw [isZeroMinimized_iff]
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨?_, fun x ↦ ?_, ⟨1, zero_lt_one, by rw [powerPenalty_apply]; exact EReal.coe_ne_top _⟩⟩
  · rw [powerPenalty_apply, abs_zero, Real.zero_rpow hp0.ne', mul_zero, EReal.coe_zero]
  · rw [powerPenalty_apply, EReal.coe_nonneg]
    exact mul_nonneg (div_nonneg hσ hp0.le) (Real.rpow_nonneg (abs_nonneg x) p)

/-- For $p \ge 0$, `powerPenalty σ p` is lower semicontinuous (`(H2)`). -/
theorem lowerSemicontinuous_powerPenalty (σ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    LowerSemicontinuous (powerPenalty σ p) := by
  rw [powerPenalty_def]
  exact (EReal.continuous_coe_iff.2
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp).const_mul (σ / p))).lowerSemicontinuous

/-- For $\sigma \ge 0$ and $p \ge 1$, `powerPenalty σ p` has convex real epigraph (`(H3)`). -/
theorem convex_epigraph_powerPenalty {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 1 ≤ p) :
    Convex ℝ {q : ℝ × ℝ | powerPenalty σ p q.1 ≤ (q.2 : EReal)} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change powerPenalty σ p q₁.1 ≤ (q₁.2 : EReal) at hq₁
  change powerPenalty σ p q₂.1 ≤ (q₂.2 : EReal) at hq₂
  change powerPenalty σ p (a * q₁.1 + b * q₂.1) ≤ ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
  rw [powerPenalty_apply, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have habs : |a * q₁.1 + b * q₂.1| ≤ a * |q₁.1| + b * |q₂.1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hrpow : |a * q₁.1 + b * q₂.1| ^ p ≤ a * |q₁.1| ^ p + b * |q₂.1| ^ p :=
    (Real.rpow_le_rpow (abs_nonneg _) habs hp0).trans
      ((convexOn_rpow hp).2 (abs_nonneg q₁.1) (abs_nonneg q₂.1) ha hb hab)
  have hmul : (σ / p) * |a * q₁.1 + b * q₂.1| ^ p ≤
      a * ((σ / p) * |q₁.1| ^ p) + b * ((σ / p) * |q₂.1| ^ p) :=
    (mul_le_mul_of_nonneg_left hrpow (div_nonneg hσ hp0)).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]

/-- For $\sigma > 0$ and $p > 1$, `powerPenalty σ p` is coercive (`(H4)`). -/
theorem isCoercive_powerPenalty {σ p : ℝ} (hσ : 0 < σ) (hp : 1 < p) :
    VariationalAnalysis.IsCoercive (powerPenalty σ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  refine fun C ↦ ⟨max 1 (p * max C 0 / σ), fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs] at hx; rw [powerPenalty_apply, EReal.coe_le_coe_iff]
  have hx1 : 1 ≤ |x| := (le_max_left _ _).trans hx
  have hx2 : p * max C 0 ≤ σ * |x| := (div_le_iff₀' hσ).1 ((le_max_right _ _).trans hx)
  have hrpow : |x| ≤ |x| ^ p := by
    rcases eq_or_lt_of_le hx1 with hxeq | hxgt
    · rw [← hxeq, Real.one_rpow]
    · exact (Real.rpow_one |x|).symm.trans_le ((Real.rpow_le_rpow_left_iff hxgt).2 hp.le)
  have hmul := mul_le_mul_of_nonneg_left hrpow (div_nonneg hσ.le hp0.le)
  have hdiv : max C 0 ≤ (σ / p) * |x| := by rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
  linarith [le_max_left C 0]

/-- For all $\sigma, p \in \mathbb{R}$, `powerPenalty σ p` is an even function (`(H5)`). -/
theorem even_powerPenalty (σ p : ℝ) :
    Function.Even (powerPenalty σ p) := fun x ↦ by simp [abs_neg]

/-- Fenchel conjugate of `powerPenalty σ p` for $\sigma > 0$ and $p > 1$. -/
theorem fenchelConjugate_powerPenalty {σ p : ℝ} (hσ : 0 < σ) (hp : 1 < p) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (powerPenalty σ p) v =
      ((((p - 1) / p) * σ ^ (-1 / (p - 1)) * |v| ^ (p / (p - 1)) : ℝ) : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.2
    ⟨hp, by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, powerPenalty_apply,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hyoung := Real.young_inequality (σ ^ (1 / p) * x) (σ ^ (-1 / p) * v) hpq
    have hab : (σ ^ (1 / p) * x) * (σ ^ (-1 / p) * v) = v * x := by
      calc (σ ^ (1 / p) * x) * (σ ^ (-1 / p) * v)
        _ = (σ ^ (1 / p) * σ ^ (-1 / p)) * (v * x) := by ring
        _ = v * x := by
          rw [← Real.rpow_add hσ, show (1 / p) + (-1 / p) = 0 by ring, Real.rpow_zero, one_mul]
    have ha_pow : |σ ^ (1 / p) * x| ^ p / p = (σ / p) * |x| ^ p := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσ _),
        Real.mul_rpow (Real.rpow_nonneg hσ.le _) (abs_nonneg x), ← Real.rpow_mul hσ.le,
        one_div_mul_cancel hp0.ne', Real.rpow_one]; ring
    have hb_pow : |σ ^ (-1 / p) * v| ^ q / q =
        ((p - 1) / p) * σ ^ (-1 / (p - 1)) * |v| ^ (p / (p - 1)) := by
      dsimp only [q]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσ _),
        Real.mul_rpow (Real.rpow_nonneg hσ.le _) (abs_nonneg v), ← Real.rpow_mul hσ.le,
        show (-1 / p) * (p / (p - 1)) = -1 / (p - 1) by field_simp [hp0.ne', hp1.ne']]
      field_simp [hp0.ne', hp1.ne']
    rw [hab, ha_pow, hb_pow] at hyoung; linarith
  · set t : ℝ := (|v| / σ) ^ (1 / (p - 1))
    have ht0 : 0 ≤ t := Real.rpow_nonneg (div_nonneg (abs_nonneg v) hσ.le) _
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (powerPenalty σ p) (signedVal v t) v
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, powerPenalty_apply,
      ← EReal.coe_sub] at hsub
    refine le_trans (le_of_eq ?_) hsub; congr 1
    rw [mul_signedVal, abs_signedVal ht0]
    rcases eq_or_lt_of_le (abs_nonneg v) with hv0 | hv_pos
    · have ht_zero : t = 0 := by
        dsimp only [t]; rw [← hv0, zero_div, Real.zero_rpow (one_div_pos.2 hp1).ne']
      rw [← hv0, ht_zero, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']; ring
    · have ht_eq : t = σ ^ (-1 / (p - 1)) * |v| ^ (1 / (p - 1)) := by
        dsimp only [t]
        rw [div_eq_mul_inv, Real.mul_rpow hv_pos.le (inv_nonneg.2 hσ.le), Real.inv_rpow hσ.le,
          ← Real.rpow_neg hσ.le, show -(1 / (p - 1)) = -1 / (p - 1) by ring]; ring
      have hvt : |v| * t = σ ^ (-1 / (p - 1)) * |v| ^ (p / (p - 1)) := by
        rw [ht_eq]
        calc |v| * (σ ^ (-1 / (p - 1)) * |v| ^ (1 / (p - 1)))
          _ = σ ^ (-1 / (p - 1)) * (|v| ^ (1 : ℝ) * |v| ^ (1 / (p - 1))) := by
            rw [Real.rpow_one]; ring
          _ = σ ^ (-1 / (p - 1)) * |v| ^ (p / (p - 1)) := by
            rw [← Real.rpow_add hv_pos]; congr 2; field_simp [hp1.ne']; ring
      have htp : (σ / p) * t ^ p = (1 / p) * σ ^ (-1 / (p - 1)) * |v| ^ (p / (p - 1)) := by
        rw [ht_eq, Real.mul_rpow (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg hv_pos.le _),
          ← Real.rpow_mul hσ.le, ← Real.rpow_mul hv_pos.le,
          show (1 / (p - 1)) * p = p / (p - 1) by ring]
        calc (σ / p) * (σ ^ ((-1 / (p - 1)) * p) * |v| ^ (p / (p - 1)))
          _ = (1 / p) * (σ ^ (1 : ℝ) * σ ^ ((-1 / (p - 1)) * p)) * |v| ^ (p / (p - 1)) := by
            rw [Real.rpow_one]; ring
          _ = (1 / p) * σ ^ (-1 / (p - 1)) * |v| ^ (p / (p - 1)) := by
            rw [← Real.rpow_add hσ]; congr 3; field_simp [hp1.ne']; ring
      rw [hvt, htp]; dsimp only [q]; field_simp [hp0.ne']

/-- Row 3: slope parameter $\tau = \sigma \bigl(\frac{p \lambda}{(p - 1) \sigma}\bigr)^{(p - 1)/p}$
for `powerPenalty σ p`. -/
theorem pertSlope_powerPenalty {σ p lam : ℝ} (hσ : 0 < σ) (hp : 1 < p) (hlam : 0 < lam) :
    pertSlope (powerPenalty σ p) lam = σ * (p * lam / ((p - 1) * σ)) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set τ₀ : ℝ := σ * (p * lam / ((p - 1) * σ)) ^ ((p - 1) / p)
  set c : ℝ := ((p - 1) / p) * σ ^ (-1 / (p - 1))
  set q : ℝ := p / (p - 1)
  have hc_pos : 0 < c := mul_pos (div_pos hp1 hp0) (Real.rpow_pos_of_pos hσ _)
  have hq_pos : 0 < q := div_pos hp0 hp1
  have hbase_pos : 0 < p * lam / ((p - 1) * σ) := by positivity
  have hτ_pos : 0 < τ₀ := mul_pos hσ (Real.rpow_pos_of_pos hbase_pos _)
  have hval : c * τ₀ ^ q = lam := by
    dsimp only [c, τ₀, q]
    rw [Real.mul_rpow hσ.le (Real.rpow_nonneg hbase_pos.le _), ← Real.rpow_mul hbase_pos.le,
      show ((p - 1) / p) * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
    calc ((p - 1) / p) * σ ^ (-1 / (p - 1)) * (σ ^ (p / (p - 1)) * (p * lam / ((p - 1) * σ)))
      _ = ((p - 1) / p) * (σ ^ (-1 / (p - 1)) * σ ^ (p / (p - 1))) *
          (p * lam / ((p - 1) * σ)) := by ring
      _ = ((p - 1) / p) * σ * (p * lam / ((p - 1) * σ)) := by
        rw [← Real.rpow_add hσ, show (-1 / (p - 1)) + (p / (p - 1)) = 1 by
          field_simp [hp1.ne']; ring, Real.rpow_one]
      _ = lam := by field_simp [hp0.ne', hp1.ne', hσ.ne']
  rw [pertSlope_def, pertSlopeEReal_def]
  have heq : (⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (powerPenalty σ p) v ≤ (lam : EReal)),
      (v : EReal)) = (τ₀ : EReal) := by
    refine iSup_eq_coe_of_iff_le hτ_pos.le fun v hv ↦ ?_
    rw [fenchelConjugate_powerPenalty hσ hp v, abs_of_nonneg hv, EReal.coe_le_coe_iff]
    change c * v ^ q ≤ lam ↔ v ≤ τ₀
    rw [← hval, mul_le_mul_iff_right₀ hc_pos, Real.rpow_le_rpow_iff hv hτ_pos.le hq_pos]
  rw [heq, EReal.toReal_coe]

/-- Row 3: breakpoint parameter $\mu = \bigl(\frac{p \lambda}{(p - 1) \sigma}\bigr)^{1 / p}$ for
`powerPenalty σ p`. -/
theorem pertLimit_powerPenalty {σ p lam : ℝ} (hσ : 0 < σ) (hp : 1 < p) (hlam : 0 < lam) :
    pertLimit (powerPenalty σ p) lam =
      (((p * lam / ((p - 1) * σ)) ^ (1 / p) : ℝ) : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set A : ℝ := p * lam / ((p - 1) * σ)
  have hA_pos : 0 < A := by positivity
  set τ₀ : ℝ := σ * A ^ ((p - 1) / p)
  have hτ_pos : 0 < τ₀ := mul_pos hσ (Real.rpow_pos_of_pos hA_pos _)
  set c : ℝ := ((p - 1) / p) * σ ^ (-1 / (p - 1))
  set q : ℝ := p / (p - 1)
  have hnhds : ∀ᶠ w in 𝓝 τ₀,
      TauCeti.fenchelConjugate (innerₗ ℝ) (powerPenalty σ p) w = ((c * w ^ q : ℝ) : EReal) := by
    filter_upwards [Ioi_mem_nhds hτ_pos] with w hw
    rw [fenchelConjugate_powerPenalty hσ hp w, abs_of_pos hw]
  have hd_raw : HasDerivAt (fun w : ℝ ↦ c * w ^ q) (c * (q * τ₀ ^ (q - 1))) τ₀ :=
    (Real.hasDerivAt_rpow_const (Or.inl hτ_pos.ne')).const_mul c
  have hd_eq : c * (q * τ₀ ^ (q - 1)) = A ^ (1 / p) := by
    have hcq : c * q = σ ^ (-1 / (p - 1)) := by dsimp only [c, q]; field_simp [hp0.ne', hp1.ne']
    have hq1 : q - 1 = 1 / (p - 1) := by dsimp only [q]; field_simp [hp1.ne']; ring
    calc c * (q * τ₀ ^ (q - 1))
      _ = σ ^ (-1 / (p - 1)) * (σ * A ^ ((p - 1) / p)) ^ (1 / (p - 1)) := by
        rw [← mul_assoc, hcq, hq1]
      _ = (σ ^ (-1 / (p - 1)) * σ ^ (1 / (p - 1))) * A ^ (((p - 1) / p) * (1 / (p - 1))) := by
        rw [Real.mul_rpow hσ.le (Real.rpow_nonneg hA_pos.le _), ← Real.rpow_mul hA_pos.le]; ring
      _ = A ^ (1 / p) := by
        rw [← Real.rpow_add hσ, show (-1 / (p - 1)) + (1 / (p - 1)) = 0 by ring,
          Real.rpow_zero, one_mul]; congr 1; field_simp [hp0.ne', hp1.ne']
  rw [hd_eq] at hd_raw
  have hh0 : powerPenalty σ p 0 ≠ ⊤ := by rw [powerPenalty_apply]; exact EReal.coe_ne_top _
  exact pertLimit_eq_coe_of_hasDerivAt hh0 (pertSlope_powerPenalty hσ hp hlam)
    (Real.rpow_nonneg hA_pos.le _) hnhds hd_raw

/-- Row 3: right-slope parameter
$\kappa = \sigma \bigl(\frac{p \lambda}{(p - 1) \sigma}\bigr)^{(p - 1) / p}$ for `powerPenalty`. -/
theorem pertRightSlope_powerPenalty {σ p lam : ℝ} (hσ : 0 < σ) (hp : 1 < p) (hlam : 0 < lam) :
    pertRightSlope (powerPenalty σ p) lam =
      ((σ * (p * lam / ((p - 1) * σ)) ^ ((p - 1) / p) : ℝ) : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set A : ℝ := p * lam / ((p - 1) * σ)
  have hA_pos : 0 < A := by positivity
  set μ₀ : ℝ := A ^ (1 / p)
  have hμ_pos : 0 < μ₀ := Real.rpow_pos_of_pos hA_pos _
  have hnhds : ∀ᶠ y in 𝓝 μ₀, powerPenalty σ p y = (((σ / p) * y ^ p : ℝ) : EReal) := by
    filter_upwards [Ioi_mem_nhds hμ_pos] with y hy; rw [powerPenalty_apply, abs_of_pos hy]
  have hd_raw : HasDerivAt (fun y : ℝ ↦ (σ / p) * y ^ p) ((σ / p) * (p * μ₀ ^ (p - 1))) μ₀ :=
    (Real.hasDerivAt_rpow_const (Or.inl hμ_pos.ne')).const_mul (σ / p)
  have hd_eq : (σ / p) * (p * μ₀ ^ (p - 1)) = σ * A ^ ((p - 1) / p) := by
    dsimp only [μ₀]; rw [← Real.rpow_mul hA_pos.le, show (1 / p) * (p - 1) = (p - 1) / p by ring]
    field_simp [hp0.ne']
  rw [hd_eq] at hd_raw
  exact pertRightSlope_eq_coe_of_hasDerivAt
    (isZeroMinimized_powerPenalty hσ.le hp).ne_bot (convex_epigraph_powerPenalty hσ.le hp.le)
    (pertLimit_powerPenalty hσ hp hlam) (mul_nonneg hσ.le (Real.rpow_nonneg hA_pos.le _))
    hnhds hd_raw

end PowerPenalty

/-! ### Row 4: Elastic-net penalty $\sigma |x| + \frac{\sigma'}{2} x^2$ -/

section ElasticNetPenalty

/-- Elastic-net scalar penalty $h(x) = \sigma |x| + \frac{\sigma'}{2} x^2$. -/
noncomputable def elasticNetPenalty (σ σ' x : ℝ) : EReal :=
  ((σ * |x| + (σ' / 2) * x ^ 2 : ℝ) : EReal)

/-- Unapplied function unfolding of `elasticNetPenalty`. -/
theorem elasticNetPenalty_def (σ σ' : ℝ) :
    elasticNetPenalty σ σ' = fun x ↦ ((σ * |x| + (σ' / 2) * x ^ 2 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `elasticNetPenalty`. -/
@[simp, grind =] theorem elasticNetPenalty_apply (σ σ' x : ℝ) :
    elasticNetPenalty σ σ' x = ((σ * |x| + (σ' / 2) * x ^ 2 : ℝ) : EReal) := by rfl

/-- For $\sigma \ge 0$ and $\sigma' \ge 0$, `elasticNetPenalty σ σ'` satisfies `(H1)`. -/
theorem isZeroMinimized_elasticNetPenalty {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') :
    IsZeroMinimized (elasticNetPenalty σ σ') := by
  rw [isZeroMinimized_iff]; refine ⟨by simp, fun x ↦ ?_, ⟨1, zero_lt_one, ?_⟩⟩
  · rw [elasticNetPenalty_apply, EReal.coe_nonneg]; positivity
  · rw [elasticNetPenalty_apply]; exact EReal.coe_ne_top _

/-- Lower semicontinuity of `elasticNetPenalty σ σ'` (`(H2)`). -/
theorem lowerSemicontinuous_elasticNetPenalty (σ σ' : ℝ) :
    LowerSemicontinuous (elasticNetPenalty σ σ') := by
  rw [elasticNetPenalty_def]
  exact (EReal.continuous_coe_iff.2 ((continuous_abs.const_mul σ).add
    ((continuous_id.pow 2).const_mul (σ' / 2)))).lowerSemicontinuous

/-- Epigraph convexity of `elasticNetPenalty σ σ'` for $\sigma, \sigma' \ge 0$ (`(H3)`). -/
theorem convex_epigraph_elasticNetPenalty {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') :
    Convex ℝ {p : ℝ × ℝ | elasticNetPenalty σ σ' p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change elasticNetPenalty σ σ' p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change elasticNetPenalty σ σ' p₂.1 ≤ (p₂.2 : EReal) at hp₂
  change elasticNetPenalty σ σ' (a * p₁.1 + b * p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [elasticNetPenalty_apply, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have habs : |a * p₁.1 + b * p₂.1| ≤ a * |p₁.1| + b * |p₂.1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hsq : (a * p₁.1 + b * p₂.1) ^ 2 ≤ a * p₁.1 ^ 2 + b * p₂.1 ^ 2 := by
    have hdiff : (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - (a * p₁.1 + b * p₂.1) ^ 2 =
        a * b * (p₁.1 - p₂.1) ^ 2 := by ring
    rw [hab, one_mul] at hdiff; nlinarith [sq_nonneg (p₁.1 - p₂.1), mul_nonneg ha hb]
  linarith [mul_le_mul_of_nonneg_left habs hσ,
    mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ σ' / 2),
    mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- For $\sigma \ge 0$ and $\sigma' > 0$, `elasticNetPenalty σ σ'` is coercive (`(H4)`). -/
theorem isCoercive_elasticNetPenalty {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 < σ') :
    VariationalAnalysis.IsCoercive (elasticNetPenalty σ σ') := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro C
  obtain ⟨R, hR⟩ := (VariationalAnalysis.isCoercive_iff_forall_exists.1
    (isCoercive_quadPenalty hσ')) C
  refine ⟨R, fun x hx ↦ (hR x hx).trans ?_⟩
  rw [quadPenalty_apply, elasticNetPenalty_apply, EReal.coe_le_coe_iff]
  linarith [mul_nonneg hσ (abs_nonneg x)]

/-- For all $\sigma, \sigma' \in \mathbb{R}$, `elasticNetPenalty σ σ'` is even (`(H5)`). -/
theorem even_elasticNetPenalty (σ σ' : ℝ) :
    Function.Even (elasticNetPenalty σ σ') := fun x ↦ by simp [abs_neg]

/-- Fenchel conjugate of `elasticNetPenalty σ σ'` for $\sigma' > 0$. -/
theorem fenchelConjugate_elasticNetPenalty (σ : ℝ) {σ' : ℝ} (hσ' : 0 < σ') (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (elasticNetPenalty σ σ') v =
      (((max 0 (|v| - σ)) ^ 2 / (2 * σ') : ℝ) : EReal) := by
  set m : ℝ := max 0 (|v| - σ)
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, elasticNetPenalty_apply,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hvx : v * x ≤ |v| * |x| := (le_abs_self _).trans_eq (abs_mul v x)
    have hm_le : (|v| - σ) * |x| ≤ m * |x| :=
      mul_le_mul_of_nonneg_right (le_max_right 0 (|v| - σ)) (abs_nonneg x)
    have hsq : m ^ 2 / (2 * σ') - (m * |x| - (σ' / 2) * x ^ 2) =
        (σ' * |x| - m) ^ 2 / (2 * σ') := by rw [← sq_abs x]; field_simp [hσ'.ne']; ring
    linarith [(by positivity : 0 ≤ (σ' * |x| - m) ^ 2 / (2 * σ'))]
  · set t : ℝ := m / σ'
    have ht0 : 0 ≤ t := div_nonneg (le_max_left 0 _) hσ'.le
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (elasticNetPenalty σ σ') (signedVal v t) v
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, elasticNetPenalty_apply,
      ← EReal.coe_sub] at hsub
    refine le_trans (le_of_eq ?_) hsub; congr 1
    rw [mul_signedVal, abs_signedVal ht0, sq_signedVal]
    rcases le_or_gt (|v| - σ) 0 with hle | hgt
    · have hm0 : m = 0 := max_eq_left hle; dsimp only [t]; rw [hm0]; ring
    · have hm_eq : m = |v| - σ := max_eq_right hgt.le
      dsimp only [t]; rw [hm_eq]; field_simp [hσ'.ne']; ring

/-- Row 4: slope parameter $\tau = \sigma + \sqrt{2 \lambda \sigma'}$ for elastic-net penalty. -/
theorem pertSlope_elasticNetPenalty {σ σ' lam : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hlam : 0 < lam) :
    pertSlope (elasticNetPenalty σ σ') lam = σ + Real.sqrt (2 * lam * σ') := by
  rw [pertSlope_def, pertSlopeEReal_def]
  have hprod : 0 ≤ 2 * lam * σ' := by positivity
  have heq : (⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (elasticNetPenalty σ σ') v ≤ (lam : EReal)),
      (v : EReal)) = ((σ + Real.sqrt (2 * lam * σ') : ℝ) : EReal) := by
    refine iSup_eq_coe_of_iff_le (add_nonneg hσ.le (Real.sqrt_nonneg _)) fun v hv ↦ ?_
    rw [fenchelConjugate_elasticNetPenalty σ hσ' v, abs_of_nonneg hv, EReal.coe_le_coe_iff,
      div_le_iff₀ (by positivity : 0 < 2 * σ'), show lam * (2 * σ') = 2 * lam * σ' by ring,
      sq_le_iff_le_sqrt (le_max_left 0 (v - σ)) hprod, max_le_iff]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨Real.sqrt_nonneg _, by linarith⟩⟩
  rw [heq, EReal.toReal_coe]

/-- Row 4: breakpoint parameter $\mu = \sqrt{2 \lambda / \sigma'}$ for `elasticNetPenalty σ σ'`. -/
theorem pertLimit_elasticNetPenalty {σ σ' lam : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hlam : 0 < lam) :
    pertLimit (elasticNetPenalty σ σ') lam = ((Real.sqrt (2 * lam / σ') : ℝ) : EReal) := by
  set τ₀ : ℝ := σ + Real.sqrt (2 * lam * σ')
  have hτ_gt : σ < τ₀ := lt_add_of_pos_right σ (Real.sqrt_pos.2 (by positivity))
  have hnhds : ∀ᶠ w in 𝓝 τ₀, TauCeti.fenchelConjugate (innerₗ ℝ) (elasticNetPenalty σ σ') w =
      (((w - σ) ^ 2 / (2 * σ') : ℝ) : EReal) := by
    filter_upwards [Ioi_mem_nhds hτ_gt] with w hw
    rw [fenchelConjugate_elasticNetPenalty σ hσ' w, abs_of_pos (hσ.trans hw),
      max_eq_right (sub_nonneg.2 hw.le)]
  have hd_raw : HasDerivAt (fun w : ℝ ↦ (w - σ) ^ 2 / (2 * σ'))
      ((2 * (τ₀ - σ)) / (2 * σ')) τ₀ := (hasDerivAt_sub_sq σ τ₀).div_const (2 * σ')
  have hd_eq : (2 * (τ₀ - σ)) / (2 * σ') = Real.sqrt (2 * lam / σ') := by
    have hsub_τ : τ₀ - σ = Real.sqrt (2 * lam * σ') := by dsimp only [τ₀]; ring
    rw [hsub_τ, show (2 * Real.sqrt (2 * lam * σ')) / (2 * σ') =
      (1 / σ') * Real.sqrt (2 * lam * σ') by field_simp [hσ'.ne']]
    exact one_div_mul_sqrt (by positivity) hσ'
  rw [hd_eq] at hd_raw
  have hh0 : elasticNetPenalty σ σ' 0 ≠ ⊤ := by
    rw [elasticNetPenalty_apply]; exact EReal.coe_ne_top _
  exact pertLimit_eq_coe_of_hasDerivAt hh0 (pertSlope_elasticNetPenalty hσ hσ' hlam)
    (Real.sqrt_nonneg _) hnhds hd_raw

/-- Row 4: right-slope parameter $\kappa = \sigma + \sqrt{2 \lambda \sigma'}$ for elastic-net. -/
theorem pertRightSlope_elasticNetPenalty {σ σ' lam : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hlam : 0 < lam) :
    pertRightSlope (elasticNetPenalty σ σ') lam =
      ((σ + Real.sqrt (2 * lam * σ') : ℝ) : EReal) := by
  set μ₀ : ℝ := Real.sqrt (2 * lam / σ')
  have hμ_pos : 0 < μ₀ := Real.sqrt_pos.2 (by positivity)
  have hnhds : ∀ᶠ y in 𝓝 μ₀,
      elasticNetPenalty σ σ' y = ((σ * y + (σ' / 2) * y ^ 2 : ℝ) : EReal) := by
    filter_upwards [Ioi_mem_nhds hμ_pos] with y hy; rw [elasticNetPenalty_apply, abs_of_pos hy]
  have hd_raw : HasDerivAt (fun y : ℝ ↦ σ * y + (σ' / 2) * y ^ 2)
      (σ * 1 + (σ' / 2) * (2 * μ₀)) μ₀ :=
    ((hasDerivAt_id μ₀).const_mul σ).add ((hasDerivAt_sq μ₀).const_mul (σ' / 2))
  have hd_eq : σ * 1 + (σ' / 2) * (2 * μ₀) = σ + Real.sqrt (2 * lam * σ') := by
    have hsqrt_id : σ' * μ₀ = Real.sqrt (2 * lam * σ') := mul_sqrt_div (by positivity) hσ'
    linarith
  rw [hd_eq] at hd_raw
  exact pertRightSlope_eq_coe_of_hasDerivAt
    (isZeroMinimized_elasticNetPenalty hσ.le hσ'.le).ne_bot
    (convex_epigraph_elasticNetPenalty hσ.le hσ'.le) (pertLimit_elasticNetPenalty hσ hσ' hlam)
    (add_nonneg hσ.le (Real.sqrt_nonneg _)) hnhds hd_raw

end ElasticNetPenalty

/-! ### Row 5: Box-constrained $\ell_1$ penalty $\sigma |x| + \iota_{[-M, M]}(x)$ -/

section BoxAbsPenalty

/-- Box-constrained $\ell_1$ penalty $h(x) = \sigma |x| + \iota_{[-M, M]}(x)$. -/
noncomputable def boxAbsPenalty (σ M x : ℝ) : EReal :=
  if |x| ≤ M then ((σ * |x| : ℝ) : EReal) else ⊤

/-- Unapplied function unfolding of `boxAbsPenalty`. -/
theorem boxAbsPenalty_def (σ M : ℝ) :
    boxAbsPenalty σ M = fun x ↦ if |x| ≤ M then ((σ * |x| : ℝ) : EReal) else ⊤ := by rfl

/-- Pointwise evaluation of `boxAbsPenalty`. -/
@[simp, grind =] theorem boxAbsPenalty_apply (σ M x : ℝ) :
    boxAbsPenalty σ M x = if |x| ≤ M then ((σ * |x| : ℝ) : EReal) else ⊤ := by rfl

/-- For $\sigma \ge 0$ and $M > 0$, `boxAbsPenalty σ M` satisfies `(H1)`. -/
theorem isZeroMinimized_boxAbsPenalty {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 < M) :
    IsZeroMinimized (boxAbsPenalty σ M) := by
  rw [isZeroMinimized_iff]; refine ⟨by simp [hM.le], fun x ↦ ?_, ⟨M, hM, ?_⟩⟩
  · rw [boxAbsPenalty_apply]; split_ifs
    · rw [EReal.coe_nonneg]; positivity
    · exact le_top
  · rw [boxAbsPenalty_apply, ite_eq_left_iff.2 fun h ↦ absurd (by rw [abs_of_pos hM]) h]
    exact EReal.coe_ne_top _

/-- Lower semicontinuity of `boxAbsPenalty σ M` (`(H2)`). -/
theorem lowerSemicontinuous_boxAbsPenalty (σ M : ℝ) :
    LowerSemicontinuous (boxAbsPenalty σ M) := by
  rw [boxAbsPenalty_def]; exact lowerSemicontinuous_ite_abs_le (continuous_abs.const_mul σ) M

/-- For $\sigma \ge 0$ and $M \in \mathbb{R}$, `boxAbsPenalty σ M` has convex epigraph (`(H3)`). -/
theorem convex_epigraph_boxAbsPenalty {σ : ℝ} (hσ : 0 ≤ σ) (M : ℝ) :
    Convex ℝ {p : ℝ × ℝ | boxAbsPenalty σ M p.1 ≤ (p.2 : EReal)} := by
  have hset : {p : ℝ × ℝ | boxAbsPenalty σ M p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | (if |p.1| ≤ M then absPenalty σ p.1 else ⊤) ≤ (p.2 : EReal)} := by ext p; simp
  rw [hset]; exact convex_epigraph_ite_abs_le (convex_epigraph_absPenalty hσ) M

/-- For all $\sigma, M \in \mathbb{R}$, `boxAbsPenalty σ M` is coercive (`(H4)`). -/
theorem isCoercive_boxAbsPenalty (σ M : ℝ) :
    VariationalAnalysis.IsCoercive (boxAbsPenalty σ M) := by
  rw [boxAbsPenalty_def]; exact isCoercive_ite_abs_le (fun x ↦ σ * |x|) M

/-- For all $\sigma, M \in \mathbb{R}$, `boxAbsPenalty σ M` is even (`(H5)`). -/
theorem even_boxAbsPenalty (σ M : ℝ) :
    Function.Even (boxAbsPenalty σ M) := fun x ↦ by simp [abs_neg]

/-- Fenchel conjugate of `boxAbsPenalty σ M` for $M \ge 0$. -/
theorem fenchelConjugate_boxAbsPenalty (σ : ℝ) {M : ℝ} (hM : 0 ≤ M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxAbsPenalty σ M) v =
      ((M * max 0 (|v| - σ) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, boxAbsPenalty_apply]
    split_ifs with hx
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hvx : v * x ≤ |v| * |x| := (le_abs_self _).trans_eq (abs_mul v x)
      have h1 : (|v| - σ) * |x| ≤ max 0 (|v| - σ) * |x| :=
        mul_le_mul_of_nonneg_right (le_max_right 0 _) (abs_nonneg x)
      have h2 : max 0 (|v| - σ) * |x| ≤ M * max 0 (|v| - σ) := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hx (le_max_left 0 _)
      linarith
    · simp
  · rcases le_or_gt (|v| - σ) 0 with hle | hgt
    · simpa [hM, max_eq_left hle] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (boxAbsPenalty σ M) 0 v
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (boxAbsPenalty σ M) (signedVal v M) v
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, boxAbsPenalty_apply,
        abs_signedVal hM] at hsub
      simp only [le_rfl, ↓reduceIte, ← EReal.coe_sub] at hsub
      refine le_trans (le_of_eq ?_) hsub; congr 1; rw [mul_signedVal, max_eq_right hgt.le]; ring

/-- Row 5: slope parameter $\tau = \sigma + \lambda / M$ for `boxAbsPenalty σ M`. -/
theorem pertSlope_boxAbsPenalty {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M) (hlam : 0 < lam) :
    pertSlope (boxAbsPenalty σ M) lam = σ + lam / M := by
  rw [pertSlope_def, pertSlopeEReal_def]
  have heq : (⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (boxAbsPenalty σ M) v ≤ (lam : EReal)),
      (v : EReal)) = ((σ + lam / M : ℝ) : EReal) := by
    refine iSup_eq_coe_of_iff_le (by positivity) fun v hv ↦ ?_
    rw [fenchelConjugate_boxAbsPenalty σ hM.le v, abs_of_nonneg hv, EReal.coe_le_coe_iff,
      ← le_div_iff₀' hM, max_le_iff]
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨div_nonneg hlam.le hM.le, by linarith⟩⟩
  rw [heq, EReal.toReal_coe]

/-- Row 5: breakpoint parameter $\mu = M$ for `boxAbsPenalty σ M`. -/
theorem pertLimit_boxAbsPenalty {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M) (hlam : 0 < lam) :
    pertLimit (boxAbsPenalty σ M) lam = (M : EReal) := by
  set τ₀ : ℝ := σ + lam / M
  have hτ_gt : σ < τ₀ := lt_add_of_pos_right σ (div_pos hlam hM)
  have hnhds : ∀ᶠ w in 𝓝 τ₀, TauCeti.fenchelConjugate (innerₗ ℝ) (boxAbsPenalty σ M) w =
      ((M * (w - σ) : ℝ) : EReal) := by
    filter_upwards [Ioi_mem_nhds hτ_gt] with w hw
    rw [fenchelConjugate_boxAbsPenalty σ hM.le w, abs_of_pos (hσ.trans hw),
      max_eq_right (sub_nonneg.2 hw.le)]
  have hd_raw : HasDerivAt (fun w : ℝ ↦ M * (w - σ)) M τ₀ := by
    simpa using ((hasDerivAt_id τ₀).sub_const σ).const_mul M
  have hh0 : boxAbsPenalty σ M 0 ≠ ⊤ := by rw [boxAbsPenalty_apply]; simp [hM.le]
  exact pertLimit_eq_coe_of_hasDerivAt hh0 (pertSlope_boxAbsPenalty hσ hM hlam) hM.le hnhds hd_raw

/-- Row 5: right-slope parameter $\kappa = +\infty$ for `boxAbsPenalty σ M`. -/
theorem pertRightSlope_boxAbsPenalty {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M) (hlam : 0 < lam) :
    pertRightSlope (boxAbsPenalty σ M) lam = ⊤ := by
  have hlim := pertLimit_boxAbsPenalty hσ hM hlam
  rw [pertRightSlope_eq_iSup (by rw [hlim]; exact EReal.coe_lt_top M), hlim, EReal.toReal_coe]
  have hfun : boxAbsPenalty σ M =
      fun x : ℝ ↦ if x ∈ {x' : ℝ | |x'| ≤ M} then ((σ * |x| : ℝ) : EReal) else ⊤ := by ext x; simp
  rw [hfun]; refine iSup_eq_top_of_Ici_subset (a := σ) fun z hz ↦ ?_
  have hM_mem : M ∈ {x' : ℝ | |x'| ≤ M} := by simp [abs_of_pos hM]
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ ℝ) hM_mem]; intro x' hx'
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, abs_of_pos hM]
  have h1 : z * (x' - M) ≤ z * (|x'| - M) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (le_abs_self x') M) (hσ.le.trans hz)
  linarith [mul_le_mul_of_nonpos_right hz (sub_nonpos.2 hx')]

end BoxAbsPenalty

/-! ### Rows 6 & 7: Box-constrained quadratic penalty $\frac{\sigma}{2} x^2 + \iota_{[-M, M]}(x)$ -/

section BoxQuadPenalty

/-- Box-constrained quadratic penalty $h(x) = \frac{\sigma}{2} x^2 + \iota_{[-M, M]}(x)$. -/
noncomputable def boxQuadPenalty (σ M x : ℝ) : EReal :=
  if |x| ≤ M then (((σ / 2) * x ^ 2 : ℝ) : EReal) else ⊤

/-- Unapplied function unfolding of `boxQuadPenalty`. -/
theorem boxQuadPenalty_def (σ M : ℝ) :
    boxQuadPenalty σ M = fun x ↦ if |x| ≤ M then (((σ / 2) * x ^ 2 : ℝ) : EReal) else ⊤ := by rfl

/-- Pointwise evaluation of `boxQuadPenalty`. -/
@[simp, grind =] theorem boxQuadPenalty_apply (σ M x : ℝ) :
    boxQuadPenalty σ M x = if |x| ≤ M then (((σ / 2) * x ^ 2 : ℝ) : EReal) else ⊤ := by rfl

/-- For $\sigma \ge 0$ and $M > 0$, `boxQuadPenalty σ M` satisfies `(H1)`. -/
theorem isZeroMinimized_boxQuadPenalty {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 < M) :
    IsZeroMinimized (boxQuadPenalty σ M) := by
  rw [isZeroMinimized_iff]; refine ⟨by simp [hM.le], fun x ↦ ?_, ⟨M, hM, ?_⟩⟩
  · rw [boxQuadPenalty_apply]; split_ifs
    · rw [EReal.coe_nonneg]; positivity
    · exact le_top
  · rw [boxQuadPenalty_apply, ite_eq_left_iff.2 fun h ↦ absurd (by rw [abs_of_pos hM]) h]
    exact EReal.coe_ne_top _

/-- Lower semicontinuity of `boxQuadPenalty σ M` (`(H2)`). -/
theorem lowerSemicontinuous_boxQuadPenalty (σ M : ℝ) :
    LowerSemicontinuous (boxQuadPenalty σ M) := by
  rw [boxQuadPenalty_def]
  exact lowerSemicontinuous_ite_abs_le ((continuous_id.pow 2).const_mul (σ / 2)) M

/-- For $\sigma \ge 0$ and $M \in \mathbb{R}$, `boxQuadPenalty σ M` has convex epigraph (`(H3)`). -/
theorem convex_epigraph_boxQuadPenalty {σ : ℝ} (hσ : 0 ≤ σ) (M : ℝ) :
    Convex ℝ {p : ℝ × ℝ | boxQuadPenalty σ M p.1 ≤ (p.2 : EReal)} := by
  have hset : {p : ℝ × ℝ | boxQuadPenalty σ M p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | (if |p.1| ≤ M then quadPenalty σ p.1 else ⊤) ≤ (p.2 : EReal)} := by ext p; simp
  rw [hset]; exact convex_epigraph_ite_abs_le (convex_epigraph_quadPenalty hσ) M

/-- For all $\sigma, M \in \mathbb{R}$, `boxQuadPenalty σ M` is coercive (`(H4)`). -/
theorem isCoercive_boxQuadPenalty (σ M : ℝ) :
    VariationalAnalysis.IsCoercive (boxQuadPenalty σ M) := by
  rw [boxQuadPenalty_def]; exact isCoercive_ite_abs_le (fun x ↦ (σ / 2) * x ^ 2) M

/-- For all $\sigma, M \in \mathbb{R}$, `boxQuadPenalty σ M` is even (`(H5)`). -/
theorem even_boxQuadPenalty (σ M : ℝ) :
    Function.Even (boxQuadPenalty σ M) := fun x ↦ by simp [abs_neg]

/-- Fenchel conjugate of `boxQuadPenalty σ M` for $\sigma > 0$ and $M \ge 0$. -/
theorem fenchelConjugate_boxQuadPenalty {σ M : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (boxQuadPenalty σ M) v =
      if |v| ≤ σ * M then ((v ^ 2 / (2 * σ) : ℝ) : EReal)
      else ((M * |v| - (σ / 2) * M ^ 2 : ℝ) : EReal) := by
  split_ifs with hv
  · refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, boxQuadPenalty_apply]
      split_ifs with hx
      · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hdiff : v ^ 2 / (2 * σ) - (v * x - (σ / 2) * x ^ 2) =
            (σ * x - v) ^ 2 / (2 * σ) := by field_simp [hσ.ne']; ring
        linarith [(by positivity : 0 ≤ (σ * x - v) ^ 2 / (2 * σ))]
      · simp
    · have hx_le : |v / σ| ≤ M := by rw [abs_div, abs_of_pos hσ, div_le_iff₀' hσ]; exact hv
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (boxQuadPenalty σ M) (v / σ) v
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, boxQuadPenalty_apply] at hsub
      simp only [hx_le, ↓reduceIte, ← EReal.coe_sub] at hsub
      refine le_trans (le_of_eq ?_) hsub; congr 1; field_simp [hσ.ne']; ring
  · have hv_gt : σ * M < |v| := lt_of_not_ge hv
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, boxQuadPenalty_apply]
      split_ifs with hx
      · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hvx : v * x ≤ |v| * |x| := (le_abs_self _).trans_eq (abs_mul v x)
        have hfac : (M * |v| - (σ / 2) * M ^ 2) - (|v| * |x| - (σ / 2) * x ^ 2) =
            (M - |x|) * (|v| - (σ / 2) * (M + |x|)) := by rw [← sq_abs x]; ring
        linarith [mul_nonneg (sub_nonneg.2 hx) (by nlinarith : 0 ≤ |v| - (σ / 2) * (M + |x|))]
      · simp
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (boxQuadPenalty σ M) (signedVal v M) v
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, boxQuadPenalty_apply,
        abs_signedVal hM, sq_signedVal] at hsub
      simp only [le_rfl, ↓reduceIte, ← EReal.coe_sub] at hsub
      rwa [mul_signedVal, mul_comm |v| M] at hsub

/-- Row 6 ($\lambda < \frac{\sigma}{2} M^2$): slope $\tau = \sqrt{2 \lambda \sigma}$. -/
theorem pertSlope_boxQuadPenalty_of_lt {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M) (hlam : 0 < lam)
    (hlam_lt : lam < (σ / 2) * M ^ 2) :
    pertSlope (boxQuadPenalty σ M) lam = Real.sqrt (2 * lam * σ) := by
  have hprod : 0 ≤ 2 * lam * σ := by positivity
  have hτ_lt : Real.sqrt (2 * lam * σ) < σ * M := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ σ * M)]; exact Real.sqrt_lt_sqrt hprod (by nlinarith)
  rw [pertSlope_def, pertSlopeEReal_def]
  have heq : (⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (boxQuadPenalty σ M) v ≤ (lam : EReal)),
      (v : EReal)) = ((Real.sqrt (2 * lam * σ) : ℝ) : EReal) := by
    refine iSup_eq_coe_of_iff_le (Real.sqrt_nonneg _) fun v hv ↦ ?_
    rw [fenchelConjugate_boxQuadPenalty hσ hM.le v, abs_of_nonneg hv]; split_ifs with hvM
    · rw [EReal.coe_le_coe_iff, div_le_iff₀ (by positivity : 0 < 2 * σ),
        show lam * (2 * σ) = 2 * lam * σ by ring, sq_le_iff_le_sqrt hv hprod]
    · rw [EReal.coe_le_coe_iff]; have hv_gt : σ * M < v := lt_of_not_ge hvM
      exact ⟨fun hle ↦ absurd hle (by nlinarith), fun hle ↦ absurd (hle.trans_lt hτ_lt).le hvM⟩
  rw [heq, EReal.toReal_coe]

/-- Row 6 ($\lambda < \frac{\sigma}{2} M^2$): breakpoint $\mu = \sqrt{2 \lambda / \sigma}$. -/
theorem pertLimit_boxQuadPenalty_of_lt {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M) (hlam : 0 < lam)
    (hlam_lt : lam < (σ / 2) * M ^ 2) :
    pertLimit (boxQuadPenalty σ M) lam = ((Real.sqrt (2 * lam / σ) : ℝ) : EReal) := by
  set τ₀ : ℝ := Real.sqrt (2 * lam * σ)
  have hτ_pos : 0 < τ₀ := Real.sqrt_pos.2 (by positivity)
  have hτ_lt : τ₀ < σ * M := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ σ * M)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hnhds : ∀ᶠ w in 𝓝 τ₀, TauCeti.fenchelConjugate (innerₗ ℝ) (boxQuadPenalty σ M) w =
      ((w ^ 2 / (2 * σ) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhds hτ_pos hτ_lt] with w ⟨hw0, hwM⟩
    rw [fenchelConjugate_boxQuadPenalty hσ hM.le w, abs_of_pos hw0,
      ite_eq_left_iff.2 fun h ↦ absurd hwM.le h]
  have hd_raw : HasDerivAt (fun w : ℝ ↦ w ^ 2 / (2 * σ)) ((2 * τ₀) / (2 * σ)) τ₀ :=
    (hasDerivAt_sq τ₀).div_const (2 * σ)
  have hd_eq : (2 * τ₀) / (2 * σ) = Real.sqrt (2 * lam / σ) := by
    rw [show (2 * τ₀) / (2 * σ) = (1 / σ) * τ₀ by field_simp [hσ.ne']]
    exact one_div_mul_sqrt (by positivity) hσ
  rw [hd_eq] at hd_raw
  have hh0 : boxQuadPenalty σ M 0 ≠ ⊤ := by rw [boxQuadPenalty_apply]; simp [hM.le]
  exact pertLimit_eq_coe_of_hasDerivAt hh0 (pertSlope_boxQuadPenalty_of_lt hσ hM hlam hlam_lt)
    (Real.sqrt_nonneg _) hnhds hd_raw

/-- Row 6 ($\lambda < \frac{\sigma}{2} M^2$): right-slope $\kappa = \sqrt{2 \lambda \sigma}$. -/
theorem pertRightSlope_boxQuadPenalty_of_lt {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (hlam : 0 < lam) (hlam_lt : lam < (σ / 2) * M ^ 2) :
    pertRightSlope (boxQuadPenalty σ M) lam = ((Real.sqrt (2 * lam * σ) : ℝ) : EReal) := by
  set μ₀ : ℝ := Real.sqrt (2 * lam / σ)
  have hμ_pos : 0 < μ₀ := Real.sqrt_pos.2 (by positivity)
  have hμ_lt : μ₀ < M := by
    rw [← Real.sqrt_sq hM.le]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_iff₀' hσ).2 (by linarith))
  have hnhds : ∀ᶠ y in 𝓝 μ₀, boxQuadPenalty σ M y = (((σ / 2) * y ^ 2 : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhds hμ_pos hμ_lt] with y ⟨hy0, hyM⟩
    simp [show |y| ≤ M by rw [abs_of_pos hy0]; exact hyM.le]
  have hd_raw : HasDerivAt (fun y : ℝ ↦ (σ / 2) * y ^ 2) ((σ / 2) * (2 * μ₀)) μ₀ :=
    (hasDerivAt_sq μ₀).const_mul (σ / 2)
  have hd_eq : (σ / 2) * (2 * μ₀) = Real.sqrt (2 * lam * σ) := by
    rw [show (σ / 2) * (2 * μ₀) = σ * μ₀ by ring]; exact mul_sqrt_div (by positivity) hσ
  rw [hd_eq] at hd_raw
  exact pertRightSlope_eq_coe_of_hasDerivAt
    (isZeroMinimized_boxQuadPenalty hσ.le hM).ne_bot (convex_epigraph_boxQuadPenalty hσ.le M)
    (pertLimit_boxQuadPenalty_of_lt hσ hM hlam hlam_lt) (Real.sqrt_nonneg _) hnhds hd_raw

/-- Row 7 ($\lambda \ge \frac{\sigma}{2} M^2$): slope
$\tau = \frac{\lambda}{M} + \frac{\sigma M}{2}$. -/
theorem pertSlope_boxQuadPenalty_of_le {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (hlam_ge : (σ / 2) * M ^ 2 ≤ lam) :
    pertSlope (boxQuadPenalty σ M) lam = lam / M + (σ * M) / 2 := by
  set τ₁ : ℝ := lam / M + (σ * M) / 2
  have hσM_le_τ : σ * M ≤ τ₁ := by
    have hdiv : (σ * M) / 2 ≤ lam / M := (div_le_div_iff₀ zero_lt_two hM).2 (by nlinarith)
    dsimp only [τ₁]; linarith
  have hτ_pos : 0 < τ₁ := (mul_pos hσ hM).trans_le hσM_le_τ
  rw [pertSlope_def, pertSlopeEReal_def]
  have heq : (⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) (boxQuadPenalty σ M) v ≤ (lam : EReal)),
      (v : EReal)) = (τ₁ : EReal) := by
    refine iSup_eq_coe_of_iff_le hτ_pos.le fun v hv ↦ ?_
    rw [fenchelConjugate_boxQuadPenalty hσ hM.le v, abs_of_nonneg hv]; split_ifs with hvM
    · rw [EReal.coe_le_coe_iff]; have hv2 : v ^ 2 ≤ (σ * M) ^ 2 := pow_le_pow_left₀ hv hvM 2
      exact ⟨fun _ ↦ hvM.trans hσM_le_τ, fun _ ↦
        (div_le_iff₀ (by positivity : 0 < 2 * σ)).2 (by nlinarith)⟩
    · rw [EReal.coe_le_coe_iff]
      have hrel : M * τ₁ - (σ / 2) * M ^ 2 = lam := by dsimp only [τ₁]; field_simp [hM.ne']; ring
      rw [← hrel]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [heq, EReal.toReal_coe]

/-- Row 7 ($\lambda \ge \frac{\sigma}{2} M^2$): breakpoint $\mu = M$ (including boundary). -/
theorem pertLimit_boxQuadPenalty_of_le {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (hlam_ge : (σ / 2) * M ^ 2 ≤ lam) :
    pertLimit (boxQuadPenalty σ M) lam = (M : EReal) := by
  set τ₁ : ℝ := lam / M + (σ * M) / 2
  have hσM_le_τ : σ * M ≤ τ₁ := by
    have hdiv : (σ * M) / 2 ≤ lam / M := (div_le_div_iff₀ zero_lt_two hM).2 (by nlinarith)
    dsimp only [τ₁]; linarith
  have hτ_pos : 0 < τ₁ := (mul_pos hσ hM).trans_le hσM_le_τ
  set ψpos : ℝ → ℝ := fun w ↦ if w ≤ σ * M then w ^ 2 / (2 * σ) else M * w - (σ / 2) * M ^ 2
  have hnhds : ∀ᶠ w in 𝓝 τ₁, TauCeti.fenchelConjugate (innerₗ ℝ) (boxQuadPenalty σ M) w =
      (ψpos w : EReal) := by
    filter_upwards [Ioi_mem_nhds hτ_pos] with w hw
    rw [fenchelConjugate_boxQuadPenalty hσ hM.le w, abs_of_pos hw]
    dsimp only [ψpos]; split_ifs <;> rfl
  have hd_ψ : HasDerivAt ψpos M τ₁ := by
    rcases lt_or_eq_of_le hσM_le_τ with hstrict | h_eq
    · have hlin : HasDerivAt (fun w : ℝ ↦ M * w - (σ / 2) * M ^ 2) M τ₁ := by
        simpa using ((hasDerivAt_id τ₁).const_mul M).sub_const ((σ / 2) * M ^ 2)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hstrict] with w hw
      dsimp only [ψpos]; exact ite_eq_right_iff.2 fun h ↦ absurd h hw.not_ge
    · rw [← h_eq, hasDerivAt_iff_tendsto_slope_zero]
      have hψ_at : ψpos (σ * M) = (σ / 2) * M ^ 2 := by
        dsimp only [ψpos]; simp only [le_rfl, ↓reduceIte]; field_simp [hσ.ne']
      have htend0 : Tendsto (fun t : ℝ ↦ |t| / (2 * σ)) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ |t| / (2 * σ)) 0 :=
          (continuous_abs.div_const (2 * σ)).continuousAt
        rw [ContinuousAt, abs_zero, zero_div] at hc; exact hc.mono_left nhdsWithin_le_nhds
      have hsub_tend : Tendsto
          (fun t : ℝ ↦ t⁻¹ • (ψpos (σ * M + t) - ψpos (σ * M)) - M)
          (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.1 ht
        rw [Real.norm_eq_abs, hψ_at]; dsimp only [ψpos]; split_ifs with hle
        · have hid : t⁻¹ • ((σ * M + t) ^ 2 / (2 * σ) - (σ / 2) * M ^ 2) - M =
              t / (2 * σ) := by simp only [smul_eq_mul]; field_simp [ht_ne, hσ.ne']; ring
          rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * σ)]
        · have hid : t⁻¹ • (M * (σ * M + t) - (σ / 2) * M ^ 2 - (σ / 2) * M ^ 2) - M = 0 := by
            simp only [smul_eq_mul]; field_simp [ht_ne]; ring
          rw [hid, abs_zero]; positivity
      simpa using hsub_tend.add_const M
  have hh0 : boxQuadPenalty σ M 0 ≠ ⊤ := by rw [boxQuadPenalty_apply]; simp [hM.le]
  exact pertLimit_eq_coe_of_hasDerivAt hh0 (pertSlope_boxQuadPenalty_of_le hσ hM hlam_ge)
    hM.le hnhds hd_ψ

/-- Row 7 ($\lambda \ge \frac{\sigma}{2} M^2$): right-slope $\kappa = +\infty$. -/
theorem pertRightSlope_boxQuadPenalty_of_le {σ M lam : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (hlam_ge : (σ / 2) * M ^ 2 ≤ lam) :
    pertRightSlope (boxQuadPenalty σ M) lam = ⊤ := by
  have hlim := pertLimit_boxQuadPenalty_of_le hσ hM hlam_ge
  rw [pertRightSlope_eq_iSup (by rw [hlim]; exact EReal.coe_lt_top M), hlim, EReal.toReal_coe]
  have hfun : boxQuadPenalty σ M =
      fun x : ℝ ↦ if x ∈ {x' : ℝ | |x'| ≤ M} then (((σ / 2) * x ^ 2 : ℝ) : EReal) else ⊤ := by
    ext x; simp
  rw [hfun]; refine iSup_eq_top_of_Ici_subset (a := σ * M) fun z hz ↦ ?_
  have hM_mem : M ∈ {x' : ℝ | |x'| ≤ M} := by simp [abs_of_pos hM]
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ ℝ) hM_mem]; intro x' hx'
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  have h1 : z * (x' - M) ≤ (σ * M) * (x' - M) :=
    mul_le_mul_of_nonpos_right hz (sub_nonpos.2 ((le_abs_self x').trans hx'))
  have hdiff : (σ / 2) * x' ^ 2 - ((σ / 2) * M ^ 2 + (σ * M) * (x' - M)) =
      (σ / 2) * (x' - M) ^ 2 := by ring
  linarith [(by positivity : 0 ≤ (σ / 2) * (x' - M) ^ 2)]

end BoxQuadPenalty

end Papers.arxiv_2506_03974
