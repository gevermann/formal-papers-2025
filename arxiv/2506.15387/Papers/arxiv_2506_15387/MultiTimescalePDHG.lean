module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15387.GradientSliding

/-!
# Multi-Timescale Primal-Dual Hybrid Gradient (MT-PDHG)

Multi-timescale primal-dual updating procedure (`Section 3.1`, `Algorithm 1`), dual three-point
proximal inequality, multi-timescale extrapolation
telescoping identities, and `O(1/N)` ergodic convergence guarantees for general convex objectives
(`Section 3.2`, `Theorem 3.1`, `Corollary 3.2`, `Corollary 3.3`).

## Main declarations

* `Papers.arxiv_2506_15387.multiTimescaleExtrap`,
  `Papers.arxiv_2506_15387.dualBlockGlobalVal`, `Papers.arxiv_2506_15387.dualGlobalVec`,
  `Papers.arxiv_2506_15387.IsMultiTimescalePDHGSeq`,
  `Papers.arxiv_2506_15387.ergodicOutput`: multi-timescale extrapolation
  `\eqref{eq:update_x_tilde}`, periodic dual hold
  `\overline{y}_s^k = y_s^{\lfloor k / r_s \rfloor}`, `Algorithm 1` trajectory predicate, and
  ergodic output `\eqref{eq:ergodic}`.
* `Papers.arxiv_2506_15387.dual_bregman_prox_le`: three-point Bregman proximal inequality for
  the dual updates `\eqref{eq:update_y}`.
* `Papers.arxiv_2506_15387.mtpdhg_dualityGap_bound`: `Theorem 3.1`.
* `Papers.arxiv_2506_15387.mtpdhg_gradientSliding_bound`: `Corollary 3.2`.
* `Papers.arxiv_2506_15387.mtpdhg_opt_rate_bound`: `Corollary 3.3`.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Section 3.1–3.2:
* `\label{sec:update-proc}`, `\eqref{eq:update_x_tilde}`, `\eqref{eq:update_y}`,
  `\eqref{eq:ergodic}`, `\label{alg:main-algo}` (lines 290–405): `multiTimescaleExtrap`,
  `dualBlockGlobalVal`, `dualGlobalVec`, `IsMultiTimescalePDHGSeq`, `ergodicOutput`.
* `\label{thm:main}` (lines 425–510): `mtpdhg_dualityGap_bound` (note: line 428 in `main_v2.tex`
  prints `G(Z^k; Z)` as a typo for `G(Z^N; Z)`).
* `\label{cor:main-cs}` (lines 517–541): `mtpdhg_gradientSliding_bound`.
* `\label{cor:main}`, `\eqref{eq:main3}` (lines 544–573): `mtpdhg_opt_rate_bound`.

## Formalization notes

None in Section 3.1–3.2 (see `AcceleratedPDHG.lean` and `Papers/arxiv_2506_15387/README.md` for
the leading constant in Section 3.3, `Theorem 3.2`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### 1. Algorithm 1: Multi-timescale primal-dual updating procedure -/

section Algorithm1

variable {S : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]

/-- Multi-timescale primal extrapolation `\widetilde{X}_s^{i_s}` (`\eqref{eq:update_x_tilde}`,
`main_v2.tex` line 300), indexed over `k' ∈ [r_s i_s - r_s, r_s i_s - 1]`. -/
def multiTimescaleExtrap (r : S → ℕ) (α : S → ℕ → ℝ) (θ : ℤ → ℝ) (X Xhat : ℤ → E)
    (s : S) (i_s : ℕ) : E :=
  let rs : ℤ := (r s : ℤ)
  let base : ℤ := rs * (i_s : ℤ) - rs
  α s i_s • (∑ i ∈ Finset.range (r s),
      θ (base + (i : ℤ)) • (Xhat (base + (i : ℤ)) - X (base + (i : ℤ) - rs))) +
    ∑ i ∈ Finset.range (r s), θ (base + (i : ℤ) + rs) • X (base + (i : ℤ))

/-- Defining formula of `multiTimescaleExtrap`. -/
theorem multiTimescaleExtrap_def (r : S → ℕ) (α : S → ℕ → ℝ) (θ : ℤ → ℝ) (X Xhat : ℤ → E)
    (s : S) (i_s : ℕ) :
    multiTimescaleExtrap r α θ X Xhat s i_s =
      let rs : ℤ := (r s : ℤ)
      let base : ℤ := rs * (i_s : ℤ) - rs
      α s i_s • (∑ i ∈ Finset.range (r s),
          θ (base + (i : ℤ)) • (Xhat (base + (i : ℤ)) - X (base + (i : ℤ) - rs))) +
        ∑ i ∈ Finset.range (r s), θ (base + (i : ℤ) + rs) • X (base + (i : ℤ)) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] in
/-- Periodic dual hold `\overline{y}_s^k = y_s^{\lfloor k / r_s \rfloor}`
(`main_v2.tex` line 305). -/
def dualBlockGlobalVal (r : S → ℕ) (y : ∀ s, ℤ → Y s) (s : S) (k : ℕ) : Y s :=
  y s ((k / r s : ℕ) : ℤ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] in
/-- Defining formula of `dualBlockGlobalVal`. -/
theorem dualBlockGlobalVal_def (r : S → ℕ) (y : ∀ s, ℤ → Y s) (s : S) (k : ℕ) :
    dualBlockGlobalVal r y s k = y s ((k / r s : ℕ) : ℤ) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] in
@[simp, grind =]
theorem dualBlockGlobalVal_apply (r : S → ℕ) (y : ∀ s, ℤ → Y s) (s : S) (k : ℕ) :
    dualBlockGlobalVal r y s k = y s ((k / r s : ℕ) : ℤ) := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] in
/-- Stacked global dual iterate `\overline{Y}^k = (\overline{y}_s^k)_{s ∈ S}` in `PiLp 2 Y`. -/
def dualGlobalVec (r : S → ℕ) (y : ∀ s, ℤ → Y s) (k : ℕ) : PiLp 2 Y :=
  (WithLp.equiv 2 (∀ s, Y s)).symm (fun s ↦ dualBlockGlobalVal r y s k)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] in
/-- Defining formula of `dualGlobalVec`. -/
theorem dualGlobalVec_def (r : S → ℕ) (y : ∀ s, ℤ → Y s) (k : ℕ) :
    dualGlobalVec r y k = (WithLp.equiv 2 (∀ s, Y s)).symm (fun s ↦ dualBlockGlobalVal r y s k) :=
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)] in
@[simp, grind =]
theorem dualGlobalVec_apply (r : S → ℕ) (y : ∀ s, ℤ → Y s) (k : ℕ) (s : S) :
    dualGlobalVec r y k s = dualBlockGlobalVal r y s k := rfl

/-- Trajectory predicate for `(Accelerated) Multi-timescale PDHG` (`Algorithm 1`, `main_v2.tex`
lines 295–405). -/
def IsMultiTimescalePDHGSeq [Fintype S] [CompleteSpace E] [∀ s, CompleteSpace (Y s)]
    (𝒳 : Set E) (F : E → ℝ) (wX : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (Rstar : ∀ s, Y s → EReal) (wY : ∀ s, Y s → ℝ) (xInit : E) (yInit : ∀ s, Y s)
    (N : ℕ) (r N_s : S → ℕ) (α : S → ℕ → ℝ) (θ : ℤ → ℝ) (η_ks : ℕ → S → ℝ)
    (τ : S → ℕ → ℝ) (invC : ℝ) (δ : ℕ → E → ℝ) (X Xhat : ℤ → E) (y : ∀ s, ℤ → Y s) : Prop :=
  (∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s) ∧
  (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
  (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s) ∧
  (∀ s, ∀ i_s ∈ Finset.range (N_s s),
    let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
    let g_s : Y s := -(Θ_s⁻¹ • K s (multiTimescaleExtrap r α θ X Xhat s i_s))
    y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
      ∀ y_s ∈ erealEffDom (Rstar s),
        ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
          τ s i_s * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
        ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
          τ s i_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1))) ∧
  (∀ k ∈ Finset.range (N + 1),
    X (k : ℤ) ∈ 𝒳 ∧ Xhat (k : ℤ) ∈ 𝒳 ∧
      SatisfiesPrimalApproxProp 𝒳 F wX K (dualGlobalVec r y k) (fun s ↦ η_ks k s)
        (fun s ↦ X ((k : ℤ) - (r s : ℤ))) invC (X (k : ℤ)) (Xhat (k : ℤ)) (δ k))

/-- Defining formula of `IsMultiTimescalePDHGSeq`. -/
theorem isMultiTimescalePDHGSeq_def [Fintype S] [CompleteSpace E] [∀ s, CompleteSpace (Y s)]
    (𝒳 : Set E) (F : E → ℝ) (wX : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (Rstar : ∀ s, Y s → EReal) (wY : ∀ s, Y s → ℝ) (xInit : E) (yInit : ∀ s, Y s)
    (N : ℕ) (r N_s : S → ℕ) (α : S → ℕ → ℝ) (θ : ℤ → ℝ) (η_ks : ℕ → S → ℝ)
    (τ : S → ℕ → ℝ) (invC : ℝ) (δ : ℕ → E → ℝ) (X Xhat : ℤ → E) (y : ∀ s, ℤ → Y s) :
    IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s α θ η_ks τ invC δ X Xhat y ↔
      (∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s) ∧
      (∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit) ∧
      (∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s) ∧
      (∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
        let g_s : Y s := -(Θ_s⁻¹ • K s (multiTimescaleExtrap r α θ X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
          ∀ y_s ∈ erealEffDom (Rstar s),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
              τ s i_s * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
              τ s i_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1))) ∧
      (∀ k ∈ Finset.range (N + 1),
        X (k : ℤ) ∈ 𝒳 ∧ Xhat (k : ℤ) ∈ 𝒳 ∧
          SatisfiesPrimalApproxProp 𝒳 F wX K (dualGlobalVec r y k) (fun s ↦ η_ks k s)
            (fun s ↦ X ((k : ℤ) - (r s : ℤ))) invC (X (k : ℤ)) (Xhat (k : ℤ)) (δ k)) := Iff.rfl

/-- Ergodic primal-dual output `Z^N = (∑_{k=0}^N θ_k)⁻¹ ∑_{k=0}^N θ_k (Xhat^k, \overline{Y}^k)`
(`\eqref{eq:ergodic}`, `main_v2.tex` line 344). -/
def ergodicOutput (N : ℕ) (r : S → ℕ) (θ : ℤ → ℝ) (Xhat : ℤ → E) (y : ∀ s, ℤ → Y s) :
    E × PiLp 2 Y :=
  let Θ : ℝ := ∑ k ∈ Finset.range (N + 1), θ (k : ℤ)
  (Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ (k : ℤ) • Xhat (k : ℤ),
    Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ (k : ℤ) • dualGlobalVec r y k)

/-- Defining formula of `ergodicOutput`. -/
theorem ergodicOutput_def (N : ℕ) (r : S → ℕ) (θ : ℤ → ℝ) (Xhat : ℤ → E) (y : ∀ s, ℤ → Y s) :
    ergodicOutput N r θ Xhat y =
      let Θ : ℝ := ∑ k ∈ Finset.range (N + 1), θ (k : ℤ)
      (Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ (k : ℤ) • Xhat (k : ℤ),
        Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ (k : ℤ) • dualGlobalVec r y k) := rfl

end Algorithm1

/-! ### 2. Three-point proximal inequality and multi-timescale telescoping lemmas -/

section ProxAndTelescope

/-- Epigraph convexity of `Rstar : F → EReal` from convexity of `(Rstar ·).toReal` on its
effective domain `erealEffDom Rstar` when `Rstar` is nowhere `⊥`. -/
lemma convex_epigraph_of_convexOn_toReal {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Rstar : F → EReal} (hconv : ConvexOn ℝ (erealEffDom Rstar) (fun u ↦ (Rstar u).toReal))
    (hbot : ∀ u, Rstar u ≠ ⊥) :
    Convex ℝ {p : F × ℝ | Rstar p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  have h1_lt : Rstar p₁.1 < ⊤ := lt_of_le_of_lt hp₁ (EReal.coe_lt_top _)
  have h2_lt : Rstar p₂.1 < ⊤ := lt_of_le_of_lt hp₂ (EReal.coe_lt_top _)
  have h1_real : (Rstar p₁.1).toReal ≤ p₁.2 := by
    simpa using EReal.toReal_le_toReal hp₁ (hbot p₁.1) (EReal.coe_ne_top _)
  have h2_real : (Rstar p₂.1).toReal ≤ p₂.2 := by
    simpa using EReal.toReal_le_toReal hp₂ (hbot p₂.1) (EReal.coe_ne_top _)
  have hcomb_dom : a • p₁.1 + b • p₂.1 ∈ erealEffDom Rstar := hconv.1 h1_lt h2_lt ha hb hab
  have hcomb_real : (Rstar (a • p₁.1 + b • p₂.1)).toReal ≤ a * p₁.2 + b * p₂.2 := by
    have hc := hconv.2 h1_lt h2_lt ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← EReal.coe_toReal hcomb_dom.ne (hbot _), EReal.coe_le_coe_iff]
  exact hcomb_real

/-- **Three-point Bregman proximal inequality** (`Proposition 2` in Lan et al., 2020, cited at
`main_v2.tex` line 451): if `yStar ∈ dom(Rstar)` minimizes `y ↦ ⟪g, y⟫_ℝ + (Rstar y).toReal +
τ * bregmanDivergence w y yBar` over `dom(Rstar)` where `Rstar` is proper convex and `w` is a
modulus-`1` distance generating function on `dom(Rstar)`, then for every `y ∈ dom(Rstar)`,
`⟪g, yStar - y⟫_ℝ + (Rstar yStar).toReal - (Rstar y).toReal ≤ τ * (D(y, yBar) - D(y, yStar) -
D(yStar, yBar))`. -/
theorem dual_bregman_prox_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {pF : Seminorm ℝ F} {Rstar : F → EReal} {w : F → ℝ} {τ : ℝ} {g yBar yStar y : F}
    (hR_conv : ConvexOn ℝ (erealEffDom Rstar) (fun u ↦ (Rstar u).toReal))
    (hw : IsDistanceGeneratingFun (erealEffDom Rstar) pF 1 w) (_hτ : 0 ≤ τ)
    (_hyBar : yBar ∈ erealEffDom Rstar) (hyStar : yStar ∈ erealEffDom Rstar)
    (hy : y ∈ erealEffDom Rstar)
    (hmin : ∀ u ∈ erealEffDom Rstar,
      ⟪g, yStar⟫_ℝ + (Rstar yStar).toReal + τ * bregmanDivergence w yStar yBar ≤
        ⟪g, u⟫_ℝ + (Rstar u).toReal + τ * bregmanDivergence w u yBar) :
    ⟪g, yStar - y⟫_ℝ + (Rstar yStar).toReal - (Rstar y).toReal ≤
      τ * (bregmanDivergence w y yBar - bregmanDivergence w y yStar -
        bregmanDivergence w yStar yBar) := by
  let q : F → ℝ := fun u ↦ (Rstar u).toReal
  let γ : ℝ → F := AffineMap.lineMap yStar y
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) (erealEffDom Rstar) := hw.1.mapsTo_lineMap hyStar hy
  have hsub_eq : ∀ t : ℝ, γ t - yStar = t • (y - yStar) := fun t ↦ by
    simp only [γ, AffineMap.lineMap_apply_module]; module
  have hsec : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ ⟪g, y - yStar⟫_ℝ + (q y - q yStar) +
        τ * ((w (γ t) - w yStar) / t - fderiv ℝ w yBar (y - yStar)) := by
    intro t ht
    have hmem : γ t ∈ erealEffDom Rstar := hmaps (Ioo_subset_Icc_self ht)
    have hopt := hmin (γ t) hmem
    have hγ_eq : γ t = (1 - t) • yStar + t • y := by
      simp only [γ, AffineMap.lineMap_apply_module]
    have hq_conv : q (γ t) ≤ (1 - t) * q yStar + t * q y := by
      rw [hγ_eq]
      simpa only [smul_eq_mul] using hR_conv.2 hyStar hy (by linarith [ht.2]) ht.1.le (by ring)
    have hlin : ⟪g, γ t⟫_ℝ - ⟪g, yStar⟫_ℝ = t * ⟪g, y - yStar⟫_ℝ := by
      rw [← inner_sub_right, hsub_eq t, inner_smul_right]
    have hbreg : bregmanDivergence w (γ t) yBar - bregmanDivergence w yStar yBar =
        (w (γ t) - w yStar) - t * fderiv ℝ w yBar (y - yStar) := by
      have hd : fderiv ℝ w yBar (γ t - yBar) - fderiv ℝ w yBar (yStar - yBar) =
          t * fderiv ℝ w yBar (y - yStar) := by
        rw [← map_sub, sub_sub_sub_cancel_right, hsub_eq t, map_smul, smul_eq_mul]
      simp only [bregmanDivergence_def]; linarith
    have ht_ne : t ≠ 0 := ht.1.ne'
    have hprod : 0 ≤ t * (⟪g, y - yStar⟫_ℝ + (q y - q yStar) +
        τ * ((w (γ t) - w yStar) / t - fderiv ℝ w yBar (y - yStar))) := by
      have hmul : t * ((w (γ t) - w yStar) / t) = w (γ t) - w yStar := mul_div_cancel₀ _ ht_ne
      nlinarith [hopt, hq_conv, hlin, hbreg, hmul]
    exact nonneg_of_mul_nonneg_right hprod ht.1
  have hlim : Tendsto (fun t : ℝ ↦ ⟪g, y - yStar⟫_ℝ + (q y - q yStar) +
      τ * ((w (γ t) - w yStar) / t - fderiv ℝ w yBar (y - yStar))) (𝓝[>] 0)
      (𝓝 (⟪g, y - yStar⟫_ℝ + (q y - q yStar) +
        τ * (fderiv ℝ w yStar (y - yStar) - fderiv ℝ w yBar (y - yStar)))) := by
    have hslope : Tendsto (fun t : ℝ ↦ (w (γ t) - w yStar) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ w yStar (y - yStar))) := by
      by_cases hy_eq : y = yStar
      · subst hy_eq
        have hγ0 : ∀ t : ℝ, γ t = y := fun t ↦ by simp [γ]
        simp only [hγ0, sub_self, zero_div, map_zero]
        exact tendsto_const_nhds
      · have hdiff_ne : y - yStar ≠ 0 := sub_ne_zero.2 hy_eq
        have hdiff_pos : 0 < ‖y - yStar‖ := norm_pos_iff.2 hdiff_ne
        have hfd : HasFDerivAt w (fderiv ℝ w yStar) yStar :=
          (hw.2.2.1 yStar hyStar).hasFDerivAt
        have hγ_cont : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 yStar) := by
          have hc : Continuous γ := AffineMap.lineMap_continuous
          have h0 : γ 0 = yStar := AffineMap.lineMap_apply_zero yStar y
          rw [← h0]
          exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hfd_tendsto := (hasFDerivAt_iff_tendsto.1 hfd).comp hγ_cont
        have hnorm_zero : Tendsto
            (fun t : ℝ ↦ ‖(w (γ t) - w yStar) / t - fderiv ℝ w yStar (y - yStar)‖)
            (𝓝[>] 0) (𝓝 0) := by
          have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
              ‖(w (γ t) - w yStar) / t - fderiv ℝ w yStar (y - yStar)‖ =
                ‖y - yStar‖ *
                  ((fun x' ↦ ‖x' - yStar‖⁻¹ *
                    ‖w x' - w yStar - fderiv ℝ w yStar (x' - yStar)‖) ∘ γ) t := by
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            have ht_ne : t ≠ 0 := ht.ne'
            have hγ_sub : γ t - yStar = t • (y - yStar) := hsub_eq t
            have hnorm_sub : ‖γ t - yStar‖ = t * ‖y - yStar‖ := by
              rw [hγ_sub, norm_smul, Real.norm_of_nonneg ht.le]
            have hmap : fderiv ℝ w yStar (γ t - yStar) = t * fderiv ℝ w yStar (y - yStar) := by
              rw [hγ_sub, map_smul, smul_eq_mul]
            have hsub_div : (w (γ t) - w yStar) / t - fderiv ℝ w yStar (y - yStar) =
                (w (γ t) - w yStar - t * fderiv ℝ w yStar (y - yStar)) / t := by
              field_simp
            simp only [Function.comp_apply]
            rw [hnorm_sub, hmap, hsub_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
              abs_of_pos ht, mul_inv]
            field_simp
          rw [tendsto_congr' heq]
          simpa only [mul_zero] using hfd_tendsto.const_mul ‖y - yStar‖
        have hsub0 : Tendsto
            (fun t : ℝ ↦ (w (γ t) - w yStar) / t - fderiv ℝ w yStar (y - yStar))
            (𝓝[>] 0) (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.2 hnorm_zero
        have hadd := hsub0.add (tendsto_const_nhds (x := fderiv ℝ w yStar (y - yStar)))
        simpa only [sub_add_cancel, zero_add] using hadd
    exact tendsto_const_nhds.add ((hslope.sub tendsto_const_nhds).const_mul τ)
  have h0_le : 0 ≤ ⟪g, y - yStar⟫_ℝ + (q y - q yStar) +
      τ * (fderiv ℝ w yStar (y - yStar) - fderiv ℝ w yBar (y - yStar)) :=
    ge_of_tendsto hlim
      (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) (fun t ht ↦ hsec t ht))
  have h3pt : bregmanDivergence w y yBar - bregmanDivergence w y yStar -
      bregmanDivergence w yStar yBar =
      fderiv ℝ w yStar (y - yStar) - fderiv ℝ w yBar (y - yStar) := by
    simp only [bregmanDivergence_def, map_sub]; ring
  rw [h3pt, inner_sub_right]
  rw [inner_sub_right] at h0_le
  linarith

/-- Helper: splitting a `Finset.range (r_s * N_s)` sum into blocks of size `r_s`. -/
lemma sum_range_mul_eq_sum_sum {M : Type*} [AddCommMonoid M] (r_s N_s : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (r_s * N_s), f k =
      ∑ i_s ∈ Finset.range N_s, ∑ i ∈ Finset.range r_s, f (r_s * i_s + i) := by
  induction N_s with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- Helper: global-to-local block pairing identity (`\eqref{eq:mix_terms}` /
`\eqref{eq:mix_terms2}`). -/
lemma sum_global_dual_pairing {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K_s : E →L[ℝ] F) {r_s N_s : ℕ} (hr : 1 ≤ r_s) (θ : ℤ → ℝ) (Xhat : ℤ → E)
    (Xtilde : ℕ → E) (y_seq : ℤ → F) (X y : E × F) :
    ∑ k ∈ Finset.range (r_s * N_s),
        θ (k : ℤ) * (⟪K_s (Xhat (k : ℤ)), y.2⟫_ℝ - ⟪K_s X.1, y_seq ((k / r_s : ℕ) : ℤ)⟫_ℝ) =
      ∑ i_s ∈ Finset.range N_s,
        ⟪(∑ i ∈ Finset.range r_s,
            θ ((r_s : ℤ) * (i_s : ℤ) + (i : ℤ)) • Xhat ((r_s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
          Xtilde i_s, K_s.adjoint (y.2 - y_seq (i_s : ℤ))⟫_ℝ +
      ∑ k ∈ Finset.range (r_s * N_s),
        θ (k : ℤ) * ⟪K_s (Xhat (k : ℤ) - X.1), y_seq ((k / r_s : ℕ) : ℤ)⟫_ℝ +
      ∑ i_s ∈ Finset.range N_s, ⟪K_s (Xtilde i_s), y.2 - y_seq (i_s : ℤ)⟫_ℝ := by
  have hdiv : ∀ (i_s i : ℕ), i < r_s → (r_s * i_s + i) / r_s = i_s := fun i_s i hi ↦ by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
  rw [sum_range_mul_eq_sum_sum, sum_range_mul_eq_sum_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i_s _ ↦ ?_
  have hblock : ∀ i ∈ Finset.range r_s,
      θ ((r_s * i_s + i : ℕ) : ℤ) *
        (⟪K_s (Xhat ((r_s * i_s + i : ℕ) : ℤ)), y.2⟫_ℝ -
          ⟪K_s X.1, y_seq (((r_s * i_s + i) / r_s : ℕ) : ℤ)⟫_ℝ) =
      ⟪θ ((r_s : ℤ) * (i_s : ℤ) + (i : ℤ)) • Xhat ((r_s : ℤ) * (i_s : ℤ) + (i : ℤ)),
        K_s.adjoint (y.2 - y_seq (i_s : ℤ))⟫_ℝ +
      θ ((r_s * i_s + i : ℕ) : ℤ) *
        ⟪K_s (Xhat ((r_s * i_s + i : ℕ) : ℤ) - X.1),
          y_seq (((r_s * i_s + i) / r_s : ℕ) : ℤ)⟫_ℝ := fun i hi ↦ by
    rw [hdiv i_s i (Finset.mem_range.1 hi)]
    push_cast
    simp only [inner_smul_left,
      RCLike.conj_to_real, ← ContinuousLinearMap.adjoint_inner_right, map_sub,
      inner_sub_left, inner_sub_right]
    ring
  rw [Finset.sum_congr rfl hblock, Finset.sum_add_distrib, ← sum_inner, inner_sub_left,
    ← ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Multi-timescale extrapolation difference decomposition (`main_v2.tex` line 473 & line 656)
for `α = 1`. -/
lemma multiTimescaleExtrap_diff_eq {S : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r : S → ℕ) (θ : ℤ → ℝ) (X Xhat : ℤ → E) (s : S) (i_s : ℕ) :
    let D : ℤ → E := fun j ↦
      ∑ i ∈ Finset.range (r s),
        θ ((r s : ℤ) * (j - 1) + (i : ℤ)) •
          (Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)) - X ((r s : ℤ) * (j - 2) + (i : ℤ)))
    (∑ i ∈ Finset.range (r s),
        θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) • Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
      multiTimescaleExtrap r (fun _ _ ↦ 1) θ X Xhat s i_s =
      D ((i_s : ℤ) + 1) - D (i_s : ℤ) := by
  intro D
  simp only [D, multiTimescaleExtrap, one_smul, add_sub_cancel_right,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : (r s : ℤ) * ((i_s : ℤ) + 1 - 2) + (i : ℤ) =
      (r s : ℤ) * (i_s : ℤ) - (r s : ℤ) + (i : ℤ) := by ring
  have h3 : (r s : ℤ) * ((i_s : ℤ) - 1) + (i : ℤ) =
      (r s : ℤ) * (i_s : ℤ) - (r s : ℤ) + (i : ℤ) := by ring
  have h4 : (r s : ℤ) * ((i_s : ℤ) - 2) + (i : ℤ) =
      (r s : ℤ) * (i_s : ℤ) - (r s : ℤ) + (i : ℤ) - (r s : ℤ) := by ring
  have h5 : (r s : ℤ) * (i_s : ℤ) - (r s : ℤ) + (i : ℤ) + (r s : ℤ) =
      (r s : ℤ) * (i_s : ℤ) + (i : ℤ) := by ring
  rw [h2, h3, h4, h5, smul_sub, smul_sub]
  abel

/-- Abel summation identity for multi-timescale extrapolation errors (`main_v2.tex` line 481 &
line 658) when `α = 1` and `X k' = Xhat k' = xInit` for all `k' < 0`. -/
lemma sum_multiTimescaleExtrap_inner {S : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)]
    [∀ s, InnerProductSpace ℝ (Y s)] [∀ s, CompleteSpace (Y s)]
    {xInit : E} {r : S → ℕ} (hr : ∀ s, 1 ≤ r s) {X Xhat : ℤ → E}
    (hinit : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (K : ∀ s, E →L[ℝ] Y s) (θ : ℤ → ℝ) (y : ∀ s, ℤ → Y s) (s : S) {N_s : ℕ} (hNs : 1 ≤ N_s)
    (y_s : Y s) :
    let D : ℤ → E := fun j ↦
      ∑ i ∈ Finset.range (r s),
        θ ((r s : ℤ) * (j - 1) + (i : ℤ)) •
          (Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)) - X ((r s : ℤ) * (j - 2) + (i : ℤ)))
    ∑ i_s ∈ Finset.range N_s,
      ⟪(∑ i ∈ Finset.range (r s),
          θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) • Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
        multiTimescaleExtrap r (fun _ _ ↦ 1) θ X Xhat s i_s,
        (K s).adjoint (y_s - y s (i_s : ℤ))⟫_ℝ =
      ⟪D (N_s : ℤ), (K s).adjoint (y_s - y s ((N_s : ℤ) - 1))⟫_ℝ +
        ∑ i_s ∈ Finset.Ico 1 N_s,
          ⟪D (i_s : ℤ), (K s).adjoint (y s (i_s : ℤ) - y s ((i_s : ℤ) - 1))⟫_ℝ := by
  intro D
  have hD0 : D 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : (i : ℤ) < (r s : ℤ) := Nat.cast_lt.2 (Finset.mem_range.1 hi)
    have hr_pos : (0 : ℤ) < (r s : ℤ) := Nat.cast_pos.2 (hr s)
    have h1 : (r s : ℤ) * (0 - 1) + (i : ℤ) < 0 := by linarith
    have h2 : (r s : ℤ) * (0 - 2) + (i : ℤ) < 0 := by linarith
    rw [(hinit _ h1).2, (hinit _ h2).1, sub_self, smul_zero]
  have hstep : ∀ i_s : ℕ,
      ⟪(∑ i ∈ Finset.range (r s),
          θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ)) • Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
        multiTimescaleExtrap r (fun _ _ ↦ 1) θ X Xhat s i_s,
        (K s).adjoint (y_s - y s (i_s : ℤ))⟫_ℝ =
      ⟪D ((i_s : ℤ) + 1) - D (i_s : ℤ), (K s).adjoint (y_s - y s (i_s : ℤ))⟫_ℝ := fun i_s ↦ by
    rw [multiTimescaleExtrap_diff_eq]
  simp_rw [hstep]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNs)
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      hD0, sub_zero, Nat.cast_one, Finset.Ico_self, Finset.sum_empty, add_zero, sub_self]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    rw [Finset.sum_range_succ, ih hk1]
    have hIco : Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hcast2 : (((k + 1).succ : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_succ, add_sub_cancel_right]
    rw [hcast2]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, inner_sub_left, map_sub,
      inner_sub_right]
    ring

/-- Primal Bregman delay-telescoping identity (`main_v2.tex` line 440 & line 628) when `r_s ≤ N + 1`
and `X k' = xInit` for `k' < 0`. -/
lemma sum_primal_delay_bregman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E → ℝ) (xInit X : E) (X_seq : ℤ → E)
    (hinit : ∀ k' : ℤ, k' < 0 → X_seq k' = xInit) {N r_s : ℕ} (_hr : 1 ≤ r_s) (hrN : r_s ≤ N + 1)
    (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), c k * bregmanDivergence w X (X_seq ((k : ℤ) - (r_s : ℤ))) =
      (∑ k ∈ Finset.range r_s, c k) * bregmanDivergence w X xInit +
        ∑ k ∈ Finset.range (N + 1 - r_s), c (k + r_s) * bregmanDivergence w X (X_seq (k : ℤ)) := by
  have hsplit : N + 1 = r_s + (N + 1 - r_s) := (Nat.add_sub_of_le hrN).symm
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hhead : ∑ k ∈ Finset.range r_s, c k * bregmanDivergence w X (X_seq ((k : ℤ) - (r_s : ℤ))) =
      (∑ k ∈ Finset.range r_s, c k) * bregmanDivergence w X xInit := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : (k : ℤ) - (r_s : ℤ) < 0 := by
      have : (k : ℤ) < (r_s : ℤ) := Nat.cast_lt.2 (Finset.mem_range.1 hk)
      linarith
    rw [hinit _ hk_lt]
  have htail : ∑ k ∈ Finset.range (N + 1 - r_s),
        c (r_s + k) * bregmanDivergence w X (X_seq (((r_s + k : ℕ) : ℤ) - (r_s : ℤ))) =
      ∑ k ∈ Finset.range (N + 1 - r_s), c (k + r_s) * bregmanDivergence w X (X_seq (k : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : ((r_s + k : ℕ) : ℤ) - (r_s : ℤ) = (k : ℤ) := by push_cast; ring
    rw [hidx, Nat.add_comm r_s k]
  rw [hhead, htail]

end ProxAndTelescope

/-! ### 3. Section 3.2: Ergodic O(1/N) convergence for general convex F -/

section GeneralConvexConvergence

variable {S : Type*} [Fintype S] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]

/-- **Theorem 3.1 (`\label{thm:main}`, `main_v2.tex` lines 425–431)**: for general convex `F`
(`μ ≥ 0`, `M ≥ 0`), parameters `α_{s, i_s} = 1`, `θ_k = 1`, `η_{k, s} = η ρ_s` with `η > 0`,
`ρ_s > 0`, `∑_s ρ_s = 1`, `τ_s = 2 κ̃_s^2 / (ρ_s η)`, and `\overline{r} = ∑_s r_s ρ_s`, for every
`Z = (X, Y) ∈ 𝒳 × dom(R^*)`,
`(N + 1) * realDualityGap F K Rstar (ergodicOutput ...) Z ≤ η rBar D(X, xInit) - η D(X, X^N) +
∑_{k=0}^N δ_k(X) + ∑_s τ_s r_s ((3/2) D(y_s, yInit_s) - (1/2) D(y_s, y_s^{N_s - 1}))`. -/
theorem mtpdhg_dualityGap_bound [FiniteDimensional ℝ E] [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M η : ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {δ : ℕ → E → ℝ} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hη : 0 < η) (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1)
    (hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ s ↦ η * ρ s)
      (fun s _ ↦ 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)) 0 δ X Xhat y)
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) (hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s)) :
    let rBar : ℝ := ∑ s : S, (r s : ℝ) * ρ s
    let τ : S → ℝ := fun s ↦ 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)
    (N + 1 : ℝ) * realDualityGap F K Rstar
        (ergodicOutput N r (fun _ ↦ 1) Xhat y) Z ≤
      η * rBar * bregmanDivergence wX Z.1 xInit - η * bregmanDivergence wX Z.1 (X (N : ℤ)) +
        ∑ k ∈ Finset.range (N + 1), δ k Z.1 +
        ∑ s : S, τ s * (r s : ℝ) *
          ((3 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
            (1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1))) := by
  intro rBar τ
  obtain ⟨hrNs, hinitX, hinitY, hdual, hprimal⟩ := hseq
  have hy_dom : ∀ s, ∀ i' : ℤ, i' < (N_s s : ℤ) → y s i' ∈ erealEffDom (Rstar s) := by
    intro s i' hi'
    by_cases hneg : i' < 0
    · rw [hinitY s i' hneg]; exact hyInit s
    · lift i' to ℕ using (by omega)
      exact (hdual s i' (Finset.mem_range.2 (Nat.cast_lt.1 hi'))).1
  have hyBar_dom : ∀ k ≤ N, ∀ s, dualGlobalVec r y k s ∈ erealEffDom (Rstar s) := by
    intro k hk s
    obtain ⟨hr, -, hEq⟩ := hrNs s
    have hdiv_lt : k / r s < N_s s :=
      (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
    exact hy_dom s ((k / r s : ℕ) : ℤ) (Nat.cast_lt.2 hdiv_lt)
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have herg := mul_realDualityGap_ergodic_le_sum hF.convexOn K
    (fun s ↦ convex_epigraph_of_convexOn_toReal (hR_conv s) (hR_bot s))
    hR_bot (θ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, mul_one]; positivity)
    (fun k hk ↦ (hprimal k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))).2.1)
    hyBar_dom
  have hergZ : (N + 1 : ℝ) * realDualityGap F K Rstar
      (ergodicOutput N r (fun _ ↦ 1) Xhat y) Z ≤
      ∑ k ∈ Finset.range (N + 1),
        realDualityGap F K Rstar (Xhat (k : ℤ), dualGlobalVec r y k) Z := by
    have h1 := herg.2.2 Z
    have hsum1 : ∑ k ∈ Finset.range (N + 1), (1 : ℝ) = (N + 1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, mul_one]
    simpa only [ergodicOutput_def, hsum1, one_smul, one_mul] using h1
  -- 1. Primal bound (\eqref{eq:primal_bound})
  have hprimal_sum : ∑ k ∈ Finset.range (N + 1),
        (⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
          F (Xhat (k : ℤ)) - F Z.1) ≤
      η * rBar * bregmanDivergence wX Z.1 xInit - η * bregmanDivergence wX Z.1 (X (N : ℤ)) -
        ∑ k ∈ Finset.range (N + 1), ∑ s : S,
          (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ))) +
        ∑ k ∈ Finset.range (N + 1), δ k Z.1 := by
    have hpt : ∀ k ∈ Finset.range (N + 1),
        ⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
          F (Xhat (k : ℤ)) - F Z.1 ≤
        (∑ s : S, (η * ρ s) * bregmanDivergence wX Z.1 (X ((k : ℤ) - (r s : ℤ)))) -
          (∑ s : S, (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) -
          η * bregmanDivergence wX Z.1 (X (k : ℤ)) + δ k Z.1 := by
      intro k hk
      have hp := (hprimal k hk).2.2 Z.1 hZX
      simp only [primalSubproblemObj_apply, zero_add] at hp
      have hsum_η : ∑ s : S, η * ρ s = η := by rw [← Finset.mul_sum, hρ_sum, mul_one]
      rw [hsum_η] at hp
      rw [inner_sub_right]
      linarith
    have hsum1 := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum1 ⊢
    have hdelay : ∑ k ∈ Finset.range (N + 1), ∑ s : S,
          (η * ρ s) * bregmanDivergence wX Z.1 (X ((k : ℤ) - (r s : ℤ))) ≤
        η * rBar * bregmanDivergence wX Z.1 xInit +
          ∑ k ∈ Finset.range (N + 1), η * bregmanDivergence wX Z.1 (X (k : ℤ)) -
          η * bregmanDivergence wX Z.1 (X (N : ℤ)) := by
      rw [Finset.sum_comm]
      have hblock : ∀ s ∈ (Finset.univ : Finset S),
          ∑ k ∈ Finset.range (N + 1),
            (η * ρ s) * bregmanDivergence wX Z.1 (X ((k : ℤ) - (r s : ℤ))) ≤
          (η * ρ s * (r s : ℝ)) * bregmanDivergence wX Z.1 xInit +
            ∑ k ∈ Finset.range N, (η * ρ s) * bregmanDivergence wX Z.1 (X (k : ℤ)) := by
        intro s _
        obtain ⟨hr, hNs_pos, hEq⟩ := hrNs s
        have hrN : r s ≤ N + 1 := by rw [hEq]; exact Nat.le_mul_of_pos_right (r s) hNs_pos
        rw [sum_primal_delay_bregman wX xInit Z.1 X (fun k' hk' ↦ (hinitX k' hk').1) hr hrN]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsub_le : N + 1 - r s ≤ N := by omega
        have hnonneg : ∀ k ∈ Finset.range N,
            0 ≤ (η * ρ s) * bregmanDivergence wX Z.1 (X (k : ℤ)) := fun k hk ↦
          mul_nonneg (mul_nonneg hη.le (hρ_pos s).le)
            (hwX.bregmanDivergence_nonneg hZX
              (hprimal k (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))).1)
        have htail_le : ∑ k ∈ Finset.range (N + 1 - r s),
              (η * ρ s) * bregmanDivergence wX Z.1 (X (k : ℤ)) ≤
            ∑ k ∈ Finset.range N, (η * ρ s) * bregmanDivergence wX Z.1 (X (k : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub_le)
            fun k hk _ ↦ hnonneg k hk
        linarith [show (r s : ℝ) * (η * ρ s) * bregmanDivergence wX Z.1 xInit =
          η * ρ s * (r s : ℝ) * bregmanDivergence wX Z.1 xInit by ring]
      have hsum_s := Finset.sum_le_sum hblock
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_s
      have hrBar_eq : (∑ s : S, η * ρ s * (r s : ℝ)) = η * rBar := by
        simp only [rBar, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      have hN_split : ∑ k ∈ Finset.range (N + 1), η * bregmanDivergence wX Z.1 (X (k : ℤ)) =
          (∑ k ∈ Finset.range N, η * bregmanDivergence wX Z.1 (X (k : ℤ))) +
            η * bregmanDivergence wX Z.1 (X (N : ℤ)) := Finset.sum_range_succ _ N
      have hswap : ∑ s : S, ∑ k ∈ Finset.range N, (η * ρ s) * bregmanDivergence wX Z.1 (X (k : ℤ)) =
          ∑ k ∈ Finset.range N, η * bregmanDivergence wX Z.1 (X (k : ℤ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hρ_sum, mul_one]
      rw [hrBar_eq, hswap] at hsum_s
      rw [hN_split]
      linarith
    linarith
  -- 2. Dual bound (\eqref{eq:dual_bound})
  have hdual_sum : ∀ s : S,
      ∑ i_s ∈ Finset.range (N_s s),
        (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s),
            Z.2 s - y s (i_s : ℤ)⟫_ℝ +
          (r s : ℝ) * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal)) ≤
      τ s * (r s : ℝ) *
        (bregmanDivergence (wY s) (Z.2 s) (yInit s) -
          bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) -
          ∑ i_s ∈ Finset.range (N_s s),
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
    intro s
    obtain ⟨hr, hNs_pos, _⟩ := hrNs s
    have hr_pos : (0 : ℝ) < (r s : ℝ) := Nat.cast_pos.2 hr
    have hτ_nn : 0 ≤ τ s := by
      dsimp only [τ]
      have := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
      have := hρ_pos s
      positivity
    have hstep_i : ∀ i_s ∈ Finset.range (N_s s),
        ⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s),
            Z.2 s - y s (i_s : ℤ)⟫_ℝ +
          (r s : ℝ) * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) ≤
        τ s * (r s : ℝ) *
          (bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1)) -
            bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ)) -
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
      intro i_s hi_s
      have hi_lt : i_s < N_s s := Finset.mem_range.1 hi_s
      obtain ⟨hy_mem, hmin⟩ := hdual s i_s hi_s
      dsimp only at hy_mem hmin
      have hΘ_s : ∑ _i ∈ Finset.range (r s), (1 : ℝ) = (r s : ℝ) := by simp
      rw [hΘ_s] at hmin
      have hyPrev : y s ((i_s : ℤ) - 1) ∈ erealEffDom (Rstar s) :=
        hy_dom s ((i_s : ℤ) - 1) (by omega)
      have hprox := dual_bregman_prox_le (hR_conv s) (hwY s) hτ_nn hyPrev hy_mem (hZY s) hmin
      have hlin : ⟪-((r s : ℝ)⁻¹ • K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1)
            X Xhat s i_s)), y s (i_s : ℤ) - Z.2 s⟫_ℝ =
          (r s : ℝ)⁻¹ * ⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1)
            X Xhat s i_s), Z.2 s - y s (i_s : ℤ)⟫_ℝ := by
        rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
          inner_sub_right]; ring
      rw [hlin] at hprox
      have hmul := mul_le_mul_of_nonneg_left hprox hr_pos.le
      have hr_ne : (r s : ℝ) ≠ 0 := hr_pos.ne'
      have hcancel : (r s : ℝ) * ((r s : ℝ)⁻¹ *
          ⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s),
            Z.2 s - y s (i_s : ℤ)⟫_ℝ) =
          ⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s),
            Z.2 s - y s (i_s : ℤ)⟫_ℝ := by field_simp
      linarith [show (r s : ℝ) * (τ s *
          (bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1)) -
            bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ)) -
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)))) =
        τ s * (r s : ℝ) *
          (bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1)) -
            bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ)) -
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) by ring]
    have hsum_i := Finset.sum_le_sum hstep_i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_i
    -- Telescope ∑_{i_s < N_s} D(y_s, y_{i_s - 1}) - ∑_{i_s < N_s} D(y_s, y_{i_s})
    -- = D(y_s, yInit) - D(y_s, y_{N_s - 1})
    have htel : (∑ i_s ∈ Finset.range (N_s s),
          bregmanDivergence (wY s) (Z.2 s) (y s ((i_s : ℤ) - 1))) -
        (∑ i_s ∈ Finset.range (N_s s),
          bregmanDivergence (wY s) (Z.2 s) (y s (i_s : ℤ))) =
        bregmanDivergence (wY s) (Z.2 s) (yInit s) -
          bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNs_pos)
      rw [hm]
      clear hm
      induction m with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
          zero_sub, hinitY s (-1) (by omega), Nat.cast_one, sub_self]
      | succ k ih =>
        rw [Finset.sum_range_succ (n := k.succ), Finset.sum_range_succ (n := k.succ)]
        have hcast2 : ((k.succ : ℕ) : ℤ) - 1 = (k : ℤ) := by
          rw [Nat.cast_succ, add_sub_cancel_right]
        have hcast3 : ((k.succ.succ : ℕ) : ℤ) - 1 = ((k.succ : ℕ) : ℤ) := by
          rw [Nat.cast_succ, add_sub_cancel_right]
        rw [hcast2] at ih
        rw [hcast2, hcast3]
        linarith
    rw [htel] at hsum_i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  -- 3. Combine primal, dual, and multi-timescale extrapolation cross terms
  have hmix_bound : ∀ s : S,
      ∑ i_s ∈ Finset.range (N_s s),
        ⟪(∑ i ∈ Finset.range (r s), Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
          multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s,
          (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ ≤
      (∑ k ∈ Finset.range (N + 1),
          (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) +
        τ s * (r s : ℝ) *
          ((1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) +
            ∑ i_s ∈ Finset.range (N_s s),
              bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
    intro s
    obtain ⟨hr, hNs_pos, hEq⟩ := hrNs s
    have habel := sum_multiTimescaleExtrap_inner (fun s' ↦ (hrNs s').1)
      (fun k' hk' ↦ hinitX k' hk') K (fun _ ↦ 1) y s hNs_pos (Z.2 s)
    dsimp only at habel
    simp only [one_smul] at habel
    rw [habel]
    set κ_s := dualAdjointOpNorm pE (pF s) (K s)
    have hκ_nn : 0 ≤ κ_s := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
    have hρs_pos : 0 < η * ρ s := mul_pos hη (hρ_pos s)
    have hYoung_blk : ∀ (j : ℤ) (v : Y s),
        (∀ i ∈ Finset.range (r s),
          Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)) ∈ 𝒳 ∧
            X ((r s : ℤ) * (j - 2) + (i : ℤ)) ∈ 𝒳) →
        v ∈ erealEffDom (Rstar s) →
        ∀ u ∈ erealEffDom (Rstar s),
        ⟪∑ i ∈ Finset.range (r s),
            (Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)) - X ((r s : ℤ) * (j - 2) + (i : ℤ))),
          (K s).adjoint (v - u)⟫_ℝ ≤
        (∑ i ∈ Finset.range (r s),
          (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)))
            (X ((r s : ℤ) * (j - 2) + (i : ℤ)))) +
        (1 / 2 : ℝ) * τ s * (r s : ℝ) * bregmanDivergence (wY s) v u := by
      intro j v hmem_j hv u hu
      rw [sum_inner]
      have hterm_i : ∀ i ∈ Finset.range (r s),
          ⟪Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)) - X ((r s : ℤ) * (j - 2) + (i : ℤ)),
            (K s).adjoint (v - u)⟫_ℝ ≤
          (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)))
            (X ((r s : ℤ) * (j - 2) + (i : ℤ))) +
          (1 / 2 : ℝ) * τ s * bregmanDivergence (wY s) v u := by
        intro i hi
        set dX := Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)) - X ((r s : ℤ) * (j - 2) + (i : ℤ))
        have hcs : ⟪dX, (K s).adjoint (v - u)⟫_ℝ ≤ κ_s * pE dX * pF s (v - u) := by
          rw [ContinuousLinearMap.adjoint_inner_right]
          exact inner_apply_le_dualAdjointOpNorm hpE (hpF s) (K s) dX (v - u)
        have hYoung : κ_s * pE dX * pF s (v - u) ≤
            ((η * ρ s) / 2) * (pE dX) ^ 2 + (κ_s ^ 2 / (2 * (η * ρ s))) * (pF s (v - u)) ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt (η * ρ s) * pE dX -
              (κ_s / Real.sqrt (η * ρ s)) * pF s (v - u)) ^ 2 := sq_nonneg _
          have hsqrt : Real.sqrt (η * ρ s) ^ 2 = η * ρ s := Real.sq_sqrt hρs_pos.le
          have hsq2 : (κ_s / Real.sqrt (η * ρ s)) ^ 2 = κ_s ^ 2 / (η * ρ s) := by
            rw [div_pow, hsqrt]
          have hne : Real.sqrt (η * ρ s) ≠ 0 := (Real.sqrt_pos.2 hρs_pos).ne'
          have halg2 : ((η * ρ s) / 2) * (pE dX) ^ 2 +
              (κ_s ^ 2 / (2 * (η * ρ s))) * (pF s (v - u)) ^ 2 =
            (1 / 2 : ℝ) * ((η * ρ s) * (pE dX) ^ 2 +
              (κ_s ^ 2 / (η * ρ s)) * (pF s (v - u)) ^ 2) := by ring
          nlinarith [sq_nonneg (pE dX), sq_nonneg (pF s (v - u)), hsq2, halg2,
            show Real.sqrt (η * ρ s) * pE dX * ((κ_s / Real.sqrt (η * ρ s)) * pF s (v - u)) =
              κ_s * pE dX * pF s (v - u) by field_simp]
        have hdgX := hwX.bregmanDivergence_ge (hmem_j i hi).1 (hmem_j i hi).2
        have hdgY := (hwY s).bregmanDivergence_ge hv hu
        have hτ_eq : κ_s ^ 2 / (2 * (η * ρ s)) = (1 / 4 : ℝ) * τ s := by
          dsimp only [τ, κ_s]; field_simp [(hρ_pos s).ne', hη.ne']; ring
        have hdgY_nn := (hwY s).bregmanDivergence_nonneg hv hu
        have hτ_nn : 0 ≤ τ s := by
          dsimp only [τ]
          have := hρ_pos s
          positivity
        nlinarith
      calc ∑ i ∈ Finset.range (r s),
            ⟪Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)) - X ((r s : ℤ) * (j - 2) + (i : ℤ)),
              (K s).adjoint (v - u)⟫_ℝ ≤
          ∑ i ∈ Finset.range (r s),
            ((η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)))
              (X ((r s : ℤ) * (j - 2) + (i : ℤ))) +
            (1 / 2 : ℝ) * τ s * bregmanDivergence (wY s) v u) := Finset.sum_le_sum hterm_i
        _ = (∑ i ∈ Finset.range (r s),
              (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * (j - 1) + (i : ℤ)))
                (X ((r s : ℤ) * (j - 2) + (i : ℤ)))) +
            (1 / 2 : ℝ) * τ s * (r s : ℝ) * bregmanDivergence (wY s) v u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hmem_range : ∀ (j : ℕ), 1 ≤ j → j ≤ N_s s → ∀ i ∈ Finset.range (r s),
        Xhat ((r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ)) ∈ 𝒳 ∧
          X ((r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ)) ∈ 𝒳 := by
      intro j hj1 hjNs i hi
      have hi_lt : i < r s := Finset.mem_range.1 hi
      have hidx1 : (r s : ℤ) * ((j : ℤ) - 1) + (i : ℤ) = ((r s * (j - 1) + i : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_one]
      have hlt1 : r s * (j - 1) + i < N + 1 := by
        rw [hEq]
        calc r s * (j - 1) + i < r s * (j - 1) + r s := by omega
          _ = r s * j := by rw [← Nat.mul_succ]; congr 1; omega
          _ ≤ r s * N_s s := Nat.mul_le_mul_left _ hjNs
      refine ⟨hidx1 ▸ (hprimal _ (Finset.mem_range.2 hlt1)).2.1, ?_⟩
      by_cases hj2 : j = 1
      · subst hj2
        have hneg : (r s : ℤ) * (((1 : ℕ) : ℤ) - 2) + (i : ℤ) < 0 := by
          have : (i : ℤ) < (r s : ℤ) := Nat.cast_lt.2 hi_lt
          simp only [Nat.cast_one]; linarith
        rw [(hinitX _ hneg).1]; exact hxInit
      · have hj2' : 2 ≤ j := by omega
        have hidx2 : (r s : ℤ) * ((j : ℤ) - 2) + (i : ℤ) = ((r s * (j - 2) + i : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj2']; push_cast; ring
        have hlt2 : r s * (j - 2) + i < N + 1 := by
          rw [hEq]
          calc r s * (j - 2) + i < r s * (j - 2) + r s := by omega
            _ = r s * (j - 1) := by rw [← Nat.mul_succ]; congr 1; omega
            _ ≤ r s * N_s s := Nat.mul_le_mul_left _ (by omega)
        rw [hidx2]; exact (hprimal _ (Finset.mem_range.2 hlt2)).1
    have hlast := hYoung_blk (N_s s : ℤ) (Z.2 s) (hmem_range (N_s s) hNs_pos le_rfl)
      (hZY s) (y s ((N_s s : ℤ) - 1)) (hy_dom s ((N_s s : ℤ) - 1) (by omega))
    have hmid_le : ∑ i_s ∈ Finset.Ico 1 (N_s s),
          ⟪∑ i ∈ Finset.range (r s),
              (Xhat ((r s : ℤ) * ((i_s : ℤ) - 1) + (i : ℤ)) -
                X ((r s : ℤ) * ((i_s : ℤ) - 2) + (i : ℤ))),
            (K s).adjoint (y s (i_s : ℤ) - y s ((i_s : ℤ) - 1))⟫_ℝ ≤
        ∑ i_s ∈ Finset.Ico 1 (N_s s),
          ((∑ i ∈ Finset.range (r s),
              (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * ((i_s : ℤ) - 1) + (i : ℤ)))
                (X ((r s : ℤ) * ((i_s : ℤ) - 2) + (i : ℤ)))) +
            (1 / 2 : ℝ) * τ s * (r s : ℝ) *
              bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) := by
      refine Finset.sum_le_sum fun i_s hi_s ↦ ?_
      have hi1 : 1 ≤ i_s := (Finset.mem_Ico.1 hi_s).1
      have hiNs : i_s ≤ N_s s := (Finset.mem_Ico.1 hi_s).2.le
      exact hYoung_blk (i_s : ℤ) (y s (i_s : ℤ)) (hmem_range i_s hi1 hiNs)
        (hy_dom s (i_s : ℤ) (Nat.cast_lt.2 (Finset.mem_Ico.1 hi_s).2))
        (y s ((i_s : ℤ) - 1)) (hy_dom s ((i_s : ℤ) - 1) (by omega))
    simp only [Finset.sum_add_distrib] at hmid_le
    -- Combine j = 1..N_s into k = 0..N
    have hIco_shift : (∑ i_s ∈ Finset.Ico 1 (N_s s),
          ∑ i ∈ Finset.range (r s),
            (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * ((i_s : ℤ) - 1) + (i : ℤ)))
              (X ((r s : ℤ) * ((i_s : ℤ) - 2) + (i : ℤ)))) +
        (∑ i ∈ Finset.range (r s),
          (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * ((N_s s : ℤ) - 1) + (i : ℤ)))
            (X ((r s : ℤ) * ((N_s s : ℤ) - 2) + (i : ℤ)))) =
      ∑ k ∈ Finset.range (N + 1),
        (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ))) := by
      have hterm_eq : ∀ (m : ℕ),
          (∑ i ∈ Finset.range (r s),
            (η * ρ s) *
              bregmanDivergence wX (Xhat ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ)))
                (X ((r s : ℤ) * ((m + 1 : ℕ) : ℤ) - 2 * (r s : ℤ) + (i : ℤ)))) =
          ∑ i ∈ Finset.range (r s),
            (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * (m : ℤ) + (i : ℤ)))
              (X ((r s : ℤ) * (m : ℤ) + (i : ℤ) - (r s : ℤ))) := fun m ↦ by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have a1 : (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ) =
            (r s : ℤ) * (m : ℤ) + (i : ℤ) := by push_cast; ring
        have a2 : (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - 2 * (r s : ℤ) + (i : ℤ) =
            (r s : ℤ) * (m : ℤ) + (i : ℤ) - (r s : ℤ) := by push_cast; ring
        rw [a1, a2]
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNs_pos)
      rw [hEq, hp, sum_range_mul_eq_sum_sum, Finset.sum_range_succ]
      have hIco_range : ∑ i_s ∈ Finset.Ico 1 (p + 1),
            ∑ i ∈ Finset.range (r s),
              (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * ((i_s : ℤ) - 1) + (i : ℤ)))
                (X ((r s : ℤ) * ((i_s : ℤ) - 2) + (i : ℤ))) =
          ∑ m ∈ Finset.range p, ∑ i ∈ Finset.range (r s),
            (η * ρ s) * bregmanDivergence wX (Xhat ((r s : ℤ) * (m : ℤ) + (i : ℤ)))
              (X ((r s : ℤ) * (m : ℤ) + (i : ℤ) - (r s : ℤ))) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hsub : p + 1 - 1 = p := Nat.add_sub_cancel p 1
        rw [hsub]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h1 := hterm_eq m
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
        have b1 : (r s : ℤ) * (((1 + m : ℕ) : ℤ) - 1) + (i : ℤ) =
            (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - (r s : ℤ) + (i : ℤ) := by push_cast; ring
        have b2 : (r s : ℤ) * (((1 + m : ℕ) : ℤ) - 2) + (i : ℤ) =
            (r s : ℤ) * ((m + 1 : ℕ) : ℤ) - 2 * (r s : ℤ) + (i : ℤ) := by push_cast; ring
        rw [b1, b2]
      rw [hIco_range]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have c1 : (r s : ℤ) * (((p + 1 : ℕ) : ℤ) - 1) + (i : ℤ) =
          ((r s * p + i : ℕ) : ℤ) := by push_cast; ring
      have c2 : (r s : ℤ) * (((p + 1 : ℕ) : ℤ) - 2) + (i : ℤ) =
          ((r s * p + i : ℕ) : ℤ) - (r s : ℤ) := by push_cast; ring
      rw [c1, c2]
    have hIco_y_le : ∑ i_s ∈ Finset.Ico 1 (N_s s),
          (1 / 2 : ℝ) * τ s * (r s : ℝ) *
            bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
        ∑ i_s ∈ Finset.range (N_s s),
          τ s * (r s : ℝ) * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) := by
      have hsub : ∑ i_s ∈ Finset.Ico 1 (N_s s),
            (1 / 2 : ℝ) * τ s * (r s : ℝ) *
              bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ∑ i_s ∈ Finset.range (N_s s),
            (1 / 2 : ℝ) * τ s * (r s : ℝ) *
              bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦
          Finset.mem_range.2 (Finset.mem_Ico.1 hx).2) fun i_s hi_s _ ↦ ?_
        have hi_lt : (i_s : ℤ) < (N_s s : ℤ) := Nat.cast_lt.2 (Finset.mem_range.1 hi_s)
        have hτ_nn : 0 ≤ τ s := by
          dsimp only [τ]
          have := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
          have := hρ_pos s
          positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ_nn) (Nat.cast_nonneg _))
          ((hwY s).bregmanDivergence_nonneg (hy_dom s _ hi_lt) (hy_dom s _ (by omega)))
      refine hsub.trans (Finset.sum_le_sum fun i_s hi_s ↦ ?_)
      have hi_lt : (i_s : ℤ) < (N_s s : ℤ) := Nat.cast_lt.2 (Finset.mem_range.1 hi_s)
      have hτ_nn : 0 ≤ τ s := by
        dsimp only [τ]
        have := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
        have := hρ_pos s
        positivity
      have hterm_nn : 0 ≤ τ s * (r s : ℝ) *
          bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) :=
        mul_nonneg (mul_nonneg hτ_nn (Nat.cast_nonneg _))
          ((hwY s).bregmanDivergence_nonneg (hy_dom s _ hi_lt) (hy_dom s _ (by omega)))
      linarith
    have halg : τ s * (r s : ℝ) *
          ((1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) +
            ∑ i_s ∈ Finset.range (N_s s),
              bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) =
        (1 / 2 : ℝ) * τ s * (r s : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) +
          ∑ i_s ∈ Finset.range (N_s s),
            τ s * (r s : ℝ) * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) := by
      rw [mul_add, Finset.mul_sum]; ring
    linarith [hlast, hmid_le, hIco_shift, hIco_y_le, halg]
  -- 4. Assemble ∑_{k=0}^N realDualityGap
  have hgap_sum : ∑ k ∈ Finset.range (N + 1),
        realDualityGap F K Rstar (Xhat (k : ℤ), dualGlobalVec r y k) Z =
      (∑ k ∈ Finset.range (N + 1),
        (⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
          F (Xhat (k : ℤ)) - F Z.1)) +
      ∑ s : S, ((∑ i_s ∈ Finset.range (N_s s),
          ⟪(∑ i ∈ Finset.range (r s), Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
            multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s,
            (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ) +
        ∑ i_s ∈ Finset.range (N_s s),
          (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s),
              Z.2 s - y s (i_s : ℤ)⟫_ℝ +
            (r s : ℝ) * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal))) := by
    have h1 : ∀ k ∈ Finset.range (N + 1),
        realDualityGap F K Rstar (Xhat (k : ℤ), dualGlobalVec r y k) Z =
        (⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ +
          F (Xhat (k : ℤ)) - F Z.1) +
        ∑ s : S, ((⟪K s (Xhat (k : ℤ)), Z.2 s⟫_ℝ -
            ⟪K s Z.1, y s ((k / r s : ℕ) : ℤ)⟫_ℝ) -
          ⟪K s (Xhat (k : ℤ) - Z.1), y s ((k / r s : ℕ) : ℤ)⟫_ℝ +
          ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal)) := by
      intro k _
      have hadj : ⟪(blockDiagOp K).adjoint (dualGlobalVec r y k), Xhat (k : ℤ) - Z.1⟫_ℝ =
          ∑ s : S, ⟪K s (Xhat (k : ℤ) - Z.1), dualGlobalVec r y k s⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, inner_blockDiagOp]
      rw [realDualityGap_def, inner_blockDiagOp, inner_blockDiagOp, hadj]
      simp only [dualGlobalVec_apply, dualBlockGlobalVal_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, map_sub, inner_sub_left]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨hr, -, hEq⟩ := hrNs s
    have hsplit_s : ∑ k ∈ Finset.range (N + 1),
          ((⟪K s (Xhat (k : ℤ)), Z.2 s⟫_ℝ - ⟪K s Z.1, y s ((k / r s : ℕ) : ℤ)⟫_ℝ) -
            ⟪K s (Xhat (k : ℤ) - Z.1), y s ((k / r s : ℕ) : ℤ)⟫_ℝ +
            ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal)) =
        (∑ k ∈ Finset.range (r s * N_s s),
          1 * (⟪K s (Xhat (k : ℤ)), Z.2 s⟫_ℝ - ⟪K s Z.1, y s ((k / r s : ℕ) : ℤ)⟫_ℝ)) -
        (∑ k ∈ Finset.range (r s * N_s s),
          1 * ⟪K s (Xhat (k : ℤ) - Z.1), y s ((k / r s : ℕ) : ℤ)⟫_ℝ) +
        ∑ k ∈ Finset.range (r s * N_s s),
          ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) := by
      rw [← hEq, Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp only [one_mul]
    have hpair := sum_global_dual_pairing (K s) (N_s := N_s s) hr (fun _ ↦ 1) Xhat
      (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s) (y s)
      (Z.1, Z.2 s) (Z.1, Z.2 s)
    dsimp only at hpair
    rw [hsplit_s, hpair]
    simp only [one_smul]
    have hR_block : ∑ k ∈ Finset.range (r s * N_s s),
          ((Rstar s (y s ((k / r s : ℕ) : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) =
        ∑ i_s ∈ Finset.range (N_s s),
          (r s : ℝ) * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal) := by
      rw [sum_range_mul_eq_sum_sum]
      refine Finset.sum_congr rfl fun i_s _ ↦ ?_
      have hconst : ∀ i ∈ Finset.range (r s),
          ((Rstar s (y s (((r s * i_s + i) / r s : ℕ) : ℤ))).toReal -
            (Rstar s (Z.2 s)).toReal) =
          (Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal := fun i hi ↦ by
        have hdiv : (r s * i_s + i) / r s = i_s := by
          rw [Nat.mul_add_div hr, Nat.div_eq_of_lt (Finset.mem_range.1 hi), add_zero]
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hR_block]
    have hcancel : ∀ a k b c : ℝ, a + k + b - k + c = a + b + c := fun _ _ _ _ ↦ by ring
    rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    funext i_s
    ring
  have hS_bound : ∑ s : S, ((∑ i_s ∈ Finset.range (N_s s),
          ⟪(∑ i ∈ Finset.range (r s), Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
            multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s,
            (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ) +
        ∑ i_s ∈ Finset.range (N_s s),
          (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s),
              Z.2 s - y s (i_s : ℤ)⟫_ℝ +
            (r s : ℝ) * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal))) ≤
      (∑ k ∈ Finset.range (N + 1), ∑ s : S,
        (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) +
      ∑ s : S, τ s * (r s : ℝ) *
        ((3 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
          (1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1))) := by
    have hterm_s : ∀ s ∈ (Finset.univ : Finset S),
        (∑ i_s ∈ Finset.range (N_s s),
            ⟪(∑ i ∈ Finset.range (r s), Xhat ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))) -
              multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s,
              (K s).adjoint (Z.2 s - y s (i_s : ℤ))⟫_ℝ) +
          (∑ i_s ∈ Finset.range (N_s s),
            (⟪K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s),
                Z.2 s - y s (i_s : ℤ)⟫_ℝ +
              (r s : ℝ) * ((Rstar s (y s (i_s : ℤ))).toReal - (Rstar s (Z.2 s)).toReal))) ≤
        (∑ k ∈ Finset.range (N + 1),
            (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))) +
          τ s * (r s : ℝ) *
            ((3 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
              (1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1))) := by
      intro s _
      have halg : τ s * (r s : ℝ) *
            ((1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) +
              ∑ i_s ∈ Finset.range (N_s s),
                bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) +
          τ s * (r s : ℝ) *
            (bregmanDivergence (wY s) (Z.2 s) (yInit s) -
              bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)) -
              ∑ i_s ∈ Finset.range (N_s s),
                bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1))) +
          (1 / 2 : ℝ) * τ s * (r s : ℝ) * bregmanDivergence (wY s) (Z.2 s) (yInit s) =
        τ s * (r s : ℝ) *
          ((3 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
            (1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1))) := by ring
      have hτ_nn : 0 ≤ τ s := by
        dsimp only [τ]
        have := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
        have := hρ_pos s
        positivity
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * τ s * (r s : ℝ) *
          bregmanDivergence (wY s) (Z.2 s) (yInit s) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ_nn) (Nat.cast_nonneg _))
          ((hwY s).bregmanDivergence_nonneg (hZY s) (hyInit s))
      linarith [hmix_bound s, hdual_sum s, halg, hnonneg]
    have hsum := Finset.sum_le_sum hterm_s
    have hcomm : ∑ s : S, ∑ k ∈ Finset.range (N + 1),
          (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ))) =
        ∑ k ∈ Finset.range (N + 1), ∑ s : S,
          (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ))) :=
      Finset.sum_comm
    rw [Finset.sum_add_distrib (f := fun s ↦ ∑ k ∈ Finset.range (N + 1),
      (η * ρ s) * bregmanDivergence wX (Xhat (k : ℤ)) (X ((k : ℤ) - (r s : ℤ)))), hcomm] at hsum
    exact hsum
  linarith [hergZ, hgap_sum, hprimal_sum, hS_bound]

/-- **Corollary 3.2 (`\label{cor:main-cs}`, `main_v2.tex` lines 517–541)**: instantiating
`Theorem 3.1` with `T ≥ 1` inner steps of generalized gradient sliding (`Corollary 3.1`) gives
`(N + 1) G(Z^N; Z) ≤ η ((3/2) rBar D(X, xInit) - D(X, X^N)) + η⁻¹ (∑_s (κ̃_s^2 r_s / ρ_s)
(3 D(y_s, yInit_s) - D(y_s, y_s^{N_s - 1})) + 4 M^2 (N + 1) / (T + 3))`. -/
theorem mtpdhg_gradientSliding_bound [FiniteDimensional ℝ E] [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M η : ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit : E} {yInit : ∀ s, Y s} {N T : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {u_gs : ℕ → ℕ → E} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hη : 0 < η) (hρ_pos : ∀ s, 0 < ρ s) (hρ_sum : ∑ s : S, ρ s = 1) (hT : 1 ≤ T)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let τ_s : ℝ := 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)
      let g_s : Y s := -(((r s : ℝ))⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
      y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
        ∀ y_s ∈ erealEffDom (Rstar s),
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
            τ_s * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
            τ_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq 𝒳 wX F' Finset.univ (fun s ↦ η * ρ s)
          ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ)))
    {Z : E × PiLp 2 Y} (hZX : Z.1 ∈ 𝒳) (hZY : ∀ s, Z.2 s ∈ erealEffDom (Rstar s)) :
    let rBar : ℝ := ∑ s : S, (r s : ℝ) * ρ s
    (N + 1 : ℝ) * realDualityGap F K Rstar
        (ergodicOutput N r (fun _ ↦ 1) Xhat y) Z ≤
      η * ((3 / 2 : ℝ) * rBar * bregmanDivergence wX Z.1 xInit -
          bregmanDivergence wX Z.1 (X (N : ℤ))) +
        η⁻¹ * ((∑ s : S, ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
            (3 * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
              bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1)))) +
          4 * M ^ 2 * (N + 1 : ℝ) / ((T : ℝ) + 3)) := by
  intro rBar
  let δ : ℕ → E → ℝ := fun k u ↦
    (2 * η / ((T : ℝ) * ((T : ℝ) + 3))) *
      (bregmanDivergence wX u (X ((k : ℤ) - 1)) - bregmanDivergence wX u (X (k : ℤ))) +
    4 * M ^ 2 / (η * ((T : ℝ) + 3))
  have hx_nat_mem : ∀ k ≤ N, X (k : ℤ) ∈ 𝒳 := by
    intro k hk
    induction k with
    | zero =>
      have hkN : 0 ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.succ_pos N)
      obtain ⟨hxEq, hgs⟩ := hgs_primal 0 hkN
      have hprev : X ((0 : ℤ) - 1) ∈ 𝒳 := by
        rw [(hinitX ((0 : ℤ) - 1) (by omega)).1]; exact hxInit
      exact hxEq ▸ hgs.iter_mem hprev le_rfl
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      have hkN : m + 1 ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
      obtain ⟨hxEq, hgs⟩ := hgs_primal (m + 1) hkN
      have hprev : X (((m + 1 : ℕ) : ℤ) - 1) ∈ 𝒳 := by
        have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        rw [hcast]; exact ih hm_le
      exact hxEq ▸ hgs.iter_mem hprev le_rfl
  have hsum_η : ∑ s : S, η * ρ s = η := by rw [← Finset.mul_sum, hρ_sum, mul_one]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hT3_pos : (0 : ℝ) < (T : ℝ) + 3 := by linarith
  have hseq : IsMultiTimescalePDHGSeq 𝒳 F wX K Rstar wY xInit yInit N r N_s
      (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ s ↦ η * ρ s)
      (fun s _ ↦ 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)) 0 δ X Xhat y := by
    refine ⟨hrNs, hinitX, hinitY, fun s i_s hi_s ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hdual s i_s hi_s
      refine ⟨h1, fun y_s hy_s ↦ ?_⟩
      have h2' := h2 y_s hy_s
      dsimp only at h2' ⊢
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact h2'
    · have hk_le : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      obtain ⟨hxEq, hgs⟩ := hgs_primal k hk
      have hprev : X ((k : ℤ) - 1) ∈ 𝒳 := by
        cases k with
        | zero => rw [(hinitX (((0 : ℕ) : ℤ) - 1) (by omega)).1]; exact hxInit
        | succ m =>
          have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
          rw [hcast]; exact hx_nat_mem m (by omega)
      have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, ((t : ℝ) + 1) :=
        Finset.sum_pos (fun t _ ↦ by positivity) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
      have hxHat_mem : Xhat (k : ℤ) ∈ 𝒳 :=
        hgs.mem_domain hF.convexOn.1 (fun t _ ↦ by positivity) hlam_pos
      have happrox := satisfiesPrimalApproxProp_of_gradientSliding_nonstronglyConvex K
        (dualGlobalVec r y k) (fun s ↦ X ((k : ℤ) - (r s : ℤ))) hF hwX
        (fun s ↦ mul_nonneg hη.le (hρ_pos s).le) (by rw [hsum_η]; exact hη) hprev hT hgs
      dsimp only at happrox
      rw [hsum_η, ← hxEq] at happrox
      exact ⟨hx_nat_mem k hk_le, hxHat_mem, happrox⟩
  have hmain := mtpdhg_dualityGap_bound hpE hpF hF hwX hR_conv hR_bot hwY hxInit hyInit
    hη hρ_pos hρ_sum hseq hZX hZY
  dsimp only at hmain
  have htel_δ : ∑ k ∈ Finset.range (N + 1), δ k Z.1 =
      (2 * η / ((T : ℝ) * ((T : ℝ) + 3))) *
        (bregmanDivergence wX Z.1 xInit - bregmanDivergence wX Z.1 (X (N : ℤ))) +
      4 * M ^ 2 * (N + 1 : ℝ) / (η * ((T : ℝ) + 3)) := by
    simp only [δ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have htel : ∀ M_idx : ℕ, ∑ k ∈ Finset.range (M_idx + 1),
          (bregmanDivergence wX Z.1 (X ((k : ℤ) - 1)) - bregmanDivergence wX Z.1 (X (k : ℤ))) =
        bregmanDivergence wX Z.1 xInit - bregmanDivergence wX Z.1 (X (M_idx : ℤ)) := by
      intro M_idx
      induction M_idx with
      | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
          zero_sub]
        rw [(hinitX (-1) (by omega)).1]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        rw [hcast]; ring
    rw [htel N]; push_cast; ring
  have hrBar_ge_one : 1 ≤ rBar := by
    calc (1 : ℝ) = ∑ s : S, 1 * ρ s := by simp [hρ_sum]
      _ ≤ ∑ s : S, (r s : ℝ) * ρ s := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 (hrNs s).1) (hρ_pos s).le
  have hT_coef : 2 * η / ((T : ℝ) * ((T : ℝ) + 3)) ≤ (1 / 2 : ℝ) * η * rBar := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    have hden : (4 : ℝ) ≤ (T : ℝ) * ((T : ℝ) + 3) := by nlinarith
    have hdiv : 2 * η / ((T : ℝ) * ((T : ℝ) + 3)) ≤ (1 / 2 : ℝ) * η := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_pos hη (show (0 : ℝ) < rBar by linarith)]
  have hdgX_init : 0 ≤ bregmanDivergence wX Z.1 xInit := hwX.bregmanDivergence_nonneg hZX hxInit
  have hdgX_N : 0 ≤ bregmanDivergence wX Z.1 (X (N : ℤ)) :=
    hwX.bregmanDivergence_nonneg hZX (hx_nat_mem N le_rfl)
  have hdual_rewrite : ∑ s : S,
        (2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)) * (r s : ℝ) *
          ((3 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
            (1 / 2 : ℝ) * bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1))) =
      η⁻¹ * ∑ s : S, ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
        (3 * bregmanDivergence (wY s) (Z.2 s) (yInit s) -
          bregmanDivergence (wY s) (Z.2 s) (y s ((N_s s : ℤ) - 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hρne : ρ s ≠ 0 := (hρ_pos s).ne'
    have hηne : η ≠ 0 := hη.ne'
    field_simp
  have hM_rewrite : 4 * M ^ 2 * (N + 1 : ℝ) / (η * ((T : ℝ) + 3)) =
      η⁻¹ * (4 * M ^ 2 * (N + 1 : ℝ) / ((T : ℝ) + 3)) := by
    have hηne : η ≠ 0 := hη.ne'
    field_simp
  rw [htel_δ, hdual_rewrite, hM_rewrite] at hmain
  have h2T_nn : 0 ≤ 2 * η / ((T : ℝ) * ((T : ℝ) + 3)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hT_coef hdgX_init,
    mul_nonneg h2T_nn hdgX_N]

/-- **Corollary 3.3 (`\label{cor:main}`, `\eqref{eq:main3}`, `main_v2.tex` lines 544–573)**:
with `D(Xhat, xInit) ≤ D^X`, `sup_{y_s ∈ dom(R_s^*)} D(y_s, yInit_s) ≤ D_s^y`,
`ρ_s = κ̃_s √(D_s^y) / ∑_{s'} κ̃_{s'} √(D_{s'}^y)`,
`η = (∑_{s'} κ̃_{s'} √(D_{s'}^y)) √(8 / (3 D^X))`,
and `T ≥ ⌊4 M^2 (N + 1) / (rBar (∑_s κ̃_s √(D_s^y))^2)⌋` (`T ≥ 1`),
`sup_{Y' ∈ PiLp 2 Y} G(Z^N; Xhat, Y') ≤ 2 √6 rBar (∑_s κ̃_s √(D_s^y)) √(D^X) / (N + 1)`. -/
theorem mtpdhg_opt_rate_bound [Nonempty S] [FiniteDimensional ℝ E] [∀ s, FiniteDimensional ℝ (Y s)]
    {𝒳 : Set E} {pE : Seminorm ℝ E} {pF : ∀ s, Seminorm ℝ (Y s)}
    {μ M D_X : ℝ} {D_y : S → ℝ} {F wX : E → ℝ} {F' : E → E} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {wY : ∀ s, Y s → ℝ}
    {xInit XhatStar : E} {yInit : ∀ s, Y s} {N T : ℕ} {r N_s : S → ℕ} {ρ : S → ℝ}
    {u_gs : ℕ → ℕ → E} {X Xhat : ℤ → E} {y : ∀ s, ℤ → Y s}
    (hpE : IsDefiniteSeminorm pE) (hpF : ∀ s, IsDefiniteSeminorm (pF s))
    (hF : IsSubgradBregmanBounded 𝒳 pE μ M F F')
    (hwX : IsDistanceGeneratingFun 𝒳 pE 1 wX)
    (hR_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal))
    (hR_bot : ∀ s u, Rstar s u ≠ ⊥)
    (hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s)) (pF s) 1 (wY s))
    (hxInit : xInit ∈ 𝒳) (hyInit : ∀ s, yInit s ∈ erealEffDom (Rstar s))
    (hXhatStar : XhatStar ∈ 𝒳) (hDX_pos : 0 < D_X) (hDX : bregmanDivergence wX XhatStar xInit ≤ D_X)
    (hDy : ∀ s, ∀ y_s ∈ erealEffDom (Rstar s), bregmanDivergence (wY s) y_s (yInit s) ≤ D_y s)
    (hρ_pos : ∀ s, 0 < ρ s)
    (hρ_eq : ∀ s,
      let S_κ := ∑ s' : S, dualAdjointOpNorm pE (pF s') (K s') * Real.sqrt (D_y s')
      ρ s = dualAdjointOpNorm pE (pF s) (K s) * Real.sqrt (D_y s) / S_κ)
    (hT : 1 ≤ T)
    (hT_low :
      let S_κ := ∑ s' : S, dualAdjointOpNorm pE (pF s') (K s') * Real.sqrt (D_y s')
      let rBar := ∑ s' : S, (r s' : ℝ) * ρ s'
      ⌊4 * M ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2)⌋ ≤ (T : ℤ))
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let S_κ := ∑ s' : S, dualAdjointOpNorm pE (pF s') (K s') * Real.sqrt (D_y s')
      let η := S_κ * Real.sqrt (8 / (3 * D_X))
      let τ_s : ℝ := 2 * (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 / (ρ s * η)
      let g_s : Y s := -(((r s : ℝ))⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
      y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
        ∀ y_s ∈ erealEffDom (Rstar s),
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
            τ_s * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
            τ_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      let S_κ := ∑ s' : S, dualAdjointOpNorm pE (pF s') (K s') * Real.sqrt (D_y s')
      let η := S_κ * Real.sqrt (8 / (3 * D_X))
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq 𝒳 wX F' Finset.univ (fun s ↦ η * ρ s)
          ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ))) :
    let S_κ := ∑ s' : S, dualAdjointOpNorm pE (pF s') (K s') * Real.sqrt (D_y s')
    let rBar := ∑ s' : S, (r s' : ℝ) * ρ s'
    (⨆ Y' : PiLp 2 Y,
        erealDualityGap F K Rstar (ergodicOutput N r (fun _ ↦ 1) Xhat y) (XhatStar, Y')) ≤
      (((2 * Real.sqrt 6 * rBar * S_κ * Real.sqrt D_X) / (N + 1 : ℝ) : ℝ) : EReal) := by
  intro S_κ rBar
  have hDy_nn : ∀ s, 0 ≤ D_y s := fun s ↦
    le_trans ((hwY s).bregmanDivergence_nonneg (hyInit s) (hyInit s)) (hDy s (yInit s) (hyInit s))
  have hS_pos : 0 < S_κ := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hρ0 := hρ_pos s₀
    have h0 := hρ_eq s₀
    dsimp only at h0
    rw [h0] at hρ0
    have hnum_nn : 0 ≤ dualAdjointOpNorm pE (pF s₀) (K s₀) * Real.sqrt (D_y s₀) :=
      mul_nonneg (dualAdjointOpNorm_nonneg hpE (hpF s₀) (K s₀)) (Real.sqrt_nonneg _)
    by_contra hle
    push Not at hle
    have hdiv_le : dualAdjointOpNorm pE (pF s₀) (K s₀) * Real.sqrt (D_y s₀) / S_κ ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum_nn hle
    linarith
  have hρ_sum : ∑ s : S, ρ s = 1 := by
    have h1 : ∑ s : S, ρ s =
        (∑ s : S, dualAdjointOpNorm pE (pF s) (K s) * Real.sqrt (D_y s)) / S_κ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ ↦ hρ_eq s
    rw [h1]; exact div_self hS_pos.ne'
  set η : ℝ := S_κ * Real.sqrt (8 / (3 * D_X))
  have hη_pos : 0 < η := mul_pos hS_pos (Real.sqrt_pos.2 (by positivity))
  have hrBar_pos : 0 < rBar :=
    Finset.sum_pos (fun s _ ↦ mul_pos (Nat.cast_pos.2 (hrNs s).1) (hρ_pos s)) Finset.univ_nonempty
  have hsum_κ : ∑ s : S, (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s * D_y s =
      rBar * S_κ ^ 2 := by
    have hterm : ∀ s ∈ (Finset.univ : Finset S),
        (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s * D_y s =
          (r s : ℝ) * ρ s * S_κ ^ 2 := fun s _ ↦ by
      by_cases hDy0 : D_y s = 0
      · have hρs := hρ_eq s
        dsimp only at hρs
        rw [hDy0] at hρs ⊢
        simp [hρs]
      · have hρs : ρ s = dualAdjointOpNorm pE (pF s) (K s) * Real.sqrt (D_y s) / S_κ := hρ_eq s
        have hρne : ρ s ≠ 0 := (hρ_pos s).ne'
        have hSne : S_κ ≠ 0 := hS_pos.ne'
        have hsq : Real.sqrt (D_y s) ^ 2 = D_y s := Real.sq_sqrt (hDy_nn s)
        have hsqrt_ne : Real.sqrt (D_y s) ≠ 0 :=
          (Real.sqrt_pos.2 (lt_of_le_of_ne (hDy_nn s) (Ne.symm hDy0))).ne'
        rw [hρs]; field_simp; rw [hsq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hM_le : 4 * M ^ 2 * (N + 1 : ℝ) / ((T : ℝ) + 3) ≤ rBar * S_κ ^ 2 := by
    have hfl := hT_low
    dsimp only at hfl
    have hlt : 4 * M ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2) < (T : ℝ) + 1 := by
      have h1 : (⌊4 * M ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2)⌋ : ℝ) ≤ (T : ℝ) := Int.cast_le.2 hfl
      linarith [Int.lt_floor_add_one (4 * M ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2))]
    have hT3_pos : (0 : ℝ) < (T : ℝ) + 3 := by positivity
    have hden_pos : 0 < rBar * S_κ ^ 2 := by positivity
    rw [div_le_iff₀ hT3_pos]
    rw [div_lt_iff₀ hden_pos] at hlt
    nlinarith [sq_nonneg M]
  have hy_dom : ∀ s, ∀ i' : ℤ, i' < (N_s s : ℤ) → y s i' ∈ erealEffDom (Rstar s) := by
    intro s i' hi'
    by_cases hneg : i' < 0
    · rw [hinitY s i' hneg]; exact hyInit s
    · lift i' to ℕ using (by omega)
      exact (hdual s i' (Finset.mem_range.2 (Nat.cast_lt.1 hi'))).1
  have hyBar_dom : ∀ k ≤ N, ∀ s, dualGlobalVec r y k s ∈ erealEffDom (Rstar s) := by
    intro k hk s
    obtain ⟨hr, -, hEq⟩ := hrNs s
    have hdiv_lt : k / r s < N_s s :=
      (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
    exact hy_dom s ((k / r s : ℕ) : ℤ) (Nat.cast_lt.2 hdiv_lt)
  have herg := mul_realDualityGap_ergodic_le_sum hF.convexOn K
    (fun s ↦ convex_epigraph_of_convexOn_toReal (hR_conv s) (hR_bot s))
    hR_bot (θ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, mul_one]; positivity)
    (fun k hk ↦ by
      have hkN := Finset.mem_range.2 (Nat.lt_succ_iff.2 hk)
      obtain ⟨-, hgs⟩ := hgs_primal k hkN
      have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, ((t : ℝ) + 1) :=
        Finset.sum_pos (fun t _ ↦ by positivity) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
      exact hgs.mem_domain hF.convexOn.1 (fun t _ ↦ by positivity) hlam_pos)
    hyBar_dom
  have hyErg_dom : ∀ s, (ergodicOutput N r (fun _ ↦ 1) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
    intro s
    simpa only [ergodicOutput_def, one_smul] using herg.2.1 s
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  refine iSup_le fun Y' ↦ ?_
  have hmul_gap : ((N + 1 : ℝ) : EReal) *
      erealDualityGap F K Rstar (ergodicOutput N r (fun _ ↦ 1) Xhat y) (XhatStar, Y') ≤
      ((2 * Real.sqrt 6 * rBar * S_κ * Real.sqrt D_X : ℝ) : EReal) := by
    refine mul_erealDualityGap_le_coe_of_mem_effDom hN1_pos hyErg_dom hR_bot fun hY'_dom ↦ ?_
    have hcs := mtpdhg_gradientSliding_bound hpE hpF hF hwX hR_conv hR_bot hwY hxInit hyInit
      hη_pos hρ_pos hρ_sum hT hrNs hinitX hinitY hdual hgs_primal hXhatStar hY'_dom
    dsimp only at hcs
    have hdgX_N : 0 ≤ bregmanDivergence wX XhatStar (X (N : ℤ)) :=
      hwX.bregmanDivergence_nonneg hXhatStar (by
        have h_all : ∀ m ≤ N, X (m : ℤ) ∈ 𝒳 := by
          intro m hm
          induction m with
          | zero =>
            obtain ⟨hx0, hgs0⟩ := hgs_primal 0 (Finset.mem_range.2 (Nat.succ_pos N))
            exact hx0 ▸ hgs0.iter_mem
              (by rw [(hinitX (((0 : ℕ) : ℤ) - 1) (by omega)).1]; exact hxInit) le_rfl
          | succ p ih =>
            obtain ⟨hxp, hgsp⟩ := hgs_primal (p + 1)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
            have hcast : ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) := by push_cast; ring
            exact hxp ▸ hgsp.iter_mem (by rw [hcast]; exact ih (Nat.le_of_succ_le hm)) le_rfl
        exact h_all N le_rfl)
    have hdual_sum_le : ∑ s : S,
          ((dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s) *
            (3 * bregmanDivergence (wY s) (Y' s) (yInit s) -
              bregmanDivergence (wY s) (Y' s) (y s ((N_s s : ℤ) - 1))) ≤
        3 * (rBar * S_κ ^ 2) := by
      rw [← hsum_κ, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hcoef_nn : 0 ≤ (dualAdjointOpNorm pE (pF s) (K s)) ^ 2 * (r s : ℝ) / ρ s := by
        have := dualAdjointOpNorm_nonneg hpE (hpF s) (K s)
        have := (hρ_pos s).le
        positivity
      have hdgY_N : 0 ≤ bregmanDivergence (wY s) (Y' s) (y s ((N_s s : ℤ) - 1)) :=
        (hwY s).bregmanDivergence_nonneg (hY'_dom s) (hy_dom s _ (by omega))
      have hdy_s := hDy s (Y' s) (hY'_dom s)
      nlinarith
    have hη_alg : η * ((3 / 2 : ℝ) * rBar * D_X) + η⁻¹ * (4 * (rBar * S_κ ^ 2)) =
        2 * Real.sqrt 6 * rBar * S_κ * Real.sqrt D_X := by
      have hη_ne : η ≠ 0 := hη_pos.ne'
      have hDX_ne : D_X ≠ 0 := hDX_pos.ne'
      have hSne : S_κ ≠ 0 := hS_pos.ne'
      have hsq_83 : Real.sqrt (8 / (3 * D_X)) ^ 2 = 8 / (3 * D_X) :=
        Real.sq_sqrt (by positivity)
      have hsq_DX : Real.sqrt D_X ^ 2 = D_X := Real.sq_sqrt hDX_pos.le
      have hsq_6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hpos1 : 0 ≤ η * ((3 / 2 : ℝ) * rBar * D_X) + η⁻¹ * (4 * (rBar * S_κ ^ 2)) := by
        positivity
      have hpos2 : 0 ≤ 2 * Real.sqrt 6 * rBar * S_κ * Real.sqrt D_X := by positivity
      have hsq_eq : (η * ((3 / 2 : ℝ) * rBar * D_X) + η⁻¹ * (4 * (rBar * S_κ ^ 2))) ^ 2 =
          (2 * Real.sqrt 6 * rBar * S_κ * Real.sqrt D_X) ^ 2 := by
        dsimp only [η]
        have hne_sqrt : Real.sqrt (8 / (3 * D_X)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        calc (S_κ * Real.sqrt (8 / (3 * D_X)) * ((3 / 2 : ℝ) * rBar * D_X) +
                (S_κ * Real.sqrt (8 / (3 * D_X)))⁻¹ * (4 * (rBar * S_κ ^ 2))) ^ 2 =
              (9 / 4 : ℝ) * rBar ^ 2 * D_X ^ 2 * S_κ ^ 2 * Real.sqrt (8 / (3 * D_X)) ^ 2 +
                12 * rBar ^ 2 * D_X * S_κ ^ 2 +
                16 * rBar ^ 2 * S_κ ^ 4 / (S_κ ^ 2 * Real.sqrt (8 / (3 * D_X)) ^ 2) := by
              field_simp; ring
          _ = (9 / 4 : ℝ) * rBar ^ 2 * D_X ^ 2 * S_κ ^ 2 * (8 / (3 * D_X)) +
                12 * rBar ^ 2 * D_X * S_κ ^ 2 +
                16 * rBar ^ 2 * S_κ ^ 4 / (S_κ ^ 2 * (8 / (3 * D_X))) := by rw [hsq_83]
          _ = 24 * rBar ^ 2 * S_κ ^ 2 * D_X := by field_simp; ring
          _ = 4 * Real.sqrt 6 ^ 2 * rBar ^ 2 * S_κ ^ 2 * Real.sqrt D_X ^ 2 := by
              rw [hsq_6, hsq_DX]; ring
          _ = (2 * Real.sqrt 6 * rBar * S_κ * Real.sqrt D_X) ^ 2 := by ring
      nlinarith
    have hη_nn : 0 ≤ η := hη_pos.le
    have hηinv_nn : 0 ≤ η⁻¹ := inv_nonneg.2 hη_nn
    nlinarith [mul_nonneg hη_nn hdgX_N,
      mul_le_mul_of_nonneg_left (show (3 / 2 : ℝ) * rBar * bregmanDivergence wX XhatStar xInit ≤
        (3 / 2 : ℝ) * rBar * D_X by nlinarith) hη_nn,
      mul_le_mul_of_nonneg_left hdual_sum_le hηinv_nn,
      mul_le_mul_of_nonneg_left hM_le hηinv_nn]
  have hinv_pos : (0 : ℝ) < (N + 1 : ℝ)⁻¹ := inv_pos.2 hN1_pos
  have hmul2 := mul_le_mul_of_nonneg_left hmul_gap
    (EReal.coe_nonneg.2 hinv_pos.le)
  have hcancel : (((N + 1 : ℝ)⁻¹ : ℝ) : EReal) * (((N + 1 : ℝ) : EReal) *
      erealDualityGap F K Rstar (ergodicOutput N r (fun _ ↦ 1) Xhat y) (XhatStar, Y')) =
      erealDualityGap F K Rstar (ergodicOutput N r (fun _ ↦ 1) Xhat y) (XhatStar, Y') := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hN1_pos.ne', EReal.coe_one, one_mul]
  rw [hcancel, ← EReal.coe_mul, inv_mul_eq_div] at hmul2
  exact hmul2

end GeneralConvexConvergence

end Papers.arxiv_2506_15387
