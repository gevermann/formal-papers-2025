module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19378.SetzerSplitting

import Papers.arxiv_2507_19378.AdmmConvergence

/-!
# `PIDSPLIT+`, `PnPSplit+` Algorithms, and Proximal Convergence

This module formalizes Algorithms 3–4, proximal `PnPSplit+` convergence,
and the firm nonexpansiveness lemmas for the three splitting blocks from Section 3 of Alessandro
Benfenati, *Plug and Play Splitting Techniques for Poisson
Image Restoration* (`arXiv:2507.19378v2`):

- **Algorithms 3 & 4 (`IsPidSplitPlusTraj`, `IsPnpSplitPlusTraj`)**: separable $w$-updates via
  `proxKLVec`, proximal regularization, and
  `projNonneg`, denoiser replacement $D$, and equivalence with three-block ADMM
  (`isPidSplitPlusTraj_iff_isAdmmTraj`).
- **Proximal `PnPSplit+` convergence (`pnpSplitPlus_converges`,
  lines 362–400)** and firm nonexpansiveness of the `deblurStepX`, `proxKLVec`, and `projNonneg`
  block updates (`deblurStepX_firmlyNonexpansive_image`, `proxKLVec_firmlyNonexpansive`,
  `projNonneg_firmlyNonexpansive`).

## Main declarations

- `IsPidSplitPlusTraj`, `IsPnpSplitPlusTraj`,
  `isPnpSplitPlusTraj_iff_isPidSplitPlusTraj_of_prox`, `isPidSplitPlusTraj_iff_isAdmmTraj`.
- `pnpSplitPlus_converges`, `deblurStepX_firmlyNonexpansive_image`,
  `proxKLVec_firmlyNonexpansive`, `projNonneg_firmlyNonexpansive`.

## Source correspondence

- `\label{al:pidsplit+}` (`PoissPnP.tex`, lines 297–314): `IsPidSplitPlusTraj`,
  `isPidSplitPlusTraj_iff_isAdmmTraj`.
- `\label{al:pnpsplit+}` (`PoissPnP.tex`, lines 318–335): `IsPnpSplitPlusTraj`,
  `isPnpSplitPlusTraj_iff_isPidSplitPlusTraj_of_prox`.
- `\label{prp:convpnp}` (`PoissPnP.tex`, lines 362–400): `pnpSplitPlus_converges`.
-/

public section

open Filter Set Real Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2507_19378

private lemma euclideanSpace_norm_sq_sub_eq {k : ℕ} (a b : EuclideanSpace ℝ (Fin k)) :
    ‖a - b‖ ^ 2 = ∑ i : Fin k, (a.ofLp i - b.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma id_add_zero_sub_norm_sq {k : ℕ} (y v : EuclideanSpace ℝ (Fin k)) :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) v + 0 - y‖ ^ 2 =
      ∑ i : Fin k, (y.ofLp i - v.ofLp i) ^ 2 := by
  rw [ContinuousLinearMap.id_apply, add_zero, norm_sub_rev, euclideanSpace_norm_sq_sub_eq]

private lemma convex_epigraph_zero_ereal (n : ℕ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (0 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    EReal.coe_nonneg] at hp hq ⊢
  positivity

private lemma tendsto_splitBlocks_of_tendsto_prox {m n : ℕ}
    {w : ℕ → SplitBlockSpace m n} {wHat : SplitBlockSpace m n}
    (hw : Tendsto w atTop (𝓝 wHat)) :
    Tendsto (fun k ↦ splitBlock1 (w k)) atTop (𝓝 (splitBlock1 wHat)) ∧
    Tendsto (fun k ↦ splitBlock2 (w k)) atTop (𝓝 (splitBlock2 wHat)) ∧
    Tendsto (fun k ↦ splitBlock3 (w k)) atTop (𝓝 (splitBlock3 wHat)) :=
  ⟨((WithLp.continuous_fst 2 _ _).tendsto wHat).comp hw,
   (((WithLp.continuous_fst 2 _ _).comp (WithLp.continuous_snd 2 _ _)).tendsto wHat).comp hw,
   (((WithLp.continuous_snd 2 _ _).comp (WithLp.continuous_snd 2 _ _)).tendsto wHat).comp hw⟩

/-! ### Algorithms 3 & 4: `PIDSPLIT+` and `PnPSplit+` -/

section PnpSplitPlusAlgorithms

/-- Trajectory predicate for **Algorithm 3 (`PIDSPLIT+`, lines 297–314)**
with exact `w₁ - lam₁ - b` shift in the `x`-update and separable `(w₁, w₂, w₃)` updates via
`proxKLVec`, `VariationalAnalysis.proximalOp`, and `projNonneg`. -/
@[expose] def IsPidSplitPlusTraj {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin m → ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n))
    (lam₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ,
    x (k + 1) = deblurStepX H b (w₁ k) (lam₁ k) (w₂ k) (w₃ k) (lam₂ k) (lam₃ k) ∧
    w₁ (k + 1) = WithLp.toLp 2
      (proxKLVec γ g (Matrix.toEuclideanLin H (x (k + 1)) + b + lam₁ k).ofLp) ∧
    w₂ (k + 1) = VariationalAnalysis.proximalOp
      (fun z ↦ (β : EReal) * R z) (Real.toNNReal γ) (x (k + 1) + lam₂ k) ∧
    w₃ (k + 1) = WithLp.toLp 2 (projNonneg (x (k + 1) + lam₃ k).ofLp) ∧
    lam₁ (k + 1) = lam₁ k + Matrix.toEuclideanLin H (x (k + 1)) - w₁ (k + 1) + b ∧
    lam₂ (k + 1) = lam₂ k + x (k + 1) - w₂ (k + 1) ∧
    lam₃ (k + 1) = lam₃ k + x (k + 1) - w₃ (k + 1)

/-- Trajectory predicate for **Algorithm 4 (`PnPSplit+`, lines 318–335)**,
replacing the `w₂` proximal update by a Gaussian denoiser `D`. -/
@[expose] def IsPnpSplitPlusTraj {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin m → ℝ) (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n))
    (lam₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ,
    x (k + 1) = deblurStepX H b (w₁ k) (lam₁ k) (w₂ k) (w₃ k) (lam₂ k) (lam₃ k) ∧
    w₁ (k + 1) = WithLp.toLp 2
      (proxKLVec γ g (Matrix.toEuclideanLin H (x (k + 1)) + b + lam₁ k).ofLp) ∧
    w₂ (k + 1) = D (x (k + 1) + lam₂ k) ∧
    w₃ (k + 1) = WithLp.toLp 2 (projNonneg (x (k + 1) + lam₃ k).ofLp) ∧
    lam₁ (k + 1) = lam₁ k + Matrix.toEuclideanLin H (x (k + 1)) - w₁ (k + 1) + b ∧
    lam₂ (k + 1) = lam₂ k + x (k + 1) - w₂ (k + 1) ∧
    lam₃ (k + 1) = lam₃ k + x (k + 1) - w₃ (k + 1)

/-- Exact equivalence between Algorithm 4 (`IsPnpSplitPlusTraj`) and Algorithm 3
(`IsPidSplitPlusTraj`) whenever `D = VariationalAnalysis.proximalOp (fun z ↦ (β : EReal) * R z)
(Real.toNNReal γ)`. -/
theorem isPnpSplitPlusTraj_iff_isPidSplitPlusTraj_of_prox {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n))
    (lam₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsPnpSplitPlusTraj H g b γ
        (VariationalAnalysis.proximalOp (fun z ↦ (β : EReal) * R z) (Real.toNNReal γ))
        x w₁ w₂ w₃ lam₁ lam₂ lam₃ ↔
      IsPidSplitPlusTraj H g b β R γ x w₁ w₂ w₃ lam₁ lam₂ lam₃ :=
  Iff.rfl

private lemma splitPhi_wStep_iff {m n : ℕ}
    {P1 : EuclideanSpace ℝ (Fin m) → EReal}
    {P2 P3 : EuclideanSpace ℝ (Fin n) → EReal}
    {lhs : SplitBlockSpace m n → EReal}
    (hterm : ∀ z : SplitBlockSpace m n,
      lhs z = P1 (splitBlock1 z) + P2 (splitBlock2 z) + P3 (splitBlock3 z))
    {w₁ : EuclideanSpace ℝ (Fin m)} {w₂ w₃ : EuclideanSpace ℝ (Fin n)}
    {w₁Opt : EuclideanSpace ℝ (Fin m)} {w₂Opt w₃Opt : EuclideanSpace ℝ (Fin n)}
    (h1_bot : ∀ z₁, P1 z₁ ≠ ⊥) (h2_bot : ∀ z₂, P2 z₂ ≠ ⊥) (h3_bot : ∀ z₃, P3 z₃ ≠ ⊥)
    (hOpt1 : P1 w₁Opt ≠ ⊤) (hOpt2 : P2 w₂Opt ≠ ⊤) (hOpt3 : P3 w₃Opt ≠ ⊤) :
    ((∀ z₁, P1 w₁ ≤ P1 z₁) ∧ (∀ z₂, P2 w₂ ≤ P2 z₂) ∧ (∀ z₃, P3 w₃ ≤ P3 z₃)) ↔
      ∀ z : SplitBlockSpace m n, lhs (mkSplitBlock w₁ w₂ w₃) ≤ lhs z := by
  have hcancel_r : ∀ {a b c : EReal}, c ≠ ⊥ → c ≠ ⊤ → a + c ≤ b + c → a ≤ b := by
    intro a b c hc_bot hc_top h
    rw [← EReal.coe_toReal hc_top hc_bot] at h
    have hadd := add_le_add h (le_refl ((-c.toReal : ℝ) : EReal))
    have hcan : ∀ z : EReal, z + (c.toReal : EReal) + ((-c.toReal : ℝ) : EReal) = z := fun z ↦ by
      induction z using EReal.rec with
      | bot | top => simp
      | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    rwa [hcan, hcan] at hadd
  have hterm_mk : ∀ a₁ a₂ a₃, lhs (mkSplitBlock a₁ a₂ a₃) = P1 a₁ + P2 a₂ + P3 a₃ :=
    fun a₁ a₂ a₃ ↦ by
    rw [hterm]; simp only [splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock,
      splitBlock3_mkSplitBlock]
  refine ⟨fun ⟨h1, h2, h3⟩ z ↦ ?_, fun hall ↦ ?_⟩
  · rw [hterm_mk, hterm z]; exact add_le_add (add_le_add (h1 _) (h2 _)) (h3 _)
  · have hlt : P1 w₁ + P2 w₂ + P3 w₃ < ⊤ := by
      have h0 := hall (mkSplitBlock w₁Opt w₂Opt w₃Opt); rw [hterm_mk, hterm_mk] at h0
      exact lt_of_le_of_lt h0 (lt_top_iff_ne_top.mpr
        (EReal.add_ne_top (EReal.add_ne_top hOpt1 hOpt2) hOpt3))
    have h1_top : P1 w₁ ≠ ⊤ := fun ht ↦ absurd (by
      rwa [ht, EReal.top_add_of_ne_bot (h2_bot _), EReal.top_add_of_ne_bot (h3_bot _)] at hlt)
      (lt_irrefl _)
    have h2_top : P2 w₂ ≠ ⊤ := fun ht ↦ absurd (by
      rwa [ht, EReal.add_top_of_ne_bot (h1_bot _), EReal.top_add_of_ne_bot (h3_bot _)] at hlt)
      (lt_irrefl _)
    have h3_top : P3 w₃ ≠ ⊤ := fun ht ↦ absurd (by
      rwa [ht, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨h1_bot _, h2_bot _⟩)] at hlt)
      (lt_irrefl _)
    refine ⟨fun z₁ ↦ ?_, fun z₂ ↦ ?_, fun z₃ ↦ ?_⟩
    · have h := hall (mkSplitBlock z₁ w₂ w₃); rw [hterm_mk, hterm_mk] at h
      exact hcancel_r (h2_bot _) h2_top (hcancel_r (h3_bot _) h3_top h)
    · have h := hall (mkSplitBlock w₁ z₂ w₃); rw [hterm_mk, hterm_mk] at h
      have h' := hcancel_r (h3_bot _) h3_top h
      rw [add_comm] at h'; nth_rw 2 [add_comm] at h'
      exact hcancel_r (h1_bot _) h1_top h'
    · have h := hall (mkSplitBlock w₁ w₂ z₃); rw [hterm_mk, hterm_mk] at h
      have h' := h
      rw [add_comm (P1 w₁ + P2 w₂) (P3 w₃), add_comm (P1 w₁ + P2 w₂) (P3 z₃)] at h'
      exact hcancel_r (EReal.add_ne_bot_iff.mpr ⟨h1_bot _, h2_bot _⟩)
        (EReal.add_ne_top h1_top h2_top) h'

/-- Equivalence between `PIDSPLIT+` (`IsPidSplitPlusTraj`) and three-block ADMM (`IsAdmmTraj`)
for `0 ≤ g`, `0 < γ`, and proper, convex-epigraph, lower semicontinuous `z ↦ (β : EReal) * R z`. -/
theorem isPidSplitPlusTraj_iff_isAdmmTraj {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * R z))
    (hR_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      (β : EReal) * R q.1 ≤ (q.2 : EReal)})
    (hR_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * R z))
    {γ : ℝ} (hγ : 0 < γ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (w₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n))
    (lam₁ : ℕ → EuclideanSpace ℝ (Fin m))
    (lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsPidSplitPlusTraj H g b β R γ x w₁ w₂ w₃ lam₁ lam₂ lam₃ ↔
      IsAdmmTraj (fun _ ↦ (0 : EReal)) 1 (splitPhi g β R)
        (splitOp H) (splitShift b) γ x
        (fun k ↦ mkSplitBlock (w₁ k) (w₂ k) (w₃ k))
        (fun k ↦ mkSplitBlock (lam₁ k) (lam₂ k) (lam₃ k)) := by
  refine forall_congr' fun k ↦ ?_
  let P1 (z₁ : EuclideanSpace ℝ (Fin m)) : EReal :=
    klPoissonEReal g z₁.ofLp +
      (((1 / (2 * γ)) * ‖Matrix.toEuclideanLin H (x (k + 1)) - z₁ + lam₁ k + b‖ ^ 2 : ℝ) : EReal)
  let P2 (z₂ : EuclideanSpace ℝ (Fin n)) : EReal :=
    (β : EReal) * R z₂ + (((1 / (2 * γ)) * ‖x (k + 1) - z₂ + lam₂ k‖ ^ 2 : ℝ) : EReal)
  let P3 (z₃ : EuclideanSpace ℝ (Fin n)) : EReal :=
    VariationalAnalysis.charIndicator (nonnegOrthant n) z₃.ofLp +
      (((1 / (2 * γ)) * ‖x (k + 1) - z₃ + lam₃ k‖ ^ 2 : ℝ) : EReal)
  have hx_iff :
      x (k + 1) = deblurStepX H b (w₁ k) (lam₁ k) (w₂ k) (w₃ k) (lam₂ k) (lam₃ k) ↔
        ∀ u : EuclideanSpace ℝ (Fin n),
          (0 : EReal) + (((1 / (2 * γ)) *
              ‖splitOp H (x (k + 1)) - mkSplitBlock (w₁ k) (w₂ k) (w₃ k) +
                mkSplitBlock (lam₁ k) (lam₂ k) (lam₃ k) + splitShift b‖ ^ 2 : ℝ) : EReal) ≤
            (0 : EReal) + (((1 / (2 * γ)) *
              ‖splitOp H u - mkSplitBlock (w₁ k) (w₂ k) (w₃ k) +
                mkSplitBlock (lam₁ k) (lam₂ k) (lam₃ k) + splitShift b‖ ^ 2 : ℝ) : EReal) := by
    rw [← isMin_xSubproblem_iff_eq_deblurStepX H b (w₁ k) (lam₁ k) (w₂ k) (w₃ k)
      (lam₂ k) (lam₃ k) hγ (x (k + 1))]
    exact forall_congr' fun u ↦ by simp only [zero_add, EReal.coe_le_coe_iff]
  have hw₁_iff :
      w₁ (k + 1) = WithLp.toLp 2
        (proxKLVec γ g (Matrix.toEuclideanLin H (x (k + 1)) + b + lam₁ k).ofLp) ↔
        ∀ z₁, P1 (w₁ (k + 1)) ≤ P1 z₁ := by
    have h_eq : ∀ z₁ : EuclideanSpace ℝ (Fin m),
        ‖Matrix.toEuclideanLin H (x (k + 1)) - z₁ + lam₁ k + b‖ ^ 2 =
          ∑ i, ((Matrix.toEuclideanLin H (x (k + 1)) + b + lam₁ k).ofLp i - z₁.ofLp i) ^ 2 :=
      fun z₁ ↦ by
        rw [show Matrix.toEuclideanLin H (x (k + 1)) - z₁ + lam₁ k + b =
          (Matrix.toEuclideanLin H (x (k + 1)) + b + lam₁ k) - z₁ by abel,
          euclideanSpace_norm_sq_sub_eq]
    dsimp only [P1]; simp only [h_eq]
    exact ⟨fun hw₁ z₁ ↦ (isMin_proxKLVec_iff hγ hg _ _).mpr
        (by rw [hw₁, WithLp.ofLp_toLp]) z₁.ofLp,
      fun hmin ↦ WithLp.ofLp_injective _ ((isMin_proxKLVec_iff hγ hg _ _).mp fun y ↦
        by simpa only [WithLp.ofLp_toLp] using hmin (WithLp.toLp 2 y))⟩
  have hw₂_iff :
      w₂ (k + 1) = VariationalAnalysis.proximalOp
        (fun z ↦ (β : EReal) * R z) (Real.toNNReal γ) (x (k + 1) + lam₂ k) ↔
        ∀ z₂, P2 (w₂ (k + 1)) ≤ P2 z₂ := by
    dsimp only [P2]
    simp only [show ∀ z₂ : EuclideanSpace ℝ (Fin n),
      ‖x (k + 1) - z₂ + lam₂ k‖ ^ 2 = ‖(x (k + 1) + lam₂ k) - z₂‖ ^ 2 by
      intro z₂; congr 1; abel_nf]
    exact (isAdmmWStep_iff_eq_proximalOp hR_prop hR_conv hR_lsc hγ
      (x (k + 1) + lam₂ k) (w₂ (k + 1))).symm
  have hw₃_iff :
      w₃ (k + 1) = WithLp.toLp 2 (projNonneg (x (k + 1) + lam₃ k).ofLp) ↔
        ∀ z₃, P3 (w₃ (k + 1)) ≤ P3 z₃ := by
    have h_eq : ∀ z₃ : EuclideanSpace ℝ (Fin n),
        ‖x (k + 1) - z₃ + lam₃ k‖ ^ 2 =
          ∑ i, ((x (k + 1) + lam₃ k).ofLp i - z₃.ofLp i) ^ 2 := fun z₃ ↦ by
      rw [show x (k + 1) - z₃ + lam₃ k = (x (k + 1) + lam₃ k) - z₃ by abel,
        euclideanSpace_norm_sq_sub_eq]
    dsimp only [P3]; simp only [h_eq]
    exact ⟨fun hw₃ z₃ ↦ (isMin_projNonneg_iff hγ _ _).mpr
        (by rw [hw₃, WithLp.ofLp_toLp]) z₃.ofLp,
      fun hmin ↦ WithLp.ofLp_injective _ ((isMin_projNonneg_iff hγ _ _).mp fun y ↦
        by simpa only [WithLp.ofLp_toLp] using hmin (WithLp.toLp 2 y))⟩
  have hlam_iff :
      (lam₁ (k + 1) = lam₁ k + Matrix.toEuclideanLin H (x (k + 1)) - w₁ (k + 1) + b ∧
       lam₂ (k + 1) = lam₂ k + x (k + 1) - w₂ (k + 1) ∧
       lam₃ (k + 1) = lam₃ k + x (k + 1) - w₃ (k + 1)) ↔
      mkSplitBlock (lam₁ (k + 1)) (lam₂ (k + 1)) (lam₃ (k + 1)) =
        mkSplitBlock (lam₁ k) (lam₂ k) (lam₃ k) + splitOp H (x (k + 1)) -
          mkSplitBlock (w₁ (k + 1)) (w₂ (k + 1)) (w₃ (k + 1)) + splitShift b := by
    rw [splitOp_apply, splitShift_def, mkSplitBlock_add, mkSplitBlock_sub, mkSplitBlock_add]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3, add_zero, add_zero],
      fun h ↦ ⟨congrArg splitBlock1 h, by simpa using congrArg splitBlock2 h,
        by simpa using congrArg splitBlock3 h⟩⟩
  have hterm : ∀ z : SplitBlockSpace m n,
      (1 : EReal) * splitPhi g β R z +
        (((1 / (2 * γ)) *
          ‖splitOp H (x (k + 1)) - z +
            mkSplitBlock (lam₁ k) (lam₂ k) (lam₃ k) + splitShift b‖ ^ 2 : ℝ) : EReal) =
      P1 (splitBlock1 z) + P2 (splitBlock2 z) + P3 (splitBlock3 z) := by
    intro z; dsimp only [P1, P2, P3]
    rw [one_mul, splitPhi_def, ← mkSplitBlock_eta z, splitOp_apply, splitShift_def,
      mkSplitBlock_sub, mkSplitBlock_add, mkSplitBlock_add, norm_sq_mkSplitBlock]
    simp only [splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock, splitBlock3_mkSplitBlock,
      add_zero]
    rw [mul_add, mul_add, EReal.coe_add, EReal.coe_add]; abel
  set w₁Opt := WithLp.toLp 2
    (proxKLVec γ g (Matrix.toEuclideanLin H (x (k + 1)) + b + lam₁ k).ofLp)
  set w₂Opt := VariationalAnalysis.proximalOp
    (fun z ↦ (β : EReal) * R z) (Real.toNNReal γ) (x (k + 1) + lam₂ k)
  set w₃Opt := WithLp.toLp 2 (projNonneg (x (k + 1) + lam₃ k).ofLp)
  have hOpt1 : P1 w₁Opt ≠ ⊤ := by
    dsimp only [P1]; refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
    rw [klPoissonEReal_def]
    have hsum_top : ∀ s : Finset (Fin m),
        (∑ i ∈ s, klScalarEReal (g i) (w₁Opt.ofLp i)) ≠ ⊤ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine EReal.add_ne_top ?_ ih
          dsimp only [w₁Opt]; rw [WithLp.ofLp_toLp, proxKLVec_apply]
          rcases eq_or_lt_of_le (hg a) with hga0 | hga_pos
          · rw [← hga0, klScalarEReal_zero_of_nonneg (proxKLScalar_nonneg hγ.le le_rfl _)]
            exact EReal.coe_ne_top _
          · rw [klScalarEReal_of_pos (proxKLScalar_pos hγ hga_pos _)]; exact EReal.coe_ne_top _
    exact hsum_top Finset.univ
  have hOpt2 : P2 w₂Opt ≠ ⊤ := by
    dsimp only [P2]; refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
    obtain ⟨z₀, hz₀⟩ := hR_prop.2
    have hm := (isAdmmWStep_iff_eq_proximalOp hR_prop hR_conv hR_lsc hγ
      (x (k + 1) + lam₂ k) w₂Opt).mpr rfl z₀
    intro htop; rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hm
    exact absurd hm (not_le_of_gt (lt_top_iff_ne_top.mpr
      (EReal.add_ne_top hz₀ (EReal.coe_ne_top _))))
  have hOpt3 : P3 w₃Opt ≠ ⊤ := by
    dsimp only [P3]; refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
    rw [VariationalAnalysis.charIndicator_of_mem (projNonneg_mem _)]; exact EReal.coe_ne_top _
  have hw_comb_iff := splitPhi_wStep_iff hterm
    (w₁ := w₁ (k + 1)) (w₂ := w₂ (k + 1)) (w₃ := w₃ (k + 1))
    (fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨klPoissonEReal_ne_bot g _, EReal.coe_ne_bot _⟩)
    (fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨hR_prop.1 _, EReal.coe_ne_bot _⟩)
    (fun _ ↦ EReal.add_ne_bot_iff.mpr
      ⟨VariationalAnalysis.charIndicator_ne_bot _ _, EReal.coe_ne_bot _⟩)
    hOpt1 hOpt2 hOpt3
  exact ⟨fun ⟨hx, hw1, hw2, hw3, hlam1, hlam2, hlam3⟩ ↦
      ⟨hx_iff.mp hx, hw_comb_iff.mp ⟨hw₁_iff.mp hw1, hw₂_iff.mp hw2, hw₃_iff.mp hw3⟩,
       hlam_iff.mp ⟨hlam1, hlam2, hlam3⟩⟩,
    fun ⟨hx, hw, hlam⟩ ↦ by
      obtain ⟨hw1, hw2, hw3⟩ := hw_comb_iff.mpr hw
      obtain ⟨hlam1, hlam2, hlam3⟩ := hlam_iff.mpr hlam
      exact ⟨hx_iff.mpr hx, hw₁_iff.mpr hw1, hw₂_iff.mpr hw2, hw₃_iff.mpr hw3,
        hlam1, hlam2, hlam3⟩⟩

/-! ### Proximal Convergence -/

/-- **Convergence of `PnPSplit+` (`\label{prp:convpnp}`, `PoissPnP.tex`, lines 362–400)**:
for `0 < γ`, `0 ≤ g`, shift `b`, blur `H`, and denoiser `D` realized as the proximal operator of a
proper lower semicontinuous convex-epigraph regularizer `z ↦ (β : EReal) * R z` admitting a
splitting saddle point `(xStar, wStar, muStar)`: the iterates of `IsPnpSplitPlusTraj` converge to
`(xHat, (w₁Hat, w₂Hat, w₃Hat), (lam₁Hat, lam₂Hat, lam₃Hat))` minimizing `\label{eq:VarProbSetzer}`.
-/
theorem pnpSplitPlus_converges {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : VariationalAnalysis.IsProperPotential (fun z ↦ (β : EReal) * R z))
    (hR_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      (β : EReal) * R q.1 ≤ (q.2 : EReal)})
    (hR_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * R z))
    {γ : ℝ} (hγ : 0 < γ)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : D = VariationalAnalysis.proximalOp
      (fun z ↦ (β : EReal) * R z) (Real.toNNReal γ))
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {w₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsPnpSplitPlusTraj H g b γ D x w₁ w₂ w₃ lam₁ lam₂ lam₃)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {wStar muStar : SplitBlockSpace m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun _ ↦ (0 : EReal))
      (fun z ↦ (1 : EReal) * splitPhi g β R z)
      (splitOp H) (-ContinuousLinearMap.id ℝ (SplitBlockSpace m n)) (-splitShift b)
      xStar wStar muStar) :
    ∃ (w₁Hat lam₁Hat : EuclideanSpace ℝ (Fin m))
      (w₂Hat w₃Hat lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin n)),
      let xHat := deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat
      Tendsto w₁ atTop (𝓝 w₁Hat) ∧
      Tendsto w₂ atTop (𝓝 w₂Hat) ∧
      Tendsto w₃ atTop (𝓝 w₃Hat) ∧
      Tendsto lam₁ atTop (𝓝 lam₁Hat) ∧
      Tendsto lam₂ atTop (𝓝 lam₂Hat) ∧
      Tendsto lam₃ atTop (𝓝 lam₃Hat) ∧
      Tendsto x atTop (𝓝 xHat) ∧
      IsConstrainedSplitMin (fun _ ↦ (0 : EReal)) 1 (splitPhi g β R)
        (splitOp H) (splitShift b) xHat (mkSplitBlock w₁Hat w₂Hat w₃Hat) := by
  subst hD
  have hadmm : IsAdmmTraj (fun _ ↦ (0 : EReal)) 1 (splitPhi g β R)
      (splitOp H) (splitShift b) γ x
      (fun k ↦ mkSplitBlock (w₁ k) (w₂ k) (w₃ k))
      (fun k ↦ mkSplitBlock (lam₁ k) (lam₂ k) (lam₃ k)) :=
    (isPidSplitPlusTraj_iff_isAdmmTraj H hg b β hR_prop hR_conv hR_lsc hγ
      x w₁ w₂ w₃ lam₁ lam₂ lam₃).mp htraj
  obtain ⟨hphi_bot, hphi_dom⟩ :=
    VariationalAnalysis.isProperPotential_iff.mp (isProperPotential_splitPhi hR_prop)
  obtain ⟨wHat, lamHat, hw_lim, hlam_lim, himp⟩ :=
    admm_primal_dual_converges hγ (convex_epigraph_zero_ereal n)
      (fun _ ↦ EReal.coe_ne_bot 0) ⟨0, EReal.coe_ne_top 0⟩
      (continuous_const (y := (0 : EReal))).lowerSemicontinuous
      (convex_epigraph_splitPhi hg hR_prop hR_conv) hphi_bot hphi_dom
      (lowerSemicontinuous_splitPhi hg hR_prop hR_lsc) hadmm hsad
  set xHat : EuclideanSpace ℝ (Fin n) :=
    deblurStepX H b (splitBlock1 wHat) (splitBlock1 lamHat)
      (splitBlock2 wHat) (splitBlock3 wHat) (splitBlock2 lamHat) (splitBlock3 lamHat)
  have hsub_min : ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ u : EuclideanSpace ℝ (Fin n),
        (0 : EReal) + (((1 / (2 * γ)) *
            ‖splitOp H v - wHat + lamHat + splitShift b‖ ^ 2 : ℝ) : EReal) ≤
          (0 : EReal) + (((1 / (2 * γ)) *
            ‖splitOp H u - wHat + lamHat + splitShift b‖ ^ 2 : ℝ) : EReal)) ↔ v = xHat := by
    intro v
    conv_lhs => rw [← mkSplitBlock_eta wHat, ← mkSplitBlock_eta lamHat]
    rw [← isMin_xSubproblem_iff_eq_deblurStepX H b (splitBlock1 wHat) (splitBlock1 lamHat)
      (splitBlock2 wHat) (splitBlock3 wHat) (splitBlock2 lamHat) (splitBlock3 lamHat) hγ v]
    exact forall_congr' fun u ↦ by simp only [zero_add, EReal.coe_le_coe_iff]
  obtain ⟨xLim, hx_lim, hmin_lim⟩ :=
    himp (Or.inr ⟨xHat, (hsub_min xHat).mpr rfl, fun v hv ↦ (hsub_min v).mp hv⟩)
  have hx_succ_lim : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xHat) :=
    (((continuous_deblurStepX H b).tendsto (wHat, lamHat)).comp
      (hw_lim.prodMk_nhds hlam_lim)).congr fun k ↦ (htraj k).1.symm
  have hx_eq : xLim = xHat :=
    tendsto_nhds_unique hx_lim ((tendsto_add_atTop_iff_nat 1).mp hx_succ_lim)
  obtain ⟨hw1, hw2, hw3⟩ := tendsto_splitBlocks_of_tendsto_prox hw_lim
  obtain ⟨hl1, hl2, hl3⟩ := tendsto_splitBlocks_of_tendsto_prox hlam_lim
  refine ⟨splitBlock1 wHat, splitBlock1 lamHat,
    splitBlock2 wHat, splitBlock3 wHat, splitBlock2 lamHat, splitBlock3 lamHat,
    hw1, hw2, hw3, hl1, hl2, hl3, ?_, ?_⟩
  · change Tendsto x atTop (𝓝 xHat)
    rwa [← hx_eq]
  · change IsConstrainedSplitMin (fun _ ↦ (0 : EReal)) 1 (splitPhi g β R)
      (splitOp H) (splitShift b) xHat
      (mkSplitBlock (splitBlock1 wHat) (splitBlock2 wHat) (splitBlock3 wHat))
    rw [← hx_eq, mkSplitBlock_eta wHat]
    exact hmin_lim

/-- Firm nonexpansiveness of the linear-image `deblurStepX` operator. -/
theorem deblurStepX_firmlyNonexpansive_image {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (z₁ z₂ : SplitBlockSpace m n)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ = deblurStepX H b (splitBlock1 z₁) 0 (splitBlock2 z₁) (splitBlock3 z₁) 0 0)
    (hx₂ : x₂ = deblurStepX H b (splitBlock1 z₂) 0 (splitBlock2 z₂) (splitBlock3 z₂) 0 0) :
    ‖(splitOp H x₁ + splitShift b) - (splitOp H x₂ + splitShift b)‖ ^ 2 ≤
      ⟪z₁ - z₂, (splitOp H x₁ + splitShift b) - (splitOp H x₂ + splitShift b)⟫_ℝ := by
  have hmin : ∀ (z : SplitBlockSpace m n) (x₀ : EuclideanSpace ℝ (Fin n)),
      x₀ = deblurStepX H b (splitBlock1 z) 0 (splitBlock2 z) (splitBlock3 z) 0 0 →
      ∀ u : EuclideanSpace ℝ (Fin n),
        (0 : EReal) + (((1 / (2 * 1)) * ‖splitOp H x₀ + splitShift b - z‖ ^ 2 : ℝ) : EReal) ≤
          (0 : EReal) + (((1 / (2 * 1)) * ‖splitOp H u + splitShift b - z‖ ^ 2 : ℝ) : EReal) := by
    intro z x₀ hx₀ u
    have hm := (isMin_xSubproblem_iff_eq_deblurStepX H b (splitBlock1 z) 0
      (splitBlock2 z) (splitBlock3 z) 0 0 zero_lt_one x₀).mpr hx₀ u
    simp only [zero_add, EReal.coe_le_coe_iff]
    have heq : ∀ v : EuclideanSpace ℝ (Fin n),
        splitOp H v - mkSplitBlock (splitBlock1 z) (splitBlock2 z) (splitBlock3 z) +
          mkSplitBlock (0 : EuclideanSpace ℝ (Fin m)) 0 0 + splitShift b =
          splitOp H v + splitShift b - z := fun v ↦ by
      rw [mkSplitBlock_eta z, mkSplitBlock_zero]; abel
    rwa [heq x₀, heq u] at hm
  exact firmlyNonexpansive_quadMin_image zero_lt_one (convex_epigraph_zero_ereal n)
    (fun _ ↦ EReal.coe_ne_bot 0) ⟨0, EReal.coe_ne_top 0⟩ (hmin z₁ x₁ hx₁) (hmin z₂ x₂ hx₂)

/-- Firm nonexpansiveness of the closed-form KL proximal operator `proxKLVec`. -/
theorem proxKLVec_firmlyNonexpansive {m : ℕ} {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    {γ : ℝ} (hγ : 0 < γ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (proxKLVec γ g y₁.ofLp) - WithLp.toLp 2 (proxKLVec γ g y₂.ofLp)‖ ^ 2 ≤
      ⟪y₁ - y₂, WithLp.toLp 2 (proxKLVec γ g y₁.ofLp) -
        WithLp.toLp 2 (proxKLVec γ g y₂.ofLp)⟫_ℝ := by
  let ψ : EuclideanSpace ℝ (Fin m) → EReal := fun z ↦ klPoissonEReal g z.ofLp
  have hmin : ∀ y u : EuclideanSpace ℝ (Fin m),
      ψ (WithLp.toLp 2 (proxKLVec γ g y.ofLp)) +
          (((1 / (2 * γ)) * ‖ContinuousLinearMap.id ℝ _
            (WithLp.toLp 2 (proxKLVec γ g y.ofLp)) + 0 - y‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * γ)) * ‖ContinuousLinearMap.id ℝ _ u + 0 - y‖ ^ 2 : ℝ) : EReal) := by
    intro y u; dsimp only [ψ]; rw [id_add_zero_sub_norm_sq, id_add_zero_sub_norm_sq]
    exact ((isMin_proxKLVec_iff hγ hg y.ofLp
      (WithLp.toLp 2 (proxKLVec γ g y.ofLp)).ofLp).mpr (by simp)) u.ofLp
  simpa using firmlyNonexpansive_quadMin_image (M := ContinuousLinearMap.id ℝ _) (c := 0)
    hγ (fun p hp q hq a b ha hb hab ↦ convex_epigraph_klPoissonEReal hg
      (x := (p.1.ofLp, p.2)) (y := (q.1.ofLp, q.2)) hp hq ha hb hab)
    (fun z ↦ klPoissonEReal_ne_bot g z.ofLp)
    ⟨WithLp.toLp 2 fun _ ↦ 1, by
      rw [WithLp.ofLp_toLp, klPoissonEReal_of_pos (fun _ ↦ zero_lt_one)]; exact EReal.coe_ne_top _⟩
    (hmin y₁) (hmin y₂)

/-- Firm nonexpansiveness of the nonnegative orthant projection `projNonneg`. -/
theorem projNonneg_firmlyNonexpansive {n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (projNonneg y₁.ofLp) - WithLp.toLp 2 (projNonneg y₂.ofLp)‖ ^ 2 ≤
      ⟪y₁ - y₂, WithLp.toLp 2 (projNonneg y₁.ofLp) -
        WithLp.toLp 2 (projNonneg y₂.ofLp)⟫_ℝ := by
  let ψ : EuclideanSpace ℝ (Fin n) → EReal :=
    fun z ↦ VariationalAnalysis.charIndicator (nonnegOrthant n) z.ofLp
  have hψ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b_sc ha hb hab
    simp only [ψ, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have hp_mem : p.1.ofLp ∈ nonnegOrthant n := by
      by_contra hnot; rw [VariationalAnalysis.charIndicator_of_notMem hnot] at hp
      exact absurd hp (not_le_of_gt (EReal.coe_lt_top _))
    have hq_mem : q.1.ofLp ∈ nonnegOrthant n := by
      by_contra hnot; rw [VariationalAnalysis.charIndicator_of_notMem hnot] at hq
      exact absurd hq (not_le_of_gt (EReal.coe_lt_top _))
    rw [VariationalAnalysis.charIndicator_of_mem hp_mem, EReal.coe_nonneg] at hp
    rw [VariationalAnalysis.charIndicator_of_mem hq_mem, EReal.coe_nonneg] at hq
    have hab_mem : (a • p.1 + b_sc • q.1).ofLp ∈ nonnegOrthant n :=
      convex_nonnegOrthant n hp_mem hq_mem ha hb hab
    rw [VariationalAnalysis.charIndicator_of_mem hab_mem, EReal.coe_nonneg]
    positivity
  have hmin : ∀ y u : EuclideanSpace ℝ (Fin n),
      ψ (WithLp.toLp 2 (projNonneg y.ofLp)) +
          (((1 / (2 * 1)) * ‖ContinuousLinearMap.id ℝ _
            (WithLp.toLp 2 (projNonneg y.ofLp)) + 0 - y‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * 1)) * ‖ContinuousLinearMap.id ℝ _ u + 0 - y‖ ^ 2 : ℝ) : EReal) := by
    intro y u; dsimp only [ψ]; rw [id_add_zero_sub_norm_sq, id_add_zero_sub_norm_sq]
    exact ((isMin_projNonneg_iff zero_lt_one y.ofLp
      (WithLp.toLp 2 (projNonneg y.ofLp)).ofLp).mpr (by simp)) u.ofLp
  simpa using firmlyNonexpansive_quadMin_image (M := ContinuousLinearMap.id ℝ _) (c := 0)
    zero_lt_one hψ_conv (fun z ↦ VariationalAnalysis.charIndicator_ne_bot _ _)
    ⟨0, by
      rw [show ψ 0 = 0 from VariationalAnalysis.charIndicator_of_mem
        (show (0 : EuclideanSpace ℝ (Fin n)).ofLp ∈ nonnegOrthant n from fun _ ↦ le_rfl)]
      exact EReal.coe_ne_top 0⟩
    (hmin y₁) (hmin y₂)

end PnpSplitPlusAlgorithms

end Papers.arxiv_2507_19378
