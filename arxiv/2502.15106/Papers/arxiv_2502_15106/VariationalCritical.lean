/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2502_15106.Defs
public import Papers.arxiv_2502_15106.Nonlinearity
public import Papers.arxiv_2502_15106.QuadraticAndInfimum

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Higher-Order Boussinesq System: Lagrange Multiplier, Critical Points, and Minimizing Sequences

Banach-space single-constraint Lagrange multiplier rule, Theorem 2.5 (minimizers of `S(ω)` are
critical points of `J_ω`, hence weak traveling-wave solutions of `\eqref{trav-eqs}`), and
Lemma 2.6 (`\label{lem-r}`, uniform boundedness of `I_ω(u_n)` and `‖u_n‖_X` along minimizing
sequences together with extraction of a subsequence with `I_ω(u_{n_k}) → L > 0`) for
Capistrano-Filho, Muñoz, and Quintero (`arXiv:2502.15106`, `5-KdV-existence-numerics-R2.tex`).

## Main declarations

* `Papers.arxiv_2502_15106.exists_fderiv_eq_smul_of_isMinOn_levelSet`: single-constraint
  Banach-space Lagrange multiplier rule via the implicit function theorem on product domains.
* `Papers.arxiv_2502_15106.fderiv_Pω_apply_self_neg`: strict negativity
  `⟨P_ω'(u), u⟩ ≤ -p I_ω(u) < 0` on `M_ω \ {0}`.
* `Papers.arxiv_2502_15106.theorem_2_5_minimizer_isWeakTravelingWave`: Theorem 2.5
  (`P_ω(u₀) = 0 ∧ J_ω(u₀) = S(ω) → u₀ ≠ 0 ∧ IsWeakTravelingWave ... u₀`).
* `Papers.arxiv_2502_15106.lemma_2_6_bdd_Iω`,
  `Papers.arxiv_2502_15106.lemma_2_6_exists_subseq_Iω_tendsto`: Lemma 2.6.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Theorem 2.5 (lines 529–541): `theorem_2_5_minimizer_isWeakTravelingWave`,
    `fderiv_Pω_apply_self_neg`.
  * Lemma 2.6 (`\label{lem-r}`, lines 544–557): `lemma_2_6_bdd_Iω`,
    `lemma_2_6_exists_subseq_Iω_tendsto`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2502_15106

/-! ### Single-Constraint Banach-Space Lagrange Multiplier Rule -/

/-- **Single-constraint Banach-space Lagrange multiplier rule**: if `J, P : E → ℝ` are `C¹` at
`u₀ ∈ E`, `u₀` minimizes `J` locally on the level set `{u | P u = 0}`, and `P'(u₀) v₀ ≠ 0`
for some `v₀ : E`, then `J'(u₀) = λ P'(u₀)` with `λ = J'(u₀) v₀ / P'(u₀) v₀`. -/
theorem exists_fderiv_eq_smul_of_isMinOn_levelSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J P : E → ℝ} {u₀ v₀ : E}
    (hJ : ContDiffAt ℝ 1 J u₀) (hP : ContDiffAt ℝ 1 P u₀)
    (hPu₀ : P u₀ = 0) (hPv₀ : fderiv ℝ P u₀ v₀ ≠ 0)
    (hmin : IsLocalMinOn J {u : E | P u = 0} u₀) :
    ∃ lam : ℝ, fderiv ℝ J u₀ = lam • fderiv ℝ P u₀ := by
  let lam : ℝ := fderiv ℝ J u₀ v₀ / fderiv ℝ P u₀ v₀
  refine ⟨lam, ContinuousLinearMap.ext fun h ↦ ?_⟩
  let A : ℝ × ℝ → E := fun q ↦ u₀ + q.1 • h + q.2 • v₀
  let L : ℝ × ℝ →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight h ∘L ContinuousLinearMap.fst ℝ ℝ ℝ +
      (ContinuousLinearMap.id ℝ ℝ).smulRight v₀ ∘L ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA0 : A (0, 0) = u₀ := by simp [A]
  have hL_apply : ∀ s t : ℝ, L (s, t) = s • h + t • v₀ := fun s t ↦ by
    simp [L, ContinuousLinearMap.smulRight_apply]
  have hA_fderiv : HasStrictFDerivAt A L (0, 0) := by
    have hL : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ L q) L (0, 0) := L.hasStrictFDerivAt
    have hc := (hasStrictFDerivAt_const u₀ (0, 0)).add hL
    have heq : ((fun _ : ℝ × ℝ ↦ u₀) + fun q : ℝ × ℝ ↦ L q) = A := by
      ext1 q; simp [A, hL_apply, add_assoc]
    rw [zero_add, heq] at hc
    exact hc
  have hP_strict : HasStrictFDerivAt P (fderiv ℝ P u₀) (A (0, 0)) := by
    rw [hA0]; exact hP.hasStrictFDerivAt_fderiv one_ne_zero
  have hJ_strict : HasStrictFDerivAt J (fderiv ℝ J u₀) (A (0, 0)) := by
    rw [hA0]; exact hJ.hasStrictFDerivAt_fderiv one_ne_zero
  let g : ℝ × ℝ → ℝ := fun q ↦ P (A q)
  let g' : ℝ × ℝ →L[ℝ] ℝ := (fderiv ℝ P u₀).comp L
  have hg_strict : HasStrictFDerivAt g g' (0, 0) := hP_strict.comp (0, 0) hA_fderiv
  have hg2_apply : g'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ P u₀ v₀) := by
    ext1; simp [g', hL_apply, smul_eq_mul]
  have hinv : (g'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    rw [hg2_apply]
    let d : ℝ := fderiv ℝ P u₀ v₀
    let inv : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight d⁻¹
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := inv) ?_ ?_
    · ext1; simp only [inv, comp_apply, smulRight_apply, id_apply, smul_eq_mul, one_mul, d]
      exact inv_mul_cancel₀ hPv₀
    · ext1; simp only [inv, comp_apply, smulRight_apply, id_apply, smul_eq_mul, one_mul, d]
      exact mul_inv_cancel₀ hPv₀
  let τ : ℝ → ℝ := hg_strict.implicitFunctionOfProdDomain hinv
  have hg0 : g (0, 0) = 0 := by simp [g, hA0, hPu₀]
  have hτ_eq : ∀ᶠ s in 𝓝 (0 : ℝ), P (A (s, τ s)) = 0 := by
    filter_upwards [hg_strict.eventually_apply_implicitFunctionOfProdDomain hinv] with s hs
    exact hs.trans hg0
  have hτ0 : τ 0 = 0 := by
    have h0 := (hg_strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds
    exact (h0.mp rfl)
  have hτ_deriv : HasStrictFDerivAt τ
      (-(g'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).inverse ∘L
        (g'.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) 0 :=
    hg_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  let dτ : ℝ := (-(g'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).inverse ∘L
    (g'.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) 1
  have hτ_hasDeriv : HasDerivAt τ dτ 0 := hτ_deriv.hasFDerivAt.hasDerivAt
  have hgτ_deriv : HasDerivAt (fun s : ℝ ↦ g (s, τ s))
      (fderiv ℝ P u₀ h + dτ * fderiv ℝ P u₀ v₀) 0 := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, τ s)) (1, dτ) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk hτ_hasDeriv
    have hg_at : HasFDerivAt g g' (0, τ 0) := by simpa [hτ0] using hg_strict.hasFDerivAt
    have hcomp := hg_at.comp_hasDerivAt 0 hpair
    refine hcomp.congr_deriv ?_
    change g' (1, dτ) = fderiv ℝ P u₀ h + dτ * fderiv ℝ P u₀ v₀
    simp only [g', comp_apply, hL_apply, one_smul, map_add, map_smul, smul_eq_mul]
  have hgτ_zero : (fun s : ℝ ↦ g (s, τ s)) =ᶠ[𝓝 (0 : ℝ)] 0 := hτ_eq
  have hgτ_deriv_zero : fderiv ℝ P u₀ h + dτ * fderiv ℝ P u₀ v₀ = 0 := by
    have h0 := hgτ_zero.deriv_eq
    change deriv (fun s ↦ g (s, τ s)) 0 = deriv (fun _ ↦ (0 : ℝ)) 0 at h0
    rw [deriv_const] at h0
    exact hgτ_deriv.deriv.symm.trans h0
  have hdτ_eq : dτ = -(fderiv ℝ P u₀ h / fderiv ℝ P u₀ v₀) := by
    field_simp [hPv₀]; linarith
  have hcont_curve : ContinuousAt (fun s : ℝ ↦ A (s, τ s)) 0 :=
    continuousAt_const.add ((continuousAt_fst.comp (continuousAt_id.prodMk
      hτ_hasDeriv.continuousAt)).smul continuousAt_const) |>.add
      ((continuousAt_snd.comp (continuousAt_id.prodMk hτ_hasDeriv.continuousAt)).smul
        continuousAt_const)
  have hA_curve_zero : A (0, τ 0) = u₀ := by simp [hτ0, hA0]
  have hmin_curve : IsLocalMin (fun s : ℝ ↦ J (A (s, τ s))) 0 := by
    rw [IsLocalMin, IsMinFilter, hA_curve_zero]
    have hmin' : ∀ᶠ y in 𝓝 u₀, P y = 0 → J u₀ ≤ J y := by
      simpa only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, mem_ofPred_eq] using hmin
    have hpull : ∀ᶠ s in 𝓝 (0 : ℝ), P (A (s, τ s)) = 0 → J u₀ ≤ J (A (s, τ s)) := by
      have ht := hcont_curve.tendsto
      rw [hA_curve_zero] at ht
      exact ht.eventually hmin'
    filter_upwards [hpull, hτ_eq] with s hs hPs
    exact hs hPs
  have hf_deriv : HasDerivAt (fun s : ℝ ↦ J (A (s, τ s)))
      (fderiv ℝ J u₀ h + dτ * fderiv ℝ J u₀ v₀) 0 := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, τ s)) (1, dτ) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk hτ_hasDeriv
    have hJA0 : HasFDerivAt (fun q ↦ J (A q)) ((fderiv ℝ J u₀).comp L) (0, 0) :=
      hJ_strict.hasFDerivAt.comp (0, 0) hA_fderiv.hasFDerivAt
    have hJA_at : HasFDerivAt (fun q ↦ J (A q)) ((fderiv ℝ J u₀).comp L) (0, τ 0) := by
      rwa [show ((0 : ℝ), (0 : ℝ)) = (0, τ 0) from Prod.ext rfl hτ0.symm] at hJA0
    have hcomp := hJA_at.comp_hasDerivAt 0 hpair
    refine hcomp.congr_deriv ?_
    change fderiv ℝ J u₀ (L (1, dτ)) = fderiv ℝ J u₀ h + dτ * fderiv ℝ J u₀ v₀
    simp only [hL_apply, one_smul, map_add, map_smul, smul_eq_mul]
  have hf_zero : fderiv ℝ J u₀ h + dτ * fderiv ℝ J u₀ v₀ = 0 :=
    hmin_curve.hasDerivAt_eq_zero hf_deriv
  rw [hdτ_eq] at hf_zero
  simp only [smul_apply, smul_eq_mul]
  have : fderiv ℝ J u₀ h - lam * fderiv ℝ P u₀ h = 0 := by
    dsimp only [lam]
    linarith [show (fderiv ℝ P u₀ h / fderiv ℝ P u₀ v₀) * fderiv ℝ J u₀ v₀ =
      (fderiv ℝ J u₀ v₀ / fderiv ℝ P u₀ v₀) * fderiv ℝ P u₀ h by ring]
  linarith

/-! ### Theorem 2.5: Minimizers of `S(ω)` Are Weak Traveling-Wave Solutions -/

section CriticalPoints

variable {a b c a₂ b₂ c₂ ω : ℝ} {F : R4 → ℝ} {p q₁ q₂ C : ℝ}

/-- On `M_ω \ {0}`, `⟨P_ω'(u), u⟩ ≤ -p I_ω(u) < 0` (Theorem 2.5 proof, lines 534–538). -/
theorem fderiv_Pω_apply_self_neg
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : EnergySpace} (hu : u ≠ 0) (hPu : Pω a b c a₂ b₂ c₂ ω F u = 0) :
    fderiv ℝ (Pω a b c a₂ b₂ c₂ ω F) u u ≤ -p * Iω a b c a₂ b₂ c₂ ω u ∧
      fderiv ℝ (Pω a b c a₂ b₂ c₂ ω F) u u < 0 := by
  have hIu : 0 < Iω a b c a₂ b₂ c₂ ω u := Iω_pos_of_ne_zero hb hb₂ hω hu
  have hNu : N F u = Iω a b c a₂ b₂ c₂ ω u := by rw [Pω_def] at hPu; linarith
  have hle : fderiv ℝ (Pω a b c a₂ b₂ c₂ ω F) u u ≤ -p * Iω a b c a₂ b₂ c₂ ω u := by
    rw [fderiv_Pω_apply_self hF hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω u]
    have hvi := lemma_2_1_vi hF hp hFa hq₁ hq₁₂ hC hFb u
    rw [hNu] at hvi
    linarith
  exact ⟨hle, hle.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hIu)⟩

/-- **Theorem 2.5 (lines 529–541)**: any `u₀ ∈ X` with `P_ω(u₀) = 0` and `J_ω(u₀) = S(ω)` is
nonzero and a weak traveling-wave solution (`fderiv ℝ J_ω u₀ = 0`). -/
theorem theorem_2_5_minimizer_isWeakTravelingWave
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (hFc : ∃ u : EnergySpace, 0 < K F u)
    {u₀ : EnergySpace} (hPu₀ : Pω a b c a₂ b₂ c₂ ω F u₀ = 0)
    (hJu₀ : Jω a b c a₂ b₂ c₂ ω F u₀ = Sω a b c a₂ b₂ c₂ ω F) :
    u₀ ≠ 0 ∧ IsWeakTravelingWave a b c a₂ b₂ c₂ ω F u₀ := by
  have hSpos : 0 < Sω a b c a₂ b₂ c₂ ω F :=
    Sω_pos hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hFc
  have hu₀ : u₀ ≠ 0 := by
    rintro rfl
    rw [Jω_zero hF0] at hJu₀
    linarith
  refine ⟨hu₀, ?_⟩
  have hJ_c1 : ContDiffAt ℝ 1 (Jω a b c a₂ b₂ c₂ ω F) u₀ :=
    (contDiff_one_Jω hF hp hFa hq₁ hq₁₂ hC hFb hF0 a b c a₂ b₂ c₂ ω).contDiffAt
  have hP_c1 : ContDiffAt ℝ 1 (Pω a b c a₂ b₂ c₂ ω F) u₀ :=
    (contDiff_one_Pω hF hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω).contDiffAt
  have hPv₀_neg := (fderiv_Pω_apply_self_neg hb hb₂ hω hF hp hFa hq₁ hq₁₂ hC hFb hu₀ hPu₀).2
  have hmin : IsLocalMinOn (Jω a b c a₂ b₂ c₂ ω F)
      {u : EnergySpace | Pω a b c a₂ b₂ c₂ ω F u = 0} u₀ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ne.mem_nhds hu₀] with u hune hPu
    rw [hJu₀]
    exact Sω_le_Jω_of_mem_constraintManifold hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hune hPu
  obtain ⟨lam, hlam⟩ :=
    exists_fderiv_eq_smul_of_isMinOn_levelSet hJ_c1 hP_c1 hPu₀ hPv₀_neg.ne hmin
  have hself := congrArg (fun L : EnergySpace →L[ℝ] ℝ ↦ L u₀) hlam
  simp only [smul_apply, smul_eq_mul] at hself
  rw [fderiv_Jω_apply_self hF hp hFa hq₁ hq₁₂ hC hFb hF0 a b c a₂ b₂ c₂ ω u₀, hPu₀] at hself
  have hlam0 : lam = 0 := (mul_eq_zero.mp hself.symm).resolve_right hPv₀_neg.ne
  rw [isWeakTravelingWave_def, hlam, hlam0, zero_smul]

/-! ### Lemma 2.6: Boundedness and `I_ω → L > 0` Along Minimizing Sequences -/

/-- **Lemma 2.6 (boundedness)** (`\label{lem-r}`, lines 544–555): along any minimizing sequence
`(u_n)_n` for `S(ω)`, `(I_ω(u_n))_n` and `(‖u_n‖_X)_n` are uniformly bounded. -/
theorem lemma_2_6_bdd_Iω
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : ℕ → EnergySpace} (hmin : IsMinimizingSeq a b c a₂ b₂ c₂ ω F u) :
    (∃ M > 0, ∀ n, Iω a b c a₂ b₂ c₂ ω (u n) ≤ M) ∧ (∃ M' > 0, ∀ n, ‖u n‖ ≤ M') := by
  obtain ⟨hu_mem, hJ_lim⟩ := (isMinimizingSeq_def _ _ _ _ _ _ _ _ _).mp hmin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hJ_lim.eventually
    (Iio_mem_nhds (by linarith : Sω a b c a₂ b₂ c₂ ω F < Sω a b c a₂ b₂ c₂ ω F + 1)))
  let C₀ : ℝ := max 1 (Finset.sup' (Finset.range (N₀ + 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ (fun n ↦ Iω a b c a₂ b₂ c₂ ω (u n)))
  let c_p : ℝ := p / (2 * (p + 2))
  have hcp : 0 < c_p := by positivity
  let M : ℝ := max C₀ (c_p⁻¹ * (Sω a b c a₂ b₂ c₂ ω F + 1))
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _)
  have hI_bdd : ∀ n, Iω a b c a₂ b₂ c₂ ω (u n) ≤ M := fun n ↦ by
    rcases lt_or_ge n (N₀ + 1) with hn | hn
    · have hle : Iω a b c a₂ b₂ c₂ ω (u n) ≤ Finset.sup' (Finset.range (N₀ + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ (fun m ↦ Iω a b c a₂ b₂ c₂ ω (u m)) :=
        Finset.le_sup' (fun m ↦ Iω a b c a₂ b₂ c₂ ω (u m)) (Finset.mem_range.mpr hn)
      exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hPn : Pω a b c a₂ b₂ c₂ ω F (u n) = 0 :=
        (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp (hu_mem n).1
      have hge := Jωp_ge_mul_Iω hF hF0 hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω (u n)
      rw [Jωp_eq_Jω_of_Pω_eq_zero hPn] at hge
      have hJn := hN₀ n (Nat.le_of_succ_le hn)
      have hle : c_p * Iω a b c a₂ b₂ c₂ ω (u n) ≤ Sω a b c a₂ b₂ c₂ ω F + 1 := hge.trans hJn.le
      have hdiv : Iω a b c a₂ b₂ c₂ ω (u n) ≤ c_p⁻¹ * (Sω a b c a₂ b₂ c₂ ω F + 1) := by
        calc Iω a b c a₂ b₂ c₂ ω (u n) = c_p⁻¹ * (c_p * Iω a b c a₂ b₂ c₂ ω (u n)) := by
              field_simp [hcp.ne']
          _ ≤ c_p⁻¹ * (Sω a b c a₂ b₂ c₂ ω F + 1) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcp.le)
      exact hdiv.trans (le_max_right _ _)
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁ : 0 < M₁ := coercivityConstM1_pos hb hb₂ hω
  let M' : ℝ := Real.sqrt (M / M₁) + 1
  have hM'_pos : 0 < M' := by positivity
  refine ⟨⟨M, hM_pos, hI_bdd⟩, ⟨M', hM'_pos, fun n ↦ ?_⟩⟩
  have hcoerc := (lemma_2_3_i hb hb₂ hω (u n)).2.1
  have hsq : ‖u n‖ ^ 2 ≤ M / M₁ := (le_div_iff₀' hM₁).mpr (hcoerc.trans (hI_bdd n))
  exact (Real.sqrt_sq (norm_nonneg (u n)) ▸ Real.sqrt_le_sqrt hsq).trans (by linarith)

/-- **Lemma 2.6 (subsequence limit)** (`\label{lem-r}`, lines 544–557): any minimizing sequence
`(u_n)_n` for `S(ω)` has a subsequence along which `I_ω(u_{n_k}) → L` for some `L > 0`. -/
theorem lemma_2_6_exists_subseq_Iω_tendsto
    (hb : 0 < b) (hb₂ : 0 < b₂) (hω : |ω| < omegaMax a b c a₂ b₂ c₂)
    (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    {u : ℕ → EnergySpace} (hmin : IsMinimizingSeq a b c a₂ b₂ c₂ ω F u) :
    ∃ (L : ℝ) (φ : ℕ → ℕ), 0 < L ∧ StrictMono φ ∧
      Tendsto (fun k ↦ Iω a b c a₂ b₂ c₂ ω (u (φ k))) atTop (𝓝 L) := by
  obtain ⟨M, hM_pos, hI_bdd⟩ := (lemma_2_6_bdd_Iω hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb hmin).1
  obtain ⟨δ, hδ_pos, hbar⟩ :=
    exists_norm_lower_bound_of_Pω_le_zero hb hb₂ hω hF hF0 hp hFa hq₁ hq₁₂ hC hFb
  set M₁ := coercivityConstM1 a b c a₂ b₂ c₂ ω
  have hM₁ : 0 < M₁ := coercivityConstM1_pos hb hb₂ hω
  let m₀ : ℝ := M₁ * δ ^ 2
  have hm₀ : 0 < m₀ := by positivity
  have hmem : ∀ n : ℕ, Iω a b c a₂ b₂ c₂ ω (u n) ∈ Icc m₀ M := fun n ↦ by
    have hu_mem := ((isMinimizingSeq_def _ _ _ _ _ _ _ _ _).mp hmin).1 n
    have hPn : Pω a b c a₂ b₂ c₂ ω F (u n) = 0 :=
      (mem_constraintManifold_iff _ _ _ _ _ _ _ _ _).mp hu_mem.1
    have hδu : δ ≤ ‖u n‖ := hbar (u n) hu_mem.2 hPn.le
    have hsq : δ ^ 2 ≤ ‖u n‖ ^ 2 := (sq_le_sq₀ hδ_pos.le (norm_nonneg _)).mpr hδu
    exact ⟨(mul_le_mul_of_nonneg_left hsq hM₁.le).trans (lemma_2_3_i hb hb₂ hω (u n)).2.1, hI_bdd n⟩
  obtain ⟨L, hL_mem, φ, hφ_strict, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨L, φ, hm₀.trans_le hL_mem.1, hφ_strict, hφ_lim⟩

end CriticalPoints

end Papers.arxiv_2502_15106
