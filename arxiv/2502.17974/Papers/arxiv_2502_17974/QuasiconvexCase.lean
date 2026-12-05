module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Van Nghi, Le Ngoc Kien, Nguyen Van
   Tuyen, "On the existence and the stability of solutions in nonconvex vector optimization",
   arXiv:2502.17974, https://arxiv.org/abs/2502.17974v2, DOI:
   https://doi.org/10.1007/s10957-025-02831-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17974.ExistenceWeakSharp

/-!
# Generalized Asymptotic Kernels and Quasiconvex Compactness (`arXiv:2502.17974v2`)

Generalized asymptotic kernels on $x \mapsto \sqrt{\lvert x \rvert}$, nonemptiness and compactness
characterizations via the $q$-horizon kernel under $\alpha$-robust orthant quasiconvexity
($\alpha > 0$), and statement-discrepancy counterexamples for constrained indicator and
unconstrained non-robust quasiconvex problems from `arXiv:2502.17974v2` under standard Lean axioms.

## Main declarations

- Level-indexed asymptotic function and $\sqrt{\lvert x \rvert}$ benchmark:
  `levelAsymptoticFunction`, `levelHorizonKernel`, `sqrtAbsPot`,
  `tendsto_sqrt_abs_comap_norm_atTop`, `argmin_univ_sqrt_abs`,
  `asymptoticCone_univ_inter_horizonKernel_sqrt_abs`,
  `asymptoticCone_univ_inter_qHorizonKernel_sqrt_abs`,
  `levelAsymptoticFunction_sqrt_abs_zero_of_ne_zero`,
  `levelAsymptoticFunction_sqrt_abs_of_pos`,
  `levelAsymptoticFunction_sqrt_abs_pos_of_ne_zero`, `levelHorizonKernel_sqrt_abs`,
  `asymptoticCone_univ_inter_levelHorizonKernel_sqrt_abs`,
  `not_levelAsymptoticFunction_sqrt_abs_zero_one_le_two`,
  `not_levelAsymptoticFunction_sqrt_abs_one_five_le_two`.
- Constrained indicator and unconstrained non-robust quasiconvex counterexamples:
  `nonnegHalflineSet`, `boundaryQuasiconvexObj`,
  `asymptoticCone_inter_qHorizonKernel_boundaryQuasiconvexObj`,
  `weakParetoSolSet_boundaryQuasiconvexObj`,
  `not_isCompact_weakParetoSolSet_boundaryQuasiconvexObj`, `boundaryIndicatorPot`,
  `qAsymptoticFunction_indicator_boundaryQuasiconvexObj_unit`,
  `tentQuasiconvex`, `shiftedTentObj`, `isOrthantQuasiconvex_shiftedTentObj`,
  `asymptoticCone_univ_inter_qHorizonKernel_shiftedTentObj`,
  `nonposHalfline_subset_weakParetoSolSet_shiftedTentObj`,
  `not_isCompact_weakParetoSolSet_shiftedTentObj`.
- Robustly quasiconvex horizon-kernel coincidence and compactness characterization:
  `IsOrthantRobustlyQuasiconvex.isRobustlyQuasiconvex_coord`,
  `qHorizonKernel_coord_eq_horizonKernel_of_isOrthantRobustlyQuasiconvex`,
  `isOrthantRobustlyQuasiconvex_perturbedObj`,
  `weakParetoSolSet_nonempty_and_isCompact_iff_qHorizonKernel_iUnion`.

## Source correspondence

Anchored to `Arxiv_v2.tex` (`arXiv:2502.17974v2`):
- `\label{section5}` motivating $\sqrt{\lvert x \rvert}$ and $f_\lambda^\infty$ discussion
  (`Arxiv_v2.tex:754-771`): `levelAsymptoticFunction`, `levelHorizonKernel`, `sqrtAbsPot`,
  `tendsto_sqrt_abs_comap_norm_atTop`, `argmin_univ_sqrt_abs`,
  `asymptoticCone_univ_inter_horizonKernel_sqrt_abs`,
  `asymptoticCone_univ_inter_qHorizonKernel_sqrt_abs`,
  `levelAsymptoticFunction_sqrt_abs_pos_of_ne_zero`, `levelHorizonKernel_sqrt_abs`,
  `asymptoticCone_univ_inter_levelHorizonKernel_sqrt_abs`.
- `\label{lemma-51}` (`Arxiv_v2.tex:777-815`):
  `weakParetoSolSet_nonempty_and_isCompact_iff_qHorizonKernel_iUnion`, together with
  `boundaryQuasiconvexObj` and `shiftedTentObj`.

## Formalization Notes

Two statement discrepancies in `Arxiv_v2.tex` (`arXiv:2502.17974v2`) are documented along with
compiling counterexamples:
1. In `Arxiv_v2.tex:763`, for $f(x) = \sqrt{\lvert x \rvert}$ and nonempty sublevel height
   $\lambda \ge 0$, the level-indexed asymptotic value $f_\lambda^\infty(u)$ ($u \ne 0$) equals
   $+\infty$ when $\lambda = 0$ and $\lvert u \rvert / (2\lambda) > 0$ when $\lambda > 0$. Thus
   $\mathcal{K}_\lambda(f) = \{0\}$ holds for every $\lambda \ge 0$, whereas the displayed upper
   bound $f_\lambda^\infty(u) \le 2$ requires $\lambda > 0$ and $\lvert u \rvert \le 4\lambda$
   (`not_levelAsymptoticFunction_sqrt_abs_zero_one_le_two`,
   `not_levelAsymptoticFunction_sqrt_abs_one_five_le_two`).
2. In `\label{lemma-51}` (`Arxiv_v2.tex:777-815`), $(f_i + \delta_X)_q^\infty(d)$ restricts the
   base point $x$ to $X$ whereas $(f_i)_q^\infty(d)$ takes the supremum over $x \in \mathbb{R}^n$
   (`boundaryQuasiconvexObj`), and even on $X = \mathbb{R}^n$ plain
   $\mathbb{R}^m_+$-quasiconvexity does not ensure $(b) \Rightarrow (a)$ when $m \ge 2$
   (`shiftedTentObj`). Strengthening plain quasiconvexity to $\mathbb{R}^m_+$-$\alpha$-robust
   quasiconvexity ($\alpha > 0$) restores the full equivalence $(a) \Leftrightarrow (b)$
   (`weakParetoSolSet_nonempty_and_isCompact_iff_qHorizonKernel_iUnion`).
-/

public section

namespace Papers.arxiv_2502_17974

open Filter Set Topology VariationalAnalysis

/-! ### Level-Indexed Asymptotic Function and the Square-Root Benchmark -/

section LevelAsymptotic
variable {E : Type*} [Add E] [SMul ℝ E]

/-- Level-indexed asymptotic function $\varphi_\lambda^\infty(u) :=
\sup_{x \in \mathrm{lev}(\varphi, \lambda)} \sup_{t > 0} (\varphi(x + t u) - \lambda) / t$. -/
noncomputable def levelAsymptoticFunction (φ : E → EReal) (lam : ℝ) (u : E) : EReal :=
  ⨆ x : sublevelSet φ lam,
    ⨆ t : {t : ℝ // 0 < t}, (φ (x.1 + t.1 • u) - (lam : EReal)) / (t.1 : EReal)
theorem levelAsymptoticFunction_def (φ : E → EReal) (lam : ℝ) :
    levelAsymptoticFunction φ lam = fun u ↦ ⨆ x : sublevelSet φ lam,
      ⨆ t : {t : ℝ // 0 < t}, (φ (x.1 + t.1 • u) - (lam : EReal)) / (t.1 : EReal) := by rfl
@[simp, grind =] theorem levelAsymptoticFunction_apply (φ : E → EReal) (lam : ℝ) (u : E) :
    levelAsymptoticFunction φ lam u = ⨆ x : sublevelSet φ lam,
      ⨆ t : {t : ℝ // 0 < t}, (φ (x.1 + t.1 • u) - (lam : EReal)) / (t.1 : EReal) := by rfl

/-- Level-indexed horizon kernel
$\mathcal{K}_\lambda(\varphi) := \{d \mid \varphi_\lambda^\infty(d) \le 0\}$. -/
def levelHorizonKernel (φ : E → EReal) (lam : ℝ) : Set E :=
  {d | levelAsymptoticFunction φ lam d ≤ 0}
theorem levelHorizonKernel_def (φ : E → EReal) (lam : ℝ) :
    levelHorizonKernel φ lam = {d | levelAsymptoticFunction φ lam d ≤ 0} := by rfl
@[simp, grind =] theorem mem_levelHorizonKernel_iff {φ : E → EReal} {lam : ℝ} {d : E} :
    d ∈ levelHorizonKernel φ lam ↔ levelAsymptoticFunction φ lam d ≤ 0 := Iff.rfl
end LevelAsymptotic

section SqrtAbsBenchmark

/-- Extended-real square-root potential $x \mapsto \sqrt{\lvert x \rvert}$ on $\mathbb{R}$. -/
noncomputable def sqrtAbsPot (x : ℝ) : EReal := (Real.sqrt |x| : EReal)
theorem sqrtAbsPot_def : sqrtAbsPot = fun x : ℝ ↦ (Real.sqrt |x| : EReal) := by rfl
@[simp, grind =] theorem sqrtAbsPot_apply (x : ℝ) :
    sqrtAbsPot x = (Real.sqrt |x| : EReal) := by rfl

private lemma asymptoticCone_univ_real : asymptoticCone ℝ (Set.univ : Set ℝ) = Set.univ := by
  ext d; refine ⟨fun _ ↦ mem_univ d, fun _ ↦ mem_asymptoticCone_iff.mpr ?_⟩
  exact (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds d).frequently
    (Eventually.frequently (Eventually.of_forall fun (_ : ℝ) ↦ mem_univ _))

private lemma ereal_coe_le_of_tendsto {g : ℕ → ℝ} {a : ℝ} {z : EReal}
    (hg : Tendsto g atTop (𝓝 a)) (hle : ∀ k, (g k : EReal) ≤ z) : (a : EReal) ≤ z := by
  induction z with
  | bot => exact False.elim (not_lt_of_ge (hle 0) (EReal.bot_lt_coe _))
  | coe μ =>
    exact EReal.coe_le_coe_iff.mpr (le_of_tendsto' hg fun k ↦ EReal.coe_le_coe_iff.mp (hle k))
  | top => exact le_top

/-- Norm-coercivity of $x \mapsto \sqrt{\lvert x \rvert}$ on $\mathbb{R}$. -/
theorem tendsto_sqrt_abs_comap_norm_atTop :
    Tendsto (fun x : ℝ ↦ Real.sqrt |x|) (Filter.comap norm atTop) atTop := by
  refine Filter.tendsto_atTop.mpr fun b ↦ Filter.mem_comap.mpr ⟨Set.Ici (max b 0 ^ 2),
    Filter.Ici_mem_atTop _, fun r hr ↦ ?_⟩
  calc b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt |r| := Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs] using hr)

/-- The global minimizer set of $x \mapsto \sqrt{\lvert x \rvert}$ on $\mathbb{R}$ is `{0}`. -/
theorem argmin_univ_sqrt_abs :
    {x ∈ (Set.univ : Set ℝ) | IsMinOn (fun z : ℝ ↦ Real.sqrt |z|) Set.univ x} = {0} := by
  simpa using VariationalAnalysis.setOf_isMinOn_sqrt_abs

/-- On $X = \mathbb{R}$, the asymptotic cone intersected with the Auslender–Teboulle horizon
kernel of $x \mapsto \sqrt{\lvert x \rvert}$ is all of $\mathbb{R}$. -/
theorem asymptoticCone_univ_inter_horizonKernel_sqrt_abs :
    asymptoticCone ℝ (Set.univ : Set ℝ) ∩
      horizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) = Set.univ := by
  rw [asymptoticCone_univ_real, horizonKernel_sqrt_abs, univ_inter]

/-- On $X = \mathbb{R}$, the asymptotic cone intersected with the $q$-horizon kernel of
$x \mapsto \sqrt{\lvert x \rvert}$ is `{0}`. -/
theorem asymptoticCone_univ_inter_qHorizonKernel_sqrt_abs :
    asymptoticCone ℝ (Set.univ : Set ℝ) ∩
      qHorizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) = {0} := by
  rw [asymptoticCone_univ_real, qHorizonKernel_sqrt_abs, univ_inter]

/-- The sublevel set of $x \mapsto \sqrt{\lvert x \rvert}$ at height `lam` is nonempty iff
`0 ≤ lam`. -/
theorem nonempty_sublevelSet_sqrt_abs_iff {lam : ℝ} :
    (sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam).Nonempty ↔ 0 ≤ lam := by
  rw [sublevelSet_coe]
  exact ⟨fun ⟨x, hx⟩ ↦ (Real.sqrt_nonneg |x|).trans hx, fun h ↦ ⟨0, by simp [h]⟩⟩

/-- At level `lam = 0`, the level-indexed asymptotic function of
$x \mapsto \sqrt{\lvert x \rvert}$ equals `⊤` in every nonzero direction. -/
theorem levelAsymptoticFunction_sqrt_abs_zero_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    levelAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) 0 u = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt fun z hz ↦ ?_
  have hx₀ : (0 : ℝ) ∈ sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) 0 := by simp
  let sec (x : sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) 0)
      (t : {t : ℝ // 0 < t}) : EReal :=
    ((Real.sqrt |x.1 + t.1 • u| : EReal) - ((0 : ℝ) : EReal)) / (t.1 : EReal)
  induction z with
  | bot =>
    rw [levelAsymptoticFunction_apply]
    exact lt_of_lt_of_le (EReal.bot_lt_coe (Real.sqrt |u|))
      ((by simp [sec] : (Real.sqrt |u| : EReal) ≤ sec ⟨0, hx₀⟩ ⟨1, zero_lt_one⟩).trans
        (le_iSup₂ (f := sec) ⟨0, hx₀⟩ ⟨1, zero_lt_one⟩))
  | coe M =>
    rw [levelAsymptoticFunction_apply]
    let B : ℝ := max (M + 1) 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    let t₀ : ℝ := |u| / B ^ 2
    have ht₀ : 0 < t₀ := div_pos hu_pos (sq_pos_of_pos hB)
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := sec) ⟨0, hx₀⟩ ⟨t₀, ht₀⟩)
    dsimp only [sec]
    rw [← EReal.coe_sub, ← EReal.coe_div, EReal.coe_lt_coe_iff, zero_add, sub_zero, smul_eq_mul,
      abs_mul, abs_of_pos ht₀, show t₀ * |u| = (|u| / B) ^ 2 by dsimp [t₀]; field_simp [hB.ne'],
      Real.sqrt_sq (div_nonneg hu_pos.le hB.le),
      show (|u| / B) / t₀ = B by dsimp [t₀]; field_simp [hu_pos.ne', hB.ne']]
    exact lt_of_lt_of_le (lt_add_one M) (le_max_left _ 1)
  | top => exact False.elim (lt_irrefl ⊤ hz)

/-- For every `lam > 0` and `u ≠ 0`, the level-indexed asymptotic function of
$x \mapsto \sqrt{\lvert x \rvert}$ equals `|u| / (2 * lam)`. -/
theorem levelAsymptoticFunction_sqrt_abs_of_pos {lam : ℝ} (hlam : 0 < lam) {u : ℝ} (hu : u ≠ 0) :
    levelAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam u =
      ((|u| / (2 * lam) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [levelAsymptoticFunction_apply]; refine iSup_le fun x ↦ iSup_le fun t ↦ ?_
    rw [← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff, div_le_iff₀ t.2]
    have hx_le : Real.sqrt |x.1| ≤ lam := by simpa using x.2
    have hx_abs : |x.1| ≤ lam ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg |x.1|) hx_le
      rwa [Real.mul_self_sqrt (abs_nonneg x.1), ← sq] at hsq
    have htri : |x.1 + t.1 • u| ≤ lam ^ 2 + t.1 * |u| := by
      have h1 : |x.1 + t.1 * u| ≤ |x.1| + t.1 * |u| := by
        simpa [abs_mul, abs_of_pos t.2] using abs_add_le x.1 (t.1 * u)
      rw [smul_eq_mul]; linarith
    have hsum : |x.1 + t.1 • u| ≤ (lam + |u| / (2 * lam) * t.1) ^ 2 := by
      have hexp : (lam + |u| / (2 * lam) * t.1) ^ 2 =
          lam ^ 2 + t.1 * |u| + (|u| / (2 * lam) * t.1) ^ 2 := by field_simp [hlam.ne']; ring
      linarith [sq_nonneg (|u| / (2 * lam) * t.1)]
    have hrhs_nn : 0 ≤ lam + |u| / (2 * lam) * t.1 :=
      add_nonneg hlam.le (mul_nonneg (div_nonneg (abs_nonneg u) (by positivity)) t.2.le)
    linarith [(Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hrhs_nn)]
  · let x₀ : ℝ := if 0 ≤ u then lam ^ 2 else -(lam ^ 2)
    have hx₀_mem : x₀ ∈ sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam := by
      rw [sublevelSet_coe, mem_ofPred_eq]; dsimp [x₀]
      split_ifs <;> simp [abs_of_pos (sq_pos_of_pos hlam), Real.sqrt_sq hlam.le]
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hrad : Tendsto (fun k : ℕ ↦ Real.sqrt (lam ^ 2 + ((k : ℝ) + 1)⁻¹ * |u|) + lam) atTop
        (𝓝 (2 * lam)) := by
      have h1 : Tendsto (fun k : ℕ ↦ lam ^ 2 + ((k : ℝ) + 1)⁻¹ * |u|) atTop (𝓝 (lam ^ 2)) := by
        simpa using tendsto_const_nhds.add (hinv.mul_const |u|)
      have h2 := (Real.continuous_sqrt.tendsto (lam ^ 2)).comp h1
      rw [Real.sqrt_sq hlam.le] at h2; simpa [two_mul] using h2.add_const lam
    refine ereal_coe_le_of_tendsto
      (g := fun k : ℕ ↦ |u| / (Real.sqrt (lam ^ 2 + ((k : ℝ) + 1)⁻¹ * |u|) + lam))
      (tendsto_const_nhds.div hrad (mul_ne_zero two_ne_zero hlam.ne')) fun k ↦ ?_
    let tk : ℝ := ((k : ℝ) + 1)⁻¹
    have htk : 0 < tk := by positivity
    let sec (x : sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam)
        (t : {t : ℝ // 0 < t}) : EReal :=
      ((Real.sqrt |x.1 + t.1 • u| : EReal) - (lam : EReal)) / (t.1 : EReal)
    rw [levelAsymptoticFunction_apply]
    refine le_trans ?_ (le_iSup₂ (f := sec) ⟨x₀, hx₀_mem⟩ ⟨tk, htk⟩)
    dsimp only [sec]; rw [← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff, smul_eq_mul]
    have habs_k : |x₀ + tk * u| = lam ^ 2 + tk * |u| := by
      dsimp [x₀]; split_ifs with hu0
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 hu.symm
        rw [abs_of_pos hu_pos, abs_of_pos (by positivity)]
      · have hu_neg : u < 0 := not_le.mp hu0
        rw [abs_of_neg hu_neg, show -(lam ^ 2) + tk * u = -(lam ^ 2 + tk * (-u)) by ring,
          abs_neg, abs_of_pos (by nlinarith [sq_pos_of_pos hlam])]
    rw [habs_k]; apply le_of_eq
    have hden : 0 < Real.sqrt (lam ^ 2 + tk * |u|) + lam :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hlam
    rw [div_eq_div_iff hden.ne' htk.ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ lam ^ 2 + tk * |u| by positivity)]

/-- Whenever $\mathrm{lev}(\sqrt{\lvert \cdot \rvert}, \lambda)$ is nonempty, the level-indexed
asymptotic function is strictly positive in every nonzero direction. -/
theorem levelAsymptoticFunction_sqrt_abs_pos_of_ne_zero {lam : ℝ}
    (hne : (sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam).Nonempty)
    {u : ℝ} (hu : u ≠ 0) :
    0 < levelAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam u := by
  rcases eq_or_lt_of_le (nonempty_sublevelSet_sqrt_abs_iff.mp hne) with rfl | hpos
  · rw [levelAsymptoticFunction_sqrt_abs_zero_of_ne_zero hu]; exact EReal.zero_lt_top
  · rw [levelAsymptoticFunction_sqrt_abs_of_pos hpos hu]
    exact EReal.coe_pos.mpr (div_pos (abs_pos.mpr hu) (mul_pos zero_lt_two hpos))

/-- Whenever $\mathrm{lev}(\sqrt{\lvert \cdot \rvert}, \lambda)$ is nonempty, the level-indexed
horizon kernel equals `{0}`. -/
theorem levelHorizonKernel_sqrt_abs {lam : ℝ}
    (hne : (sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam).Nonempty) :
    levelHorizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam = {0} := by
  ext u; rw [mem_levelHorizonKernel_iff, mem_singleton_iff]
  by_cases hu : u = 0
  · subst hu; refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    rw [levelAsymptoticFunction_apply]; refine iSup_le fun x ↦ iSup_le fun t ↦ ?_
    have hx : Real.sqrt |x.1| ≤ lam := by simpa using x.2
    rw [smul_zero, add_zero, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) t.2.le
  · exact ⟨fun hle ↦ False.elim (not_lt_of_ge hle
      (levelAsymptoticFunction_sqrt_abs_pos_of_ne_zero hne hu)), fun h0 ↦ False.elim (hu h0)⟩

/-- On $X = \mathbb{R}$, the asymptotic cone intersected with the level-indexed horizon kernel of
$x \mapsto \sqrt{\lvert x \rvert}$ is `{0}` for every nonempty sublevel height `lam`. -/
theorem asymptoticCone_univ_inter_levelHorizonKernel_sqrt_abs {lam : ℝ}
    (hne : (sublevelSet (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam).Nonempty) :
    asymptoticCone ℝ (Set.univ : Set ℝ) ∩
      levelHorizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) lam = {0} := by
  rw [asymptoticCone_univ_real, levelHorizonKernel_sqrt_abs hne, univ_inter]

/-- At `lam = 0` and `u = 1`, the level-indexed asymptotic value of
$x \mapsto \sqrt{\lvert x \rvert}$ is `⊤`, exceeding `2`. -/
theorem not_levelAsymptoticFunction_sqrt_abs_zero_one_le_two :
    ¬ levelAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) 0 1 ≤ 2 := by
  rw [levelAsymptoticFunction_sqrt_abs_zero_of_ne_zero one_ne_zero]
  exact not_le_of_gt (EReal.coe_lt_top (2 : ℝ))

/-- At `lam = 1` and `u = 5`, the level-indexed asymptotic value of
$x \mapsto \sqrt{\lvert x \rvert}$ equals `5 / 2`, exceeding `2`. -/
theorem not_levelAsymptoticFunction_sqrt_abs_one_five_le_two :
    ¬ levelAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) 1 5 ≤ 2 := by
  rw [levelAsymptoticFunction_sqrt_abs_of_pos zero_lt_one (by norm_num : (5 : ℝ) ≠ 0)]
  change ¬ (((|(5 : ℝ)| / (2 * 1) : ℝ) : EReal) ≤ ((2 : ℝ) : EReal))
  rw [EReal.coe_le_coe_iff]; norm_num

end SqrtAbsBenchmark

/-! ### Constrained Indicator and Unconstrained Non-Robust Quasiconvex Counterexamples -/

section QuasiconvexCounterexamples

/-- Closed unbounded convex nonnegative halfline `{x | 0 ≤ x 0}` in `EuclideanSpace ℝ (Fin 1)`. -/
def nonnegHalflineSet : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
theorem nonnegHalflineSet_def :
    nonnegHalflineSet = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by rfl
@[simp, grind =] theorem mem_nonnegHalflineSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ nonnegHalflineSet ↔ 0 ≤ x 0 := Iff.rfl

/-- The nonnegative halfline `nonnegHalflineSet` is closed. -/
theorem isClosed_nonnegHalflineSet : IsClosed nonnegHalflineSet :=
  isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)

/-- The nonnegative halfline `nonnegHalflineSet` is nonempty. -/
theorem nonnegHalflineSet_nonempty : nonnegHalflineSet.Nonempty := ⟨0, by simp⟩

/-- The nonnegative halfline `nonnegHalflineSet` is unbounded. -/
theorem not_isBounded_nonnegHalflineSet : ¬ Bornology.IsBounded nonnegHalflineSet := by
  intro hbdd
  rcases Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd with ⟨M, hM⟩
  let t : ℝ := max M 0 + 1
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have ht_pos : 0 ≤ t := by positivity
  have hle : ‖x‖ ≤ M := by simpa using hM (mem_nonnegHalflineSet_iff.mpr ht_pos)
  have ht_norm : t ≤ ‖x‖ := by
    simpa [x, Real.norm_eq_abs, abs_of_nonneg ht_pos] using PiLp.norm_apply_le x 0
  linarith [le_max_left M 0]

/-- The nonnegative halfline `nonnegHalflineSet` is convex. -/
theorem convex_nonnegHalflineSet : Convex ℝ nonnegHalflineSet := fun x hx y hy a b ha hb _ ↦ by
  simp only [mem_nonnegHalflineSet_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  positivity

/-- The asymptotic cone of `nonnegHalflineSet` equals `nonnegHalflineSet`. -/
theorem asymptoticCone_nonnegHalflineSet :
    asymptoticCone ℝ nonnegHalflineSet = nonnegHalflineSet := by
  ext d
  rw [mem_asymptoticCone_iff_of_convex_isClosed convex_nonnegHalflineSet
    isClosed_nonnegHalflineSet (by simp : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nonnegHalflineSet)]
  simp only [zero_add, mem_nonnegHalflineSet_iff, PiLp.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by simpa using h 1 zero_le_one, fun hd t ht ↦ mul_nonneg ht hd⟩

/-- Continuous scalar-to-vector quasiconvex mapping `x ↦ min (x 0) 0` vanishing on
`nonnegHalflineSet` while decreasing with slope `1` on `(-∞, 0]`. -/
def boundaryQuasiconvexObj (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![min (x 0) 0]
theorem boundaryQuasiconvexObj_def :
    boundaryQuasiconvexObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![min (x 0) 0] := by
  rfl
@[simp, grind =] theorem boundaryQuasiconvexObj_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    boundaryQuasiconvexObj x 0 = min (x 0) 0 := by rfl

/-- `boundaryQuasiconvexObj` is continuous. -/
theorem continuous_boundaryQuasiconvexObj : Continuous boundaryQuasiconvexObj := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i; exact (PiLp.continuous_apply 2 _ 0).min continuous_const

/-- `boundaryQuasiconvexObj` is orthant-quasiconvex. -/
theorem isOrthantQuasiconvex_boundaryQuasiconvexObj :
    IsOrthantQuasiconvex boundaryQuasiconvexObj := by
  refine isOrthantQuasiconvex_iff_forall_quasiconvexOn.mpr fun i ↦ ?_
  fin_cases i; rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp [smul_eq_mul]
  change min ((a • x + b • y) 0) 0 ≤ max (min (x 0) 0) (min (y 0) 0)
  rw [hlin]
  rcases le_total (x 0) (y 0) with hxy | hyx
  · have hcomb : a * x 0 + b * y 0 ≤ y 0 := by
      calc a * x 0 + b * y 0 ≤ a * y 0 + b * y 0 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) _
        _ = y 0 := by linear_combination y 0 * hab
    exact (min_le_min_right 0 hcomb).trans (le_max_right _ _)
  · have hcomb : a * x 0 + b * y 0 ≤ x 0 := by
      calc a * x 0 + b * y 0 ≤ a * x 0 + b * x 0 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hyx hb) _
        _ = x 0 := by linear_combination x 0 * hab
    exact (min_le_min_right 0 hcomb).trans (le_max_left _ _)

/-- The unconstrained $q$-horizon kernel of `boundaryQuasiconvexObj` is `{d | d 0 ≤ 0}`. -/
theorem qHorizonKernel_boundaryQuasiconvexObj :
    qHorizonKernel (fun x ↦ (boundaryQuasiconvexObj x 0 : EReal)) = {d | d 0 ≤ 0} := by
  ext d; rw [mem_qHorizonKernel_coe_iff]
  simp only [boundaryQuasiconvexObj_apply_zero, mem_ofPred_eq]
  constructor
  · intro hd; by_contra hpos; rw [not_le] at hpos
    have hstep := hd (WithLp.toLp 2 ![-d 0]) 1 one_pos
    simp only [one_smul, PiLp.add_apply, Matrix.cons_val_zero, neg_add_cancel, min_self] at hstep
    rw [min_eq_left (by linarith : -d 0 ≤ 0)] at hstep; linarith
  · intro hd x t ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact min_le_min_right 0 (by nlinarith)

/-- On `nonnegHalflineSet`, the asymptotic cone meets the $q$-horizon kernel of
`boundaryQuasiconvexObj` only at `0`. -/
theorem asymptoticCone_inter_qHorizonKernel_boundaryQuasiconvexObj :
    asymptoticCone ℝ nonnegHalflineSet ∩
      (⋃ i : Fin 1, qHorizonKernel (fun x ↦ (boundaryQuasiconvexObj x i : EReal))) = {0} := by
  rw [asymptoticCone_nonnegHalflineSet]; ext d
  simp only [mem_inter_iff, mem_nonnegHalflineSet_iff, mem_iUnion, Fin.exists_fin_one,
    qHorizonKernel_boundaryQuasiconvexObj, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  ext i; fin_cases i; simpa using le_antisymm h2 h1

/-- Every point of `nonnegHalflineSet` is a weak Pareto solution of `boundaryQuasiconvexObj` on
`nonnegHalflineSet`. -/
theorem weakParetoSolSet_boundaryQuasiconvexObj :
    weakParetoSolSet nonnegHalflineSet boundaryQuasiconvexObj = nonnegHalflineSet := by
  ext x; refine ⟨fun hx ↦ weakParetoSolSet_subset _ _ hx, fun hx ↦ ?_⟩
  refine mem_weakParetoSolSet_iff_exists_le.mpr ⟨hx, fun y hy ↦ ⟨0, ?_⟩⟩
  simp [min_eq_right (mem_nonnegHalflineSet_iff.mp hx),
    min_eq_right (mem_nonnegHalflineSet_iff.mp hy)]

/-- The weak Pareto solution set of `boundaryQuasiconvexObj` on `nonnegHalflineSet` is not
compact, even though `asymptoticCone ℝ nonnegHalflineSet ∩ qHorizonKernel ... = {0}`. -/
theorem not_isCompact_weakParetoSolSet_boundaryQuasiconvexObj :
    ¬ IsCompact (weakParetoSolSet nonnegHalflineSet boundaryQuasiconvexObj) := by
  rw [weakParetoSolSet_boundaryQuasiconvexObj]
  exact fun hcpct ↦ not_isBounded_nonnegHalflineSet hcpct.isBounded

/-- Indicator-restricted extended-real potential of `boundaryQuasiconvexObj` on
`nonnegHalflineSet`, equal to `(boundaryQuasiconvexObj x 0 : EReal)` for `x ∈ nonnegHalflineSet`
and `⊤` outside `nonnegHalflineSet`. -/
noncomputable def boundaryIndicatorPot (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  if 0 ≤ x 0 then (boundaryQuasiconvexObj x 0 : EReal) else ⊤
theorem boundaryIndicatorPot_def (x : EuclideanSpace ℝ (Fin 1)) :
    boundaryIndicatorPot x = if 0 ≤ x 0 then (boundaryQuasiconvexObj x 0 : EReal) else ⊤ := by rfl
private lemma boundaryIndicatorPot_of_mem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ nonnegHalflineSet) :
    boundaryIndicatorPot x = (boundaryQuasiconvexObj x 0 : EReal) := by
  rw [boundaryIndicatorPot_def]; split_ifs with h
  · rfl
  · exact False.elim (h (mem_nonnegHalflineSet_iff.mp hx))

/-- Along the unit ray `d = (1) ∈ asymptoticCone ℝ nonnegHalflineSet`, the indicator-restricted
$q$-asymptotic value `qAsymptoticFunction boundaryIndicatorPot d` is `0`, whereas the
unconstrained $q$-asymptotic value is at least `1`. -/
theorem qAsymptoticFunction_indicator_boundaryQuasiconvexObj_unit :
    WithLp.toLp 2 ![1] ∈ asymptoticCone ℝ nonnegHalflineSet ∧
      qAsymptoticFunction boundaryIndicatorPot (WithLp.toLp 2 ![1]) = 0 ∧
        1 ≤ qAsymptoticFunction (fun x ↦ (boundaryQuasiconvexObj x 0 : EReal))
          (WithLp.toLp 2 ![1]) := by
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨by rw [asymptoticCone_nonnegHalflineSet]; simp, ?_, ?_⟩
  · have hprop : IsProperPotential boundaryIndicatorPot := isProperPotential_iff.mpr
      ⟨fun x ↦ by rw [boundaryIndicatorPot_def]; split_ifs <;> simp, 0,
        by rw [boundaryIndicatorPot_of_mem (by simp)]; exact EReal.coe_ne_top _⟩
    rw [qAsymptoticFunction_apply]
    have : Nonempty (effectiveDomain boundaryIndicatorPot) :=
      hprop.effectiveDomain_nonempty.to_subtype
    have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
    have hzero : ∀ (x : effectiveDomain boundaryIndicatorPot) (t : {t : ℝ // 0 < t}),
        (boundaryIndicatorPot (x.1 + t.1 • d) - boundaryIndicatorPot x.1) / (t.1 : EReal) = 0 :=
      fun x t ↦ by
        have hx_nn : 0 ≤ x.1 0 := by
          by_contra hnot
          have htop : boundaryIndicatorPot x.1 = ⊤ := by
            rw [boundaryIndicatorPot_def]; split_ifs; rfl
          exact (mem_effectiveDomain_iff.mp x.2).ne htop
        have hxt_nn : 0 ≤ (x.1 + t.1 • d) 0 := by
          simp only [d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            mul_one]
          linarith [t.2]
        rw [boundaryIndicatorPot_of_mem (mem_nonnegHalflineSet_iff.mpr hxt_nn),
          boundaryIndicatorPot_of_mem (mem_nonnegHalflineSet_iff.mpr hx_nn),
          boundaryQuasiconvexObj_apply_zero, boundaryQuasiconvexObj_apply_zero,
          min_eq_right hxt_nn, min_eq_right hx_nn]
        simp
    rw [iSup_congr fun x ↦ iSup_congr fun t ↦ hzero x t, iSup_const, iSup_const]
  · rw [qAsymptoticFunction_coe]
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    refine le_trans ?_ (le_iSup₂ (f := fun (x : EuclideanSpace ℝ (Fin 1)) (t : {t : ℝ // 0 < t}) ↦
      (((boundaryQuasiconvexObj (x + t.1 • d) 0 - boundaryQuasiconvexObj x 0) / t.1 : ℝ) : EReal))
      x₀ ⟨1, zero_lt_one⟩)
    simp [x₀, d]

/-- Continuous piecewise-linear scalar quasiconvex function constant equal to `0` on `(-∞, 0]`,
decreasing to `-1` on `[0, 1]`, and growing linearly as `t - 2` on `[1, +∞)`. -/
noncomputable def tentQuasiconvex (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -t else t - 2
theorem tentQuasiconvex_def (t : ℝ) :
    tentQuasiconvex t = if t ≤ 0 then 0 else if t ≤ 1 then -t else t - 2 := by rfl

/-- Representation of `tentQuasiconvex` as `max (min (-t) 0) (t - 2)`. -/
theorem tentQuasiconvex_eq_max_min (t : ℝ) :
    tentQuasiconvex t = max (min (-t) 0) (t - 2) := by
  rw [tentQuasiconvex_def]; split_ifs with ht0 ht1
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- `tentQuasiconvex` is continuous on `ℝ`. -/
theorem continuous_tentQuasiconvex : Continuous tentQuasiconvex := by
  rw [funext tentQuasiconvex_eq_max_min]
  exact (continuous_id.neg.min continuous_const).max (continuous_id.sub continuous_const)

/-- `tentQuasiconvex` is quasiconvex on `ℝ`. -/
theorem quasiconvexOn_tentQuasiconvex : QuasiconvexOn ℝ Set.univ tentQuasiconvex := by
  intro r
  have hsub : {t ∈ (Set.univ : Set ℝ) | tentQuasiconvex t ≤ r} =
      if r < 0 then Set.Icc (-r) (r + 2) else Set.Iic (r + 2) := by
    ext t; simp only [mem_univ, true_and, tentQuasiconvex_eq_max_min, max_le_iff, min_le_iff,
      mem_ofPred_eq]
    split_ifs with hr
    · simp only [mem_Icc]
      exact ⟨fun ⟨h12, h3⟩ ↦ ⟨by rcases h12 with h1 | h2 <;> linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inl (by linarith), by linarith⟩⟩
    · simp only [mem_Iic]
      exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun h ↦ ⟨Or.inr (not_lt.mp hr), by linarith⟩⟩
  rw [hsub]; split_ifs
  · exact convex_Icc (-r) (r + 2)
  · exact convex_Iic (r + 2)

private lemma qHorizonKernel_tentQuasiconvex_shift (c : ℝ) :
    qHorizonKernel (fun x : EuclideanSpace ℝ (Fin 1) ↦ (tentQuasiconvex (x 0 - c) : EReal)) =
      {0} := by
  ext d; rw [mem_qHorizonKernel_coe_iff, mem_singleton_iff]
  constructor
  · intro hd; by_contra hd0
    have hd0_ne : d 0 ≠ 0 := fun h ↦ hd0 (by ext i; fin_cases i; simpa using h)
    rcases lt_trichotomy (d 0) 0 with hneg | hzero | hpos
    · let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c + 1]
      have ht : 0 < (-d 0)⁻¹ := inv_pos.mpr (neg_pos.mpr hneg)
      have hstep := hd x (-d 0)⁻¹ ht
      have hx0 : x 0 - c = 1 := by simp [x]
      have hxt0 : (x + (-d 0)⁻¹ • d) 0 - c = 0 := by
        simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        have hmul : (-d 0)⁻¹ * d 0 = -1 := by field_simp [hd0_ne]
        linarith
      rw [hx0, hxt0, tentQuasiconvex_eq_max_min, tentQuasiconvex_eq_max_min] at hstep
      norm_num at hstep
    · exact hd0_ne hzero
    · let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c + 2]
      have hstep := hd x 1 one_pos
      have hx0 : x 0 - c = 2 := by simp [x]
      have hxt0 : (x + (1 : ℝ) • d) 0 - c = 2 + d 0 := by
        simp only [x, one_smul, PiLp.add_apply, Matrix.cons_val_zero]; ring
      rw [hx0, hxt0, tentQuasiconvex_eq_max_min, tentQuasiconvex_eq_max_min,
        min_eq_left (by linarith : -(2 + d 0) ≤ 0),
        max_eq_right (by linarith : -(2 + d 0) ≤ 2 + d 0 - 2)] at hstep
      norm_num at hstep; linarith
  · rintro rfl _ _ _; simp

/-- Bi-objective unconstrained quasiconvex mapping
`x ↦ (tentQuasiconvex (x 0), tentQuasiconvex (x 0 - 3))` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def shiftedTentObj (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![tentQuasiconvex (x 0), tentQuasiconvex (x 0 - 3)]
theorem shiftedTentObj_def :
    shiftedTentObj = fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 ![tentQuasiconvex (x 0), tentQuasiconvex (x 0 - 3)] := by rfl
@[simp, grind =] theorem shiftedTentObj_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    shiftedTentObj x 0 = tentQuasiconvex (x 0) := by rfl
@[simp, grind =] theorem shiftedTentObj_apply_one (x : EuclideanSpace ℝ (Fin 1)) :
    shiftedTentObj x 1 = tentQuasiconvex (x 0 - 3) := by rfl

/-- `shiftedTentObj` is continuous. -/
theorem continuous_shiftedTentObj : Continuous shiftedTentObj := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_tentQuasiconvex.comp (PiLp.continuous_apply 2 _ 0)
  · exact continuous_tentQuasiconvex.comp ((PiLp.continuous_apply 2 _ 0).sub continuous_const)

/-- `shiftedTentObj` is orthant-quasiconvex. -/
theorem isOrthantQuasiconvex_shiftedTentObj : IsOrthantQuasiconvex shiftedTentObj := by
  refine isOrthantQuasiconvex_iff_forall_quasiconvexOn.mpr fun i ↦ ?_
  have hqc_shift (c : ℝ) : QuasiconvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ tentQuasiconvex (x 0 - c)) := by
    rw [quasiconvexOn_iff_le_max]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hqc := (quasiconvexOn_iff_le_max.mp quasiconvexOn_tentQuasiconvex).2
      (mem_univ (x 0 - c)) (mem_univ (y 0 - c)) ha hb hab
    have hlin : (a • x + b • y) 0 - c = a • (x 0 - c) + b • (y 0 - c) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination c * hab
    rwa [hlin]
  fin_cases i
  · simpa using hqc_shift 0
  · simpa using hqc_shift 3

/-- On `Set.univ`, the asymptotic cone meets the union of the coordinate $q$-horizon kernels of
`shiftedTentObj` only at `0`. -/
theorem asymptoticCone_univ_inter_qHorizonKernel_shiftedTentObj :
    asymptoticCone ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∩
      (⋃ i : Fin 2, qHorizonKernel (fun x ↦ (shiftedTentObj x i : EReal))) = {0} := by
  have h0 : qHorizonKernel (fun x ↦ (shiftedTentObj x 0 : EReal)) = {0} := by
    simpa using qHorizonKernel_tentQuasiconvex_shift 0
  have h1 : qHorizonKernel (fun x ↦ (shiftedTentObj x 1 : EReal)) = {0} :=
    qHorizonKernel_tentQuasiconvex_shift 3
  ext d; simp only [mem_inter_iff, mem_iUnion, Fin.exists_fin_two, h0, h1, or_self,
    mem_singleton_iff]
  refine ⟨fun ⟨_, hd⟩ ↦ hd, ?_⟩
  rintro rfl
  exact ⟨zero_mem_asymptoticCone.mpr ⟨0, mem_univ 0⟩, rfl⟩

/-- The entire nonpositive halfline `{x | x 0 ≤ 0}` consists of weak Pareto solutions of
`shiftedTentObj` on `Set.univ`. -/
theorem nonposHalfline_subset_weakParetoSolSet_shiftedTentObj :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 0} ⊆ weakParetoSolSet Set.univ shiftedTentObj := by
  intro x hx; rw [mem_ofPred_eq] at hx
  have hx0 : tentQuasiconvex (x 0) = 0 := by
    rw [tentQuasiconvex_eq_max_min, min_eq_right (by linarith), max_eq_left (by linarith)]
  have hx1 : tentQuasiconvex (x 0 - 3) = 0 := by
    rw [tentQuasiconvex_eq_max_min, min_eq_right (by linarith), max_eq_left (by linarith)]
  refine mem_weakParetoSolSet_iff_forall_not_lt.mpr ⟨mem_univ x, fun y _ hlt ↦ ?_⟩
  have hy0 := hlt 0; have hy1 := hlt 1
  simp only [shiftedTentObj_apply_zero, shiftedTentObj_apply_one, hx0, hx1,
    tentQuasiconvex_eq_max_min, max_lt_iff] at hy0 hy1
  rcases lt_or_ge (-(y 0 - 3)) 0 with hneg | hnn
  · linarith [hy0.2]
  · rw [min_eq_right hnn] at hy1; exact lt_irrefl 0 hy1.1

/-- Despite satisfying the unconstrained $q$-horizon-kernel condition, the weak Pareto solution
set of `shiftedTentObj` on `Set.univ` is not compact. -/
theorem not_isCompact_weakParetoSolSet_shiftedTentObj :
    ¬ IsCompact (weakParetoSolSet Set.univ shiftedTentObj) := by
  intro hcpct
  have hbdd := hcpct.isBounded.subset nonposHalfline_subset_weakParetoSolSet_shiftedTentObj
  rcases Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd with ⟨M, hM⟩
  let s : ℝ := max M 0 + 1
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-s]
  have hs_pos : 0 ≤ s := by positivity
  have hle : ‖x‖ ≤ M := by
    simpa using hM (mem_ofPred_eq.mpr (show (-s : ℝ) ≤ 0 by linarith))
  have hs_norm : s ≤ ‖x‖ := by
    simpa [x, Real.norm_eq_abs, abs_of_nonneg hs_pos] using PiLp.norm_apply_le x 0
  linarith [le_max_left M 0]

end QuasiconvexCounterexamples

/-! ### Robustly Quasiconvex Compactness Characterization -/

section RobustCompactness
variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Each coordinate of an $\alpha$-robustly orthant-quasiconvex vector mapping is an
$\alpha$-robustly quasiconvex scalar potential. -/
theorem IsOrthantRobustlyQuasiconvex.isRobustlyQuasiconvex_coord {α : ℝ}
    (hf : IsOrthantRobustlyQuasiconvex α f) (i : Fin m) :
    IsRobustlyQuasiconvex α (fun x ↦ (f x i : EReal)) := by
  refine isRobustlyQuasiconvex_iff.mpr fun v hv r ↦ ?_
  have hqc := isOrthantRobustlyQuasiconvex_iff_forall_quasiconvexOn.mp hf i v hv
  simpa [EReal.coe_add] using
    (forall_convex_sublevelSet_coe_iff_quasiconvexOn (fun x ↦ f x i + inner ℝ v x)).mpr hqc r

/-- For a componentwise lower semicontinuous $\alpha$-robustly orthant-quasiconvex mapping
($\alpha > 0$), each coordinate $q$-horizon kernel coincides with its Auslender–Teboulle horizon
kernel. -/
theorem qHorizonKernel_coord_eq_horizonKernel_of_isOrthantRobustlyQuasiconvex {α : ℝ} (hα : 0 < α)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hf_rob : IsOrthantRobustlyQuasiconvex α f) (i : Fin m) :
    qHorizonKernel (fun x ↦ (f x i : EReal)) = horizonKernel (fun x ↦ (f x i : EReal)) :=
  qHorizonKernel_coe_eq_horizonKernel_of_isRobustlyQuasiconvex hα (hf_lsc i)
    (hf_rob.isRobustlyQuasiconvex_coord i)

/-- Subtracting a linear perturbation `u` from an $\alpha$-robustly orthant-quasiconvex mapping
preserves $(\alpha - \lVert u \rVert)$-robust orthant quasiconvexity. -/
theorem isOrthantRobustlyQuasiconvex_perturbedObj {α : ℝ}
    (hf : IsOrthantRobustlyQuasiconvex α f) (u : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsOrthantRobustlyQuasiconvex (α - ‖u‖) (perturbedObj f u) := by
  refine isOrthantRobustlyQuasiconvex_iff.mpr fun v hv ↦ ?_
  have hqc := isOrthantRobustlyQuasiconvex_iff.mp hf (v - u)
    (lt_of_le_of_lt (norm_sub_le v u) (by linarith))
  have heq : (fun x ↦ f x + linearPerturbTerm (v - u) x) =
      fun x ↦ perturbedObj f u x + linearPerturbTerm v x := by
    ext x i
    simp only [PiLp.add_apply, perturbedObj_apply, linearPerturbTerm_apply, Pi.sub_apply,
      inner_sub_left]
    ring
  rwa [heq] at hqc

private lemma not_mem_outside_ray_of_isBounded {S : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded S) (x₀ : EuclideanSpace ℝ (Fin n)) {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ≠ 0) (hray : ∀ t : ℝ, 0 < t → x₀ + t • d ∈ S) : False := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rcases Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd with ⟨M, hM⟩
  let t : ℝ := (max M 0 + ‖x₀‖ + 1) / ‖d‖
  have ht_pos : 0 < t := div_pos (by positivity) hd_pos
  have hmem : ‖x₀ + t • d‖ ≤ M := by simpa using hM (hray t ht_pos)
  have hrev : t * ‖d‖ ≤ ‖x₀ + t • d‖ + ‖x₀‖ := by
    calc t * ‖d‖ = ‖(x₀ + t • d) - x₀‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ ‖x₀ + t • d‖ + ‖x₀‖ := norm_sub_le _ _
  linarith [div_mul_cancel₀ (max M 0 + ‖x₀‖ + 1) hd_pos.ne', le_max_left M 0]

private lemma inter_iInter_qHorizonKernel_subset_zero
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hSol_ne : (weakParetoSolSet X f).Nonempty)
    (hSol_bdd : Bornology.IsBounded (weakParetoSolSet X f)) :
    asymptoticCone ℝ X ∩ (⋂ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) ⊆ {0} := by
  rintro u ⟨huX, huK⟩; rw [mem_singleton_iff]; by_contra hu0
  rcases hSol_ne with ⟨xHat, hxHat⟩
  have hxHatX : xHat ∈ X := weakParetoSolSet_subset X f hxHat
  refine not_mem_outside_ray_of_isBounded hSol_bdd xHat hu0 fun t ht ↦ ?_
  refine mem_weakParetoSolSet_iff_exists_le.mpr
    ⟨(mem_asymptoticCone_iff_of_convex_isClosed hX_conv hX_cl hxHatX).mp huX t ht.le,
      fun y hy ↦ ?_⟩
  rcases (mem_weakParetoSolSet_iff_exists_le.mp hxHat).2 y hy with ⟨i, hi⟩
  exact ⟨i, (mem_qHorizonKernel_coe_iff.mp (mem_iInter.mp huK i) xHat t ht).trans hi⟩

private lemma exists_tendsto_sphere_of_pos_norm {zSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {rSeq : ℕ → ℝ} (hr_pos : ∀ k, 0 < rSeq k) (hr_norm : ∀ k, ‖zSeq k‖ = rSeq k) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ (∀ k, ‖(rSeq k)⁻¹ • zSeq k‖ = 1) ∧
        Tendsto (fun k ↦ (rSeq (φ k))⁻¹ • zSeq (φ k)) atTop (𝓝 u) := by
  have hnorm : ∀ k, ‖(rSeq k)⁻¹ • zSeq k‖ = 1 := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le), hr_norm k,
      inv_mul_cancel₀ (hr_pos k).ne']
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact
      (fun k ↦ mem_sphere_zero_iff_norm.mpr (hnorm k)) with ⟨u, hu, φ, hφ, hlim⟩
  exact ⟨u, hu, φ, hφ, hnorm, hlim⟩

private lemma mem_horizonKernel_of_seq_le_const {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {tSeq : ℕ → ℝ} {dSeq : ℕ → EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (ht_pos : ∀ k, 0 < tSeq k) (ht_tend : Tendsto tSeq atTop atTop)
    (hd_tend : Tendsto dSeq atTop (𝓝 d)) (hle : ∀ k, g (tSeq k • dSeq k) ≤ C) :
    d ∈ horizonKernel (fun x ↦ (g x : EReal)) := by
  refine mem_horizonKernel_iff.mpr ((asymptoticFunction_le_liminf _ ht_tend hd_tend).trans ?_)
  have hq : ∀ k : ℕ, ((g (tSeq k • dSeq k) : EReal) / (tSeq k : EReal)) ≤
      (((C * (tSeq k)⁻¹ : ℝ)) : EReal) := fun k ↦ by
    rw [← EReal.coe_div, EReal.coe_le_coe_iff, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hle k) (inv_nonneg.mpr (ht_pos k).le)
  have hz : Tendsto (fun k ↦ (((C * (tSeq k)⁻¹ : ℝ)) : EReal)) atTop (𝓝 (0 : EReal)) :=
    EReal.tendsto_coe.mpr <| by simpa using ht_tend.inv_tendsto_atTop.const_mul C
  exact (liminf_le_liminf (Eventually.of_forall hq)).trans hz.liminf_eq.le

private lemma exists_strict_improve_of_robust_quasiconvex {S : Finset (Fin m)}
    {α : ℝ} (hα : 0 < α) (hf_rob : IsOrthantRobustlyQuasiconvex α f)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_conv : Convex ℝ C)
    {z y : EuclideanSpace ℝ (Fin n)} (hz : z ∈ C) (hy : y ∈ C) (hyz : y ≠ z)
    (hlt : ∀ j ∈ S, f y j < f z j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z' ∈ C, ‖z' - z‖ < δ ∧ ∀ j ∈ S, f z' j < f z j := by
  have hd_pos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  let θ : ℝ := min (1 / 2 : ℝ) (δ / (2 * ‖y - z‖))
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos hδ (mul_pos zero_lt_two hd_pos))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  let z' : EuclideanSpace ℝ (Fin n) := (1 - θ) • z + θ • y
  have hz'_eq : z' = z + θ • (y - z) := by dsimp [z']; rw [sub_smul, one_smul, smul_sub]; abel
  refine ⟨z', hC_conv hz hy (by linarith) hθ_pos.le (sub_add_cancel 1 θ), ?_, fun j hj ↦ ?_⟩
  · rw [hz'_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ_pos.le]
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp (min_le_right (1 / 2) _ : θ ≤ _)]
  · let γ : ℝ := min (α / 2) ((f z j - f y j) / (2 * ‖y - z‖))
    have hγ_pos : 0 < γ :=
      lt_min (half_pos hα) (div_pos (sub_pos.mpr (hlt j hj)) (mul_pos zero_lt_two hd_pos))
    let u : EuclideanSpace ℝ (Fin n) := (γ / ‖y - z‖) • (y - z)
    have hu_ball : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) α := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hγ_pos.le hd_pos.le), div_mul_cancel₀ γ hd_pos.ne']
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hα)
    have hqc := isOrthantRobustlyQuasiconvex_iff_forall_quasiconvexOn.mp hf_rob j u hu_ball
    have hstep := (quasiconvexOn_iff_le_max.mp hqc).2 (mem_univ z) (mem_univ y)
      (by linarith : 0 ≤ 1 - θ) hθ_pos.le (sub_add_cancel 1 θ)
    have hu_self : inner ℝ u (y - z) = γ * ‖y - z‖ := by
      dsimp [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']
    have hy_le : f y j + inner ℝ u y ≤ f z j + inner ℝ u z := by
      have hdiff : inner ℝ u y - inner ℝ u z = γ * ‖y - z‖ := by rw [← inner_sub_right, hu_self]
      have hγ_le : γ ≤ (f z j - f y j) / (2 * ‖y - z‖) := min_le_right _ _
      have h1 := (le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp hγ_le
      have h2 : γ * (2 * ‖y - z‖) = 2 * (γ * ‖y - z‖) := by ring
      linarith [mul_pos hγ_pos hd_pos]
    have hin_z' : inner ℝ u z' = inner ℝ u z + θ * (γ * ‖y - z‖) := by
      rw [hz'_eq, inner_add_right, real_inner_smul_right, hu_self]
    change f z' j + inner ℝ u z' ≤ max (f z j + inner ℝ u z) (f y j + inner ℝ u y) at hstep
    rw [max_eq_left hy_le, hin_z'] at hstep
    linarith [mul_pos hθ_pos (mul_pos hγ_pos hd_pos)]

/-- Under convexity and closedness of `X`, componentwise lower semicontinuity, and $\alpha$-robust
orthant quasiconvexity ($\alpha > 0$), the weak Pareto solution set is nonempty and compact if and
only if the asymptotic cone of `X` meets the union of the coordinate $q$-horizon kernels only at
`0`. -/
theorem weakParetoSolSet_nonempty_and_isCompact_iff_qHorizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) {α : ℝ} (hα : 0 < α)
    (hf_rob : IsOrthantRobustlyQuasiconvex α f) :
    ((weakParetoSolSet X f).Nonempty ∧ IsCompact (weakParetoSolSet X f)) ↔
      asymptoticCone ℝ X ∩ (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) = {0} := by
  have hkern_eq : (⋃ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal))) =
      ⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal)) :=
    iUnion_congr fun i ↦
      qHorizonKernel_coord_eq_horizonKernel_of_isOrthantRobustlyQuasiconvex hα hf_lsc hf_rob i
  constructor
  · rintro ⟨hSol_ne, hSol_cpct⟩
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr hX_ne,
      mem_iUnion.mpr ⟨(0 : Fin m), zero_mem_qHorizonKernel _⟩⟩)
    rintro d ⟨hdX, hdU⟩; rw [mem_singleton_iff]; by_contra hd0
    rcases mem_iUnion.mp hdU with ⟨i₀, hdi₀⟩
    by_cases hmin_ex : ∃ xStar ∈ X, IsMinOn (fun z ↦ f z i₀) X xStar
    · rcases hmin_ex with ⟨xStar, hxStarX, hxStar_min⟩
      refine not_mem_outside_ray_of_isBounded hSol_cpct.isBounded xStar hd0 fun t ht ↦ ?_
      refine mem_weakParetoSolSet_iff_exists_le.mpr
        ⟨(mem_asymptoticCone_iff_of_convex_isClosed hX_conv hX_cl hxStarX).mp hdX t ht.le,
          fun y hy ↦ ⟨i₀, (mem_qHorizonKernel_coe_iff.mp hdi₀ xStar t ht).trans (hxStar_min hy)⟩⟩
    · classical
      let S : Finset (Fin m) := Finset.univ.erase i₀
      have hS_ne : S.Nonempty := by
        by_contra hS_emp; rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
        rcases hSol_ne with ⟨xHat, hxHat⟩
        refine hmin_ex ⟨xHat, weakParetoSolSet_subset X f hxHat, fun y hy ↦ ?_⟩
        rcases (mem_weakParetoSolSet_iff_exists_le.mp hxHat).2 y hy with ⟨j, hj⟩
        by_cases hji : j = i₀
        · exact hji ▸ hj
        · exact False.elim (Finset.notMem_empty j
            (hS_emp ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      obtain ⟨xHat, hxHatW, hxHat_min⟩ := LowerSemicontinuousOn.exists_isMinOn hSol_ne hSol_cpct
        ((hf_lsc i₀).lowerSemicontinuousOn _)
      have hnot_min : ¬ IsMinOn (fun z ↦ f z i₀) X xHat := fun hm ↦
        hmin_ex ⟨xHat, weakParetoSolSet_subset X f hxHatW, hm⟩
      simp only [IsMinOn, IsMinFilter, eventually_principal, not_forall, not_le] at hnot_min
      rcases hnot_min with ⟨w₁, hw₁X, hw₁_lt⟩
      let C₁ : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ X | f z i₀ ≤ f w₁ i₀}
      have hC₁_cl : IsClosed C₁ := hX_cl.inter ((hf_lsc i₀).isClosed_preimage (f w₁ i₀))
      have hC₁_conv : Convex ℝ C₁ := by
        rw [show C₁ = X ∩ {z ∈ Set.univ | f z i₀ ≤ f w₁ i₀} by ext; simp [C₁]]
        exact hX_conv.inter (isOrthantQuasiconvex_iff_forall_quasiconvexOn.mp
          (hf_rob.isOrthantQuasiconvex hα) i₀ (f w₁ i₀))
      have hno_eff : ∀ z ∈ C₁, ∃ y ∈ C₁, ∀ j ∈ S, f y j < f z j := fun z hzC₁ ↦ by
        by_contra hno; push Not at hno
        have hzW : z ∈ weakParetoSolSet X f :=
          mem_weakParetoSolSet_iff_forall_not_lt.mpr ⟨hzC₁.1, fun y hyX hlt ↦
            let ⟨j, _, hjle⟩ := hno y ⟨hyX, (hlt i₀).le.trans hzC₁.2⟩; not_lt_of_ge hjle (hlt j)⟩
        have h1 : f xHat i₀ ≤ f z i₀ := hxHat_min hzW
        have h2 : f z i₀ ≤ f w₁ i₀ := hzC₁.2
        linarith
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ S.sup' hS_ne (fun j ↦ f z j - f w₁ j)
      have hg_lsc : LowerSemicontinuous g := by
        rw [lowerSemicontinuous_iff_isClosed_preimage]; intro r
        have hpre : g ⁻¹' Iic r = ⋂ j ∈ S, (fun z ↦ f z j) ⁻¹' Iic (r + f w₁ j) := by
          ext z; simp only [g, mem_preimage, mem_Iic, Finset.sup'_le_iff, mem_iInter,
            sub_le_iff_le_add]
        rw [hpre]; exact isClosed_biInter fun j _ ↦ (hf_lsc j).isClosed_preimage (r + f w₁ j)
      let RSeq : ℕ → ℝ := fun k ↦ ‖w₁‖ + (k : ℝ) + 1
      have hw₁K : ∀ k : ℕ, w₁ ∈ C₁ ∩ Metric.closedBall 0 (RSeq k) := fun k ↦ ⟨⟨hw₁X, le_rfl⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]; dsimp [RSeq]
        linarith [Nat.cast_nonneg (α := ℝ) k]⟩
      choose zSeq hzK hz_min using fun k : ℕ ↦ LowerSemicontinuousOn.exists_isMinOn ⟨w₁, hw₁K k⟩
        ((isCompact_closedBall 0 (RSeq k)).inter_left hC₁_cl) (hg_lsc.lowerSemicontinuousOn _)
      have hz_norm : ∀ k : ℕ, ‖zSeq k‖ = RSeq k := fun k ↦ by
        refine le_antisymm (by simpa using (hzK k).2) ?_; by_contra hlt; rw [not_le] at hlt
        rcases hno_eff (zSeq k) (hzK k).1 with ⟨y, hyC₁, hy_lt⟩
        have hyz : y ≠ zSeq k := let ⟨j₀, hj₀⟩ := hS_ne
          fun heq ↦ (ne_of_lt (hy_lt j₀ hj₀)) (congrArg (fun v ↦ f v j₀) heq)
        obtain ⟨z', hz'C₁, hz'_dist, hz'_lt⟩ := exists_strict_improve_of_robust_quasiconvex
          hα hf_rob hC₁_conv (hzK k).1 hyC₁ hyz hy_lt (sub_pos.mpr hlt)
        have hz'K : z' ∈ C₁ ∩ Metric.closedBall 0 (RSeq k) := ⟨hz'C₁, by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith [show ‖z'‖ ≤ ‖zSeq k‖ + ‖z' - zSeq k‖ by
            simpa using norm_add_le (zSeq k) (z' - zSeq k)]⟩
        exact not_lt_of_ge (hz_min k hz'K) ((Finset.sup'_lt_iff hS_ne).mpr fun j hj ↦
          lt_of_lt_of_le (sub_lt_sub_right (hz'_lt j hj) (f w₁ j))
            (Finset.le_sup' (fun l ↦ f (zSeq k) l - f w₁ l) hj))
      have hz_bound : ∀ (k : ℕ) (i : Fin m), f (zSeq k) i ≤ f w₁ i := fun k i ↦ by
        by_cases hi : i = i₀
        · exact hi ▸ (hzK k).1.2
        · have hgle : g (zSeq k) ≤ 0 := (hz_min k (hw₁K k)).trans_eq (by simp [g])
          linarith [Finset.le_sup' (fun j ↦ f (zSeq k) j - f w₁ j)
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      have hR_pos : ∀ k : ℕ, 0 < RSeq k := fun k ↦ by dsimp [RSeq]; positivity
      obtain ⟨u, hu_sph_lim, φ, hφ_mono, _, hφ_lim⟩ :=
        exists_tendsto_sphere_of_pos_norm hR_pos hz_norm
      let tSeq : ℕ → ℝ := fun k ↦ RSeq (φ k)
      have ht_tend : Tendsto tSeq atTop atTop := tendsto_atTop_mono
        (fun k ↦ by dsimp [tSeq, RSeq]; linarith [norm_nonneg w₁])
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ_mono.tendsto_atTop)
      have hu_cone : u ∈ asymptoticCone ℝ X := mem_asymptoticCone_iff_seq.mpr
        ⟨tSeq, fun k ↦ zSeq (φ k), fun k ↦ (hzK (φ k)).1.1, ht_tend, hφ_lim⟩
      have hu_all : u ∈ ⋂ i : Fin m, qHorizonKernel (fun x ↦ (f x i : EReal)) := mem_iInter.mpr
        fun i ↦ by
          rw [qHorizonKernel_coord_eq_horizonKernel_of_isOrthantRobustlyQuasiconvex
            hα hf_lsc hf_rob i]
          exact mem_horizonKernel_of_seq_le_const (fun k ↦ hR_pos (φ k)) ht_tend hφ_lim fun k ↦ by
            simpa [tSeq, smul_smul, mul_inv_cancel₀ (hR_pos (φ k)).ne'] using hz_bound (φ k) i
      have hu_zero : u = 0 := mem_singleton_iff.mp
        (inter_iInter_qHorizonKernel_subset_zero hX_cl hX_conv hSol_ne hSol_cpct.isBounded
          ⟨hu_cone, hu_all⟩)
      rw [hu_zero, mem_sphere_zero_iff_norm, norm_zero] at hu_sph_lim
      exact zero_ne_one hu_sph_lim
  · intro hCQq; rw [hkern_eq] at hCQq
    exact ⟨weakParetoSolSet_nonempty_of_horizonKernel_iUnion hX_cl hX_ne hf_lsc hCQq,
      isCompact_weakParetoSolSet_of_horizonKernel_iUnion hX_cl hf_lsc hCQq⟩

end RobustCompactness

end Papers.arxiv_2502_17974
