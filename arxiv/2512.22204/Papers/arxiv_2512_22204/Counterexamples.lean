module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Bilal Tekyoldaş, "Smarandache
   curves and their properties on null curves in lightlike cone space $\mathbb{Q}_{2}^{3}$",
   arXiv:2512.22204 (v2), https://arxiv.org/abs/2512.22204. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22204.SmarandacheTwoFrame
public import Papers.arxiv_2512_22204.SmarandacheThreeFrame
public import Papers.arxiv_2512_22204.SmarandacheMultiFrame
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witness and Counterexamples for `arXiv:2512.22204v2`

Formalizes `standing_hypotheses_nonvacuous`, typo counterexamples, and formal disproofs of
Theorems 1–7 (`refuted_theorem_1_GW`–`refuted_theorem_7_GXiNW`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_22204

/-- Standing-hypothesis witness: `exampleFrenetFrame` lies on $\mathbb{Q}_2^3 \subset E_2^4$
with everywhere nonzero curvatures $h = 2$, $\kappa_1 = -1$, and $\kappa_2(t) = e^{-2t}$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ F : NaturalFrenetFrame,
      (∀ t, F.γ t ∈ standardLightlikeCone) ∧ (∀ t, F.h t ≠ 0 ∧ F.κ₁ t ≠ 0 ∧ F.κ₂ t ≠ 0) :=
  ⟨exampleFrenetFrame, mem_standardLightlikeCone_of_frame exampleFrenetFrame,
    exampleFrenetFrame_curvatures_ne_zero⟩

/-- Counterexample to Lemma 1(i) typo $\langle U, W \rangle = \langle U_{13}^\perp,
V_{13}^\perp \rangle$: explicit null vectors with $\langle U, W \rangle = 2 \neq 0$. -/
theorem counterexample_lemma_1_i_typo :
    let U : Fin 4 → ℝ := ![1, 0, 1, 0]; let V : Fin 4 → ℝ := ![0, 1, 0, 1]
    let W : Fin 4 → ℝ := ![1, 0, -1, 0]
    IsNullVec U ∧ IsNullVec V ∧ IsNullVec W ∧
      innerE24 U W ≠ innerE24 (orthoNull13 U) (orthoNull13 V) := by
  intro U V W; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [U, V, W]

/-- Counterexample to Equation (3.4b) typo $\gamma_2 - \gamma_4 = -2gm^2$:
for $f(t) = t + 2, g(t) = 1, m = 1$, $\gamma_2(0) - \gamma_4(0) = -4 \neq -2 = -2 g(0) m^2$. -/
theorem counterexample_eq_3_4b_typo :
    let f : ℝ → ℝ := fun t => t + 2; let g : ℝ → ℝ := fun _ => 1; let m : ℝ := 1
    let γ : ℝ → Fin 4 → ℝ := coneCurveConstM f g m
    (∀ t, γ t ∈ standardLightlikeCone) ∧ (∀ t, IsNullVec (deriv γ t)) ∧
      γ 0 1 - γ 0 3 ≠ -2 * g 0 * m ^ 2 := by
  intro f g m γ; refine ⟨fun t => ?_, fun t => ?_, by simp [γ, f, g, m]; norm_num⟩
  · rw [mem_standardLightlikeCone_iff, ← isNullVec_iff, show γ t = coneCurveParam f g (fun _ => m) t
      from PseudoEuclidean.coneCurveConstM_def f g m t]; exact isNullVec_coneCurveParam f g _ t
  · rw [isNullVec_iff]; exact PseudoEuclidean.e42Inner_deriv_coneCurveConstM_self m
      (differentiableAt_id.add (differentiableAt_const 2)) (differentiableAt_const 1)

/-- Counterexample to unsigned Equation (3.20) for $W$: for $f(t)=t, g(t)=1, m=0$ at $t=0$,
$\langle \gamma_{14}^\perp, \gamma' \rangle^{-1} (\gamma_{14}^\perp)'$ has inner product
$-1 \neq 1$ with $\gamma(0)$. -/
theorem counterexample_eq_3_20_unsigned_W :
    let f : ℝ → ℝ := fun t => t; let g : ℝ → ℝ := fun _ => 1; let m : ℝ := 0
    let W_printed : Fin 4 → ℝ :=
      (innerE24 (orthoNull14 (coneCurveConstM f g m 0)) (deriv (coneCurveConstM f g m) 0))⁻¹ •
        deriv (fun s => orthoNull14 (coneCurveConstM f g m s)) 0
    innerE24 (coneCurveConstM f g m 0) W_printed = -1 ∧
      innerE24 (coneCurveConstM f g m 0) W_printed ≠ 1 := by
  intro f g m W_printed
  have hf : DifferentiableAt ℝ f 0 := differentiableAt_id
  have hg : DifferentiableAt ℝ g 0 := differentiableAt_const 1
  have hdiff : DifferentiableAt ℝ (coneCurveConstM f g m) 0 := differentiableAt_pi.mpr fun i => by
    fin_cases i <;> [convert hf.add (hg.const_mul m) using 1;
      convert hg.sub (hf.const_mul m) using 1; convert hf.sub (hg.const_mul m) using 1;
      convert hg.add (hf.const_mul m) using 1] <;> (funext s; simp)
  have hval : innerE24 (coneCurveConstM f g m 0) W_printed = -1 := by
    dsimp only [W_printed]; rw [innerE24_smul_right, deriv_orthoNull14 hdiff,
      innerE24_orthoNull14_deriv_coneCurveConstM m hf hg, deriv_coneCurveConstM m hf hg]
    simp only [innerE24_apply, PseudoEuclidean.coneCurveConstM_def,
      PseudoEuclidean.coneCurveParam_zero, PseudoEuclidean.coneCurveParam_one,
      PseudoEuclidean.coneCurveParam_two, PseudoEuclidean.coneCurveParam_three,
      PseudoEuclidean.orthoNull14_zero, PseudoEuclidean.orthoNull14_one,
      PseudoEuclidean.orthoNull14_two, PseudoEuclidean.orthoNull14_three, f, g, m,
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to the sign in Equation (3.21): for $f(t) = t, g(t) = 1, m \equiv 0$,
$\langle \gamma_{14}^\perp(0), \gamma'(0) \rangle_{E_2^4} = 2$, whereas printed
$2(1 + m(0)^2)\Omega_1(0) = -2$. -/
theorem counterexample_eq_3_21_sign :
    let f : ℝ → ℝ := fun t => t; let g : ℝ → ℝ := fun _ => 1; let m : ℝ → ℝ := fun _ => 0
    innerE24 (orthoNull14 (coneCurveParam f g m 0)) (deriv (coneCurveParam f g m) 0) = 2 ∧
      2 * (1 + m 0 ^ 2) * (f 0 * deriv g 0 - deriv f 0 * g 0) = -2 := by
  intro f g m; refine ⟨?_, by simp [f, g, m]⟩
  rw [deriv_coneCurveParam (by exact differentiableAt_id : DifferentiableAt ℝ f 0)
    (differentiableAt_const 1) (differentiableAt_const 0)]
  simp only [innerE24_apply, PseudoEuclidean.orthoNull14_zero, PseudoEuclidean.orthoNull14_one,
    PseudoEuclidean.orthoNull14_two, PseudoEuclidean.orthoNull14_three,
    PseudoEuclidean.coneCurveParam_zero, PseudoEuclidean.coneCurveParam_one,
    PseudoEuclidean.coneCurveParam_two, PseudoEuclidean.coneCurveParam_three, f, g, m,
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]; norm_num

/-- Counterexample to the omitted exponent in Equation (3.64) ($M_6$): for $\omega_1(t) = t$ and
$\gamma_3(t) = \cosh t$, at $t = \log 2$ we have $\gamma_3'(\log 2) = 3/4 \neq (3/4)^2$. -/
theorem counterexample_eq_3_64_missing_square :
    let γ₃ : ℝ → ℝ := fun t => Real.cosh t
    deriv γ₃ (Real.log 2) ≠ deriv γ₃ (Real.log 2) ^ 2 := by
  intro γ₃; rw [(Real.hasDerivAt_cosh _).deriv, show Real.sinh (Real.log 2) = 3 / 4 by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]; norm_num

/-- Counterexample to the Eq. (3.67) prefactor $1/2$: for $\omega_1(t) = t$ and $\omega_2(t) = 0$,
$\Omega_6(0) = -1/4$, whereas the printed formula evaluates to $-1/2$. -/
theorem counterexample_eq_3_67_prefactor :
    let ω₁ : ℝ → ℝ := fun t => t; let ω₂ : ℝ → ℝ := fun _ => 0
    let printed : ℝ := (1 / 2) * (-deriv ω₁ 0 * (Real.sin (ω₂ 0) + Real.cos (ω₂ 0)) -
      (1 / 2) * deriv ω₂ 0 * (Real.cos (ω₂ 0) - Real.sin (ω₂ 0)) * Real.sinh (2 * ω₁ 0))
    wronskianGXiW ω₁ ω₂ 0 = -1 / 4 ∧ printed = -1 / 2 ∧ printed ≠ wronskianGXiW ω₁ ω₂ 0 := by
  intro ω₁ ω₂ printed
  have hw : wronskianGXiW ω₁ ω₂ 0 = -1 / 4 := by rw [wronskianGXiW_def]; simp [ω₁, ω₂]; norm_num
  have hp : printed = -1 / 2 := by dsimp only [printed]; simp [ω₁, ω₂]; norm_num
  exact ⟨hw, hp, by rw [hw, hp]; norm_num⟩

/-- Counterexample to the sign of $-\kappa_2\cosh\omega_2$ in Eq. (3.73): on `exampleFrenetFrame`
with $\omega_1 \equiv 0, \omega_2 \equiv 0$ (verified by `deriv_smarandacheGXiNW`), the true first
Frenet-frame coefficient is $1/\sqrt{2}$, whereas the printed value is $-1/\sqrt{2}$. -/
theorem counterexample_eq_3_73_sign :
    let ω₁ : ℝ → ℝ := fun _ => 0; let ω₂ : ℝ → ℝ := fun _ => 0
    let printed : ℝ := (deriv ω₁ 0 * Real.cosh (ω₁ 0) +
      Real.sinh (ω₂ 0) * exampleFrenetFrame.κ₁ 0 -
      exampleFrenetFrame.κ₂ 0 * Real.cosh (ω₂ 0)) / Real.sqrt 2
    rawTangentCoeffsGXiNW exampleFrenetFrame ω₁ ω₂ 0 0 = 1 / Real.sqrt 2 ∧
      printed = -1 / Real.sqrt 2 ∧
      printed ≠ rawTangentCoeffsGXiNW exampleFrenetFrame ω₁ ω₂ 0 0 := by
  intro ω₁ ω₂ printed
  have ht : rawTangentCoeffsGXiNW exampleFrenetFrame ω₁ ω₂ 0 0 = 1 / Real.sqrt 2 := by
    simp [rawTangentCoeffsGXiNW_def, ω₁, ω₂]
  have hp : printed = -1 / Real.sqrt 2 := by dsimp only [printed]; simp [ω₁, ω₂]
  refine ⟨ht, hp, fun h => ?_⟩; rw [ht, hp] at h
  have hsq := congr_arg (· * Real.sqrt 2) h
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne',
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne'] at hsq; norm_num at hsq

private lemma cone_null_of_eq {F : NaturalFrenetFrame} {α₁ α₂ α₃ α₄ : ℝ → ℝ}
    (h : IsSmarandacheCurve F α₁ α₂ α₃ α₄) (σ : ℝ → Fin 4 → ℝ)
    (heq : ∀ s, σ s = F.frameCombo s (α₁ s) (α₂ s) (α₃ s) (α₄ s)) (t : ℝ) : IsNullVec (σ t) := by
  rw [heq t, isNullVec_iff, ← mem_standardLightlikeCone_iff]
  exact ((isSmarandacheCurve_iff _ _ _ _ _).mp h).1 t
private lemma vel_null_of_eq {F : NaturalFrenetFrame} {α₁ α₂ α₃ α₄ : ℝ → ℝ}
    (h : IsSmarandacheCurve F α₁ α₂ α₃ α₄) (σ : ℝ → Fin 4 → ℝ)
    (heq : ∀ s, σ s = F.frameCombo s (α₁ s) (α₂ s) (α₃ s) (α₄ s)) (t : ℝ) :
    innerE24 (deriv σ t) (deriv σ t) = 0 := by
  rw [show σ = fun s => F.frameCombo s (α₁ s) (α₂ s) (α₃ s) (α₄ s) from funext heq, ← isNullVec_iff]
  exact ((isSmarandacheCurve_iff _ _ _ _ _).mp h).2.2 t
private lemma hasDerivAt_scale2 {f : ℝ → Fin 4 → ℝ} (hf : Differentiable ℝ f) (c t : ℝ) :
    HasDerivAt (fun s => c • f (2 * s)) ((2 * c) • deriv f (2 * t)) t :=
  (by rw [smul_smul]; congr 1; ring :
      c • ((2 * 1 : ℝ) • deriv f (2 * t)) = (2 * c) • deriv f (2 * t)) ▸
    ((hf (2 * t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_mul 2)).const_smul c
private lemma diff_scale2_id {f : ℝ → Fin 4 → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun s => f (2 * s)) := fun t =>
  ((hf (2 * t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_mul 2)).differentiableAt
private lemma inner_smul_l {c : ℝ} {u v : Fin 4 → ℝ} (h : PseudoEuclidean.e42Inner u v = 0) :
    PseudoEuclidean.e42Inner (c • u) v = 0 := by
  change innerE24 (c • u) v = 0; rw [innerE24_smul_left, show innerE24 u v = 0 from h, mul_zero]
private lemma inner_smul_r {c : ℝ} {u v : Fin 4 → ℝ} (h : PseudoEuclidean.e42Inner u v = 0) :
    PseudoEuclidean.e42Inner u (c • v) = 0 := by
  change innerE24 u (c • v) = 0; rw [innerE24_smul_right, show innerE24 u v = 0 from h, mul_zero]
private noncomputable def rescaledExampleFrenetFrame : NaturalFrenetFrame :=
  let F := exampleFrenetFrame; PseudoEuclidean.LightlikeConeNullFrenetFrame.ofInnerProducts
    (fun t => F.γ (2 * t)) (fun t => (2 : ℝ) • F.ξ (2 * t)) (fun t => (1 / 2 : ℝ) • F.N (2 * t))
    (fun t => F.W (2 * t)) (diff_scale2_id F.diff_γ) ((differentiable_const 2).fun_smul
    (diff_scale2_id F.diff_ξ)) ((differentiable_const (1 / 2)).fun_smul (diff_scale2_id F.diff_N))
    (diff_scale2_id F.diff_W) (fun t => F.inner_γγ (2 * t)) (fun t => inner_smul_r
    (F.inner_γξ (2 * t))) (fun t => inner_smul_r (F.inner_γN (2 * t))) (fun t => inner_smul_l
    (inner_smul_r (F.inner_ξξ (2 * t)))) (fun t => inner_smul_l (F.inner_ξW (2 * t))) (fun t => by
      change innerE24 ((2 : ℝ) • F.ξ (2 * t)) ((1 / 2 : ℝ) • F.N (2 * t)) = 1
      rw [innerE24_smul_left, innerE24_smul_right,
        show innerE24 (F.ξ (2 * t)) (F.N (2 * t)) = 1 from F.inner_ξN (2 * t)]; norm_num)
    (fun t => F.inner_γW (2 * t)) (fun t => inner_smul_l (inner_smul_r (F.inner_NN (2 * t))))
    (fun t => F.inner_WW (2 * t)) (fun t => inner_smul_l (F.inner_NW (2 * t)))
    (fun t => by have h := hasDerivAt_scale2 F.diff_γ 1 t; simp at h; rw [h.deriv, F.deriv_γ])
private lemma rescaledExampleFrenetFrame_curvatures (t : ℝ) :
    rescaledExampleFrenetFrame.h t = 4 ∧ rescaledExampleFrenetFrame.κ₁ t = -4 ∧
      rescaledExampleFrenetFrame.κ₂ t = Real.exp (-4 * t) := by
  let F := exampleFrenetFrame; dsimp only [rescaledExampleFrenetFrame]
  simp only [PseudoEuclidean.LightlikeConeNullFrenetFrame.ofInnerProducts_h,
    PseudoEuclidean.LightlikeConeNullFrenetFrame.ofInnerProducts_kappa1,
    PseudoEuclidean.LightlikeConeNullFrenetFrame.ofInnerProducts_kappa2]; refine ⟨?_, ?_, ?_⟩
  · rw [(hasDerivAt_scale2 F.diff_ξ 2 t).deriv, show PseudoEuclidean.e42Inner _ _ = innerE24 _ _
      from rfl, innerE24_smul_left, innerE24_smul_right, ← frenet_h_eq, exampleFrenetFrame_h]
    norm_num
  · rw [(hasDerivAt_scale2 F.diff_ξ 2 t).deriv, show PseudoEuclidean.e42Inner _ _ = innerE24 _ _
      from rfl, innerE24_smul_left, ← frenet_kappa1_eq, exampleFrenetFrame_kappa1]; norm_num
  · rw [(hasDerivAt_scale2 F.diff_N (1 / 2) t).deriv, show PseudoEuclidean.e42Inner _ _ =
      innerE24 _ _ from rfl, innerE24_smul_left, ← frenet_kappa2_eq, exampleFrenetFrame_kappa2]
    ring_nf

/-- Formal refutation of Theorem 1 (`arXiv:2512.22204v2`). -/
theorem refuted_theorem_1_GW :
    (∀ ψ₁ : ℝ → ℝ, Differentiable ℝ ψ₁ →
      ¬ IsSmarandacheCurve exampleFrenetFrame
          (fun t => Real.sinh (ψ₁ t)) 0 0 (fun t => Real.cosh (ψ₁ t))) ∧
      (speedRadicandGW exampleFrenetFrame (fun t => t) 0 < 0 ∧
        innerE24 (deriv (smarandacheGW exampleFrenetFrame (fun t => t)) 0)
            (deriv (smarandacheGW exampleFrenetFrame (fun t => t)) 0) ≠
          speedRadicandGW exampleFrenetFrame (fun t => t) 0) := by
  have hid : DifferentiableAt ℝ (fun t : ℝ => t) 0 := differentiableAt_id
  refine ⟨fun ψ₁ hψ₁ hS => ?_, (by rw [speedRadicandGW_def]; simp),
    (by rw [innerE24_deriv_smarandacheGW_self exampleFrenetFrame hid, speedRadicandGW_def]; simp)⟩
  have hzero : ∀ t, ψ₁ t = 0 := fun t => (isNullVec_smarandacheGW_iff _ _ _).mp
    (cone_null_of_eq hS (smarandacheGW exampleFrenetFrame ψ₁) (fun _ => by simp) t)
  have hv := vel_null_of_eq hS (smarandacheGW exampleFrenetFrame ψ₁) (fun _ => by simp) 0
  rw [innerE24_deriv_smarandacheGW_self exampleFrenetFrame (hψ₁ 0), hzero 0, show deriv ψ₁ 0 = 0
    by rw [show ψ₁ = fun _ => 0 from funext hzero, deriv_const']] at hv; simp at hv

/-- Formal refutation of Theorem 2 (`arXiv:2512.22204v2`). -/
theorem refuted_theorem_2_XiN :
    (∀ ψ₂ : ℝ → ℝ, Differentiable ℝ ψ₂ →
      ¬ IsSmarandacheCurve exampleFrenetFrame
          0 (fun t => Real.sinh (ψ₂ t)) (fun t => Real.cosh (ψ₂ t)) 0) ∧
      innerE24 (deriv (smarandacheXiN exampleFrenetFrame (fun t => t)) 0)
          (deriv (smarandacheXiN exampleFrenetFrame (fun t => t)) 0) ≠
        speedRadicandXiN exampleFrenetFrame (fun t => t) 0 := by
  have hid : DifferentiableAt ℝ (fun t : ℝ => t) 0 := differentiableAt_id
  refine ⟨fun ψ₂ hψ₂ hS => ?_, (by
    rw [innerE24_deriv_smarandacheXiN_self exampleFrenetFrame hid, speedRadicandXiN_def]
    simp; norm_num)⟩
  have hzero : ∀ t, ψ₂ t = 0 := fun t => (isNullVec_smarandacheXiN_iff _ _ _).mp
    (cone_null_of_eq hS (smarandacheXiN exampleFrenetFrame ψ₂) (fun _ => by simp) t)
  have hv := vel_null_of_eq hS (smarandacheXiN exampleFrenetFrame ψ₂) (fun _ => by simp) 0
  rw [innerE24_deriv_smarandacheXiN_self exampleFrenetFrame (hψ₂ 0), hzero 0, show deriv ψ₂ 0 = 0
    by rw [show ψ₂ = fun _ => 0 from funext hzero, deriv_const']] at hv; simp at hv

/-- Formal refutation of Theorem 3 (`arXiv:2512.22204v2`). -/
theorem refuted_theorem_3_WN :
    ¬ IsSmarandacheCurve exampleFrenetFrame 0 0 (fun t => Real.sin t) (fun t => Real.cos t) ∧
      (innerE24 (deriv (smarandacheWN exampleFrenetFrame (fun t => t)) 0)
          (deriv (smarandacheWN exampleFrenetFrame (fun t => t)) 0) = -4 ∧
        speedRadicandWN exampleFrenetFrame (fun t => t) 0 = 3) ∧
      (let ψ₃ : ℝ → ℝ := fun t => t; let m : ℝ := 1
       deriv (transversalNWN ψ₃ m) 0 0 = 1 / 2 ∧
         (1 / (1 + m ^ 2)) * (-(deriv (deriv ψ₃) 0 / deriv ψ₃ 0 ^ 2) *
           (Real.cos (ψ₃ 0) - m * Real.sin (ψ₃ 0)) + Real.sin (ψ₃ 0) - m * Real.cos (ψ₃ 0)) =
           -1 / 2) := by
  have hid : DifferentiableAt ℝ (fun t : ℝ => t) 0 := differentiableAt_id
  refine ⟨fun hS => ?_, ⟨?_, ?_⟩, ?_⟩
  · have hv :=
      vel_null_of_eq hS (smarandacheWN exampleFrenetFrame (fun t => t)) (fun _ => by simp) 0
    rw [innerE24_deriv_smarandacheWN_self exampleFrenetFrame hid] at hv; simp at hv
  · rw [innerE24_deriv_smarandacheWN_self exampleFrenetFrame hid]; simp; norm_num
  · rw [speedRadicandWN_def]; simp; norm_num
  · intro ψ₃ m
    have hd_eq : deriv ψ₃ = fun _ : ℝ => (1 : ℝ) := funext fun s => (hasDerivAt_id s).deriv
    rw [deriv_transversalNWN hid (by rw [hd_eq]; exact differentiableAt_const 1)
      (by rw [hd_eq]; norm_num)]
    simp only [derivCoeffsNWN_def, ψ₃, m, hd_eq, Matrix.cons_val_zero, Real.cos_zero, Real.sin_zero]
    constructor <;> norm_num

private lemma refuted_thm4_neg_pos :
    let Φ₁ : ℝ → ℝ := fun _ => Real.pi / 2; let Φ₂ : ℝ → ℝ := fun t => t + 1
    0 < speedRadicandGZetaN exampleFrenetFrame Φ₁ Φ₂ 0 ∧
      innerE24 (deriv (smarandacheGZetaN exampleFrenetFrame Φ₁ Φ₂) 0)
        (deriv (smarandacheGZetaN exampleFrenetFrame Φ₁ Φ₂) 0) < 0 := by
  intro Φ₁ Φ₂
  have hsh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hsh1 : Real.sinh 1 ≠ 0 := hsh1_pos.ne'
  have hch1 := Real.one_le_cosh 1; have hch_sq := Real.cosh_sq_sub_sinh_sq 1
  have hlin : HasDerivAt (fun s : ℝ => s + 1) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).add_const 1
  have dsh : HasDerivAt (fun s : ℝ => Real.sinh (s + 1)) (Real.cosh 1) (0 : ℝ) := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh ((0 : ℝ) + 1)).comp (0 : ℝ) hlin
  have dch : HasDerivAt (fun s : ℝ => Real.cosh (s + 1)) (Real.sinh 1) (0 : ℝ) := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh ((0 : ℝ) + 1)).comp (0 : ℝ) hlin
  have hc0 : (fun s => coeffsGZetaN Φ₁ Φ₂ s 0) = fun s => 1 / Real.sinh (s + 1) :=
    funext fun s => by simp [coeffsGZetaN_def, Φ₁, Φ₂, Real.sin_pi_div_two]
  have hc1 : (fun s => coeffsGZetaN Φ₁ Φ₂ s 1) = fun _ => 0 :=
    funext fun _ => by simp [coeffsGZetaN_def, Φ₁, Φ₂, Real.cos_pi_div_two]
  have hc2 : (fun s => coeffsGZetaN Φ₁ Φ₂ s 2) = fun s => Real.cosh (s + 1) / Real.sinh (s + 1) :=
    funext fun s => by simp [coeffsGZetaN_def, Φ₁, Φ₂]
  have hdc0 : deriv (fun s => coeffsGZetaN Φ₁ Φ₂ s 0) 0 = -Real.cosh 1 / Real.sinh 1 ^ 2 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div dsh (by simp [hsh1])).deriv
    change deriv (fun s => 1 / Real.sinh (s + 1)) 0 = _ at h; rw [hc0, h]; simp
  have hdc1 : deriv (fun s => coeffsGZetaN Φ₁ Φ₂ s 1) 0 = 0 := by rw [hc1, deriv_const']
  have hdc2 : deriv (fun s => coeffsGZetaN Φ₁ Φ₂ s 2) 0 = -1 / Real.sinh 1 ^ 2 := by
    have h := (dch.div dsh (by simp [hsh1])).deriv
    change deriv (fun s => Real.cosh (s + 1) / Real.sinh (s + 1)) 0 = _ at h
    rw [hc2, h]; simp only [zero_add]; field_simp [hsh1]; linear_combination -hch_sq
  have hsh_gt1 : 1 < Real.sinh 1 := by
    have h1 : (625 / 256 : ℝ) < Real.exp 1 := by
      rw [show (1 : ℝ) = (4 : ℕ) * (1 / 4) by norm_num, Real.exp_nat_mul,
        show (625 / 256 : ℝ) = (5 / 4) ^ 4 by norm_num]
      exact pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)])
        (by norm_num) (by norm_num)
    have hinv : (Real.exp 1)⁻¹ < 256 / 625 := inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    rw [Real.sinh_eq, Real.exp_neg]; linarith
  refine ⟨?_, ?_⟩
  · rw [speedRadicandGZetaN_def]; dsimp only; rw [hdc0, hdc1, hdc2,
      show coeffsGZetaN Φ₁ Φ₂ 0 0 = 1 / Real.sinh 1 from by simpa using congr_fun hc0 0,
      show coeffsGZetaN Φ₁ Φ₂ 0 1 = 0 from congr_fun hc1 0,
      show coeffsGZetaN Φ₁ Φ₂ 0 2 = Real.cosh 1 / Real.sinh 1 from by simpa using congr_fun hc2 0]
    simp only [exampleFrenetFrame_h, exampleFrenetFrame_kappa1, exampleFrenetFrame_kappa2, mul_zero,
      Real.exp_zero]
    rw [show -(-Real.cosh 1 / Real.sinh 1 ^ 2 + 0 + 1 * (Real.cosh 1 / Real.sinh 1)) ^ 2 -
        (1 / Real.sinh 1 + 0 + 0) ^ 2 +
          (-1 / Real.sinh 1 ^ 2 - 2 * (Real.cosh 1 / Real.sinh 1)) ^ 2 +
        (Real.cosh 1 / Real.sinh 1) ^ 2 = (4 * Real.cosh 1 ^ 2 * Real.sinh 1 ^ 2 - Real.cosh 1 ^ 2 -
          Real.sinh 1 ^ 2 + 2 * Real.cosh 1 ^ 2 * Real.sinh 1 + 4 * Real.cosh 1 * Real.sinh 1 + 1) /
          Real.sinh 1 ^ 4 by field_simp [hsh1]; ring]
    exact div_pos (by nlinarith) (pow_pos hsh1_pos 4)
  · rw [@innerE24_deriv_smarandacheGZetaN_self exampleFrenetFrame Φ₁ Φ₂ 0 (differentiableAt_const _)
      (differentiableAt_id.add_const 1) (by simp [Φ₂, hsh1]), hdc0, hdc1, hdc2, hc0, hc1, hc2]
    simp only [zero_add, exampleFrenetFrame_h, exampleFrenetFrame_kappa1, exampleFrenetFrame_kappa2,
      mul_zero, Real.exp_zero]
    rw [show 2 * (-(-Real.cosh 1 / Real.sinh 1 ^ 2 + 0 + 1 * (Real.cosh 1 / Real.sinh 1)) *
        (Real.cosh 1 / Real.sinh 1) + (1 / Real.sinh 1 + 0 + 0) * (-1 / Real.sinh 1 ^ 2 -
        2 * (Real.cosh 1 / Real.sinh 1))) = -(2 * (Real.cosh 1 ^ 2 * (Real.sinh 1 - 1) + 1 +
          2 * Real.cosh 1 * Real.sinh 1)) / Real.sinh 1 ^ 3 by field_simp [hsh1]; ring]
    exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos hsh1_pos 3)

/-- Formal refutation of Theorem 4 (`arXiv:2512.22204v2`): universal cone degeneracy,
non-degenerate off-cone witness, and non-constant cone-locus witness with $0 < M_4^2$. -/
theorem refuted_theorem_4_GZetaN :
    (∀ (F : NaturalFrenetFrame) (Φ₁ Φ₂ : ℝ → ℝ),
      Differentiable ℝ Φ₁ → Differentiable ℝ Φ₂ → (∀ t, Real.sinh (Φ₂ t) ≠ 0) →
      (∀ t, smarandacheGZetaN F Φ₁ Φ₂ t ∈ standardLightlikeCone) →
      ∀ t, Real.cos (Φ₁ t) = 0 ∧ paramGGZetaN Φ₁ Φ₂ t = 0 ∧ wronskianGZetaN Φ₁ Φ₂ t = 0) ∧
    (let Φ₁ : ℝ → ℝ := fun t => t; let Φ₂ : ℝ → ℝ := fun t => t + 1
     paramFGZetaN Φ₁ Φ₂ 0 ≠ 0 ∧ paramGGZetaN Φ₁ Φ₂ 0 ≠ 0 ∧ wronskianGZetaN Φ₁ Φ₂ 0 ≠ 0 ∧
       ¬ IsSmarandacheCurve exampleFrenetFrame (fun t => Real.sin (Φ₁ t) / Real.sinh (Φ₂ t))
         (fun t => Real.cos (Φ₁ t) / Real.sinh (Φ₂ t))
         (fun t => Real.cosh (Φ₂ t) / Real.sinh (Φ₂ t)) 0) ∧
    (let Φ₁ : ℝ → ℝ := fun _ => Real.pi / 2; let Φ₂ : ℝ → ℝ := fun t => t + 1
     (∀ t, smarandacheGZetaN exampleFrenetFrame Φ₁ Φ₂ t ∈ standardLightlikeCone) ∧
       ¬ IsSmarandacheCurve exampleFrenetFrame (fun t => Real.sin (Φ₁ t) / Real.sinh (Φ₂ t))
         (fun t => Real.cos (Φ₁ t) / Real.sinh (Φ₂ t))
         (fun t => Real.cosh (Φ₂ t) / Real.sinh (Φ₂ t)) 0 ∧
       0 < speedRadicandGZetaN exampleFrenetFrame Φ₁ Φ₂ 0 ∧
       innerE24 (deriv (smarandacheGZetaN exampleFrenetFrame Φ₁ Φ₂) 0)
           (deriv (smarandacheGZetaN exampleFrenetFrame Φ₁ Φ₂) 0) ≠
         speedRadicandGZetaN exampleFrenetFrame Φ₁ Φ₂ 0) := by
  have hsh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hsh1 : Real.sinh 1 ≠ 0 := hsh1_pos.ne'; have hch1 := Real.one_le_cosh 1
  refine ⟨fun F Φ₁ Φ₂ _ _ hsh hcone => ?_, ?_, ?_⟩
  · have hcos : ∀ t, Real.cos (Φ₁ t) = 0 := fun t => (isNullVec_smarandacheGZetaN_iff F Φ₁ Φ₂
      (hsh t)).mp (by rw [isNullVec_iff, ← mem_standardLightlikeCone_iff]; exact hcone t)
    have hg : paramGGZetaN Φ₁ Φ₂ = fun _ => 0 := funext fun s => by simp [paramGGZetaN_def, hcos s]
    intro t; refine ⟨hcos t, by rw [hg], ?_⟩; rw [wronskianGZetaN_def, hg, deriv_const']; ring
  · intro Φ₁ Φ₂; have hsh0 : Real.sinh (Φ₂ 0) ≠ 0 := by simp [Φ₂, hsh1]
    refine ⟨?_, ?_, ?_, fun hS => ?_⟩
    · simp only [paramFGZetaN_def, Φ₁, Φ₂, zero_add, Real.sin_zero]
      exact div_ne_zero (by linarith) (by positivity)
    · simp only [paramGGZetaN_def, Φ₁, Φ₂, zero_add, Real.cos_zero]
      exact div_ne_zero one_ne_zero (by positivity)
    · rw [@wronskianGZetaN_eq Φ₁ Φ₂ 0 differentiableAt_id (differentiableAt_id.add_const 1) hsh0]
      simp only [Φ₁, Φ₂, show deriv (fun t : ℝ => t) 0 = 1 by simp,
        show deriv (fun t : ℝ => t + 1) 0 = 1 by simp, zero_add, Real.sin_zero, Real.cos_zero,
        mul_one]; exact div_ne_zero (by linarith) (by positivity)
    · have hm :=
        cone_null_of_eq hS (smarandacheGZetaN exampleFrenetFrame Φ₁ Φ₂) (fun _ => by simp) 0
      rw [isNullVec_smarandacheGZetaN_iff _ _ _ hsh0] at hm; simp [Φ₁] at hm
  · intro Φ₁ Φ₂; obtain ⟨hrad, hneg⟩ := refuted_thm4_neg_pos
    refine ⟨fun _ => ?_, fun hS => ?_, hrad, ne_of_lt (lt_trans hneg hrad)⟩
    · rw [mem_standardLightlikeCone_iff, innerE24_smarandacheGZetaN_self]
      simp [Φ₁, Real.cos_pi_div_two]
    · have hv :=
        vel_null_of_eq hS (smarandacheGZetaN exampleFrenetFrame Φ₁ Φ₂) (fun _ => by simp) 0
      linarith

/-- Formal refutation of Theorem 5 (`arXiv:2512.22204v2`). -/
theorem refuted_theorem_5_XiNW :
    (∀ Φ₃ : ℝ → ℝ, Differentiable ℝ Φ₃ → (∃ t, Φ₃ t ≠ 0) →
      ¬ IsSmarandacheCurve exampleFrenetFrame 0 (fun t => Real.sinh (Φ₃ t) / Real.sqrt 2)
          (fun _ => 1 / Real.sqrt 2) (fun t => Real.cosh (Φ₃ t) / Real.sqrt 2)) ∧
      ¬ IsNullVec (smarandacheXiNW exampleFrenetFrame (fun t => t) 1) ∧
      innerE24 (deriv (smarandacheXiNW exampleFrenetFrame (fun t => t)) 0)
          (deriv (smarandacheXiNW exampleFrenetFrame (fun t => t)) 0) ≠
        speedRadicandXiNW exampleFrenetFrame (fun t => t) 0 := by
  have hid : DifferentiableAt ℝ (fun t : ℝ => t) 0 := differentiableAt_id
  refine ⟨fun Φ₃ _ ⟨t, ht⟩ hS => ht ((isNullVec_smarandacheXiNW_iff _ _ _).mp
    (cone_null_of_eq hS (smarandacheXiNW exampleFrenetFrame Φ₃) (fun _ => by simp) t)),
    (by rw [isNullVec_smarandacheXiNW_iff]; norm_num), ?_⟩
  rw [innerE24_deriv_smarandacheXiNW_self exampleFrenetFrame hid, speedRadicandXiNW_def]
  simp only [rawTangentCoeffsXiNW_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show deriv (fun t : ℝ => t) 0 = 1 from (hasDerivAt_id (0 : ℝ)).deriv, exampleFrenetFrame_h,
    exampleFrenetFrame_kappa1, exampleFrenetFrame_kappa2, Real.sinh_zero, Real.cosh_zero, mul_zero,
    mul_one, zero_add, neg_add_rev, zero_sub]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; rw [hsq2]; norm_num

private lemma refuted_thm6_neg_pos :
    let ω₁ : ℝ → ℝ := fun t => (t + 1) / 10; let ω₂ : ℝ → ℝ := fun _ => 0
    0 < speedRadicandGXiW exampleFrenetFrame ω₁ ω₂ 0 ∧
      innerE24 (deriv (smarandacheGXiW exampleFrenetFrame ω₁ ω₂) 0)
        (deriv (smarandacheGXiW exampleFrenetFrame ω₁ ω₂) 0) < 0 := by
  intro ω₁ ω₂
  have hlin : HasDerivAt (fun s : ℝ => (s + 1) / 10) (1 / 10) (0 : ℝ) := by
    convert ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 10 using 1; norm_num
  have hc0 : (fun s => coeffsGXiW ω₁ ω₂ s 0) = fun _ => 0 :=
    funext fun _ => by simp [coeffsGXiW_def, ω₂]
  have hc1 : (fun s => coeffsGXiW ω₁ ω₂ s 1) = fun s => Real.sinh ((s + 1) / 10) :=
    funext fun s => by simp [coeffsGXiW_def, ω₁, ω₂]
  have hc2 : (fun s => coeffsGXiW ω₁ ω₂ s 2) = fun s => Real.cosh ((s + 1) / 10) :=
    funext fun s => by simp [coeffsGXiW_def, ω₁, ω₂]
  have hdc0 : deriv (fun s => coeffsGXiW ω₁ ω₂ s 0) 0 = 0 := by rw [hc0, deriv_const']
  have hdc1 : deriv (fun s => coeffsGXiW ω₁ ω₂ s 1) 0 = Real.cosh (1 / 10) / 10 := by
    rw [hc1, (by simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sinh
      ((0 + 1) / 10 : ℝ)).comp (0 : ℝ) hlin : HasDerivAt (fun s => Real.sinh ((s + 1) / 10))
      (Real.cosh (1 / 10) / 10) 0).deriv]
  have hdc2 : deriv (fun s => coeffsGXiW ω₁ ω₂ s 2) 0 = Real.sinh (1 / 10) / 10 := by
    rw [hc2, (by simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_cosh
      ((0 + 1) / 10 : ℝ)).comp (0 : ℝ) hlin : HasDerivAt (fun s => Real.cosh ((s + 1) / 10))
      (Real.sinh (1 / 10) / 10) 0).deriv]
  have hsh_pos : 0 < Real.sinh (1 / 10) := Real.sinh_pos_iff.mpr (by norm_num)
  have hch_ge1 := Real.one_le_cosh (1 / 10); have hch_sq := Real.cosh_sq_sub_sinh_sq (1 / 10)
  have hsh_le : Real.sinh (1 / 10) ≤ 19 / 180 := by
    have hexp := Real.exp_bound_div_one_sub_of_interval (x := 1 / 10) (by norm_num) (by norm_num)
    norm_num at hexp
    have hinv : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := Real.exp_neg (1 / 10) ▸
      le_trans (by norm_num) ((inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp)
    rw [Real.sinh_eq]; linarith
  refine ⟨?_, ?_⟩
  · rw [speedRadicandGXiW_def]; dsimp only; rw [hdc0, hdc1, hdc2,
      show coeffsGXiW ω₁ ω₂ 0 0 = 0 from congr_fun hc0 0,
      show coeffsGXiW ω₁ ω₂ 0 1 = Real.sinh (1 / 10) from by simpa using congr_fun hc1 0,
      show coeffsGXiW ω₁ ω₂ 0 2 = Real.cosh (1 / 10) from by simpa using congr_fun hc2 0]
    simp only [exampleFrenetFrame_h, exampleFrenetFrame_kappa1, exampleFrenetFrame_kappa2, mul_zero,
      Real.exp_zero]
    rw [show -((0 : ℝ) + Real.sinh (1 / 10) * -1) ^ 2 - (0 + Real.cosh (1 / 10) / 10 +
        2 * Real.sinh (1 / 10) - 1 * Real.cosh (1 / 10)) ^ 2 + (-(-1) * Real.cosh (1 / 10)) ^ 2 +
        (Real.sinh (1 / 10) / 10) ^ 2 = (19 * Real.cosh (1 / 10) ^ 2 + 360 * Real.sinh (1 / 10) *
          Real.cosh (1 / 10) - 499 * Real.sinh (1 / 10) ^ 2) / 100 by ring]
    exact div_pos (by nlinarith) (by norm_num)
  · rw [@innerE24_deriv_smarandacheGXiW_self exampleFrenetFrame ω₁ ω₂ 0
      ((differentiableAt_id.add_const 1).div_const 10) (differentiableAt_const 0),
      hdc0, hdc1, hdc2, hc0, hc1, hc2]
    simp only [zero_add, exampleFrenetFrame_h, exampleFrenetFrame_kappa1, exampleFrenetFrame_kappa2,
      mul_zero, Real.exp_zero]
    rw [show 2 * ((Real.sinh (1 / 10) * -1) * (Real.sinh (1 / 10) / 10) +
        (Real.cosh (1 / 10) / 10 + 2 * Real.sinh (1 / 10) - 1 * Real.cosh (1 / 10)) *
        (-(-1) * Real.cosh (1 / 10))) = (40 * Real.sinh (1 / 10) * Real.cosh (1 / 10) -
          2 * Real.sinh (1 / 10) ^ 2 - 18 * Real.cosh (1 / 10) ^ 2) / 10 by ring]
    exact div_neg_of_neg_of_pos (by nlinarith) (by norm_num)

/-- Formal refutation of Theorem 6 (`arXiv:2512.22204v2`): non-degenerate off-cone witness
and non-degenerate cone-locus witness with $0 < M_6^2$ and negative squared velocity. -/
theorem refuted_theorem_6_GXiW :
    (let ω₁ : ℝ → ℝ := fun t => t + 1; let ω₂ : ℝ → ℝ := fun _ => Real.pi / 4
     paramFGXiW ω₁ ω₂ 0 ≠ 0 ∧ paramGGXiW ω₁ ω₂ 0 ≠ 0 ∧ wronskianGXiW ω₁ ω₂ 0 ≠ 0 ∧
       ¬ IsSmarandacheCurve exampleFrenetFrame (fun t => Real.sinh (ω₁ t) * Real.sin (ω₂ t))
         (fun t => Real.sinh (ω₁ t) * Real.cos (ω₂ t)) 0 (fun t => Real.cosh (ω₁ t))) ∧
    (let ω₁ : ℝ → ℝ := fun t => (t + 1) / 10; let ω₂ : ℝ → ℝ := fun _ => 0
     (∀ t, smarandacheGXiW exampleFrenetFrame ω₁ ω₂ t ∈ standardLightlikeCone) ∧
       paramFGXiW ω₁ ω₂ 0 ≠ 0 ∧ paramGGXiW ω₁ ω₂ 0 ≠ 0 ∧ wronskianGXiW ω₁ ω₂ 0 ≠ 0 ∧
       0 < speedRadicandGXiW exampleFrenetFrame ω₁ ω₂ 0 ∧
       ¬ IsSmarandacheCurve exampleFrenetFrame (fun t => Real.sinh (ω₁ t) * Real.sin (ω₂ t))
         (fun t => Real.sinh (ω₁ t) * Real.cos (ω₂ t)) 0 (fun t => Real.cosh (ω₁ t)) ∧
       innerE24 (deriv (smarandacheGXiW exampleFrenetFrame ω₁ ω₂) 0)
           (deriv (smarandacheGXiW exampleFrenetFrame ω₁ ω₂) 0) ≠
         speedRadicandGXiW exampleFrenetFrame ω₁ ω₂ 0) := by
  refine ⟨?_, ?_⟩
  · intro ω₁ ω₂; have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, ?_, ?_, fun hS => ?_⟩
    · simp only [paramFGXiW_def, ω₁, ω₂, zero_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
      exact div_ne_zero (mul_ne_zero (Real.sinh_pos_iff.mpr one_pos).ne' (by linarith)) two_ne_zero
    · simp only [paramGGXiW_def, ω₁, zero_add]; exact div_ne_zero (Real.cosh_pos 1).ne' two_ne_zero
    · simp only [wronskianGXiW_def, ω₁, ω₂, show deriv ω₁ 0 = 1 by simp [ω₁],
        show deriv ω₂ 0 = 0 by simp [ω₂], Real.sin_pi_div_four, Real.cos_pi_div_four]; linarith
    · have hm := cone_null_of_eq hS (smarandacheGXiW exampleFrenetFrame ω₁ ω₂) (fun _ => by simp) 0
      rw [isNullVec_smarandacheGXiW_iff] at hm
      simp only [ω₁, ω₂, zero_add, one_ne_zero, Real.sin_pi_div_four, false_or] at hm; linarith
  · intro ω₁ ω₂; obtain ⟨hrad, hneg⟩ := refuted_thm6_neg_pos
    refine ⟨fun _ => ?_, ?_, ?_, ?_, hrad, fun hS => ?_, ne_of_lt (lt_trans hneg hrad)⟩
    · rw [mem_standardLightlikeCone_iff, ← isNullVec_iff, isNullVec_smarandacheGXiW_iff]
      exact Or.inr (by simp [ω₂])
    · simp only [paramFGXiW_def, ω₁, ω₂, zero_add, Real.sin_zero, Real.cos_zero, mul_one]
      exact div_ne_zero (Real.sinh_pos_iff.mpr (by norm_num)).ne' two_ne_zero
    · simp only [paramGGXiW_def, ω₁, zero_add]; exact div_ne_zero (Real.cosh_pos _).ne' two_ne_zero
    · simp only [wronskianGXiW_def, ω₁, ω₂, show deriv ω₁ 0 = 1 / 10 from (((hasDerivAt_id
        (0 : ℝ)).add_const 1).div_const 10).deriv, show deriv ω₂ 0 = 0 by simp [ω₂], Real.sin_zero,
        Real.cos_zero]; norm_num
    · have hv := vel_null_of_eq hS (smarandacheGXiW exampleFrenetFrame ω₁ ω₂) (fun _ => by simp) 0
      linarith

private lemma inner_deriv_GXiNW_lin (F : NaturalFrenetFrame) (h₀ k₁₀ k₂₀ : ℝ)
    (hh : F.h 0 = h₀) (hk1 : F.κ₁ 0 = k₁₀) (hk2 : F.κ₂ 0 = k₂₀) :
    innerE24 (deriv (smarandacheGXiNW F (fun t => t + 1) (fun t => -(t + 1))) 0)
        (deriv (smarandacheGXiNW F (fun t => t + 1) (fun t => -(t + 1))) 0) =
      ((1 + k₂₀) * Real.cosh 1 - k₁₀ * Real.sinh 1) * (Real.sinh 1 - Real.cosh 1) +
        ((1 - h₀) * Real.sinh 1 - (1 + k₂₀) * Real.cosh 1) *
          (Real.sinh 1 - (h₀ + k₁₀) * Real.cosh 1) := by
  have hω₁ : DifferentiableAt ℝ (fun t : ℝ => t + 1) 0 := differentiableAt_id.add_const 1
  rw [innerE24_deriv_smarandacheGXiNW_self F hω₁ hω₁.fun_neg]
  simp only [rawTangentCoeffsGXiNW_def, hh, hk1, hk2, show deriv (fun t : ℝ => t + 1) 0 = 1 by simp,
    show deriv (fun t : ℝ => -(t + 1)) 0 = -1 by simp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_add,
    Real.sinh_neg, Real.cosh_neg]; field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Formal refutation of Theorem 7 (`arXiv:2512.22204v2`). -/
theorem refuted_theorem_7_GXiNW :
    ¬ IsSmarandacheCurve exampleFrenetFrame (fun _ => Real.sinh 1 / Real.sqrt 2)
        (fun _ => Real.sinh 0 / Real.sqrt 2) (fun _ => Real.cosh 0 / Real.sqrt 2)
        (fun _ => Real.cosh 1 / Real.sqrt 2) ∧
      (∃ F : NaturalFrenetFrame, (∀ t, F.γ t ∈ standardLightlikeCone) ∧
        (∀ t, F.h t ≠ 0 ∧ F.κ₁ t ≠ 0 ∧ F.κ₂ t ≠ 0) ∧
        ¬ IsSmarandacheCurve F (fun t => Real.sinh (t + 1) / Real.sqrt 2)
          (fun t => Real.sinh (-(t + 1)) / Real.sqrt 2)
          (fun t => Real.cosh (-(t + 1)) / Real.sqrt 2)
          (fun t => Real.cosh (t + 1) / Real.sqrt 2)) ∧
      (speedRadicandGXiNW exampleFrenetFrame (fun t => t + 1) (fun t => -(t + 1)) 0 < 0 ∧
        innerE24
            (deriv (smarandacheGXiNW exampleFrenetFrame (fun t => t + 1) (fun t => -(t + 1))) 0)
            (deriv (smarandacheGXiNW exampleFrenetFrame (fun t => t + 1) (fun t => -(t + 1))) 0) ≠
          speedRadicandGXiNW exampleFrenetFrame (fun t => t + 1) (fun t => -(t + 1)) 0) := by
  let ω₁ : ℝ → ℝ := fun t => t + 1; let ω₂ : ℝ → ℝ := fun t => -(t + 1)
  have hch_pos := Real.cosh_pos 1; have hch2_sub := Real.cosh_sq_sub_sinh_sq 1
  have hsh_nonneg := Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)
  have hrad_neg : speedRadicandGXiNW exampleFrenetFrame ω₁ ω₂ 0 < 0 := by
    rw [speedRadicandGXiNW_def]; simp only [rawTangentCoeffsGXiNW_def, exampleFrenetFrame_h,
      exampleFrenetFrame_kappa1, exampleFrenetFrame_kappa2, ω₁, ω₂,
      show deriv ω₁ 0 = 1 by simp [ω₁], show deriv ω₂ 0 = -1 by simp [ω₂], Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, zero_add, mul_zero, Real.exp_zero, Real.sinh_neg, Real.cosh_neg]
    rw [show -((1 * Real.cosh 1 + -Real.sinh 1 * -1 + 1 * Real.cosh 1) / Real.sqrt 2) ^ 2 -
        ((Real.sinh 1 + -1 * Real.cosh 1 + 2 * -Real.sinh 1 - 1 * Real.cosh 1) /
          Real.sqrt 2) ^ 2 + ((-1 * -Real.sinh 1 - 2 * Real.cosh 1 - -1 * Real.cosh 1) /
          Real.sqrt 2) ^ 2 + ((-Real.cosh 1 + 1 * Real.sinh 1) / Real.sqrt 2) ^ 2 =
        -(3 * Real.cosh 1 ^ 2 + 6 * Real.sinh 1 * Real.cosh 1) by
        field_simp; rw [Real.sq_sqrt (by norm_num)]; ring]; nlinarith
  refine ⟨fun hS => ?_, ⟨rescaledExampleFrenetFrame,
    mem_standardLightlikeCone_of_frame rescaledExampleFrenetFrame, fun t => ?_, fun hS => ?_⟩,
    hrad_neg, ?_⟩
  · have hm := cone_null_of_eq hS (smarandacheGXiNW exampleFrenetFrame (fun _ => 1) (fun _ => 0))
      (fun _ => by simp) 0; rw [isNullVec_smarandacheGXiNW_iff] at hm; norm_num at hm
  · obtain ⟨hh, hk1, hk2⟩ := rescaledExampleFrenetFrame_curvatures t; rw [hh, hk1, hk2]
    exact ⟨by norm_num, by norm_num, Real.exp_ne_zero _⟩
  · have hv :=
      vel_null_of_eq hS (smarandacheGXiNW rescaledExampleFrenetFrame ω₁ ω₂)
        (smarandacheGXiNW_eq_frameCombo rescaledExampleFrenetFrame ω₁ ω₂) 0
    obtain ⟨hh0, hk10, hk20⟩ := rescaledExampleFrenetFrame_curvatures 0
    rw [inner_deriv_GXiNW_lin rescaledExampleFrenetFrame 4 (-4) 1 hh0 hk10 (by simpa using hk20)]
      at hv; nlinarith
  · rw [inner_deriv_GXiNW_lin exampleFrenetFrame 2 (-1) 1 (exampleFrenetFrame_h 0)
        (exampleFrenetFrame_kappa1 0) (by simp), show ((1 + 1) * Real.cosh 1 - (-1) * Real.sinh 1) *
        (Real.sinh 1 - Real.cosh 1) + ((1 - 2) * Real.sinh 1 - (1 + 1) * Real.cosh 1) *
        (Real.sinh 1 - (2 + -1) * Real.cosh 1) = 0 by ring]; exact ne_of_gt hrad_neg

end Papers.arxiv_2512_22204
