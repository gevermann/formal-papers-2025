module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15602.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Verification Theorem and Parabolic Directional Second-Derivative Identity

Formalization of Section 2 Theorem 2.2,
Section 3 Proposition 3.1, and Appendix A.1 of Patrick Cheridito, Jean-Loup Dupret, and Donatien
Hainaut, *"Deep Learning
for Continuous-Time Stochastic Control with Jumps"* (`arXiv:2505.15602v3`), proved under standard
Lean axioms.

## Source correspondence

* `GPI2.tex`:
  * Section 2, Theorem 2.2:
    `bddAbove_jumpCtrlHamiltonian_of_isMax`, `jumpCtrlHamiltonian_eq_sSup_of_isMax`,
    `jumpCtrlExtHamiltonian_le_zero_of_hjb`, `jumpCtrlExtHamiltonian_eq_zero_of_hjb_of_isMax`,
    `jumpCtrlProcessReward_eq_add_expected_extHamiltonian`,
    `jumpCtrlPolicyReward_eq_add_expected_extHamiltonian`,
    `jumpCtrlPolicyReward_eq_of_extHamiltonian_eq_zero`,
    `jumpCtrlProcessReward_le_of_extHamiltonian_le_zero`, `jumpCtrl_verification_of_mem_domain`,
    `jumpCtrl_verification_theorem`, `jumpCtrl_verification_on_jumpCtrlSpace`,
    `jumpCtrl_verification_at_terminal`.
  * Section 3, Proposition 3.1, and
    Appendix A.1:
    `jumpCtrlPsiTerm`, `jumpCtrlPsi`, `deriv_jumpCtrlPsiTerm_zero`, `deriv_jumpCtrlPsi_zero`,
    `hasDerivAt_deriv_jumpCtrlPsiTerm_zero`, `deriv_deriv_jumpCtrlPsiTerm_zero`,
    `deriv_deriv_jumpCtrlPsi_zero`, `deriv_deriv_jumpCtrlPsi_zero_of_classV`,
    `deriv_deriv_jumpCtrlPsi_zero_of_contDiffAt`,
    `jumpCtrlExtHamiltonian_eq_deriv_deriv_jumpCtrlPsi`,
    `jumpCtrlG_eq_deriv_deriv_jumpCtrlPsi`, `jumpCtrlCalG_eq_deriv_deriv_jumpCtrlPsi`.

## Formalization notes

None. -/

public section
noncomputable section
namespace Papers.arxiv_2505_15602
open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Policy evaluation, comparison, and verification theorem -/
section VerificationTheorem
variable {d k : ℕ} {A Z Ω : Type*}

section HamiltonianMax
variable [MeasurableSpace Z] (μZ : Measure Z) {U : Set A}
  (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
  (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
  (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- If `a₀` dominates `jumpCtrlHamiltonian` over `U`, then `H(t, x, v, ·) '' U` is bounded above. -/
theorem bddAbove_jumpCtrlHamiltonian_of_isMax {a₀ : A}
    (hmax : ∀ a ∈ U, jumpCtrlHamiltonian μZ f β σ lam γ v t x a ≤
      jumpCtrlHamiltonian μZ f β σ lam γ v t x a₀) :
    BddAbove (jumpCtrlHamiltonian μZ f β σ lam γ v t x '' U) :=
  ⟨_, by rintro _ ⟨a, ha, rfl⟩; exact hmax a ha⟩

/-- If `a₀ ∈ U` maximizes `H(t, x, v, ·)` over `U`, then `H(t, x, v, a₀)` equals `sSup`. -/
theorem jumpCtrlHamiltonian_eq_sSup_of_isMax {a₀ : A} (ha₀ : a₀ ∈ U)
    (hmax : ∀ a ∈ U, jumpCtrlHamiltonian μZ f β σ lam γ v t x a ≤
      jumpCtrlHamiltonian μZ f β σ lam γ v t x a₀) : jumpCtrlHamiltonian μZ f β σ lam γ v t x a₀ =
      sSup (jumpCtrlHamiltonian μZ f β σ lam γ v t x '' U) :=
  le_antisymm (le_csSup (bddAbove_jumpCtrlHamiltonian_of_isMax μZ f β σ lam γ v t x hmax)
    ⟨a₀, ha₀, rfl⟩) (csSup_le ⟨_, a₀, ha₀, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hmax a ha))
end HamiltonianMax

section ImplicitCoeffs
variable [MeasurableSpace Z] [MeasurableSpace Ω] {P : Measure Ω} {μZ : Measure Z}
  {T : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
  {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ}
  {lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d)}
  {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

/-- For a classical HJB solution `v`, every `a ∈ U` satisfies `ℋ(t, x, v, a) ≤ 0` on
`[0, T) × D`. -/
theorem jumpCtrlExtHamiltonian_le_zero_of_hjb (μZ : Measure Z)
    (hhjb : IsJumpCtrlHJBSolution μZ T D U f F β σ lam γ v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {a : A} (ha : a ∈ U) :
    jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a ≤ 0 := by
  obtain ⟨hbdd, _⟩ := ((isJumpCtrlHJBSolution_iff ..).1 hhjb).2.1 t ht x hx
  rw [jumpCtrlExtHamiltonian_apply]; linarith [le_csSup hbdd ⟨a, ha, rfl⟩]

/-- For a classical HJB solution `v` and maximizer `αHat(t, x) ∈ U`, `ℋ(t, x, v, αHat(t, x)) = 0`
on `[0, T) × D`. -/
theorem jumpCtrlExtHamiltonian_eq_zero_of_hjb_of_isMax (μZ : Measure Z)
    {αHat : ℝ → EuclideanSpace ℝ (Fin d) → A}
    (hhjb : IsJumpCtrlHJBSolution μZ T D U f F β σ lam γ v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hαU : αHat t x ∈ U)
    (hmax : ∀ a ∈ U, jumpCtrlHamiltonian μZ f β σ lam γ v t x a ≤
      jumpCtrlHamiltonian μZ f β σ lam γ v t x (αHat t x)) :
    jumpCtrlExtHamiltonian μZ f β σ lam γ v t x (αHat t x) = 0 := by
  rw [jumpCtrlExtHamiltonian_apply, jumpCtrlHamiltonian_eq_sSup_of_isMax μZ f β σ lam γ v t x
    hαU hmax, (((isJumpCtrlHJBSolution_iff ..).1 hhjb).2.1 t ht x hx).2]

private lemma ae_mem_Ico_of_Ioc {t T : ℝ} :
    ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioc t T), s ∈ Set.Ico t T :=
  (ae_restrict_mem measurableSet_Ioc).mp <| (ae_restrict_of_ae (by rw [ae_iff]; simp :
    ∀ᵐ s : ℝ ∂volume, s ≠ T)).mono fun _ hne hs ↦ ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩

private lemma ae_path_mem_of_admissible {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → Ω → A} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hAdm : IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x) :
    ∀ᵐ ω ∂P, ∀ s ∈ Set.Ico t T, X s ω ∈ D ∧ α s ω ∈ U :=
  ((solvesJumpDiffusionDynkin_iff ..).1 ((isAdmissibleJumpControl_iff ..).1 hAdm).1).2.1

/-- Expected Dynkin reward decomposition for an admissible pair `(X, α)` when `v ∈ 𝒟` satisfies
`v(T, y) = F(y)` on `D`. -/
theorem jumpCtrlProcessReward_eq_add_expected_extHamiltonian
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ → Ω → A} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hvD : v ∈ 𝒟) (hterm : ∀ y ∈ D, v (T, y) = F y)
    (hAdm : IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x) :
    jumpCtrlProcessReward P T f F X α t = v (t, x) +
      ∫ ω, (∫ s in t..T, jumpCtrlExtHamiltonian μZ f β σ lam γ v s (X s ω) (α s ω)) ∂P := by
  obtain ⟨hdyn, hf_p, hf_i, hF_i⟩ := (isAdmissibleJumpControl_iff ..).1 hAdm
  obtain ⟨_, _, hXT, hgen⟩ := (solvesJumpDiffusionDynkin_iff ..).1 hdyn
  obtain ⟨hg_p, _, hg_i, hdynkin⟩ := hgen v hvD
  rw [jumpCtrlProcessReward_apply, integral_add hf_i hF_i, ← integral_congr_ae (hXT.mono fun _ h ↦
    hterm _ h), hdynkin, ← integral_congr_ae (hf_p.mp <| hg_p.mono fun ω hg hf ↦
      (intervalIntegral.integral_add hf hg).symm.trans (intervalIntegral.integral_congr fun s _ ↦
        (jumpCtrlExtHamiltonian_eq_add_generator ..).symm)), integral_add hf_i hg_i]; ring

/-- Markov feedback reward decomposition: if `v ∈ 𝒟` and `v(T, y) = F(y)` on `D`, then
`V^α(t, x) = v(t, x) + 𝔼[∫_t^T ℋ(s, X_s, v, α(s, X_s)) ds]`. -/
theorem jumpCtrlPolicyReward_eq_add_expected_extHamiltonian {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → EuclideanSpace ℝ (Fin d) → A} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hvD : v ∈ 𝒟) (hterm : ∀ y ∈ D, v (T, y) = F y)
    (hAdm : IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X (fun s ω ↦ α s (X s ω)) t x) :
    jumpCtrlPolicyReward P T f F X α t = v (t, x) +
      ∫ ω, (∫ s in t..T, jumpCtrlExtHamiltonian μZ f β σ lam γ v s (X s ω) (α s (X s ω))) ∂P :=
  (jumpCtrlPolicyReward_def P T f F X α).symm ▸
    jumpCtrlProcessReward_eq_add_expected_extHamiltonian hvD hterm hAdm

/-- Nonlinear Lyapunov policy evaluation identity: if `v ∈ 𝒟` satisfies
`ℋ(s, y, v, α(s, y)) = 0` on `[t, T) × D` and `v(T, y) = F(y)` on `D`, then
`V^α(t, x) = v(t, x)`. -/
theorem jumpCtrlPolicyReward_eq_of_extHamiltonian_eq_zero {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → EuclideanSpace ℝ (Fin d) → A} {t : ℝ} (htT : t ≤ T) {x : EuclideanSpace ℝ (Fin d)}
    (hvD : v ∈ 𝒟) (hlyap : ∀ s ∈ Set.Ico t T, ∀ y ∈ D,
      jumpCtrlExtHamiltonian μZ f β σ lam γ v s y (α s y) = 0) (hterm : ∀ y ∈ D, v (T, y) = F y)
    (hAdm : IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X (fun s ω ↦ α s (X s ω)) t x) :
    jumpCtrlPolicyReward P T f F X α t = v (t, x) := by
  rw [jumpCtrlPolicyReward_eq_add_expected_extHamiltonian hvD hterm hAdm, integral_congr_ae
    ((ae_path_mem_of_admissible hAdm).mono fun ω hω ↦ (intervalIntegral.integral_of_le htT).trans
      ((integral_congr_ae (ae_mem_Ico_of_Ioc.mono fun s hs ↦ hlyap s hs _ (hω s hs).1)).trans
        (integral_zero _ _))), integral_zero, add_zero]

/-- Super-solution comparison bound over arbitrary admissible control processes. -/
theorem jumpCtrlProcessReward_le_of_extHamiltonian_le_zero {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → Ω → A} {t : ℝ} (htT : t ≤ T) {x : EuclideanSpace ℝ (Fin d)} (hvD : v ∈ 𝒟)
    (hle : ∀ s ∈ Set.Ico t T, ∀ y ∈ D, ∀ a ∈ U, jumpCtrlExtHamiltonian μZ f β σ lam γ v s y a ≤ 0)
    (hterm : ∀ y ∈ D, v (T, y) = F y)
    (hAdm : IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x) :
    jumpCtrlProcessReward P T f F X α t ≤ v (t, x) := by
  rw [jumpCtrlProcessReward_eq_add_expected_extHamiltonian hvD hterm hAdm]
  suffices h : 0 ≤ -∫ ω, (∫ s in t..T, jumpCtrlExtHamiltonian μZ f β σ lam γ v s (X s ω)
      (α s ω)) ∂P by linarith
  rw [← integral_neg]; refine integral_nonneg_of_ae ((ae_path_mem_of_admissible hAdm).mono fun ω hω
    ↦ by dsimp only; rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le htT]
         exact integral_nonneg_of_ae (ae_mem_Ico_of_Ioc.mono fun s hs ↦
           neg_nonneg.2 (hle s hs _ (hω s hs).1 _ (hω s hs).2)))

/-- Domain-parametrized HJB verification theorem on `[0, T] × D` (including `t = T`). -/
theorem jumpCtrl_verification_of_mem_domain {αHat : ℝ → EuclideanSpace ℝ (Fin d) → A}
    (hvD : v ∈ 𝒟) (hhjb : IsJumpCtrlHJBSolution μZ T D U f F β σ lam γ v)
    (hαU : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, αHat s y ∈ U)
    (hmax : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, ∀ a ∈ U, jumpCtrlHamiltonian μZ f β σ lam γ v s y a ≤
      jumpCtrlHamiltonian μZ f β σ lam γ v s y (αHat s y))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ XHat
      (fun s ω ↦ αHat s (XHat s ω)) t x) : jumpCtrlPolicyReward P T f F XHat αHat t = v (t, x) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A), IsAdmissibleJumpControl P μZ T D U 𝒟
      f F β σ lam γ X α t x → jumpCtrlProcessReward P T f F X α t ≤ v (t, x)) ∧
    v (t, x) = jumpCtrlValueFunction P μZ T D U 𝒟 f F β σ lam γ t x := by
  have hterm := ((isJumpCtrlHJBSolution_iff ..).1 hhjb).2.2
  have hEq := jumpCtrlPolicyReward_eq_of_extHamiltonian_eq_zero ht.2 hvD (fun s hs y hy ↦
    jumpCtrlExtHamiltonian_eq_zero_of_hjb_of_isMax μZ hhjb ⟨ht.1.trans hs.1, hs.2⟩ hy
      (hαU s ⟨ht.1.trans hs.1, hs.2⟩ y hy) (hmax s ⟨ht.1.trans hs.1, hs.2⟩ y hy)) hterm hAdmHat
  have hLe : ∀ X α, IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x →
      jumpCtrlProcessReward P T f F X α t ≤ v (t, x) := fun X α hAdm ↦
    jumpCtrlProcessReward_le_of_extHamiltonian_le_zero ht.2 hvD (fun s hs y hy a ha ↦
      jumpCtrlExtHamiltonian_le_zero_of_hjb μZ hhjb ⟨ht.1.trans hs.1, hs.2⟩ hy ha) hterm hAdm
  have hmem : v (t, x) ∈ {J : ℝ | ∃ X α, IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ
      X α t x ∧ J = jumpCtrlProcessReward P T f F X α t} := ⟨XHat, fun s ω ↦ αHat s (XHat s ω),
    hAdmHat, by rw [← hEq, jumpCtrlPolicyReward_apply, jumpCtrlProcessReward_apply]⟩
  refine ⟨hEq, hLe, ?_⟩; rw [jumpCtrlValueFunction_apply]; exact le_antisymm (le_csSup ⟨v (t, x), by
    rintro _ ⟨X, α, h, rfl⟩; exact hLe X α h⟩ hmem) (csSup_le ⟨_, hmem⟩ (by
      rintro _ ⟨X, α, h, rfl⟩; exact hLe X α h))

/-- Finite-horizon verification theorem for controlled jump diffusions on `[0, T] × D` over
`𝒟 ∩ {w | IsInJumpCtrlSpace μZ T D U γ w}`. -/
theorem jumpCtrl_verification_theorem {αHat : ℝ → EuclideanSpace ℝ (Fin d) → A}
    (hv : IsInJumpCtrlSpace μZ T D U γ v) (hvD : v ∈ 𝒟)
    (hhjb : IsJumpCtrlHJBSolution μZ T D U f F β σ lam γ v)
    (hαU : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, αHat s y ∈ U)
    (hmax : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, ∀ a ∈ U, jumpCtrlHamiltonian μZ f β σ lam γ v s y a ≤
      jumpCtrlHamiltonian μZ f β σ lam γ v s y (αHat s y)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {x : EuclideanSpace ℝ (Fin d)} {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T D U (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T D U γ w})
      f F β σ lam γ XHat (fun s ω ↦ αHat s (XHat s ω)) t x) : jumpCtrlPolicyReward P T f F XHat
      αHat t = v (t, x) ∧ (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A),
      IsAdmissibleJumpControl P μZ T D U (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T D U γ w}) f F β σ lam γ
        X α t x → jumpCtrlProcessReward P T f F X α t ≤ v (t, x)) ∧ v (t, x) =
      jumpCtrlValueFunction P μZ T D U (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T D U γ w}) f F β σ lam γ t
        x := jumpCtrl_verification_of_mem_domain (Set.mem_inter hvD hv) hhjb hαU hmax ht hAdmHat

/-- Verification theorem on `[0, T] × D` specialized to `{w | IsInJumpCtrlSpace μZ T D U γ w}`. -/
theorem jumpCtrl_verification_on_jumpCtrlSpace {αHat : ℝ → EuclideanSpace ℝ (Fin d) → A}
    (hv : IsInJumpCtrlSpace μZ T D U γ v) (hhjb : IsJumpCtrlHJBSolution μZ T D U f F β σ lam γ v)
    (hαU : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, αHat s y ∈ U)
    (hmax : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ D, ∀ a ∈ U, jumpCtrlHamiltonian μZ f β σ lam γ v s y a ≤
      jumpCtrlHamiltonian μZ f β σ lam γ v s y (αHat s y)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {x : EuclideanSpace ℝ (Fin d)} {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T D U {w | IsInJumpCtrlSpace μZ T D U γ w}
      f F β σ lam γ XHat (fun s ω ↦ αHat s (XHat s ω)) t x) :
    jumpCtrlPolicyReward P T f F XHat αHat t = v (t, x) ∧ (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (α : ℝ → Ω → A), IsAdmissibleJumpControl P μZ T D U {w | IsInJumpCtrlSpace μZ T D U γ w}
        f F β σ lam γ X α t x → jumpCtrlProcessReward P T f F X α t ≤ v (t, x)) ∧
    v (t, x) = jumpCtrlValueFunction P μZ T D U {w | IsInJumpCtrlSpace μZ T D U γ w}
      f F β σ lam γ t x := jumpCtrl_verification_of_mem_domain hv hhjb hαU hmax ht hAdmHat

/-- Terminal-time verification identity: at `t = T` and `x ∈ D`, if at least one admissible pair
`(X₀, α₀)` exists starting at `(T, x)` and `P` is a probability measure, then
`v(T, x) = F(x) = jumpCtrlValueFunction ... T x`. -/
theorem jumpCtrl_verification_at_terminal [IsProbabilityMeasure P]
    (hhjb : IsJumpCtrlHJBSolution μZ T D U f F β σ lam γ v) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) {X₀ : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α₀ : ℝ → Ω → A}
    (hAdm₀ : IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X₀ α₀ T x) :
    v (T, x) = F x ∧
      v (T, x) = jumpCtrlValueFunction P μZ T D U 𝒟 f F β σ lam γ T x := by
  have hvT : v (T, x) = F x := ((isJumpCtrlHJBSolution_iff ..).1 hhjb).2.2 x hx
  have heval : ∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A),
      IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α T x →
      jumpCtrlProcessReward P T f F X α T = F x := fun X α hAdm ↦ by
    have hX : ∀ᵐ ω ∂P, X T ω = x :=
      ((solvesJumpDiffusionDynkin_iff ..).1 ((isAdmissibleJumpControl_iff ..).1 hAdm).1).1
    rw [jumpCtrlProcessReward_apply]
    refine (integral_congr_ae (hX.mono fun ω hω ↦ ?_)).trans (by
      rw [integral_const, probReal_univ, one_smul])
    rw [intervalIntegral.integral_same, zero_add, hω]
  have hmem : F x ∈ {J : ℝ | ∃ X α, IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ
      X α T x ∧ J = jumpCtrlProcessReward P T f F X α T} :=
    ⟨X₀, α₀, hAdm₀, (heval X₀ α₀ hAdm₀).symm⟩
  refine ⟨hvT, ?_⟩
  rw [hvT, jumpCtrlValueFunction_apply]
  exact le_antisymm (le_csSup ⟨F x, by rintro _ ⟨X, α, h, rfl⟩; exact (heval X α h).le⟩ hmem)
    (csSup_le ⟨_, hmem⟩ (by rintro _ ⟨X, α, h, rfl⟩; exact (heval X α h).le))
end ImplicitCoeffs
end VerificationTheorem

/-! ### Univariate parabolic directional second-derivative identity on `IsJumpCtrlC12` -/
section DirectionalSecondDerivative
variable {d k : ℕ} {A Z : Type*}

section PsiDefs
variable (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
  (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)

/-- `i`-th directional parabolic probe
`ψ_i(h) := v(t + h² / (2k), x + (h / √2) σ_i(t, x, a) + (h² / (2k)) β(t, x, a))`. -/
def jumpCtrlPsiTerm (i : Fin k) (h : ℝ) : ℝ := v (t + h ^ 2 / (2 * (k : ℝ)),
  x + (h / Real.sqrt 2) • WithLp.toLp 2 (fun j ↦ σ t x a j i) + (h ^ 2 / (2 * (k : ℝ))) • β t x a)

theorem jumpCtrlPsiTerm_def (i : Fin k) : jumpCtrlPsiTerm β σ v t x a i = fun h ↦ v (t + h ^ 2 /
    (2 * (k : ℝ)), x + (h / Real.sqrt 2) • WithLp.toLp 2 (fun j ↦ σ t x a j i) +
    (h ^ 2 / (2 * (k : ℝ))) • β t x a) := by ext h; rw [jumpCtrlPsiTerm]

@[simp, grind =] theorem jumpCtrlPsiTerm_apply (i : Fin k) (h : ℝ) :
    jumpCtrlPsiTerm β σ v t x a i h = v (t + h ^ 2 / (2 * (k : ℝ)), x + (h / Real.sqrt 2) •
      WithLp.toLp 2 (fun j ↦ σ t x a j i) + (h ^ 2 / (2 * (k : ℝ))) • β t x a) := by
  rw [jumpCtrlPsiTerm]

theorem jumpCtrlPsiTerm_zero (i : Fin k) :
    jumpCtrlPsiTerm β σ v t x a i 0 = v (t, x) := by simp [jumpCtrlPsiTerm_apply]

/-- Univariate sum `ψ(h) := ∑_{i=1}^k ψ_i(h)` evaluating the diffusion operator at `h = 0`. -/
def jumpCtrlPsi (h : ℝ) : ℝ := ∑ i : Fin k, jumpCtrlPsiTerm β σ v t x a i h

theorem jumpCtrlPsi_def : jumpCtrlPsi β σ v t x a =
    fun h ↦ ∑ i : Fin k, jumpCtrlPsiTerm β σ v t x a i h := by ext h; rw [jumpCtrlPsi]

@[simp, grind =] theorem jumpCtrlPsi_apply (h : ℝ) : jumpCtrlPsi β σ v t x a h =
    ∑ i : Fin k, jumpCtrlPsiTerm β σ v t x a i h := by rw [jumpCtrlPsi]

theorem jumpCtrlPsi_zero :
    jumpCtrlPsi β σ v t x a 0 = (k : ℝ) * v (t, x) := by simp [jumpCtrlPsi_apply]
end PsiDefs

private lemma exists_time_mvt {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsJumpCtrlC12 T v) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ico (0 : ℝ) T)
    (hs₂ : s₂ ∈ Set.Ico (0 : ℝ) T) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ τ ∈ Set.uIcc s₁ s₂, v (s₂, z) - v (s₁, z) = jumpCtrlTimeDeriv v τ z * (s₂ - s₁) := by
  have hd := ((isJumpCtrlC12_iff T v).1 hv).2.1
  have mvt : ∀ {a b : ℝ}, a ∈ Set.Ico (0 : ℝ) T → b ∈ Set.Ico (0 : ℝ) T → a < b →
      ∃ τ ∈ Set.Icc a b, v (b, z) - v (a, z) = jumpCtrlTimeDeriv v τ z * (b - a) := by
    intro a b ha hb hlt
    have hsub : Set.Icc a b ⊆ Set.Ico 0 T := fun _ h ↦ ⟨ha.1.trans h.1, lt_of_le_of_lt h.2 hb.2⟩
    obtain ⟨τ, hτ, heq⟩ := exists_deriv_eq_slope (fun τ ↦ v (τ, z)) hlt
      (fun τ hτ ↦ (hd τ (hsub hτ) z).1.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hd τ (hsub (Set.Ioo_subset_Icc_self hτ)) z).1.differentiableWithinAt)
    exact ⟨τ, Set.Ioo_subset_Icc_self hτ, by
      rw [jumpCtrlTimeDeriv_apply, heq, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]⟩
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · obtain ⟨τ, hτ, heq⟩ := mvt hs₁ hs₂ hlt; exact ⟨τ, Set.uIcc_of_le hlt.le ▸ hτ, heq⟩
  · exact ⟨s₁, Set.left_mem_uIcc, by simp⟩
  · obtain ⟨τ, hτ, heq⟩ := mvt hs₂ hs₁ hgt; exact ⟨τ, Set.uIcc_of_ge hgt.le ▸ hτ, by linarith⟩

private lemma fderiv_space_eq_inner (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (y w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ v (s, z)) y w = ⟪w, jumpCtrlSpaceGrad v s y⟫_ℝ := by
  rw [jumpCtrlSpaceGrad_apply, inner_gradient_right, conj_trivial]

private lemma fderiv_fderiv_space_eq_hessian (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (y w : EuclideanSpace ℝ (Fin d)) (hc2 : ContDiffAt ℝ 2 (fun z ↦ v (s, z)) y) :
    fderiv ℝ (fderiv ℝ (fun z ↦ v (s, z))) y w w =
      ∑ r : Fin d, ∑ q : Fin d, w r * w q * jumpCtrlSpaceHessian v s y r q := by
  conv_lhs =>
    rw [show w = ∑ r, w r • EuclideanSpace.single r (1 : ℝ) by ext r; simp [Pi.single_apply]]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [jumpCtrlSpaceHessian_apply, hessianMatrix_apply, (hc2.isSymmSndFDerivAt (by simp)).eq]; ring

private lemma dist_uIcc_pair_lt {a b t δ : ℝ} {y x : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ Set.uIcc t b) (ht : t ≤ b) (hbt : dist b t < δ) (hy : dist y x < δ) :
    dist (a, y) (t, x) < δ := by
  rw [Set.uIcc_of_le ht] at ha; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht)] at hbt
  exact Prod.dist_eq.trans_lt <| max_lt ((Real.dist_eq _ _).symm ▸
    (abs_of_nonneg (sub_nonneg.2 ha.1)).symm ▸ lt_of_le_of_lt (sub_le_sub_right ha.2 t) hbt) hy

private lemma parabolic_s_mem_Ico {k : ℕ} {t T h : ℝ} (hk : 0 < k) (ht : t ∈ Set.Ico (0 : ℝ) T)
    (hh : h ^ 2 < 2 * (k : ℝ) * (T - t)) : t + h ^ 2 / (2 * (k : ℝ)) ∈ Set.Ico (0 : ℝ) T :=
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  ⟨by linarith [ht.1, div_nonneg (sq_nonneg h) hk_pos.le], by linarith [(div_lt_iff₀' hk_pos).2 hh]⟩

private lemma eventually_sq_lt_nhds {c : ℝ} (hc : 0 < c) : ∀ᶠ h : ℝ in 𝓝 0, h ^ 2 < c :=
  ((continuous_pow 2).tendsto' 0 0 (by simp)).eventually (isOpen_Iio.mem_nhds hc)

private lemma abs_diff_lt_of_ball {α : Type*} [PseudoMetricSpace α] {φ : α → ℝ} {S : Set α}
    {p₀ : α} {ε : ℝ} (hcont : ContinuousWithinAt φ S p₀) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {p₁ p₂ : α}, p₁ ∈ S → p₂ ∈ S → dist p₁ p₀ < δ → dist p₂ p₀ < δ →
      |φ p₁ - φ p₂| < ε := by
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h1 h2 d1 d2 ↦ ?_⟩
  have a1 := Real.dist_eq _ _ ▸ hb h1 d1; have a2 := Real.dist_eq _ _ ▸ hb h2 d2
  rw [abs_sub_comm] at a2; exact lt_of_le_of_lt (abs_sub_le _ (φ p₀) _) (by linarith)

private lemma hasFDerivAt_of_isJumpCtrlC12_of_mem_Ioo {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsJumpCtrlC12 T v) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) T)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt v (jumpCtrlTimeDeriv v s₀ y₀ • ContinuousLinearMap.fst ℝ ℝ _ +
      (innerSL ℝ (jumpCtrlSpaceGrad v s₀ y₀)).comp (ContinuousLinearMap.snd ℝ ℝ _)) (s₀, y₀) := by
  obtain ⟨_, hv_diff, hv_dt_cont, _, _⟩ := (isJumpCtrlC12_iff T v).1 hv
  have hs₀_Ico := Set.Ioo_subset_Ico_self hs₀
  have hspace : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v (s₀, q.2))
      ((innerSL ℝ (jumpCtrlSpaceGrad v s₀ y₀)).comp (ContinuousLinearMap.snd ℝ ℝ _)) (s₀, y₀) := by
    have hsnd : HasFDerivAt (fun z ↦ v (s₀, z)) (innerSL ℝ (jumpCtrlSpaceGrad v s₀ y₀)) y₀ := by
      convert ((hv_diff s₀ hs₀_Ico y₀).2.differentiableAt (by decide)).hasFDerivAt using 1
      ext w; rw [innerSL_apply_apply, real_inner_comm, fderiv_space_eq_inner]
    exact hsnd.comp (s₀, y₀) (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt
  have htime : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v q - v (s₀, q.2))
      (jumpCtrlTimeDeriv v s₀ y₀ • ContinuousLinearMap.fst ℝ ℝ _) (s₀, y₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    have hnhds : Set.Ico (0 : ℝ) T ×ˢ Set.univ ∈ 𝓝 (s₀, y₀) := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs₀, trivial⟩)
      (Set.prod_mono Set.Ioo_subset_Ico_self subset_rfl)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.1 (hv_dt_cont.continuousAt hnhds) ε hε
    filter_upwards [(((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        s₀ + p.1).tendsto' 0 s₀ (by simp)).eventually (isOpen_Ioo.mem_nhds hs₀)).and
      ((continuous_norm.tendsto' (0 : ℝ × EuclideanSpace ℝ (Fin d)) 0 norm_zero).eventually
        (isOpen_Iio.mem_nhds hδ₁))] with p ⟨hpIoo, hpδ⟩
    obtain ⟨τ, hτ, hmvt⟩ := exists_time_mvt hv hs₀_Ico (Set.Ioo_subset_Ico_self hpIoo) (y₀ + p.2)
    rw [show (s₀ + p.1) - s₀ = p.1 by ring] at hmvt
    have hp1 : |p.1| ≤ ‖p‖ := Prod.norm_def (x := p) ▸ le_max_left _ _
    have hp2 : ‖p.2‖ ≤ ‖p‖ := Prod.norm_def (x := p) ▸ le_max_right _ _
    have hdist_τ : dist τ s₀ ≤ |p.1| := by
      rw [Real.dist_eq, abs_le]; rcases Set.mem_uIcc.1 hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        constructor <;> linarith [le_abs_self p.1, neg_abs_le p.1, abs_nonneg p.1]
    have hlt := Real.dist_eq _ _ ▸ @hball (τ, y₀ + p.2) (Prod.dist_eq.trans_lt (max_lt
      (lt_of_le_of_lt hdist_τ (hp1.trans_lt hpδ)) (by simpa [dist_eq_norm] using hp2.trans_lt hpδ)))
    simp only [sub_self, sub_zero, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    calc ‖v (s₀ + p.1, y₀ + p.2) - v (s₀, y₀ + p.2) - jumpCtrlTimeDeriv v s₀ y₀ * p.1‖
        = |jumpCtrlTimeDeriv v τ (y₀ + p.2) - jumpCtrlTimeDeriv v s₀ y₀| * |p.1| := by
          rw [hmvt, Real.norm_eq_abs, ← abs_mul]; congr 1; ring
      _ ≤ ε * ‖p‖ := mul_le_mul hlt.le hp1 (abs_nonneg _) hε.le
  convert htime.add hspace using 1; ext q; simp

private lemma hasDerivAt_parabolicTime (t : ℝ) (k : ℕ) (h : ℝ) :
    HasDerivAt (fun r : ℝ ↦ t + r ^ 2 / (2 * (k : ℝ))) (h / (k : ℝ)) h := by
  simpa using (by rw [← mul_div_mul_left h (k : ℝ) two_ne_zero]; simpa using
    (hasDerivAt_pow 2 h).div_const (2 * (k : ℝ)) :
    HasDerivAt (fun r : ℝ ↦ r ^ 2 / (2 * (k : ℝ))) (h / (k : ℝ)) h).const_add t

private lemma hasDerivAt_parabolicSpace (x w b : EuclideanSpace ℝ (Fin d)) (k : ℕ) (h : ℝ) :
    HasDerivAt (fun r : ℝ ↦ x + (r / Real.sqrt 2) • w + (r ^ 2 / (2 * (k : ℝ))) • b)
      ((1 / Real.sqrt 2) • w + (h / (k : ℝ)) • b) h :=
  ((((by simpa [div_eq_mul_inv] using (hasDerivAt_id h).div_const (Real.sqrt 2) :
      HasDerivAt (fun r ↦ r / Real.sqrt 2) _ h).smul_const w).const_add x).add
    ((by simpa using hasDerivAt_parabolicTime 0 k h :
      HasDerivAt (fun r ↦ r ^ 2 / (2 * (k : ℝ))) _ h).smul_const b))

private lemma hasDerivAt_jumpCtrlPsiTerm_of_abs_lt (hk : 0 < k)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ) {T : ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsJumpCtrlC12 T v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin k) {h : ℝ}
    (hh : h ^ 2 < 2 * (k : ℝ) * (T - t)) : HasDerivAt (jumpCtrlPsiTerm β σ v t x a i)
      ((h / (k : ℝ)) * jumpCtrlTimeDeriv v (t + h ^ 2 / (2 * (k : ℝ))) (x + (h / Real.sqrt 2) •
          WithLp.toLp 2 (fun j ↦ σ t x a j i) + (h ^ 2 / (2 * (k : ℝ))) • β t x a) + (h / (k : ℝ))
        * ⟪β t x a, jumpCtrlSpaceGrad v (t + h ^ 2 / (2 * (k : ℝ))) (x + (h / Real.sqrt 2) •
            WithLp.toLp 2 (fun j ↦ σ t x a j i) + (h ^ 2 / (2 * (k : ℝ))) • β t x a)⟫_ℝ +
        (1 / Real.sqrt 2) * ⟪WithLp.toLp 2 (fun j ↦ σ t x a j i), jumpCtrlSpaceGrad v
          (t + h ^ 2 / (2 * (k : ℝ))) (x + (h / Real.sqrt 2) • WithLp.toLp 2 (fun j ↦ σ t x a j i)
            + (h ^ 2 / (2 * (k : ℝ))) • β t x a)⟫_ℝ) h := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ σ t x a j i); let b := β t x a
  let s : ℝ → ℝ := fun r ↦ t + r ^ 2 / (2 * (k : ℝ))
  let y : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun r ↦ x + (r / Real.sqrt 2) • w + (r ^ 2 / (2 * (k : ℝ))) • b
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  by_cases hh0 : h = 0
  · subst hh0; obtain ⟨_, hv_diff, hv_dt_cont, _, _⟩ := (isJumpCtrlC12_iff T v).1 hv
    have hy0 : y 0 = x := by simp [y]
    have hspace : HasDerivAt (fun r ↦ v (t, y r)) ((1 / Real.sqrt 2) * ⟪w, jumpCtrlSpaceGrad v
        t x⟫_ℝ) 0 := by
      refine (((hy0 ▸ ((hv_diff t ht x).2.differentiableAt (by decide)).hasFDerivAt :
        HasFDerivAt (fun z ↦ v (t, z)) _ (y 0))).comp_hasDerivAt 0
        (hasDerivAt_parabolicSpace x w b k 0)).congr_deriv ?_
      rw [hy0, zero_div, zero_smul, add_zero, map_smul, smul_eq_mul, fderiv_space_eq_inner]
    have htime : HasDerivAt (fun r ↦ v (s r, y r) - v (t, y r)) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]; refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.1 (hv_dt_cont (t, x) ⟨ht, trivial⟩)
        1 zero_lt_one
      let M := |jumpCtrlTimeDeriv v t x| + 1; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      filter_upwards [nhdsWithin_le_nhds ((eventually_sq_lt_nhds (by simpa using hh)).and
        ((((by fun_prop : Continuous fun r : ℝ ↦ (s r, y r)).tendsto' 0 (t, x) (by simp [s, y])
          ).eventually (Metric.ball_mem_nhds (t, x) hδ₁)).and (((by fun_prop : Continuous fun r :
            ℝ ↦ |r| / (2 * (k : ℝ)) * M).tendsto' 0 0 (by simp)).eventually (isOpen_Iio.mem_nhds
          hε)))), self_mem_nhdsWithin] with r ⟨hr0, hrδ, hrε⟩ _
      rw [Prod.dist_eq, max_lt_iff] at hrδ; have hsr := parabolic_s_mem_Ico hk ht hr0
      obtain ⟨τ, hτ, hmvt⟩ := exists_time_mvt hv ht hsr (y r)
      have hsr_le : t ≤ s r := by dsimp only [s]; linarith [div_nonneg (sq_nonneg r) hk_pos.le]
      have hbd : |jumpCtrlTimeDeriv v τ (y r)| ≤ M := by
        have hτ_Ico : τ ∈ Set.Ico (0 : ℝ) T :=
          Set.uIcc_of_le hsr_le ▸ hτ |> fun h ↦ ⟨ht.1.trans h.1, lt_of_le_of_lt h.2 hsr.2⟩
        have := Real.dist_eq _ _ ▸ hball ⟨hτ_Ico, trivial⟩ (dist_uIcc_pair_lt hτ hsr_le hrδ.1 hrδ.2)
        linarith [abs_sub_abs_le_abs_sub (jumpCtrlTimeDeriv v τ (y r)) (jumpCtrlTimeDeriv v t x)]
      rw [zero_add, show s 0 = t by simp [s], sub_self, sub_zero, smul_eq_mul, hmvt,
        show s r - t = r ^ 2 / (2 * (k : ℝ)) by dsimp only [s]; ring,
        show r⁻¹ * (jumpCtrlTimeDeriv v τ (y r) * (r ^ 2 / (2 * (k : ℝ)))) =
          jumpCtrlTimeDeriv v τ (y r) * (r / (2 * (k : ℝ))) by field_simp,
        Real.dist_eq, sub_zero, abs_mul, abs_div, abs_of_pos hk_pos]
      exact (mul_le_mul_of_nonneg_right hbd (div_nonneg (abs_nonneg r) hk_pos.le)).trans_lt
        (by linarith)
    exact ((htime.fun_add hspace).congr_of_eventuallyEq <| .of_forall fun r ↦ by
      rw [jumpCtrlPsiTerm_apply]; dsimp only [s, y, w, b]; ring).congr_deriv (by simp [w])
  · have hs_Ioo : s h ∈ Set.Ioo (0 : ℝ) T :=
      ⟨by dsimp only [s]; linarith [ht.1, div_pos (sq_pos_of_ne_zero hh0) hk_pos],
       by dsimp only [s]; linarith [(div_lt_iff₀' hk_pos).2 hh]⟩
    rw [jumpCtrlPsiTerm_def]; refine ((hasFDerivAt_of_isJumpCtrlC12_of_mem_Ioo hv hs_Ioo
      (y h)).comp_hasDerivAt h ((hasDerivAt_parabolicTime t k h).prodMk
      (hasDerivAt_parabolicSpace x w b k h))).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      inner_add_right, inner_smul_right]
    rw [real_inner_comm (jumpCtrlSpaceGrad v (s h) (y h)) w,
      real_inner_comm (jumpCtrlSpaceGrad v (s h) (y h)) b]; dsimp only [s, y, w, b]; ring

private lemma hasDerivAt_timeShift_spaceGrad_zero (hk : 0 < k) {T : ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsJumpCtrlC12 T v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) (x w b : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun h : ℝ ↦ ⟪w, jumpCtrlSpaceGrad v (t + h ^ 2 / (2 * (k : ℝ)))
        (x + (h / Real.sqrt 2) • w + (h ^ 2 / (2 * (k : ℝ))) • b)⟫_ℝ - ⟪w, jumpCtrlSpaceGrad v t
          (x + (h / Real.sqrt 2) • w + (h ^ 2 / (2 * (k : ℝ))) • b)⟫_ℝ) 0 0 := by
  obtain ⟨_, hv_diff, hv_dt_cont, _, hv_hess_cont⟩ := (isJumpCtrlC12_iff T v).1 hv
  let s : ℝ → ℝ := fun h ↦ t + h ^ 2 / (2 * (k : ℝ))
  let y : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun h ↦ x + (h / Real.sqrt 2) • w + (h ^ 2 / (2 * (k : ℝ))) • b
  let Q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ∑ r : Fin d, ∑ q : Fin d, w r * w q * jumpCtrlSpaceHessian v p.1 p.2 r q
  have hQ_cont : ContinuousOn Q (Set.Ico 0 T ×ˢ Set.univ) := (by fun_prop : Continuous fun M :
    Matrix (Fin d) (Fin d) ℝ ↦ ∑ r, ∑ q, w r * w q * M r q).comp_continuousOn hv_hess_cont
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := mul_pos two_pos (Nat.cast_pos.2 hk)
  rw [hasDerivAt_iff_tendsto_slope_zero]; refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ_dt, hδ_dt, hball_dt⟩ := abs_diff_lt_of_ball (hv_dt_cont (t, x) ⟨ht, trivial⟩)
    (show 0 < (k : ℝ) * ε by positivity)
  obtain ⟨δ_Q, hδ_Q, hball_Q⟩ := abs_diff_lt_of_ball (hQ_cont (t, x) ⟨ht, trivial⟩) (half_pos hε)
  let δ := min δ_dt δ_Q
  filter_upwards [nhdsWithin_le_nhds ((eventually_sq_lt_nhds (mul_pos hk_pos (sub_pos.2 ht.2))).and
    (((by fun_prop : Continuous fun h : ℝ ↦ max (dist (s h) t) (dist (y h) x + |h| * ‖w‖)
      ).tendsto' 0 0 (by simp [s, y])).eventually (isOpen_Iio.mem_nhds (lt_min hδ_dt hδ_Q)))),
    self_mem_nhdsWithin] with h ⟨hhT, hmx⟩ hh_ne
  obtain ⟨hsδ, hyδ⟩ := max_lt_iff.1 hmx; have hsh := parabolic_s_mem_Ico hk ht hhT
  have hsh_le : t ≤ s h := by dsimp only [s]; linarith [div_nonneg (sq_nonneg h) hk_pos.le]
  let φ : ℝ → ℝ → ℝ := fun τ θ ↦ v (τ, y h + θ • w); let Δ : ℝ → ℝ := fun θ ↦ φ (s h) θ - φ t θ
  have hline : ∀ θ : ℝ, HasDerivAt (fun r : ℝ ↦ y h + r • w) w θ :=
    fun θ ↦ by simpa using ((hasDerivAt_id θ).smul_const w).const_add (y h)
  have hφ_d1 : ∀ τ ∈ Set.Ico (0 : ℝ) T, ∀ θ, HasDerivAt (φ τ) (⟪w, jumpCtrlSpaceGrad v τ
      (y h + θ • w)⟫_ℝ) θ := fun τ hτ θ ↦
    ((((hv_diff τ hτ (y h + θ • w)).2.differentiableAt (by decide)).hasFDerivAt :
      HasFDerivAt (fun z ↦ v (τ, z)) _ (y h + θ • w)).comp_hasDerivAt θ (hline θ)).congr_deriv
      (fderiv_space_eq_inner v τ (y h + θ • w) w)
  have hφ_d2 : ∀ τ ∈ Set.Ico (0 : ℝ) T, ∀ θ, HasDerivAt (deriv (φ τ)) (Q (τ, y h + θ • w)) θ :=
    fun τ hτ θ ↦ by
    rw [show deriv (φ τ) = fun r ↦ fderiv ℝ (fun z ↦ v (τ, z)) (y h + r • w) w by
      ext r; rw [(hφ_d1 τ hτ r).deriv, fderiv_space_eq_inner]]
    exact (((hv_diff τ hτ (y h + θ • w)).2.hasFDerivAt_fderiv_apply le_rfl w).comp_hasDerivAt θ
      (hline θ)).congr_deriv ((ContinuousLinearMap.flip_apply _ w w).trans
        (fderiv_fderiv_space_eq_hessian v τ (y h + θ • w) w (hv_diff τ hτ (y h + θ • w)).2))
  have hΔ_d1 : ∀ θ, HasDerivAt Δ (⟪w, jumpCtrlSpaceGrad v (s h) (y h + θ • w)⟫_ℝ -
      ⟪w, jumpCtrlSpaceGrad v t (y h + θ • w)⟫_ℝ) θ := fun θ ↦ (hφ_d1 _ hsh θ).sub (hφ_d1 _ ht θ)
  have hΔ_d2 : ∀ θ, HasDerivAt (deriv Δ) (Q (s h, y h + θ • w) - Q (t, y h + θ • w)) θ := fun θ ↦ by
    rw [show deriv Δ = fun r ↦ deriv (φ (s h)) r - deriv (φ t) r by
      ext r; rw [(hΔ_d1 r).deriv, (hφ_d1 _ hsh r).deriv, (hφ_d1 _ ht r).deriv]]
    exact (hφ_d2 _ hsh θ).sub (hφ_d2 _ ht θ)
  have habs_pos : 0 < |h| := abs_pos.2 hh_ne
  obtain ⟨θ₁, hθ₁, hmvt1⟩ := exists_deriv_eq_slope Δ habs_pos (fun θ _ ↦
    (hΔ_d1 θ).continuousAt.continuousWithinAt) (fun θ _ ↦
      (hΔ_d1 θ).differentiableAt.differentiableWithinAt)
  obtain ⟨θ₂, hθ₂, hmvt2⟩ := exists_deriv_eq_slope (deriv Δ) hθ₁.1 (fun θ _ ↦
    (hΔ_d2 θ).continuousAt.continuousWithinAt) (fun θ _ ↦
      (hΔ_d2 θ).differentiableAt.differentiableWithinAt)
  obtain ⟨τ₁, hτ₁, htmvt1⟩ := exists_time_mvt hv ht hsh (y h + |h| • w)
  obtain ⟨τ₂, hτ₂, htmvt2⟩ := exists_time_mvt hv ht hsh (y h)
  have hτ_Ico : ∀ τ ∈ Set.uIcc t (s h), τ ∈ Set.Ico (0 : ℝ) T := fun τ hτ ↦ by
    rw [Set.uIcc_of_le hsh_le] at hτ; exact ⟨ht.1.trans hτ.1, lt_of_le_of_lt hτ.2 hsh.2⟩
  have hdist_space : ∀ θ, |θ| ≤ |h| → dist (y h + θ • w) x < δ := fun θ hθ ↦ by
    have : dist (y h + θ • w) (y h) = |θ| * ‖w‖ := by simp [dist_eq_norm, norm_smul]
    linarith [dist_triangle (y h + θ • w) (y h) x, mul_le_mul_of_nonneg_right hθ (norm_nonneg w)]
  have hterm1 : |Δ |h| - Δ 0| / h ^ 2 < ε / 2 := by
    have hΔ_diff : Δ |h| - Δ 0 = (jumpCtrlTimeDeriv v τ₁ (y h + |h| • w) -
        jumpCtrlTimeDeriv v τ₂ (y h)) * (h ^ 2 / (2 * (k : ℝ))) := by
      dsimp only [Δ, φ]; rw [zero_smul, add_zero, htmvt1, htmvt2]; ring
    have hd0 : dist (y h) x < δ := by simpa using hdist_space 0 (by simp)
    have hm := hball_dt ⟨hτ_Ico τ₁ hτ₁, trivial⟩ ⟨hτ_Ico τ₂ hτ₂, trivial⟩ (dist_uIcc_pair_lt hτ₁
      hsh_le (hsδ.trans_le (min_le_left _ _)) ((hdist_space |h| (by rw [abs_abs])).trans_le
        (min_le_left _ _))) (dist_uIcc_pair_lt hτ₂ hsh_le (hsδ.trans_le (min_le_left _ _))
      (hd0.trans_le (min_le_left _ _)))
    rw [show |Δ |h| - Δ 0| / h ^ 2 =
        |jumpCtrlTimeDeriv v τ₁ (y h + |h| • w) - jumpCtrlTimeDeriv v τ₂ (y h)| / (2 * (k : ℝ)) by
      rw [hΔ_diff, abs_mul, abs_div, abs_of_pos (sq_pos_of_ne_zero hh_ne), abs_of_pos hk_pos,
        mul_div_assoc', div_div, mul_comm (2 * (k : ℝ)) (h ^ 2), ← div_div,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hh_ne)], div_lt_iff₀ hk_pos]; linarith
  have hterm2 : |deriv (deriv Δ) θ₂| < ε / 2 := by
    rw [(hΔ_d2 θ₂).deriv]
    have hθ₂_le : |θ₂| ≤ |h| := (abs_of_pos hθ₂.1).symm ▸ hθ₂.2.le.trans hθ₁.2.le
    exact hball_Q ⟨hsh, trivial⟩ ⟨ht, trivial⟩ (Prod.dist_eq.trans_lt <| max_lt (hsδ.trans_le
      (min_le_right _ _)) ((hdist_space θ₂ hθ₂_le).trans_le (min_le_right _ _)))
      (Prod.dist_eq.trans_lt <| max_lt (by simp [hδ_Q])
        ((hdist_space θ₂ hθ₂_le).trans_le (min_le_right _ _)))
  have hbound : |h|⁻¹ * |deriv Δ 0| ≤ |Δ |h| - Δ 0| / h ^ 2 + |deriv (deriv Δ) θ₂| := by
    have hm2 := congrArg (· * θ₁) hmvt2; rw [sub_zero, div_mul_cancel₀ _ hθ₁.1.ne'] at hm2
    rw [sub_zero] at hmvt1
    have hb : |h|⁻¹ * |deriv Δ 0| ≤ |h|⁻¹ * (|Δ |h| - Δ 0| / |h| + |deriv (deriv Δ) θ₂| * θ₁) :=
      mul_le_mul_of_nonneg_left (by
        rw [show deriv Δ 0 = (Δ |h| - Δ 0) / |h| - deriv (deriv Δ) θ₂ * θ₁ by linarith]
        exact (abs_sub _ _).trans_eq <| by
          rw [abs_div, abs_of_pos habs_pos, abs_mul, abs_of_pos hθ₁.1]) (inv_nonneg.2 habs_pos.le)
    rw [show |h|⁻¹ * (|Δ |h| - Δ 0| / |h| + |deriv (deriv Δ) θ₂| * θ₁) = |Δ |h| - Δ 0| / h ^ 2 +
        |deriv (deriv Δ) θ₂| * (θ₁ / |h|) by rw [← sq_abs h]; field_simp [habs_pos.ne']] at hb
    linarith [mul_le_of_le_one_right (abs_nonneg (deriv (deriv Δ) θ₂))
      ((div_le_one habs_pos).2 hθ₁.2.le)]
  change dist (h⁻¹ • _) 0 < ε; dsimp only [s, y] at hΔ_d1 ⊢
  rw [zero_add, Real.dist_eq, sub_zero, show t + 0 ^ 2 / (2 * (k : ℝ)) = t by simp, sub_self,
    sub_zero, smul_eq_mul, ← show deriv Δ 0 = ⟪w, jumpCtrlSpaceGrad v (t + h ^ 2 / (2 * (k : ℝ)))
      (x + (h / Real.sqrt 2) • w + (h ^ 2 / (2 * (k : ℝ))) • b)⟫_ℝ - ⟪w, jumpCtrlSpaceGrad v t
        (x + (h / Real.sqrt 2) • w + (h ^ 2 / (2 * (k : ℝ))) • b)⟫_ℝ by
      simpa [s, y] using (hΔ_d1 0).deriv, abs_mul, abs_inv]; linarith

private lemma sum_jumpCtrlPsiTerm_second_order_eq (hk : 0 < k)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    (∑ i : Fin k, ((1 / (k : ℝ)) * (jumpCtrlTimeDeriv v t x + ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ)
      + (1 / 2 : ℝ) * ∑ r : Fin d, ∑ s : Fin d, σ t x a r i * σ t x a s i *
        jumpCtrlSpaceHessian v t x r s)) = jumpCtrlTimeDeriv v t x +
      jumpCtrlDiffusionOp β σ v t x a := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_one_div_cancel hk_ne, one_mul, ← Finset.mul_sum, jumpCtrlDiffusionOp_apply,
    trace_mul_transpose_mul_eq_sum, add_assoc]
  congr 3; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, Matrix.mul_apply]; simp [Matrix.transpose_apply]

section PsiTheorems
variable (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)

/-- First derivative of `jumpCtrlPsiTerm` at `h = 0` for `v` in `IsJumpCtrlC12 T`. -/
theorem deriv_jumpCtrlPsiTerm_zero (hk : 0 < k) {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsJumpCtrlC12 T v) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d))
    (a : A) (i : Fin k) : deriv (jumpCtrlPsiTerm β σ v t x a i) 0 =
      (1 / Real.sqrt 2) * ⟪WithLp.toLp 2 (fun j ↦ σ t x a j i), jumpCtrlSpaceGrad v t x⟫_ℝ := by
  have h := (hasDerivAt_jumpCtrlPsiTerm_of_abs_lt hk β σ hv ht x a i
    (by rw [zero_pow two_ne_zero]; exact mul_pos (by positivity) (sub_pos.2 ht.2))).deriv
  simpa only [zero_div, zero_mul, zero_add, add_zero, zero_pow two_ne_zero, zero_smul] using h

/-- First derivative of `jumpCtrlPsi` at `h = 0` for `v` in `IsJumpCtrlC12 T`. -/
theorem deriv_jumpCtrlPsi_zero (hk : 0 < k) {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsJumpCtrlC12 T v) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d))
    (a : A) : deriv (jumpCtrlPsi β σ v t x a) 0 = ∑ i : Fin k, (1 / Real.sqrt 2) *
      ⟪WithLp.toLp 2 (fun j ↦ σ t x a j i), jumpCtrlSpaceGrad v t x⟫_ℝ := by
  have h0 : (0 : ℝ) ^ 2 < 2 * (k : ℝ) * (T - t) := by
    rw [zero_pow two_ne_zero]; exact mul_pos (by positivity) (sub_pos.2 ht.2)
  rw [jumpCtrlPsi_def]; exact (HasDerivAt.fun_sum fun i _ ↦ by
    simpa only [zero_div, zero_mul, zero_add, add_zero, zero_pow two_ne_zero, zero_smul] using
      hasDerivAt_jumpCtrlPsiTerm_of_abs_lt hk β σ hv ht x a i h0).deriv

/-- Explicit derivative at `0` of `deriv (jumpCtrlPsiTerm β σ v t x a i)` for any parabolic
$C^{1,2}([0, T) \times \mathbb{R}^d)$ function `v` and any `t ∈ [0, T)`. -/
theorem hasDerivAt_deriv_jumpCtrlPsiTerm_zero (hk : 0 < k)
    {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsJumpCtrlC12 T v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) (a : A) (i : Fin k) :
    HasDerivAt (deriv (jumpCtrlPsiTerm β σ v t x a i))
      ((1 / (k : ℝ)) * (jumpCtrlTimeDeriv v t x + ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ) +
        (1 / 2 : ℝ) * ∑ r : Fin d, ∑ s : Fin d,
          σ t x a r i * σ t x a s i * jumpCtrlSpaceHessian v t x r s) 0 := by
  obtain ⟨_, hv_diff, hv_dt_cont, hv_grad_cont, _⟩ := (isJumpCtrlC12_iff T v).1 hv
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ σ t x a j i); let b := β t x a
  let s : ℝ → ℝ := fun h ↦ t + h ^ 2 / (2 * (k : ℝ))
  let y : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun h ↦ x + (h / Real.sqrt 2) • w + (h ^ 2 / (2 * (k : ℝ))) • b
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h2kT_pos : (0 : ℝ) < 2 * (k : ℝ) * (T - t) := mul_pos (by positivity) (sub_pos.2 ht.2)
  have hsy_tendsto :
      Tendsto (fun h : ℝ ↦ (s h, y h)) (𝓝[≠] 0) (𝓝[Set.Ico (0 : ℝ) T ×ˢ Set.univ] (t, x)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((by fun_prop : Continuous fun h :
        ℝ ↦ (s h, y h)).tendsto' 0 (t, x) (by simp [s, y])) ((eventually_sq_lt_nhds
      h2kT_pos).mono fun _ hh ↦ Set.mk_mem_prod (parabolic_s_mem_Ico hk ht hh) trivial)).mono_left
      nhdsWithin_le_nhds
  have hd_lin : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : ℝ × EuclideanSpace ℝ (Fin d) → E} {L : E},
      Tendsto g (𝓝[Set.Ico (0 : ℝ) T ×ˢ Set.univ] (t, x)) (𝓝 L) → ∀ φ : E → ℝ, Continuous φ →
      HasDerivAt (fun h : ℝ ↦ (h / (k : ℝ)) * φ (g (s h, y h))) ((1 / (k : ℝ)) * φ L) 0 := by
    intro E _ _ g L hg φ hφ; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (((hφ.tendsto L).comp (hg.comp hsy_tendsto)).const_mul (1 / (k : ℝ))).congr'
      (eventually_nhdsWithin_iff.2 <| .of_forall fun h hh0 ↦ ?_)
    have hne : h ≠ 0 := Set.mem_compl_singleton_iff.1 hh0
    simp only [Function.comp_apply, zero_add, zero_div, zero_mul, sub_zero, smul_eq_mul]
    field_simp [hne, hk_ne]
  have hd1 := hd_lin (hv_dt_cont (t, x) ⟨ht, trivial⟩).tendsto id continuous_id
  have hd2 := hd_lin (hv_grad_cont (t, x) ⟨ht, trivial⟩).tendsto (fun g ↦ ⟪b, g⟫_ℝ)
    (continuous_const.inner continuous_id)
  have hd3_space : HasDerivAt (fun h : ℝ ↦ (1 / Real.sqrt 2) * ⟪w, jumpCtrlSpaceGrad v t (y h)⟫_ℝ)
      ((1 / 2 : ℝ) * ∑ r : Fin d, ∑ q : Fin d,
        σ t x a r i * σ t x a q i * jumpCtrlSpaceHessian v t x r q) 0 := by
    rw [show (fun h : ℝ ↦ (1 / Real.sqrt 2) * ⟪w, jumpCtrlSpaceGrad v t (y h)⟫_ℝ) =
        fun h ↦ (1 / Real.sqrt 2) * fderiv ℝ (fun z ↦ v (t, z)) (y h) w by
      ext h; rw [fderiv_space_eq_inner]]
    have hy0 : y 0 = x := by simp [y]
    have hcomp := (((hy0 ▸ (hv_diff t ht x).2 : ContDiffAt ℝ 2 (fun z ↦ v (t, z))
      (y 0)).hasFDerivAt_fderiv_apply le_rfl w).comp_hasDerivAt 0
      (hasDerivAt_parabolicSpace x w b k 0)).const_mul (1 / Real.sqrt 2)
    rw [hy0] at hcomp; refine hcomp.congr_deriv ?_
    rw [zero_div, zero_smul, add_zero, ContinuousLinearMap.flip_apply, map_smul, smul_apply,
      smul_eq_mul, ← mul_assoc, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num),
      fderiv_fderiv_space_eq_hessian v t x w (hv_diff t ht x).2]
  have hd3 : HasDerivAt (fun h : ℝ ↦ (1 / Real.sqrt 2) * ⟪w, jumpCtrlSpaceGrad v (s h) (y h)⟫_ℝ)
      ((1 / 2 : ℝ) * ∑ r : Fin d, ∑ q : Fin d,
        σ t x a r i * σ t x a q i * jumpCtrlSpaceHessian v t x r q) 0 :=
    ((hd3_space.fun_add ((hasDerivAt_timeShift_spaceGrad_zero hk hv ht x w b).const_mul
      (1 / Real.sqrt 2))).congr_of_eventuallyEq <| .of_forall fun r ↦ by
      dsimp only [s, y]; ring).congr_deriv (by simp)
  exact ((hd1.fun_add hd2).fun_add hd3).congr_deriv (by dsimp only [b]; simp only [id_eq]; ring)
    |>.congr_of_eventuallyEq ((eventually_sq_lt_nhds h2kT_pos).mono fun _ hh ↦
      (hasDerivAt_jumpCtrlPsiTerm_of_abs_lt hk β σ hv ht x a i hh).deriv)

/-- Second derivative at `h = 0` of `jumpCtrlPsiTerm` on `IsJumpCtrlC12 T`. -/
theorem deriv_deriv_jumpCtrlPsiTerm_zero (hk : 0 < k) {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsJumpCtrlC12 T v) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d))
    (a : A) (i : Fin k) : deriv (deriv (jumpCtrlPsiTerm β σ v t x a i)) 0 = (1 / (k : ℝ)) *
      (jumpCtrlTimeDeriv v t x + ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ) + (1 / 2 : ℝ) * ∑ r : Fin d,
        ∑ s : Fin d, σ t x a r i * σ t x a s i * jumpCtrlSpaceHessian v t x r s :=
  (hasDerivAt_deriv_jumpCtrlPsiTerm_zero β σ hk hv ht x a i).deriv

/-- Directional second-derivative trace identity on `IsJumpCtrlC12 T`: for `k > 0` and `t ∈ [0, T)`,
`ψ''(0) = ∂_t v(t, x) + β(t, x, a)ᵀ ∇_x v(t, x) + (1 / 2) Tr[σ σᵀ(t, x, a) ∇²_x v(t, x)]`. -/
theorem deriv_deriv_jumpCtrlPsi_zero (hk : 0 < k) {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsJumpCtrlC12 T v) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d))
    (a : A) : deriv (deriv (jumpCtrlPsi β σ v t x a)) 0 =
      jumpCtrlTimeDeriv v t x + jumpCtrlDiffusionOp β σ v t x a := by
  have hev : deriv (jumpCtrlPsi β σ v t x a) =ᶠ[𝓝 0]
      fun h ↦ ∑ i : Fin k, deriv (jumpCtrlPsiTerm β σ v t x a i) h := by
    filter_upwards [eventually_sq_lt_nhds (mul_pos (mul_pos two_pos (Nat.cast_pos.2 hk))
      (sub_pos.2 ht.2))] with h hh
    rw [jumpCtrlPsi_def, deriv_fun_sum fun i _ ↦
      (hasDerivAt_jumpCtrlPsiTerm_of_abs_lt hk β σ hv ht x a i hh).differentiableAt]
  rw [hev.deriv_eq, (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivAt_deriv_jumpCtrlPsiTerm_zero β σ hk hv ht x a i).deriv,
    sum_jumpCtrlPsiTerm_second_order_eq hk β σ]
end PsiTheorems

/-- Directional second-derivative trace identity on `IsInJumpCtrlClassV`. -/
theorem deriv_deriv_jumpCtrlPsi_zero_of_classV [MeasurableSpace Z] {μZ : Measure Z} (hk : 0 < k)
    {T : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d)}
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsInJumpCtrlClassV μZ T D U γ v)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    deriv (deriv (jumpCtrlPsi β σ v t x a)) 0 = jumpCtrlTimeDeriv v t x +
      jumpCtrlDiffusionOp β σ v t x a :=
  deriv_deriv_jumpCtrlPsi_zero β σ hk ((isInJumpCtrlClassV_iff ..).1 hv).1 ht x a

/-- Point-local `ContDiffAt ℝ 2 v (t, x)` version of the directional second-derivative trace
identity at `(t, x)`. -/
theorem deriv_deriv_jumpCtrlPsi_zero_of_contDiffAt (hk : 0 < k)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : ContDiffAt ℝ 2 v (t, x)) (a : A) : deriv (deriv (jumpCtrlPsi β σ v t x a)) 0 =
      jumpCtrlTimeDeriv v t x + jumpCtrlDiffusionOp β σ v t x a := by
  have hterm : ∀ i : Fin k, ContDiffAt ℝ 2 (jumpCtrlPsiTerm β σ v t x a i) 0 ∧
      deriv (deriv (jumpCtrlPsiTerm β σ v t x a i)) 0 = (1 / (k : ℝ)) *
        (jumpCtrlTimeDeriv v t x + ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ) + (1 / 2 : ℝ) *
          ∑ r : Fin d, ∑ s : Fin d, σ t x a r i * σ t x a s i * jumpCtrlSpaceHessian v t x r s :=
    fun i ↦ by
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ σ t x a j i)
    let c₁ : ℝ := 1 / (2 * (k : ℝ)); let c₂ : ℝ := 1 / Real.sqrt 2; let u := ((1 : ℝ), β t x a)
    let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) :=
      fun h ↦ (t, x) + (h ^ 2 * c₁) • u + (h * c₂) • ((0 : ℝ), w)
    have hEq : jumpCtrlPsiTerm β σ v t x a i = v ∘ γ := by
      ext h; rw [jumpCtrlPsiTerm_apply, Function.comp_apply]; congr 1
      ext <;> simp [γ, u, w, c₁, c₂, div_eq_mul_inv, add_assoc, add_comm, add_left_comm]
    have hγ0 : γ 0 = (t, x) := by simp [γ]
    have hγ_c2 : ContDiffAt ℝ 2 γ 0 := ((contDiff_const.add (((contDiff_id.pow 2).mul
      contDiff_const).smul contDiff_const)).add ((contDiff_id.mul contDiff_const).smul
      contDiff_const)).contDiffAt
    refine ⟨hEq ▸ (by simpa [hγ0] using hv : ContDiffAt ℝ 2 v (γ 0)).comp 0 hγ_c2, ?_⟩
    have hderiv_γ : deriv γ = fun h ↦ (2 * h * c₁) • u + c₂ • ((0 : ℝ), w) := funext fun h ↦
      ((by simpa [mul_assoc] using (hasDerivAt_pow 2 h).mul_const c₁ :
        HasDerivAt (fun s ↦ s ^ 2 * c₁) _ h).smul_const u |>.const_add (t, x) |>.fun_add
        ((by simpa using (hasDerivAt_id h).mul_const c₂ :
          HasDerivAt (fun s ↦ s * c₂) _ h).smul_const ((0 : ℝ), w))).deriv
    rw [show deriv (deriv (jumpCtrlPsiTerm β σ v t x a i)) 0 = iteratedDeriv 2 (v ∘ γ) 0 by
        rw [hEq, iteratedDeriv_succ, iteratedDeriv_one],
      TauCeti.iteratedDeriv_two_comp (γ := γ) (hγ0.symm ▸ hv) hγ_c2, hγ0,
      show deriv γ 0 = (0, c₂ • w) by rw [hderiv_γ]; ext <;> simp,
      show iteratedDeriv 2 γ 0 = (2 * c₁) • u by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_γ]
        exact ((((by simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c₁ :
          HasDerivAt (fun h : ℝ ↦ 2 * h * c₁) (2 * c₁) 0).smul_const u).add_const
          (c₂ • ((0 : ℝ), w)))).deriv]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have h1 : fderiv ℝ v (t, x) ((2 * c₁) • u) =
        (1 / (k : ℝ)) * (jumpCtrlTimeDeriv v t x + ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ) := by
      rw [map_smul, smul_eq_mul, show 2 * c₁ = 1 / (k : ℝ) by dsimp only [c₁]; field_simp,
        TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
          (hv.differentiableAt (by decide)) u]
      dsimp only [u]; rw [fderiv_apply_one_eq_deriv, ← jumpCtrlTimeDeriv_apply,
        jumpCtrlSpaceGrad_apply, inner_gradient_right, conj_trivial]
    have h2 : fderiv ℝ (fderiv ℝ v) (t, x) (0, c₂ • w) (0, c₂ • w) = (1 / 2 : ℝ) * ∑ r : Fin d,
        ∑ s : Fin d, σ t x a r i * σ t x a s i * jumpCtrlSpaceHessian v t x r s := by
      rw [← TauCeti.fderiv_fderiv_slice_right_apply hv (c₂ • w) (c₂ • w), map_smul, map_smul,
        smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, show c₂ * c₂ = 1 / 2 by
          dsimp only [c₂]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]]
      exact congrArg _ <| fderiv_fderiv_space_eq_hessian v t x w
        ((by simpa using hv : ContDiffAt ℝ 2 v _).comp x (contDiffAt_const.prodMk contDiffAt_id))
    rw [h1, h2, add_comm]
  have hev : deriv (jumpCtrlPsi β σ v t x a) =ᶠ[𝓝 0]
      fun h ↦ ∑ i : Fin k, deriv (jumpCtrlPsiTerm β σ v t x a i) h := by
    filter_upwards [eventually_all.2 fun i : Fin k ↦ (((hterm i).1).eventually (by simp)).mono
      fun h hh ↦ hh.differentiableAt (by decide)] with h hh
    rw [jumpCtrlPsi_def, deriv_fun_sum fun i _ ↦ hh i]
  rw [hev.deriv_eq, deriv_fun_sum fun i _ ↦
    ((((hterm i).1).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  simp_rw [(hterm _).2]; exact sum_jumpCtrlPsiTerm_second_order_eq hk β σ v t x a

section PsiHamiltonians
variable (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
  (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
  (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))

/-- Directional second-derivative representation of `ℋ(t, x, v, a)` on `IsJumpCtrlC12 T`. -/
theorem jumpCtrlExtHamiltonian_eq_deriv_deriv_jumpCtrlPsi [MeasurableSpace Z] (μZ : Measure Z)
    (hk : 0 < k) {T : ℝ} {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsJumpCtrlC12 T v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a = deriv (deriv (jumpCtrlPsi β σ v t x a)) 0 +
      f t x a + lam t x a * jumpCtrlJumpIntegral μZ γ v t x a := by
  rw [deriv_deriv_jumpCtrlPsi_zero β σ hk hv ht x a, jumpCtrlExtHamiltonian_apply,
    jumpCtrlHamiltonian_apply]; ring

/-- Directional second-derivative representation of `G_ζ(t, x, z, v, a)` on `IsJumpCtrlC12 T`.
-/
theorem jumpCtrlG_eq_deriv_deriv_jumpCtrlPsi (hk : 0 < k) {T : ℝ} (ζ : ℝ)
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsJumpCtrlC12 T v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) (z : Z) (a : A) :
    jumpCtrlG f β σ lam γ ζ v t x z a = v (t, x) + ζ *
      (deriv (deriv (jumpCtrlPsi β σ v t x a)) 0 + f t x a +
        lam t x a * jumpCtrlJumpDiff γ v t x z a) := by
  rw [deriv_deriv_jumpCtrlPsi_zero β σ hk hv ht x a, jumpCtrlG_apply]; ring

/-- Directional second-derivative representation of `𝒢(t, x, z, v, a)` on `IsJumpCtrlC12 T`. -/
theorem jumpCtrlCalG_eq_deriv_deriv_jumpCtrlPsi (hk : 0 < k) {T : ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsJumpCtrlC12 T v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) (z : Z) (a : A) :
    jumpCtrlCalG f β σ lam γ v t x z a = deriv (deriv (jumpCtrlPsi β σ v t x a)) 0 + f t x a +
      lam t x a * jumpCtrlJumpDiff γ v t x z a := by
  rw [deriv_deriv_jumpCtrlPsi_zero β σ hk hv ht x a, jumpCtrlCalG_apply]; ring
end PsiHamiltonians
end DirectionalSecondDerivative

end Papers.arxiv_2505_15602
end

