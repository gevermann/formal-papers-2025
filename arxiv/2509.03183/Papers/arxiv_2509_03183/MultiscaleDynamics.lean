module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Lapo, Samuele Mosso,
   J. Nathan Kutz, "Phasor notation of Dynamic Mode Decomposition",
   arXiv:2509.03183 (v1), https://arxiv.org/abs/2509.03183v1.
   Original paper copyright (c) 2025 Karl Lapo, Samuele Mosso, J. Nathan Kutz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Multi-Scale Oscillator Dynamics and Orthogonal Mixing

Analytical formalization of the multi-scale coupled oscillator subsystem from Karl Lapo,
Samuele Mosso, and J. Nathan Kutz, *Phasor notation of Dynamic Mode Decomposition*
(`arXiv:2509.03183v1`), under `namespace Papers.arxiv_2509_03183`:
- the FitzHugh–Nagumo slow relaxation oscillator (`fitzhughNagumoField`), its unique equilibrium
  with voltage in `(-1, 0)`, its coordinate divergence (`fitzhughNagumoDivergence`), and high-`|v|`
  dissipativity;
- the unforced Duffing fast nonlinear oscillator (`duffingField`), its unique equilibrium at the
  origin, positive-definite Hamiltonian energy (`duffingEnergy`), exact conservation along smooth
  trajectories, and uniform state bounds;
- the 40-dimensional spatial stacking (`stackSlow`, `stackFast`), `O(40)` orthogonal mixing
  (`orthogonalMix`, `multiscaleOscillatorSignal`), slow/fast orthogonality, exact
  `10 (v² + w² + p² + q²)` energy conservation, and the benchmark rotation
  `pythagoreanMixOrthogonal`.

## Main declarations

- **FitzHugh–Nagumo slow mode**: `Papers.arxiv_2509_03183.fitzhughNagumoField`,
  `Papers.arxiv_2509_03183.fitzhughNagumoField_eq_zero_iff`,
  `Papers.arxiv_2509_03183.strictMono_fitzhughNagumo_cubic`,
  `Papers.arxiv_2509_03183.exists_fitzhughNagumo_cubic_root_mem_Ioo`,
  `Papers.arxiv_2509_03183.fitzhughNagumoEquilibrium`,
  `Papers.arxiv_2509_03183.existsUnique_fitzhughNagumoField_eq_zero`,
  `Papers.arxiv_2509_03183.fitzhughNagumoField_fst_mem_Ioo_of_eq_zero`,
  `Papers.arxiv_2509_03183.fitzhughNagumoDivergence`,
  `Papers.arxiv_2509_03183.hasDerivAt_fitzhughNagumoField_fst`,
  `Papers.arxiv_2509_03183.hasDerivAt_fitzhughNagumoField_snd`,
  `Papers.arxiv_2509_03183.hasDerivAt_fitzhughNagumoField_divergence`,
  `Papers.arxiv_2509_03183.deriv_fst_add_deriv_snd_fitzhughNagumoField`,
  `Papers.arxiv_2509_03183.fitzhughNagumoDivergence_neg`,
  `Papers.arxiv_2509_03183.fitzhughNagumoDivergence_two`.
- **Unforced Duffing fast mode**: `Papers.arxiv_2509_03183.duffingField`,
  `Papers.arxiv_2509_03183.duffingField_eq_zero_iff`, `Papers.arxiv_2509_03183.duffingEnergy`,
  `Papers.arxiv_2509_03183.duffingEnergy_nonneg`,
  `Papers.arxiv_2509_03183.duffingEnergy_eq_zero_iff`,
  `Papers.arxiv_2509_03183.hasDerivAt_duffingEnergy`,
  `Papers.arxiv_2509_03183.duffingEnergy_eq_of_hasDerivAt`,
  `Papers.arxiv_2509_03183.duffing_trajectory_fst_sq_le`,
  `Papers.arxiv_2509_03183.duffing_trajectory_snd_sq_le`.
- **40D stacking & mixing**: `Papers.arxiv_2509_03183.stackSlow`,
  `Papers.arxiv_2509_03183.stackFast`, `Papers.arxiv_2509_03183.orthogonalMix`,
  `Papers.arxiv_2509_03183.multiscaleOscillatorSignal`,
  `Papers.arxiv_2509_03183.multiscaleOscillatorSignal_eq_add`,
  `Papers.arxiv_2509_03183.sum_stackSlow_mul_stackFast`,
  `Papers.arxiv_2509_03183.sum_orthogonalMix_mul_orthogonalMix`,
  `Papers.arxiv_2509_03183.sum_orthogonalMix_stackSlow_mul_stackFast`,
  `Papers.arxiv_2509_03183.sum_orthogonalMix_sq`,
  `Papers.arxiv_2509_03183.sum_multiscaleOscillatorSignal_sq`,
  `Papers.arxiv_2509_03183.pythagoreanMixOrthogonal`,
  `Papers.arxiv_2509_03183.pythagoreanMixOrthogonal_ne_one`.

## Source correspondence

Anchored to `main_article_arxiv.tex` (`arXiv:2509.03183v1`):
- Subsection 4.2, `\label{eq:slow-mode}` (lines 307–311, 317) and Subsection 4.3 (line 356):
  FitzHugh–Nagumo slow dynamics, equilibrium, and divergence.
- Subsection 4.2, `\label{eq:fast-mode}` (lines 312–317): unforced Duffing fast dynamics and
  Hamiltonian energy conservation.
- Subsection 4.2, spatial stacking and orthogonal mixing (lines 317–325): 40-dimensional stacking
  and `O(40)` norm preservation.

## Formalization notes

- **Subsection 4.2 (`main_article_arxiv.tex`, line 322, `arXiv:2509.03183v1`)**: The displayed
  block row writes `u & v & \cdots & u & v` for the ten stacked copies of the slow FitzHugh–Nagumo
  state pair `[v, w]` specified in the immediately preceding sentence (line 317). Formalized via
  `Papers.arxiv_2509_03183.stackSlow v w`.
-/

public section

namespace Papers.arxiv_2509_03183

/-! ### 1. FitzHugh–Nagumo Slow Mode -/

/-- Planar vector field of the FitzHugh–Nagumo slow oscillator with time-scale parameter `τ₁`:
`v' = v - (1/3) v³ - w + 13/20`, `w' = (v + 7/10 - (4/5) w) / τ₁`. -/
noncomputable def fitzhughNagumoField (τ₁ : ℝ) (vw : ℝ × ℝ) : ℝ × ℝ :=
  (vw.1 - (1 / 3 : ℝ) * vw.1 ^ 3 - vw.2 + (13 / 20 : ℝ),
   (vw.1 + (7 / 10 : ℝ) - (4 / 5 : ℝ) * vw.2) / τ₁)

/-- Definitional unfolding of `fitzhughNagumoField`. -/
theorem fitzhughNagumoField_def (τ₁ : ℝ) (vw : ℝ × ℝ) :
    fitzhughNagumoField τ₁ vw =
      (vw.1 - (1 / 3 : ℝ) * vw.1 ^ 3 - vw.2 + (13 / 20 : ℝ),
       (vw.1 + (7 / 10 : ℝ) - (4 / 5 : ℝ) * vw.2) / τ₁) := by rfl

/-- First coordinate of `fitzhughNagumoField`. -/
@[simp, grind =]
theorem fitzhughNagumoField_fst (τ₁ : ℝ) (vw : ℝ × ℝ) :
    (fitzhughNagumoField τ₁ vw).1 =
      vw.1 - (1 / 3 : ℝ) * vw.1 ^ 3 - vw.2 + (13 / 20 : ℝ) := by rfl

/-- Second coordinate of `fitzhughNagumoField`. -/
@[simp, grind =]
theorem fitzhughNagumoField_snd (τ₁ : ℝ) (vw : ℝ × ℝ) :
    (fitzhughNagumoField τ₁ vw).2 =
      (vw.1 + (7 / 10 : ℝ) - (4 / 5 : ℝ) * vw.2) / τ₁ := by rfl

/-- For nonzero time scale `τ₁`, equilibria of `fitzhughNagumoField` are characterized by the
linear nullcline `w = (5/4) v + 7/8` together with the depressed cubic equation
`(1/3) v³ + (1/4) v + 9/40 = 0`. -/
theorem fitzhughNagumoField_eq_zero_iff {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (vw : ℝ × ℝ) :
    fitzhughNagumoField τ₁ vw = (0, 0) ↔
      vw.2 = (5 / 4 : ℝ) * vw.1 + (7 / 8 : ℝ) ∧
        (1 / 3 : ℝ) * vw.1 ^ 3 + (1 / 4 : ℝ) * vw.1 + (9 / 40 : ℝ) = 0 := by
  simp only [Prod.ext_iff, fitzhughNagumoField_fst, fitzhughNagumoField_snd, div_eq_zero_iff,
    or_iff_left hτ₁]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The reduced FitzHugh–Nagumo equilibrium cubic `v ↦ (1/3) v³ + (1/4) v + 9/40` is strictly
increasing on `ℝ`. -/
theorem strictMono_fitzhughNagumo_cubic :
    StrictMono (fun v : ℝ ↦ (1 / 3 : ℝ) * v ^ 3 + (1 / 4 : ℝ) * v + (9 / 40 : ℝ)) := by
  intro a b hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hquad : 0 < (1 / 3 : ℝ) * ((a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2) + (1 / 4 : ℝ) := by
    positivity
  have hpos := mul_pos hba hquad
  linarith

/-- By the intermediate value theorem, the reduced FitzHugh–Nagumo equilibrium cubic has a root
strictly inside `(-1, 0)`. -/
theorem exists_fitzhughNagumo_cubic_root_mem_Ioo :
    ∃ v ∈ Set.Ioo (-1 : ℝ) 0, (1 / 3 : ℝ) * v ^ 3 + (1 / 4 : ℝ) * v + (9 / 40 : ℝ) = 0 := by
  let g : ℝ → ℝ := fun v ↦ (1 / 3 : ℝ) * v ^ 3 + (1 / 4 : ℝ) * v + (9 / 40 : ℝ)
  have hmem : (0 : ℝ) ∈ Set.Ioo (g (-1)) (g 0) := by
    simp only [g, Set.mem_Ioo]
    norm_num
  exact intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) (by fun_prop) hmem

private lemma existsUnique_fitzhughNagumo_cubic_root :
    ∃! v : ℝ, (1 / 3 : ℝ) * v ^ 3 + (1 / 4 : ℝ) * v + (9 / 40 : ℝ) = 0 := by
  rcases exists_fitzhughNagumo_cubic_root_mem_Ioo with ⟨v₀, _, hv₀⟩
  exact ⟨v₀, hv₀, fun v hv ↦ strictMono_fitzhughNagumo_cubic.injective (hv.trans hv₀.symm)⟩

/-- The canonical `τ₁`-independent equilibrium point `(v*, w*)` of the FitzHugh–Nagumo slow
oscillator. -/
noncomputable def fitzhughNagumoEquilibrium : ℝ × ℝ :=
  let v := Exists.choose existsUnique_fitzhughNagumo_cubic_root.exists
  (v, (5 / 4 : ℝ) * v + (7 / 8 : ℝ))

/-- Specification of `fitzhughNagumoEquilibrium` on the nullcline and cubic equations. -/
theorem fitzhughNagumoEquilibrium_spec :
    fitzhughNagumoEquilibrium.2 = (5 / 4 : ℝ) * fitzhughNagumoEquilibrium.1 + (7 / 8 : ℝ) ∧
      (1 / 3 : ℝ) * fitzhughNagumoEquilibrium.1 ^ 3 +
        (1 / 4 : ℝ) * fitzhughNagumoEquilibrium.1 + (9 / 40 : ℝ) = 0 :=
  ⟨by rfl, Exists.choose_spec existsUnique_fitzhughNagumo_cubic_root.exists⟩

/-- `fitzhughNagumoEquilibrium` is an equilibrium of `fitzhughNagumoField` for every `τ₁ ≠ 0`. -/
theorem fitzhughNagumoField_equilibrium_eq_zero {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) :
    fitzhughNagumoField τ₁ fitzhughNagumoEquilibrium = (0, 0) :=
  (fitzhughNagumoField_eq_zero_iff hτ₁ fitzhughNagumoEquilibrium).mpr fitzhughNagumoEquilibrium_spec

/-- The equilibrium voltage of `fitzhughNagumoEquilibrium` lies strictly in `(-1, 0)`. -/
theorem fitzhughNagumoEquilibrium_fst_mem_Ioo :
    fitzhughNagumoEquilibrium.1 ∈ Set.Ioo (-1 : ℝ) 0 := by
  rcases exists_fitzhughNagumo_cubic_root_mem_Ioo with ⟨v₀, hv₀_mem, hv₀_eq⟩
  have huniq : fitzhughNagumoEquilibrium.1 = v₀ :=
    strictMono_fitzhughNagumo_cubic.injective
      (fitzhughNagumoEquilibrium_spec.2.trans hv₀_eq.symm)
  rwa [huniq]

/-- For every nonzero time scale `τ₁`, the FitzHugh–Nagumo vector field admits a unique
equilibrium in `ℝ × ℝ`. -/
theorem existsUnique_fitzhughNagumoField_eq_zero {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) :
    ∃! vw : ℝ × ℝ, fitzhughNagumoField τ₁ vw = (0, 0) := by
  refine ⟨fitzhughNagumoEquilibrium, fitzhughNagumoField_equilibrium_eq_zero hτ₁, fun vw hvw ↦ ?_⟩
  rcases (fitzhughNagumoField_eq_zero_iff hτ₁ vw).mp hvw with ⟨hw, hv⟩
  have hv_eq : vw.1 = fitzhughNagumoEquilibrium.1 :=
    strictMono_fitzhughNagumo_cubic.injective
      (hv.trans fitzhughNagumoEquilibrium_spec.2.symm)
  exact Prod.ext hv_eq (by rw [hw, hv_eq, fitzhughNagumoEquilibrium_spec.1])

/-- Any equilibrium `(v, w)` of `fitzhughNagumoField` for `τ₁ ≠ 0` has voltage `v ∈ (-1, 0)`. -/
theorem fitzhughNagumoField_fst_mem_Ioo_of_eq_zero {τ₁ : ℝ} {vw : ℝ × ℝ} (hτ₁ : τ₁ ≠ 0)
    (hvw : fitzhughNagumoField τ₁ vw = (0, 0)) :
    vw.1 ∈ Set.Ioo (-1 : ℝ) 0 := by
  have heq : vw = fitzhughNagumoEquilibrium :=
    (existsUnique_fitzhughNagumoField_eq_zero hτ₁).unique hvw
      (fitzhughNagumoField_equilibrium_eq_zero hτ₁)
  rw [heq]
  exact fitzhughNagumoEquilibrium_fst_mem_Ioo

/-- Planar divergence `∂(v')/∂v + ∂(w')/∂w = 1 - v² - 4 / (5 τ₁)` of `fitzhughNagumoField`. -/
noncomputable def fitzhughNagumoDivergence (τ₁ v : ℝ) : ℝ :=
  1 - v ^ 2 - 4 / (5 * τ₁)

/-- Definitional unfolding of `fitzhughNagumoDivergence`. -/
theorem fitzhughNagumoDivergence_def (τ₁ v : ℝ) :
    fitzhughNagumoDivergence τ₁ v = 1 - v ^ 2 - 4 / (5 * τ₁) := by rfl

/-- Partial derivative of the first component of `fitzhughNagumoField` with respect to `v`. -/
theorem hasDerivAt_fitzhughNagumoField_fst (τ₁ v w : ℝ) :
    HasDerivAt (fun x ↦ (fitzhughNagumoField τ₁ (x, w)).1) (1 - v ^ 2) v := by
  simp only [fitzhughNagumoField_fst]
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 v := hasDerivAt_id v
  have hsub : HasDerivAt (fun x : ℝ ↦ x - (1 / 3 : ℝ) * x ^ 3 - w + (13 / 20 : ℝ))
      (1 - (1 / 3 : ℝ) * (3 * v ^ (3 - 1) * 1) - 0 + 0) v :=
    ((h1.sub ((h1.pow 3).const_mul (1 / 3 : ℝ))).sub (hasDerivAt_const v w)).add
      (hasDerivAt_const v (13 / 20 : ℝ))
  convert hsub using 1
  ring

/-- Partial derivative of the second component of `fitzhughNagumoField` with respect to `w`. -/
theorem hasDerivAt_fitzhughNagumoField_snd (τ₁ v w : ℝ) :
    HasDerivAt (fun y ↦ (fitzhughNagumoField τ₁ (v, y)).2) (-(4 / (5 * τ₁))) w := by
  simp only [fitzhughNagumoField_snd]
  have hnum : HasDerivAt (fun y : ℝ ↦ v + (7 / 10 : ℝ) - (4 / 5 : ℝ) * y)
      (0 - (4 / 5 : ℝ) * 1) w :=
    (hasDerivAt_const w (v + (7 / 10 : ℝ))).sub ((hasDerivAt_id w).const_mul (4 / 5 : ℝ))
  convert hnum.div_const τ₁ using 1
  ring

/-- `fitzhughNagumoDivergence τ₁ v` equals the sum of the two coordinate partial derivatives of
`fitzhughNagumoField τ₁` at `(v, w)`. -/
theorem hasDerivAt_fitzhughNagumoField_divergence (τ₁ v w : ℝ) :
    HasDerivAt (fun x ↦ (fitzhughNagumoField τ₁ (x, w)).1) (1 - v ^ 2) v ∧
      HasDerivAt (fun y ↦ (fitzhughNagumoField τ₁ (v, y)).2) (-(4 / (5 * τ₁))) w ∧
      (1 - v ^ 2) + (-(4 / (5 * τ₁))) = fitzhughNagumoDivergence τ₁ v :=
  ⟨hasDerivAt_fitzhughNagumoField_fst τ₁ v w, hasDerivAt_fitzhughNagumoField_snd τ₁ v w, by
    rw [fitzhughNagumoDivergence_def]; ring⟩

/-- Sum of the coordinate `deriv` partials of `fitzhughNagumoField` equals
`fitzhughNagumoDivergence`. -/
theorem deriv_fst_add_deriv_snd_fitzhughNagumoField (τ₁ v w : ℝ) :
    deriv (fun x ↦ (fitzhughNagumoField τ₁ (x, w)).1) v +
        deriv (fun y ↦ (fitzhughNagumoField τ₁ (v, y)).2) w =
      fitzhughNagumoDivergence τ₁ v := by
  rw [(hasDerivAt_fitzhughNagumoField_fst τ₁ v w).deriv,
    (hasDerivAt_fitzhughNagumoField_snd τ₁ v w).deriv, fitzhughNagumoDivergence_def]
  ring

/-- For positive `τ₁` and `1 ≤ |v|`, the FitzHugh–Nagumo vector field is strictly dissipative
(`fitzhughNagumoDivergence τ₁ v < 0`). -/
theorem fitzhughNagumoDivergence_neg {τ₁ v : ℝ} (hτ₁ : 0 < τ₁) (hv : 1 ≤ |v|) :
    fitzhughNagumoDivergence τ₁ v < 0 := by
  rw [fitzhughNagumoDivergence_def]
  have hv_sq : 1 ≤ v ^ 2 := by rw [← sq_abs]; nlinarith
  have hterm : 0 < 4 / (5 * τ₁) := by positivity
  linarith

/-- At the benchmark slow time scale `τ₁ = 2`, the FitzHugh–Nagumo divergence simplifies to
`3/5 - v²`. -/
@[simp]
theorem fitzhughNagumoDivergence_two (v : ℝ) : fitzhughNagumoDivergence 2 v = 3 / 5 - v ^ 2 := by
  rw [fitzhughNagumoDivergence_def]; ring

/-! ### 2. Unforced Duffing Fast Mode -/

/-- Planar vector field of the unforced Duffing fast oscillator with time-scale parameter `τ₂`:
`p' = q`, `q' = -(p + p³) / τ₂`. -/
noncomputable def duffingField (τ₂ : ℝ) (pq : ℝ × ℝ) : ℝ × ℝ :=
  (pq.2, -(pq.1 + pq.1 ^ 3) / τ₂)

/-- Definitional unfolding of `duffingField`. -/
theorem duffingField_def (τ₂ : ℝ) (pq : ℝ × ℝ) :
    duffingField τ₂ pq = (pq.2, -(pq.1 + pq.1 ^ 3) / τ₂) := by rfl

/-- First coordinate of `duffingField`. -/
@[simp, grind =]
theorem duffingField_fst (τ₂ : ℝ) (pq : ℝ × ℝ) :
    (duffingField τ₂ pq).1 = pq.2 := by rfl

/-- Second coordinate of `duffingField`. -/
@[simp, grind =]
theorem duffingField_snd (τ₂ : ℝ) (pq : ℝ × ℝ) :
    (duffingField τ₂ pq).2 = -(pq.1 + pq.1 ^ 3) / τ₂ := by rfl

/-- For `τ₂ ≠ 0`, the unforced Duffing oscillator has a unique real equilibrium at `(0, 0)`. -/
theorem duffingField_eq_zero_iff {τ₂ : ℝ} (hτ₂ : τ₂ ≠ 0) (pq : ℝ × ℝ) :
    duffingField τ₂ pq = (0, 0) ↔ pq = (0, 0) := by
  simp only [Prod.ext_iff, duffingField_fst, duffingField_snd, div_eq_zero_iff, or_iff_left hτ₂,
    neg_eq_zero]
  refine ⟨fun ⟨hq, hp⟩ ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp, hq]⟩
  have hfac : pq.1 * (1 + pq.1 ^ 2) = 0 := by linear_combination hp
  have hpos : 1 + pq.1 ^ 2 ≠ 0 := by positivity
  exact ⟨(mul_eq_zero.mp hfac).resolve_right hpos, hq⟩

/-- Mechanical Hamiltonian energy `q² / 2 + (p² / 2 + p⁴ / 4) / τ₂` of the unforced Duffing
oscillator. -/
noncomputable def duffingEnergy (τ₂ : ℝ) (pq : ℝ × ℝ) : ℝ :=
  pq.2 ^ 2 / 2 + (pq.1 ^ 2 / 2 + pq.1 ^ 4 / 4) / τ₂

/-- Definitional unfolding of `duffingEnergy`. -/
theorem duffingEnergy_def (τ₂ : ℝ) (pq : ℝ × ℝ) :
    duffingEnergy τ₂ pq = pq.2 ^ 2 / 2 + (pq.1 ^ 2 / 2 + pq.1 ^ 4 / 4) / τ₂ := by rfl

/-- For `0 < τ₂`, the Duffing Hamiltonian energy is nonnegative everywhere on `ℝ × ℝ`. -/
theorem duffingEnergy_nonneg {τ₂ : ℝ} (hτ₂ : 0 < τ₂) (pq : ℝ × ℝ) :
    0 ≤ duffingEnergy τ₂ pq := by
  rw [duffingEnergy_def]
  positivity

/-- For `0 < τ₂`, the Duffing Hamiltonian energy vanishes if and only if `(p, q) = (0, 0)`. -/
theorem duffingEnergy_eq_zero_iff {τ₂ : ℝ} (hτ₂ : 0 < τ₂) (pq : ℝ × ℝ) :
    duffingEnergy τ₂ pq = 0 ↔ pq = (0, 0) := by
  simp only [duffingEnergy_def, Prod.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ by simp [hp, hq]⟩
  have h1_nonneg : 0 ≤ pq.2 ^ 2 / 2 := by positivity
  have h2_nonneg : 0 ≤ (pq.1 ^ 2 / 2 + pq.1 ^ 4 / 4) / τ₂ := by positivity
  have hp_num : pq.1 ^ 2 / 2 + pq.1 ^ 4 / 4 = 0 :=
    (div_eq_zero_iff.mp (by linarith)).resolve_right hτ₂.ne'
  have hp4_nonneg : 0 ≤ pq.1 ^ 4 / 4 := by positivity
  exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg pq.1)),
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg pq.2))⟩

/-- Pointwise position bound `p² ≤ 2 τ₂ E(p, q)` for `0 < τ₂`. -/
theorem fst_sq_le_two_mul_duffingEnergy {τ₂ : ℝ} (hτ₂ : 0 < τ₂) (pq : ℝ × ℝ) :
    pq.1 ^ 2 ≤ 2 * τ₂ * duffingEnergy τ₂ pq := by
  rw [duffingEnergy_def]
  have hτ_ne : τ₂ ≠ 0 := hτ₂.ne'
  have hdiff :
      2 * τ₂ * (pq.2 ^ 2 / 2 + (pq.1 ^ 2 / 2 + pq.1 ^ 4 / 4) / τ₂) - pq.1 ^ 2 =
        τ₂ * pq.2 ^ 2 + pq.1 ^ 4 / 2 := by
    field_simp
    ring
  have hnonneg : 0 ≤ τ₂ * pq.2 ^ 2 + pq.1 ^ 4 / 2 := by positivity
  linarith

/-- Pointwise velocity bound `q² ≤ 2 E(p, q)` for `0 < τ₂`. -/
theorem snd_sq_le_two_mul_duffingEnergy {τ₂ : ℝ} (hτ₂ : 0 < τ₂) (pq : ℝ × ℝ) :
    pq.2 ^ 2 ≤ 2 * duffingEnergy τ₂ pq := by
  rw [duffingEnergy_def]
  have hpot : 0 ≤ (pq.1 ^ 2 / 2 + pq.1 ^ 4 / 4) / τ₂ := by positivity
  linarith

/-- Instantaneous conservation of `duffingEnergy` along any trajectory satisfying the unforced
Duffing differential equations at time `t`. -/
theorem hasDerivAt_duffingEnergy {τ₂ : ℝ} (hτ₂ : τ₂ ≠ 0) {p q : ℝ → ℝ} {t : ℝ}
    (hp : HasDerivAt p (q t) t) (hq : HasDerivAt q (-(p t + p t ^ 3) / τ₂) t) :
    HasDerivAt (fun s ↦ duffingEnergy τ₂ (p s, q s)) 0 t := by
  simp only [duffingEnergy_def]
  have hkin : HasDerivAt (fun s ↦ q s ^ 2 / 2)
      (2 * q t ^ (2 - 1) * (-(p t + p t ^ 3) / τ₂) / 2) t :=
    (hq.pow 2).div_const 2
  have hp2 : HasDerivAt (fun s ↦ p s ^ 2 / 2) (2 * p t ^ (2 - 1) * q t / 2) t :=
    (hp.pow 2).div_const 2
  have hp4 : HasDerivAt (fun s ↦ p s ^ 4 / 4) (4 * p t ^ (4 - 1) * q t / 4) t :=
    (hp.pow 4).div_const 4
  have hpot : HasDerivAt (fun s ↦ (p s ^ 2 / 2 + p s ^ 4 / 4) / τ₂)
      ((2 * p t ^ (2 - 1) * q t / 2 + 4 * p t ^ (4 - 1) * q t / 4) / τ₂) t :=
    (hp2.add hp4).div_const τ₂
  convert hkin.add hpot using 1
  field_simp
  ring

/-- Global conservation of `duffingEnergy` along smooth trajectories of the unforced Duffing
oscillator on `ℝ`. -/
theorem duffingEnergy_eq_of_hasDerivAt {τ₂ : ℝ} (hτ₂ : τ₂ ≠ 0) {p q : ℝ → ℝ}
    (hp : ∀ s : ℝ, HasDerivAt p (q s) s)
    (hq : ∀ s : ℝ, HasDerivAt q (-(p s + p s ^ 3) / τ₂) s) (t : ℝ) :
    duffingEnergy τ₂ (p t, q t) = duffingEnergy τ₂ (p 0, q 0) := by
  let E : ℝ → ℝ := fun s ↦ duffingEnergy τ₂ (p s, q s)
  have hE : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ hasDerivAt_duffingEnergy hτ₂ (hp s) (hq s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0

/-- Uniform position bound `p(t)² ≤ 2 τ₂ E(p(0), q(0))` along smooth Duffing trajectories for
`0 < τ₂`. -/
theorem duffing_trajectory_fst_sq_le {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {p q : ℝ → ℝ}
    (hp : ∀ s : ℝ, HasDerivAt p (q s) s)
    (hq : ∀ s : ℝ, HasDerivAt q (-(p s + p s ^ 3) / τ₂) s) (t : ℝ) :
    p t ^ 2 ≤ 2 * τ₂ * duffingEnergy τ₂ (p 0, q 0) := by
  rw [← duffingEnergy_eq_of_hasDerivAt hτ₂.ne' hp hq t]
  exact fst_sq_le_two_mul_duffingEnergy hτ₂ (p t, q t)

/-- Uniform velocity bound `q(t)² ≤ 2 E(p(0), q(0))` along smooth Duffing trajectories for
`0 < τ₂`. -/
theorem duffing_trajectory_snd_sq_le {τ₂ : ℝ} (hτ₂ : 0 < τ₂) {p q : ℝ → ℝ}
    (hp : ∀ s : ℝ, HasDerivAt p (q s) s)
    (hq : ∀ s : ℝ, HasDerivAt q (-(p s + p s ^ 3) / τ₂) s) (t : ℝ) :
    q t ^ 2 ≤ 2 * duffingEnergy τ₂ (p 0, q 0) := by
  rw [← duffingEnergy_eq_of_hasDerivAt hτ₂.ne' hp hq t]
  exact snd_sq_le_two_mul_duffingEnergy hτ₂ (p t, q t)

/-! ### 3. 40-Dimensional Spatial Stacking and Orthogonal Mixing -/

/-- Embedding of the slow state pair `[v, w]` repeated ten times in the first twenty coordinates
of `ℝ⁴⁰` and padded with zeros in the remaining twenty coordinates. -/
def stackSlow (v w : ℝ) (i : Fin 40) : ℝ :=
  if i.1 < 20 then if i.1 % 2 = 0 then v else w else 0

/-- Definitional unfolding of `stackSlow`. -/
theorem stackSlow_def (v w : ℝ) (i : Fin 40) :
    stackSlow v w i = if i.1 < 20 then if i.1 % 2 = 0 then v else w else 0 := by rfl

/-- Embedding of the fast state pair `[p, q]` padded with zeros in the first twenty coordinates of
`ℝ⁴⁰` and repeated ten times in the last twenty coordinates. -/
def stackFast (p q : ℝ) (i : Fin 40) : ℝ :=
  if i.1 < 20 then 0 else if i.1 % 2 = 0 then p else q

/-- Definitional unfolding of `stackFast`. -/
theorem stackFast_def (p q : ℝ) (i : Fin 40) :
    stackFast p q i = if i.1 < 20 then 0 else if i.1 % 2 = 0 then p else q := by rfl

/-- Right row-vector orthogonal mixing `x ↦ x O` on `ℝ⁴⁰` by an orthogonal matrix
`O ∈ O(40)`. -/
def orthogonalMix (x : Fin 40 → ℝ) (O : Matrix.orthogonalGroup (Fin 40) ℝ) : Fin 40 → ℝ :=
  Matrix.vecMul x O.1

/-- Definitional unfolding of `orthogonalMix`. -/
theorem orthogonalMix_def (x : Fin 40 → ℝ) (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    orthogonalMix x O = Matrix.vecMul x O.1 := by rfl

/-- Additivity of `orthogonalMix` in the input vector. -/
@[simp, grind =]
theorem orthogonalMix_add (x y : Fin 40 → ℝ) (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    orthogonalMix (x + y) O = orthogonalMix x O + orthogonalMix y O := by
  simp only [orthogonalMix_def]
  exact Matrix.add_vecMul O.1 x y

/-- Combined 40-dimensional oscillator signal obtained by stacking the slow `[v, w]` and fast
`[p, q]` pairs ten times each and mixing via `O ∈ O(40)`. -/
def multiscaleOscillatorSignal (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) : Fin 40 → ℝ :=
  orthogonalMix (stackSlow v w + stackFast p q) O

/-- Definitional unfolding of `multiscaleOscillatorSignal`. -/
theorem multiscaleOscillatorSignal_def (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    multiscaleOscillatorSignal v w p q O =
      orthogonalMix (stackSlow v w + stackFast p q) O := by rfl

/-- Linear decomposition of `multiscaleOscillatorSignal` into its orthogonally mixed slow and fast
spatial components. -/
theorem multiscaleOscillatorSignal_eq_add (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    multiscaleOscillatorSignal v w p q O =
      orthogonalMix (stackSlow v w) O + orthogonalMix (stackFast p q) O := by
  rw [multiscaleOscillatorSignal_def, orthogonalMix_add]

/-- Pointwise disjointness of `stackSlow` and `stackFast` across all 40 spatial coordinates. -/
@[simp, grind =]
theorem stackSlow_mul_stackFast (v w p q : ℝ) (i : Fin 40) :
    stackSlow v w i * stackFast p q i = 0 := by
  rw [stackSlow_def, stackFast_def]
  split_ifs <;> ring

/-- Unmixed slow and fast stacked vectors have disjoint spatial support and are Euclidean-orthogonal
in `ℝ⁴⁰`. -/
theorem sum_stackSlow_mul_stackFast (v w p q : ℝ) :
    ∑ i : Fin 40, stackSlow v w i * stackFast p q i = 0 := by
  simp

/-- Orthogonal mixing by any `O ∈ O(40)` preserves standard Euclidean inner products on `ℝ⁴⁰`. -/
theorem sum_orthogonalMix_mul_orthogonalMix (x y : Fin 40 → ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    ∑ i : Fin 40, orthogonalMix x O i * orthogonalMix y O i = ∑ i : Fin 40, x i * y i := by
  simp only [orthogonalMix_def]
  change dotProduct (Matrix.vecMul x O.1) (Matrix.vecMul y O.1) = dotProduct x y
  have hOOt : O.1 * O.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 40) ℝ).mp O.2
  have htr : dotProduct (Matrix.vecMul (Matrix.vecMul y O.1) O.1.transpose) x =
      dotProduct (Matrix.vecMul x O.1) (Matrix.vecMul y O.1) :=
    Matrix.dotProduct_vecMul_transpose O.1 (Matrix.vecMul y O.1) x
  rw [← htr, Matrix.vecMul_vecMul, hOOt, Matrix.vecMul_one, dotProduct_comm]

/-- Orthogonally mixed slow and fast oscillator signals remain mutually orthogonal in `ℝ⁴⁰` for
every `O ∈ O(40)`. -/
@[simp]
theorem sum_orthogonalMix_stackSlow_mul_stackFast (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    ∑ i : Fin 40, orthogonalMix (stackSlow v w) O i * orthogonalMix (stackFast p q) O i = 0 := by
  rw [sum_orthogonalMix_mul_orthogonalMix, sum_stackSlow_mul_stackFast]

/-- Orthogonal mixing by `O ∈ O(40)` preserves the squared Euclidean norm on `ℝ⁴⁰`. -/
@[simp]
theorem sum_orthogonalMix_sq (x : Fin 40 → ℝ) (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    ∑ i : Fin 40, (orthogonalMix x O i) ^ 2 = ∑ i : Fin 40, (x i) ^ 2 := by
  simp_rw [sq]
  exact sum_orthogonalMix_mul_orthogonalMix x x O

private lemma sum_parity_sq (P : Fin 40 → Prop) [DecidablePred P] (x y : ℝ)
    (h1 : (∑ i : Fin 40, if P i ∧ i.1 % 2 = 0 then (1 : ℝ) else 0) = 10)
    (h2 : (∑ i : Fin 40, if P i ∧ ¬i.1 % 2 = 0 then (1 : ℝ) else 0) = 10) :
    ∑ i : Fin 40, (if P i then if i.1 % 2 = 0 then x else y else 0) ^ 2 =
      10 * (x ^ 2 + y ^ 2) := by
  have hpt : ∀ i : Fin 40, (if P i then if i.1 % 2 = 0 then x else y else 0) ^ 2 =
      (if P i ∧ i.1 % 2 = 0 then (1 : ℝ) else 0) * x ^ 2 +
        (if P i ∧ ¬i.1 % 2 = 0 then (1 : ℝ) else 0) * y ^ 2 := by
    intro i; by_cases hp : P i <;> by_cases he : i.1 % 2 = 0 <;> simp [hp, he]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, h1, h2]
  ring

/-- Exact squared Euclidean norm identity for the 40-dimensional orthogonally mixed multi-scale
oscillator signal, independent of the mixing matrix `O ∈ O(40)`. -/
theorem sum_multiscaleOscillatorSignal_sq (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) :
    ∑ i : Fin 40, (multiscaleOscillatorSignal v w p q O i) ^ 2 =
      10 * (v ^ 2 + w ^ 2 + p ^ 2 + q ^ 2) := by
  rw [multiscaleOscillatorSignal_def, sum_orthogonalMix_sq]
  have hadd : ∀ i : Fin 40,
      ((stackSlow v w + stackFast p q) i) ^ 2 =
        (stackSlow v w i) ^ 2 + (stackFast p q i) ^ 2 := by
    intro i; simp only [Pi.add_apply]
    linear_combination 2 * stackSlow_mul_stackFast v w p q i
  have hs : ∑ i : Fin 40, (stackSlow v w i) ^ 2 = 10 * (v ^ 2 + w ^ 2) := by
    simp_rw [stackSlow_def]
    exact sum_parity_sq (fun i : Fin 40 ↦ i.1 < 20) v w
      (by exact_mod_cast (by decide : (∑ i : Fin 40, if i.1 < 20 ∧ i.1 % 2 = 0 then 1 else 0) = 10))
      (by exact_mod_cast (by decide : (∑ i : Fin 40, if i.1 < 20 ∧
        ¬i.1 % 2 = 0 then 1 else 0) = 10))
  have hf : ∑ i : Fin 40, (stackFast p q i) ^ 2 = 10 * (p ^ 2 + q ^ 2) := by
    have hrew : ∀ i : Fin 40, stackFast p q i =
        if ¬i.1 < 20 then if i.1 % 2 = 0 then p else q else 0 := by
      intro i; rw [stackFast_def]; split_ifs <;> rfl
    simp_rw [hrew]
    exact sum_parity_sq (fun i : Fin 40 ↦ ¬i.1 < 20) p q
      (by exact_mod_cast (by decide : (∑ i : Fin 40, if ¬i.1 < 20 ∧
        i.1 % 2 = 0 then 1 else 0) = 10))
      (by exact_mod_cast (by decide : (∑ i : Fin 40, if ¬i.1 < 20 ∧
        ¬i.1 % 2 = 0 then 1 else 0) = 10))
  simp_rw [hadd, Finset.sum_add_distrib, hs, hf]
  ring

/-- Explicit non-diagonal `O(40)` orthogonal matrix performing a `(3/5, 4/5)` Pythagorean rotation
between slow coordinate `0` and fast coordinate `20` while fixing the remaining 38 coordinates. -/
noncomputable def pythagoreanMixOrthogonal : Matrix.orthogonalGroup (Fin 40) ℝ :=
  ⟨Matrix.of fun i j : Fin 40 ↦
      if i = 0 ∧ j = 0 then (3 / 5 : ℝ)
      else if i = 0 ∧ j = 20 then (4 / 5 : ℝ)
      else if i = 20 ∧ j = 0 then -(4 / 5 : ℝ)
      else if i = 20 ∧ j = 20 then (3 / 5 : ℝ)
      else if i = j then 1 else 0, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [Fintype.sum_eq_add (0 : Fin 40) (20 : Fin 40) (by decide) fun j ⟨hj0, hj20⟩ ↦ by
        simp [hj0, hj20, hj0.symm]]
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · rcases eq_or_ne k 20 with rfl | hk20
        · norm_num
        · simp [hk0, hk20, hk0.symm]
    · rcases eq_or_ne i 20 with rfl | hi20
      · rw [Fintype.sum_eq_add (0 : Fin 40) (20 : Fin 40) (by decide) fun j ⟨hj0, hj20⟩ ↦ by
          simp [hj0, hj20, hj20.symm]]
        rcases eq_or_ne k 0 with rfl | hk0
        · norm_num
        · rcases eq_or_ne k 20 with rfl | hk20
          · norm_num
          · simp [hk0, hk20, hk20.symm]
      · rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
        · rcases eq_or_ne i k with rfl | hik
          · simp [hi0, hi20]
          · simp [hi0, hi20, hik, hik.symm]
        · intro j _ hji
          simp [hi0, hi20, hji.symm]⟩

/-- `pythagoreanMixOrthogonal` genuinely mixes slow and fast coordinates (`O ≠ 1`). -/
theorem pythagoreanMixOrthogonal_ne_one : pythagoreanMixOrthogonal ≠ 1 := by
  intro h
  have h020 : (pythagoreanMixOrthogonal : Matrix (Fin 40) (Fin 40) ℝ) 0 20 =
      (1 : Matrix (Fin 40) (Fin 40) ℝ) 0 20 := by rw [h]; rfl
  simp [pythagoreanMixOrthogonal, (by decide : (0 : Fin 40) ≠ 20)] at h020

end Papers.arxiv_2509_03183
