module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harpreet Singh, Malay K. Nandy, "Trapped
   string states in AdS$_5$ black hole geometry: A path toward Hawking radiation",
   arXiv:2507.07690 (v1), https://arxiv.org/abs/2507.07690. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Analysis.SpecialFunctions.ConfluentHeun
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Angular Sector and Confluent Heun Solutions
Section 7 of *Trapped string states in AdS$_5$ black hole geometry: A path toward Hawking
radiation* (`arXiv:2507.07690v1`) under standard Lean axioms (Eqs. (33), (65)–(71), repaired
partial-fraction coefficient, linear independence, and the $\alpha=1,\beta=1,\gamma=3/16,\delta=1$
witness). -/

public section
noncomputable section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2507_07690

/-! ### 1. Normalized Angular ODE -/

/-- Dimensionless angular parameter $k_1 = r_0^4 k^2 / (4 \pi^2 \alpha'^2 \hbar^2)$. -/
def angK1 (α' ħ r₀ k : ℝ) : ℝ := r₀ ^ 4 * k ^ 2 / (4 * Real.pi ^ 2 * α' ^ 2 * ħ ^ 2)
@[simp] theorem angK1_apply (α' ħ r₀ k : ℝ) :
    angK1 α' ħ r₀ k = r₀ ^ 4 * k ^ 2 / (4 * Real.pi ^ 2 * α' ^ 2 * ħ ^ 2) := by rfl
/-- Dimensionless angular parameter $k_2 = K^2 / (\pi \alpha' \hbar^2)$. -/
def angK2 (α' ħ K : ℝ) : ℝ := K ^ 2 / (Real.pi * α' * ħ ^ 2)
@[simp] theorem angK2_apply (α' ħ K : ℝ) : angK2 α' ħ K = K ^ 2 / (Real.pi * α' * ħ ^ 2) := by rfl
/-- Dimensionless angular parameter $k_3 = \kappa / (\pi \alpha' \hbar^2)$. -/
def angK3 (α' ħ κ : ℝ) : ℝ := κ / (Real.pi * α' * ħ ^ 2)
@[simp] theorem angK3_apply (α' ħ κ : ℝ) : angK3 α' ħ κ = κ / (Real.pi * α' * ħ ^ 2) := by rfl
/-- Solution predicate for the raw separated angular ODE Eq. (33). -/
def IsRawAngularODESolOn (α' ħ r₀ k K κ : ℝ) (Θ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ Real.pi * α' * ħ ^ 2) (fun _ ↦ 0) (fun θ ↦
    -(k ^ 2 * r₀ ^ 4 / (4 * Real.pi * α')) * Real.sin θ ^ 2 - K ^ 2 / Real.cos θ ^ 2 + κ) Θ S
@[simp] theorem isRawAngularODESolOn_iff (α' ħ r₀ k K κ : ℝ) (Θ : ℝ → ℝ) (S : Set ℝ) :
    IsRawAngularODESolOn α' ħ r₀ k K κ Θ S ↔ ∀ θ ∈ S, DifferentiableAt ℝ Θ θ ∧ DifferentiableAt ℝ
      (deriv Θ) θ ∧ Real.pi * α' * ħ ^ 2 * deriv (deriv Θ) θ + (-(k ^ 2 * r₀ ^ 4 /
        (4 * Real.pi * α') * Real.sin θ ^ 2) - K ^ 2 / Real.cos θ ^ 2 + κ) * Θ θ = 0 := by
  simp [IsRawAngularODESolOn, neg_mul]
/-- Solution predicate for the normalized real angular ODE Eq. (65). -/
def IsAngularODESolOn (k₁ k₂ k₃ : ℝ) (Θ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
    (fun θ ↦ -k₁ * Real.sin θ ^ 2 - k₂ / Real.cos θ ^ 2 + k₃) Θ S
@[simp] theorem isAngularODESolOn_iff (k₁ k₂ k₃ : ℝ) (Θ : ℝ → ℝ) (S : Set ℝ) :
    IsAngularODESolOn k₁ k₂ k₃ Θ S ↔ ∀ θ ∈ S, DifferentiableAt ℝ Θ θ ∧ DifferentiableAt ℝ
      (deriv Θ) θ ∧ deriv (deriv Θ) θ + (-(k₁ * Real.sin θ ^ 2) -
        k₂ / Real.cos θ ^ 2 + k₃) * Θ θ = 0 := by simp [IsAngularODESolOn, neg_mul]
/-- Complex-valued solution predicate for Eq. (65) along $\theta \in S$. -/
def IsAngularComplexODESolOn (k₁ k₂ k₃ : ℂ) (Θ : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ θ ∈ S, DifferentiableAt ℝ Θ θ ∧ DifferentiableAt ℝ (deriv Θ) θ ∧ deriv (deriv Θ) θ +
    (-(k₁ * (Real.sin θ : ℂ) ^ 2) - k₂ / (Real.cos θ : ℂ) ^ 2 + k₃) * Θ θ = 0
@[simp] theorem isAngularComplexODESolOn_iff (k₁ k₂ k₃ : ℂ) (Θ : ℝ → ℂ) (S : Set ℝ) :
    IsAngularComplexODESolOn k₁ k₂ k₃ Θ S ↔ ∀ θ ∈ S, DifferentiableAt ℝ Θ θ ∧ DifferentiableAt ℝ
      (deriv Θ) θ ∧ deriv (deriv Θ) θ + (-(k₁ * (Real.sin θ : ℂ) ^ 2) -
        k₂ / (Real.cos θ : ℂ) ^ 2 + k₃) * Θ θ = 0 := by rfl
/-- Equivalence between Eq. (33) and Eq. (65) away from $\alpha' = 0$, $\hbar = 0$,
and $\cos \theta = 0$. -/
theorem isRawAngularODESolOn_iff_isAngularODESolOn {α' ħ : ℝ} (hα : α' ≠ 0) (hħ : ħ ≠ 0)
    (r₀ k K κ : ℝ) (Θ : ℝ → ℝ) (S : Set ℝ) (hcos : ∀ θ ∈ S, Real.cos θ ≠ 0) :
    IsRawAngularODESolOn α' ħ r₀ k K κ Θ S ↔
      IsAngularODESolOn (angK1 α' ħ r₀ k) (angK2 α' ħ K) (angK3 α' ħ κ) Θ S := by
  have hmul (θ : ℝ) (hc : Real.cos θ ≠ 0) : Real.pi * α' * ħ ^ 2 * (-(angK1 α' ħ r₀ k *
      Real.sin θ ^ 2) - angK2 α' ħ K / Real.cos θ ^ 2 + angK3 α' ħ κ) = -(k ^ 2 * r₀ ^ 4 /
      (4 * Real.pi * α') * Real.sin θ ^ 2) - K ^ 2 / Real.cos θ ^ 2 + κ := by
    dsimp [angK1, angK2, angK3]; field_simp [Real.pi_ne_zero, hα, hħ, hc]
  rw [isRawAngularODESolOn_iff, isAngularODESolOn_iff]
  exact forall₂_congr fun θ hθ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun he ↦ by
        rw [← hmul θ (hcos θ hθ)] at he
        exact (mul_eq_zero.mp (by linear_combination he)).resolve_left
          (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα) (pow_ne_zero 2 hħ)),
     fun he ↦ by rw [← hmul θ (hcos θ hθ)]; linear_combination (Real.pi * α' * ħ ^ 2) * he⟩

/-! ### 2. Coordinate Change `η = sin^2 θ` -/

/-- Solution predicate for the real-variable $\eta$-ODE Eq. (67) on $S \setminus \{0, 1\}$. -/
def IsEtaODESolOnReal (k₁ k₂ k₃ : ℝ) (Θ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun η ↦ 4 * η * (1 - η)) (fun η ↦ 2 * (1 - 2 * η))
    (fun η ↦ -k₁ * η - k₂ / (1 - η) + k₃) Θ (S \ {0, 1})
@[simp] theorem isEtaODESolOnReal_iff (k₁ k₂ k₃ : ℝ) (Θ : ℝ → ℝ) (S : Set ℝ) :
    IsEtaODESolOnReal k₁ k₂ k₃ Θ S ↔ ∀ η ∈ S \ {0, 1}, DifferentiableAt ℝ Θ η ∧ DifferentiableAt ℝ
      (deriv Θ) η ∧ 4 * η * (1 - η) * deriv (deriv Θ) η + 2 * (1 - 2 * η) * deriv Θ η +
        (-(k₁ * η) - k₂ / (1 - η) + k₃) * Θ η = 0 := by simp [IsEtaODESolOnReal, neg_mul]
/-- Solution predicate for the complex $\eta$-ODE Eq. (67) on $S \setminus \{0, 1\}$. -/
def IsEtaODESolOn (k₁ k₂ k₃ : ℂ) (Θ : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun η ↦ 4 * η * (1 - η)) (fun η ↦ 2 * (1 - 2 * η))
    (fun η ↦ -k₁ * η - k₂ / (1 - η) + k₃) Θ (S \ {0, 1})
@[simp] theorem isEtaODESolOn_iff (k₁ k₂ k₃ : ℂ) (Θ : ℂ → ℂ) (S : Set ℂ) :
    IsEtaODESolOn k₁ k₂ k₃ Θ S ↔ ∀ η ∈ S \ {0, 1}, DifferentiableAt ℂ Θ η ∧ DifferentiableAt ℂ
      (deriv Θ) η ∧ 4 * η * (1 - η) * deriv (deriv Θ) η + 2 * (1 - 2 * η) * deriv Θ η +
        (-(k₁ * η) - k₂ / (1 - η) + k₃) * Θ η = 0 := by simp [IsEtaODESolOn, neg_mul]
private lemma sin_sq_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Real.sin θ ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  exact ⟨sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])),
    by nlinarith [Real.sin_sq_add_cos_sq θ, hc]⟩
private lemma arcsin_sqrt_mem_Ioo {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) : Real.arcsin (Real.sqrt η) ∈
    Ioo 0 (Real.pi / 2) := ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hη.1),
  Real.arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' one_pos).mpr (by simpa using hη.2))⟩
private lemma sin_sq_arcsin_sqrt {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) : Real.sin (Real.arcsin
    (Real.sqrt η)) ^ 2 = η := by rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg η])
  ((Real.sqrt_lt' one_pos).mpr (by simpa using hη.2)).le, Real.sq_sqrt hη.1.le]
private lemma hasDerivAt_arcsin_sqrt {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) : HasDerivAt
    (fun u : ℝ ↦ Real.arcsin (Real.sqrt u)) (2 * Real.sqrt η * Real.sqrt (1 - η))⁻¹ η := by
  have hs1 : Real.sqrt η < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hη.2)
  refine ((Real.hasDerivAt_arcsin (by linarith [Real.sqrt_pos.mpr hη.1]) (by linarith)).comp η
    (Real.hasDerivAt_sqrt hη.1.ne')).congr_deriv ?_; rw [Real.sq_sqrt hη.1.le, one_div]; ring
private lemma deriv_comp_sin_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Θ : ℝ → E}
    (hΘ : ∀ η ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ Θ η ∧ DifferentiableAt ℝ (deriv Θ) η)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : DifferentiableAt ℝ (fun t ↦ Θ (Real.sin t ^ 2)) θ ∧
      DifferentiableAt ℝ (deriv (fun t ↦ Θ (Real.sin t ^ 2))) θ ∧
      deriv (deriv (fun t ↦ Θ (Real.sin t ^ 2))) θ = (4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) •
        deriv (deriv Θ) (Real.sin θ ^ 2) + (2 * (1 - 2 * Real.sin θ ^ 2)) •
        deriv Θ (Real.sin θ ^ 2) := by
  have hs (t : ℝ) : HasDerivAt (fun u ↦ Real.sin u ^ 2) (2 * Real.sin t * Real.cos t) t :=
    ((Real.hasDerivAt_sin t).pow 2).congr_deriv (by simp [pow_one])
  have h2s : HasDerivAt (fun t ↦ 2 * Real.sin t * Real.cos t) (2 * (1 - 2 * Real.sin θ ^ 2)) θ :=
    (((Real.hasDerivAt_sin θ).const_mul 2).mul (Real.hasDerivAt_cos θ)).congr_deriv
      (by linear_combination 2 * Real.cos_sq' θ)
  have hd2 := (h2s.fun_smul ((hΘ _ (sin_sq_mem_Ioo hθ)).2.hasDerivAt.scomp θ
    (hs θ))).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) fun t ht ↦
      ((hΘ _ (sin_sq_mem_Ioo ht)).1.hasDerivAt.scomp t (hs t)).deriv)
  refine ⟨((hΘ _ (sin_sq_mem_Ioo hθ)).1.hasDerivAt.scomp θ (hs θ)).differentiableAt,
    hd2.differentiableAt, by dsimp only [Function.comp_def] at hd2; rw [hd2.deriv, smul_smul,
      show 2 * Real.sin θ * Real.cos θ * (2 * Real.sin θ * Real.cos θ) =
        4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) by rw [← Real.cos_sq' θ]; ring]⟩
/-- Chain-rule equivalence between Eq. (65) on `(0, π / 2)` and Eq. (67) on `(0, 1)`. -/
theorem isAngularODESolOn_comp_sin_sq_iff (k₁ k₂ k₃ : ℝ) (Θ : ℝ → ℝ) :
    IsAngularODESolOn k₁ k₂ k₃ (fun θ ↦ Θ (Real.sin θ ^ 2)) (Ioo 0 (Real.pi / 2)) ↔
      IsEtaODESolOnReal k₁ k₂ k₃ Θ (Ioo 0 1) := by
  rw [isAngularODESolOn_iff, isEtaODESolOnReal_iff]; refine ⟨fun h η hη ↦ ?_, fun h θ hθ ↦ ?_⟩
  · have hη' : η ∈ Ioo (0 : ℝ) 1 := hη.1
    let ψ : ℝ → ℝ := fun v ↦ Real.arcsin (Real.sqrt v)
    have hinv : ∀ u ∈ Ioo (0 : ℝ) 1, Θ =ᶠ[𝓝 u] fun v ↦ Θ (Real.sin (ψ v) ^ 2) := fun u hu ↦
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦ by
        dsimp only [ψ]; rw [sin_sq_arcsin_sqrt hv]
    have hda : ∀ u ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ Θ u ∧ DifferentiableAt ℝ (deriv Θ) u :=
      fun u hu ↦ by
        obtain ⟨hd1, hd2, -⟩ := h (ψ u) (arcsin_sqrt_mem_Ioo hu)
        have hψ := hasDerivAt_arcsin_sqrt hu
        have hevd : deriv Θ =ᶠ[𝓝 u] fun v ↦ (2 * Real.sqrt v * Real.sqrt (1 - v))⁻¹ •
            deriv (fun t ↦ Θ (Real.sin t ^ 2)) (ψ v) := Filter.eventually_of_mem
              (isOpen_Ioo.mem_nhds hu) fun v hv ↦ by rw [(hinv v hv).deriv_eq]; exact ((h (ψ v)
                (arcsin_sqrt_mem_Ioo hv)).1.hasDerivAt.scomp v (hasDerivAt_arcsin_sqrt hv)).deriv
        have hψ' := (((Real.hasDerivAt_sqrt hu.1.ne').differentiableAt.const_mul 2).mul
          ((Real.hasDerivAt_sqrt (sub_pos.mpr hu.2).ne').differentiableAt.comp u
            ((differentiableAt_const 1).sub differentiableAt_id))).inv (mul_pos (mul_pos
              two_pos (Real.sqrt_pos.mpr hu.1)) (Real.sqrt_pos.mpr (sub_pos.mpr hu.2))).ne'
        exact ⟨((hd1.hasDerivAt.scomp u hψ).congr_of_eventuallyEq (hinv u hu)).differentiableAt,
          (hψ'.smul (hd2.comp u hψ.differentiableAt)).congr_of_eventuallyEq hevd⟩
    have hd := deriv_comp_sin_sq hda (arcsin_sqrt_mem_Ioo hη')
    have heq := (h (ψ η) (arcsin_sqrt_mem_Ioo hη')).2.2
    rw [hd.2.2, Real.cos_sq' (ψ η), sin_sq_arcsin_sqrt hη'] at heq
    exact ⟨(hda η hη').1, (hda η hη').2, by simpa only [smul_eq_mul, neg_mul] using heq⟩
  · have hmem : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ Ioo (0 : ℝ) 1 \ {0, 1} := fun u hu ↦
      ⟨hu, fun m ↦ by rcases m with rfl | rfl <;> linarith [hu.1, hu.2]⟩
    have hd := deriv_comp_sin_sq (fun u hu ↦ ⟨(h u (hmem u hu)).1, (h u (hmem u hu)).2.1⟩) hθ
    have heq := (h (Real.sin θ ^ 2) (hmem _ (sin_sq_mem_Ioo hθ))).2.2
    rw [hd.2.2, Real.cos_sq' θ]
    exact ⟨hd.1, hd.2.1, by simpa only [smul_eq_mul, neg_mul] using heq⟩
/-- Pulling back a solution of Eq. (67) on `S ⊇ (0, 1)` solves Eq. (65) on `(0, π/2)`. -/
theorem isAngularComplexODESolOn_of_isEtaODESolOn {k₁ k₂ k₃ : ℂ} {Θ : ℂ → ℂ} {S : Set ℂ}
    (hIoo : ∀ η ∈ Ioo (0 : ℝ) 1, (η : ℂ) ∈ S) (hΘ : IsEtaODESolOn k₁ k₂ k₃ Θ S) :
    IsAngularComplexODESolOn k₁ k₂ k₃ (fun θ ↦ Θ ((Real.sin θ : ℂ) ^ 2))
      (Ioo 0 (Real.pi / 2)) := by
  let Θr : ℝ → ℂ := fun u ↦ Θ u
  have hΘr : ∀ η ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ Θr η ∧ DifferentiableAt ℝ (deriv Θr) η ∧
      4 * (η : ℂ) * (1 - η) * deriv (deriv Θr) η + 2 * (1 - 2 * η) * deriv Θr η +
        (-k₁ * η - k₂ / (1 - η) + k₃) * Θr η = 0 := fun η hη ↦ by
    obtain ⟨hd1, hd2, he⟩ := hΘ η ⟨hIoo η hη, by simp [hη.1.ne', hη.2.ne]⟩
    have h1 := hd1.hasDerivAt.comp_ofReal; have h2 := hd2.hasDerivAt.comp_ofReal
      |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hη) fun u hu ↦
        (hΘ u ⟨hIoo u hu, by simp [hu.1.ne', hu.2.ne]⟩).1.hasDerivAt.comp_ofReal.deriv)
    rw [← h1.deriv, ← h2.deriv] at he; exact ⟨h1.differentiableAt, h2.differentiableAt, he⟩
  intro θ hθ; have hd := deriv_comp_sin_sq (fun u hu ↦ ⟨(hΘr u hu).1, (hΘr u hu).2.1⟩) hθ
  have heq := (hΘr (Real.sin θ ^ 2) (sin_sq_mem_Ioo hθ)).2.2
  simp only [Θr, Complex.ofReal_pow] at hd heq ⊢
  exact ⟨hd.1, hd.2.1, by rw [hd.2.2]; simpa only [Complex.real_smul, show (Real.cos θ : ℂ) ^ 2 =
    1 - (Real.sin θ : ℂ) ^ 2 from by exact_mod_cast Real.cos_sq' θ, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, neg_mul]
    using heq⟩

/-! ### 3. Partial Fraction Form Eq. (68) and Coefficient B Repair -/

/-- Partial-fraction coefficient $A = (k_3 - k_2) / 4$. -/
def angA (k₂ k₃ : ℂ) : ℂ := (k₃ - k₂) / 4
@[simp] theorem angA_apply (k₂ k₃ : ℂ) : angA k₂ k₃ = (k₃ - k₂) / 4 := by rfl
/-- Repaired partial-fraction coefficient $B = (k_1 + k_2 - k_3) / 4$. -/
def angB (k₁ k₂ k₃ : ℂ) : ℂ := (k₁ + k₂ - k₃) / 4
@[simp] theorem angB_apply (k₁ k₂ k₃ : ℂ) : angB k₁ k₂ k₃ = (k₁ + k₂ - k₃) / 4 := by rfl
/-- Literal (erroneous) partial-fraction coefficient $B_{\mathrm{lit}} = (k_1 - k_2 - k_3) / 4$. -/
def angBLiteral (k₁ k₂ k₃ : ℂ) : ℂ := (k₁ - k₂ - k₃) / 4
@[simp] theorem angBLiteral_apply (k₁ k₂ k₃ : ℂ) :
    angBLiteral k₁ k₂ k₃ = (k₁ - k₂ - k₃) / 4 := by rfl
/-- Partial-fraction coefficient $C = -k_2 / 4$. -/
def angC (k₂ : ℂ) : ℂ := -k₂ / 4
@[simp] theorem angC_apply (k₂ : ℂ) : angC k₂ = -(k₂ / 4) := by simp [angC, neg_div]
/-- Solution predicate for the partial-fraction ODE Eq. (68) on $S \setminus \{0, 1\}$. -/
def IsPartialFractionAngularODESolOn (A B C : ℂ) (Θ : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun η ↦ 2⁻¹ * (η⁻¹ + (η - 1)⁻¹))
    (fun η ↦ A / η + B / (η - 1) + C / (η - 1) ^ 2) Θ (S \ {0, 1})
theorem isPartialFractionAngularODESolOn_def (A B C : ℂ) (Θ : ℂ → ℂ) (S : Set ℂ) :
    IsPartialFractionAngularODESolOn A B C Θ S = ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1)
      (fun η ↦ 2⁻¹ * (η⁻¹ + (η - 1)⁻¹)) (fun η ↦ A / η + B / (η - 1) + C / (η - 1) ^ 2) Θ
      (S \ {0, 1}) := by rfl
@[simp] theorem isPartialFractionAngularODESolOn_iff (A B C : ℂ) (Θ : ℂ → ℂ) (S : Set ℂ) :
    IsPartialFractionAngularODESolOn A B C Θ S ↔ ∀ η ∈ S \ {0, 1}, DifferentiableAt ℂ Θ η ∧
      DifferentiableAt ℂ (deriv Θ) η ∧ deriv (deriv Θ) η + 2⁻¹ * (η⁻¹ + (η - 1)⁻¹) * deriv Θ η +
        (A / η + B / (η - 1) + C / (η - 1) ^ 2) * Θ η = 0 := by
  simp [IsPartialFractionAngularODESolOn]
/-- Equivalence between Eq. (67) and Eq. (68) on $S \setminus \{0, 1\}$ (`angB`). -/
theorem isEtaODESolOn_iff_isPartialFractionAngularODESolOn (k₁ k₂ k₃ : ℂ) (Θ : ℂ → ℂ)
    (S : Set ℂ) : IsEtaODESolOn k₁ k₂ k₃ Θ S ↔
      IsPartialFractionAngularODESolOn (angA k₂ k₃) (angB k₁ k₂ k₃) (angC k₂) Θ S := by
  rw [isEtaODESolOn_iff, isPartialFractionAngularODESolOn_iff]
  refine forall₂_congr fun η hη ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hη0 : η ≠ 0 := fun h0 ↦ hη.2 (by simp [h0]); have hη1 : η - 1 ≠ 0 := sub_ne_zero.mpr
    fun h1 ↦ hη.2 (by simp [h1]); have h1η : 1 - η ≠ 0 := fun h1 ↦ hη1 (by linear_combination -h1)
  have hid : 4 * η * (1 - η) * (deriv (deriv Θ) η + 2⁻¹ * (η⁻¹ + (η - 1)⁻¹) * deriv Θ η +
      (angA k₂ k₃ / η + angB k₁ k₂ k₃ / (η - 1) + angC k₂ / (η - 1) ^ 2) * Θ η) = 4 * η * (1 - η) *
      deriv (deriv Θ) η + 2 * (1 - 2 * η) * deriv Θ η + (-(k₁ * η) - k₂ / (1 - η) + k₃) * Θ η := by
    dsimp [angA, angB, angC]; field_simp [hη0, hη1, h1η]; ring
  exact ⟨fun he ↦ (mul_eq_zero.mp (hid.trans he)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hη0) h1η), fun he ↦ by rw [← hid, he, mul_zero]⟩
/-- Exact difference between literal `angBLiteral` and repaired `angB`. -/
theorem angBLiteral_sub_angB (k₁ k₂ k₃ : ℂ) :
    angBLiteral k₁ k₂ k₃ - angB k₁ k₂ k₃ = -k₂ / 2 := by dsimp [angBLiteral, angB]; ring
/-- Literal-coefficient discrepancy identity: `angBLiteral` shifts the potential by `-k₂ / (2 *
(η - 1))`. -/
theorem partialFraction_literal_discrepancy {k₁ k₂ k₃ η : ℂ} (h0 : η ≠ 0) (h1 : η ≠ 1) :
    (angA k₂ k₃ / η + angBLiteral k₁ k₂ k₃ / (η - 1) + angC k₂ / (η - 1) ^ 2) -
      (-k₁ * η - k₂ / (1 - η) + k₃) / (4 * η * (1 - η)) = -k₂ / (2 * (η - 1)) := by
  dsimp [angA, angBLiteral, angC]
  field_simp [h0, sub_ne_zero.mpr h1, sub_ne_zero.mpr h1.symm]; ring
/-- Literal-coefficient discrepancy nonvanishing for $k_2 \neq 0$, $\eta \notin \{0, 1\}$,
$\Theta(\eta) \neq 0$. -/
theorem partialFraction_literal_discrepancy_ne_zero {k₁ k₂ k₃ η : ℂ} (hk₂ : k₂ ≠ 0)
    (h0 : η ≠ 0) (h1 : η ≠ 1) {Θ : ℂ → ℂ} (hΘ : Θ η ≠ 0) :
    (deriv (deriv Θ) η + ((1 / 2 : ℂ) * (1 / η + 1 / (η - 1))) * deriv Θ η +
      (angA k₂ k₃ / η + angBLiteral k₁ k₂ k₃ / (η - 1) + angC k₂ / (η - 1) ^ 2) * Θ η) -
    (deriv (deriv Θ) η + ((1 / 2 : ℂ) * (1 / η + 1 / (η - 1))) * deriv Θ η +
      ((-k₁ * η - k₂ / (1 - η) + k₃) / (4 * η * (1 - η))) * Θ η) ≠ 0 := by
  have hd := @partialFraction_literal_discrepancy k₁ k₂ k₃ η h0 h1
  exact ne_of_eq_of_ne (by linear_combination Θ η * hd) (mul_ne_zero (div_ne_zero
    (neg_ne_zero.mpr hk₂) (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h1))) hΘ)
/-- Concrete partial-fraction counterexample at `k₁ = 1, k₂ = 1, k₃ = 1, η = 1 / 2`. -/
theorem partialFraction_literal_counterexample_point : (angA 1 1 / (1 / 2 : ℂ) +
    angBLiteral 1 1 1 / ((1 / 2 : ℂ) - 1) + angC 1 / ((1 / 2 : ℂ) - 1) ^ 2) -
    (-(1 : ℂ) * (1 / 2) - 1 / (1 - 1 / 2) + 1) / (4 * (1 / 2) * (1 - 1 / 2)) = 1 := by
  norm_num [angA, angBLiteral, angC]
/-- Genuine ODE counterexample for `angBLiteral`: `Θ(η) = 1 - η` with `(k₁, k₂, k₃) = (0, 2, 4)`. -/
theorem partialFraction_literal_ode_counterexample :
    IsEtaODESolOn 0 2 4 (fun η : ℂ ↦ 1 - η) Set.univ ∧
      IsPartialFractionAngularODESolOn (angA 2 4) (angB 0 2 4) (angC 2)
        (fun η : ℂ ↦ 1 - η) Set.univ ∧ ¬ IsPartialFractionAngularODESolOn (angA 2 4)
        (angBLiteral 0 2 4) (angC 2) (fun η : ℂ ↦ 1 - η) Set.univ := by
  have hdrv : deriv (fun t : ℂ ↦ 1 - t) = fun _ ↦ -1 := funext fun z ↦ by simp
  have heta : IsEtaODESolOn 0 2 4 (fun η : ℂ ↦ 1 - η) Set.univ := fun η hη ↦ by
    have h1η : 1 - η ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hη.2 (by simp [h1.symm])
    refine ⟨(differentiableAt_const 1).sub differentiableAt_id,
      by rw [hdrv]; exact differentiableAt_const (-1), ?_⟩
    rw [hdrv, deriv_const]; field_simp [h1η]; ring
  refine ⟨heta, (isEtaODESolOn_iff_isPartialFractionAngularODESolOn 0 2 4 _ _).mp heta, fun h ↦ ?_⟩
  obtain ⟨_, _, he⟩ := h (1 / 2) (by simp); rw [hdrv, deriv_const] at he
  norm_num [angA, angBLiteral, angC] at he

/-! ### 4. Power Gauge Transformation Eq. (69) -/

/-- Normal-form parameter $\alpha = A + 1 / 8$. -/
def heunAlpha (A : ℂ) : ℂ := A + 1 / 8
@[simp] theorem heunAlpha_apply (A : ℂ) : heunAlpha A = A + (8⁻¹ : ℂ) := by simp [heunAlpha]
/-- Normal-form parameter $\beta = B - 1 / 8$. -/
def heunBeta (B : ℂ) : ℂ := B - 1 / 8
@[simp] theorem heunBeta_apply (B : ℂ) : heunBeta B = B - (8⁻¹ : ℂ) := by simp [heunBeta]
/-- Normal-form parameter $\gamma = 3 / 16$. -/
def heunGamma : ℂ := 3 / 16
@[simp] theorem heunGamma_eq : heunGamma = 3 / 16 := by rfl
/-- Normal-form parameter $\delta = C + 3 / 16$. -/
def heunDelta (C : ℂ) : ℂ := C + 3 / 16
@[simp] theorem heunDelta_apply (C : ℂ) : heunDelta C = C + 3 / 16 := by rfl
private lemma mul_gauge_sol {S : Set ℂ} (hS : IsOpen S) (h0 : (0 : ℂ) ∉ S) (h1 : (1 : ℂ) ∉ S)
    (a : ℂ) {M p₁ p₀ q₁ q₀ f : ℂ → ℂ} (hM : ∀ z ∈ S, HasDerivAt M ((a / z + a / (z - 1)) * M z) z)
    (hp₁ : ∀ z ∈ S, q₁ z = p₁ z + 2 * (a / z + a / (z - 1))) (hp₀ : ∀ z ∈ S, q₀ z = p₀ z +
      p₁ z * (a / z + a / (z - 1)) + (-a / z ^ 2 - a / (z - 1) ^ 2) + (a / z + a / (z - 1)) ^ 2)
    (hf : ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) q₁ q₀ f (S \ {0, 1})) :
    ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) p₁ p₀ (fun z ↦ M z * f z) (S \ {0, 1}) := by
  let P : ℂ → ℂ := fun t ↦ a / t + a / (t - 1); intro z hz; obtain ⟨hf1, hf2, hfeq⟩ := hf z hz
  have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz.1)
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h1 (h ▸ hz.1)
  have hm : HasDerivAt (fun t ↦ M t * f t) (P z * M z * f z + M z * deriv f z) z :=
    ((hM z hz.1).fun_mul hf1.hasDerivAt).congr_deriv (by ring)
  have hev : (fun t ↦ M t * (P t * f t + deriv f t)) =ᶠ[𝓝 z] deriv (fun t ↦ M t * f t) :=
    Filter.eventually_of_mem (hS.mem_nhds hz.1) fun t ht ↦ by rw [((hM t ht).fun_mul (hf t ⟨ht,
      fun m ↦ by rcases m with rfl | rfl <;> contradiction⟩).1.hasDerivAt).deriv]; ring
  have hdP : HasDerivAt P (-a / z ^ 2 - a / (z - 1) ^ 2) z := (((hasDerivAt_const z a).fun_div
    (hasDerivAt_id' z) hz0).fun_add ((hasDerivAt_const z a).fun_div ((hasDerivAt_id' z).sub_const 1)
      hz1)).congr_deriv (by field_simp [hz0, hz1]; ring)
  have hd2 : HasDerivAt (deriv (fun t ↦ M t * f t)) (M z * (deriv (deriv f) z + 2 * P z *
      deriv f z + ((-a / z ^ 2 - a / (z - 1) ^ 2) + P z ^ 2) * f z)) z := (((hM z hz.1).fun_mul
        ((hdP.fun_mul hf1.hasDerivAt).fun_add hf2.hasDerivAt)).congr_deriv
          (by ring)).congr_of_eventuallyEq hev.symm
  refine ⟨hm.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hm.deriv, hd2.deriv, hp₁ z hz.1, hp₀ z hz.1] at *; dsimp only [P] at hfeq ⊢
  linear_combination M z * hfeq
private lemma hasDerivAt_linear_cpow {s c z : ℂ} (hs : s ≠ 0) (hz : s * (z - c) ∈
    Complex.slitPlane) : HasDerivAt (fun t : ℂ ↦ (s * (t - c)) ^ (1 / 4 : ℂ))
      (((1 / 4 : ℂ) / (z - c)) * (s * (z - c)) ^ (1 / 4 : ℂ)) z := by
  have hnz := Complex.slitPlane_ne_zero hz
  refine ((((hasDerivAt_id' z).sub_const c).const_mul s).cpow_const hz).congr_deriv ?_
  rw [Complex.cpow_sub _ _ hnz, Complex.cpow_one]; field_simp [hnz, right_ne_zero_of_mul hnz, hs]
private lemma isPartialFraction_iff_isHeunNormalForm_shifted
    (s : ℂ) (hs : s ≠ 0) (A B C : ℂ) (Θ : ℂ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (hSlit : S ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ s * (z - 1) ∈ Complex.slitPlane}) :
    IsPartialFractionAngularODESolOn A B C Θ S ↔
      SpecialFunctions.IsHeunNormalFormSolOn (heunAlpha A) (heunBeta B) heunGamma
        (heunDelta C) (fun η ↦ η ^ (1 / 4 : ℂ) * (s * (η - 1)) ^ (1 / 4 : ℂ) * Θ η) S := by
  have h0 : (0 : ℂ) ∉ S := fun h ↦ Complex.slitPlane_ne_zero (hSlit h).1 rfl
  have h1 : (1 : ℂ) ∉ S := fun h ↦ Complex.slitPlane_ne_zero (hSlit h).2 (by simp)
  let M : ℂ → ℂ := fun η ↦ η ^ (1 / 4 : ℂ) * (s * (η - 1)) ^ (1 / 4 : ℂ)
  have hM : ∀ z ∈ S, M z ≠ 0 ∧ HasDerivAt M (((1 / 4 : ℂ) / z + (1 / 4 : ℂ) / (z - 1)) * M z) z :=
    fun z hz ↦ by
      have hdz : HasDerivAt (fun t : ℂ ↦ t ^ (1 / 4 : ℂ)) (((1 / 4 : ℂ) / z) * z ^ (1 / 4 : ℂ)) z :=
        by simpa using hasDerivAt_linear_cpow (c := 0) one_ne_zero (by simpa using (hSlit hz).1)
      exact ⟨mul_ne_zero (by simp [Complex.slitPlane_ne_zero (hSlit hz).1])
        (by simp [Complex.slitPlane_ne_zero (hSlit hz).2]), (hdz.fun_mul
          (hasDerivAt_linear_cpow (c := 1) hs (hSlit hz).2)).congr_deriv (by ring)⟩
  have hq₀ : ∀ z ∈ S, A / z + B / (z - 1) + C / (z - 1) ^ 2 = (heunAlpha A / z + heunBeta B /
      (z - 1) + heunGamma / z ^ 2 + heunDelta C / (z - 1) ^ 2) + 0 * ((1 / 4 : ℂ) / z +
      (1 / 4 : ℂ) / (z - 1)) + (-(1 / 4 : ℂ) / z ^ 2 - (1 / 4 : ℂ) / (z - 1) ^ 2) +
      ((1 / 4 : ℂ) / z + (1 / 4 : ℂ) / (z - 1)) ^ 2 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz); have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr
      fun h ↦ h1 (h ▸ hz); dsimp [heunAlpha, heunBeta, heunGamma, heunDelta]
    field_simp [hz0, hz1]; ring
  rw [isPartialFractionAngularODESolOn_def, SpecialFunctions.isHeunNormalFormSolOn_iff]
  refine ⟨fun hΘ ↦ mul_gauge_sol hS h0 h1 (1 / 4) (fun z hz ↦ (hM z hz).2)
    (fun _ _ ↦ by ring) hq₀ hΘ, fun hY ↦ ?_⟩
  have hMinv : ∀ z ∈ S, HasDerivAt (fun t ↦ (M t)⁻¹)
      (((-(1 / 4 : ℂ)) / z + (-(1 / 4 : ℂ)) / (z - 1)) * (M z)⁻¹) z := fun z hz ↦
    ((hM z hz).2.inv (hM z hz).1).congr_deriv (by field_simp [(hM z hz).1]; ring)
  exact ODE.IsSecondOrderLinearODESolOn.congr (hS.sdiff ({0, 1} : Set ℂ).toFinite.isClosed)
    (mul_gauge_sol hS h0 h1 (-(1 / 4)) hMinv (fun _ _ ↦ by ring) (fun z hz ↦ by
      rw [hq₀ z hz]; ring) hY) fun z hz ↦ by dsimp only [M]; rw [← mul_assoc,
        inv_mul_cancel₀ (hM z hz.1).1, one_mul]
/-- Power-gauge equivalence Eq. (68) $\leftrightarrow$ Eq. (69) on `(1 - z)` slits. -/
theorem isPartialFractionAngularODESolOn_iff_isHeunNormalFormSolOn_one_sub
    (A B C : ℂ) (Θ : ℂ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (hSlit : S ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}) :
    IsPartialFractionAngularODESolOn A B C Θ S ↔
      SpecialFunctions.IsHeunNormalFormSolOn (heunAlpha A) (heunBeta B) heunGamma
        (heunDelta C) (fun η ↦ η ^ (1 / 4 : ℂ) * (1 - η) ^ (1 / 4 : ℂ) * Θ η) S := by
  simpa only [show ∀ η : ℂ, (-1 : ℂ) * (η - 1) = 1 - η from fun η ↦ by ring] using
    isPartialFraction_iff_isHeunNormalForm_shifted (-1) (by norm_num) A B C Θ hS
      (fun z hz ↦ by simpa [show (-1 : ℂ) * (z - 1) = 1 - z by ring] using hSlit hz)
/-- Power-gauge equivalence Eq. (68) $\leftrightarrow$ Eq. (69) on `(z - 1)` slits. -/
theorem isPartialFractionAngularODESolOn_iff_isHeunNormalFormSolOn
    (A B C : ℂ) (Θ : ℂ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (hSlit : S ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}) :
    IsPartialFractionAngularODESolOn A B C Θ S ↔
      SpecialFunctions.IsHeunNormalFormSolOn (heunAlpha A) (heunBeta B) heunGamma
        (heunDelta C) (fun η ↦ η ^ (1 / 4 : ℂ) * (η - 1) ^ (1 / 4 : ℂ) * Θ η) S := by
  simpa only [one_mul] using isPartialFraction_iff_isHeunNormalForm_shifted 1 one_ne_zero A B C Θ
    hS (fun z hz ↦ by simpa only [one_mul] using hSlit hz)
/-- Bridge via `SpecialFunctions.isHeunNormalFormSolOn_cpow_one_sub_gauge_iff`. -/
theorem isReducedConfluentHeunODESolOn_iff_isHeunNormalFormSolOn_one_sub
    {α β δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 / 4) (hs₂ : s₂ ^ 2 = 1 - 4 * δ) {w : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hSlit : S ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}) :
    ODE.IsReducedConfluentHeunODESolOn (1 + s₁) (1 + s₂) (α + β)
        (-(α - (1 + s₁) * (1 + s₂) / 2)) w S ↔ SpecialFunctions.IsHeunNormalFormSolOn α β
          heunGamma δ (fun z ↦ z ^ ((1 + s₁) / 2) * (1 - z) ^ ((1 + s₂) / 2) * w z) S :=
  SpecialFunctions.isHeunNormalFormSolOn_cpow_one_sub_gauge_iff
    (by rw [heunGamma_eq]; linear_combination hs₁) hs₂ hS hSlit
/-- Bridge via `SpecialFunctions.isHeunNormalFormSolOn_cpow_gauge_iff`. -/
theorem isReducedConfluentHeunODESolOn_iff_isHeunNormalFormSolOn
    {α β δ s₁ s₂ : ℂ} (hs₁ : s₁ ^ 2 = 1 / 4) (hs₂ : s₂ ^ 2 = 1 - 4 * δ) {w : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hSlit : S ⊆ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}) :
    ODE.IsReducedConfluentHeunODESolOn (1 + s₁) (1 + s₂) (α + β)
        (-(α - (1 + s₁) * (1 + s₂) / 2)) w S ↔ SpecialFunctions.IsHeunNormalFormSolOn α β
          heunGamma δ (fun z ↦ z ^ ((1 + s₁) / 2) * (z - 1) ^ ((1 + s₂) / 2) * w z) S :=
  SpecialFunctions.isHeunNormalFormSolOn_cpow_gauge_iff
    (by rw [heunGamma_eq]; linear_combination hs₁) hs₂ hS hSlit

/-! ### 5. Confluent Heun Solutions Eq. (70) and Eq. (71), Independence & Witness -/

/-- Principal complex square root $s_2 = \sqrt{1 - 4 \delta}$. -/
def angS2 (δ : ℂ) : ℂ := (1 - 4 * δ) ^ (1 / 2 : ℂ)
@[simp] theorem angS2_apply (δ : ℂ) : angS2 δ = (1 - 4 * δ) ^ (2⁻¹ : ℂ) := by simp [angS2]
theorem angS2_sq (δ : ℂ) : (angS2 δ) ^ 2 = 1 - 4 * δ := by
  dsimp [angS2]; rw [← Complex.cpow_nat_mul]; norm_num
/-- Open domain containing $(0, 1) \subset \mathbb{R}$ for `angYSol` and `angThetaSol`. -/
def angPhysicalDomain : Set ℂ :=
  Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}
@[simp] theorem angPhysicalDomain_eq : angPhysicalDomain =
    Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane} := by rfl
theorem isOpen_angPhysicalDomain : IsOpen angPhysicalDomain :=
  Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)))
theorem mem_angPhysicalDomain_of_Ioo {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    (η : ℂ) ∈ angPhysicalDomain :=
  SpecialFunctions.mem_ball_inter_one_sub_slitPlane_of_Ioo hη.1 hη.2
/-- First Frobenius confluent Heun branch (`a₃ = 3 / 2`) on `angPhysicalDomain`. -/
def angBranch1 (α β δ η : ℂ) : ℂ :=
  η ^ (3 / 4 : ℂ) * (1 - η) ^ ((1 + angS2 δ) / 2) * SpecialFunctions.confluentHeunC
    (α - (3 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (3 / 2) (1 + angS2 δ) 0 η
theorem angBranch1_def (α β δ : ℂ) : angBranch1 α β δ = fun η ↦
    η ^ (3 / 4 : ℂ) * (1 - η) ^ ((1 + angS2 δ) / 2) * SpecialFunctions.confluentHeunC
      (α - (3 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (3 / 2) (1 + angS2 δ) 0 η := by rfl
@[simp] theorem angBranch1_apply (α β δ η : ℂ) : angBranch1 α β δ η =
    η ^ (3 / 4 : ℂ) * (1 - η) ^ ((1 + angS2 δ) / 2) * SpecialFunctions.confluentHeunC
      (α - (3 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (3 / 2) (1 + angS2 δ) 0 η := by rfl
/-- Second Frobenius confluent Heun branch (`a₃ = 1 / 2`) on `angPhysicalDomain`. -/
def angBranch2 (α β δ η : ℂ) : ℂ :=
  η ^ (1 / 4 : ℂ) * (1 - η) ^ ((1 + angS2 δ) / 2) * SpecialFunctions.confluentHeunC
    (α - (1 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (1 / 2) (1 + angS2 δ) 0 η
theorem angBranch2_def (α β δ : ℂ) : angBranch2 α β δ = fun η ↦
    η ^ (1 / 4 : ℂ) * (1 - η) ^ ((1 + angS2 δ) / 2) * SpecialFunctions.confluentHeunC
      (α - (1 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (1 / 2) (1 + angS2 δ) 0 η := by rfl
@[simp] theorem angBranch2_apply (α β δ η : ℂ) : angBranch2 α β δ η =
    η ^ (4⁻¹ : ℂ) * (1 - η) ^ ((1 + angS2 δ) / 2) * SpecialFunctions.confluentHeunC
      (α - (4⁻¹ : ℂ) * (1 + angS2 δ)) (α + β) (2⁻¹ : ℂ) (1 + angS2 δ) 0 η := by simp [angBranch2]
/-- General two-parameter normal-form confluent Heun solution Eq. (70). -/
def angYSol (α β δ c₁ c₂ η : ℂ) : ℂ := c₁ * angBranch1 α β δ η + c₂ * angBranch2 α β δ η
theorem angYSol_def (α β δ c₁ c₂ : ℂ) :
    angYSol α β δ c₁ c₂ = fun η ↦ c₁ * angBranch1 α β δ η + c₂ * angBranch2 α β δ η := by rfl
@[simp] theorem angYSol_apply (α β δ c₁ c₂ η : ℂ) :
    angYSol α β δ c₁ c₂ η = c₁ * angBranch1 α β δ η + c₂ * angBranch2 α β δ η := by rfl
/-- General angular eigenfunction Eq. (71) on `angPhysicalDomain`. -/
def angThetaSol (α β δ c₁ c₂ η : ℂ) : ℂ :=
  η ^ (-(1 / 4 : ℂ)) * (1 - η) ^ (-(1 / 4 : ℂ)) * angYSol α β δ c₁ c₂ η
theorem angThetaSol_def (α β δ c₁ c₂ : ℂ) : angThetaSol α β δ c₁ c₂ =
    fun η ↦ η ^ (-(1 / 4 : ℂ)) * (1 - η) ^ (-(1 / 4 : ℂ)) * angYSol α β δ c₁ c₂ η := by rfl
@[simp] theorem angThetaSol_apply (α β δ c₁ c₂ η : ℂ) : angThetaSol α β δ c₁ c₂ η =
    η ^ (-(4⁻¹ : ℂ)) * (1 - η) ^ (-(4⁻¹ : ℂ)) * angYSol α β δ c₁ c₂ η := by simp [angThetaSol]
private lemma nonneg_add_re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) (n : ℕ) : (n : ℂ) + z ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma gauge_cancel_quarter {z w y : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    z ^ (1 / 4 : ℂ) * w ^ (1 / 4 : ℂ) * (z ^ (-(1 / 4 : ℂ)) * w ^ (-(1 / 4 : ℂ)) * y) = y := by
  have h1 : z ^ (1 / 4 : ℂ) * z ^ (-(1 / 4 : ℂ)) = 1 := by rw [← Complex.cpow_add _ _ hz]; simp
  have h2 : w ^ (1 / 4 : ℂ) * w ^ (-(1 / 4 : ℂ)) = 1 := by rw [← Complex.cpow_add _ _ hw]; simp
  linear_combination (w ^ (1 / 4 : ℂ) * w ^ (-(1 / 4 : ℂ)) * y) * h1 + y * h2
/-- `angYSol` solves Eq. (69) with $\gamma = 3 / 16$ on `angPhysicalDomain`. -/
theorem isHeunNormalFormSolOn_angYSol (α β δ c₁ c₂ : ℂ) :
    SpecialFunctions.IsHeunNormalFormSolOn α β heunGamma δ (angYSol α β δ c₁ c₂)
      angPhysicalDomain :=
  (SpecialFunctions.confluentHeunC_normalForm_one_sub_sol (α := α) (β := β)
    (by rw [heunGamma_eq]; norm_num : (1 / 2 : ℂ) ^ 2 = 1 - 4 * heunGamma) (angS2_sq δ)
    (fun n ↦ nonneg_add_re_pos_ne_zero (by norm_num) n)
    (fun n ↦ nonneg_add_re_pos_ne_zero (by norm_num) n) c₁ c₂).congr isOpen_angPhysicalDomain
    fun _ _ ↦ by simp only [angYSol_def, angBranch1_def, angBranch2_def]; norm_num; ring_nf
/-- $(\eta - 1)$ branch confluent Heun solutions of Eq. (69) and Eq. (68). -/
theorem isSolOn_sub_one_sol (α β δ c₁ c₂ : ℂ) :
    let Y : ℂ → ℂ := fun η ↦ c₁ * (η ^ (3 / 4 : ℂ) * (η - 1) ^ ((1 + angS2 δ) / 2) *
      SpecialFunctions.confluentHeunC (α - (3 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (3 / 2)
        (1 + angS2 δ) 0 η) + c₂ * (η ^ (1 / 4 : ℂ) * (η - 1) ^ ((1 + angS2 δ) / 2) *
      SpecialFunctions.confluentHeunC (α - (1 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (1 / 2)
        (1 + angS2 δ) 0 η)
    let S := Metric.ball 0 1 ∩ {z : ℂ | z ∈ Complex.slitPlane ∧ z - 1 ∈ Complex.slitPlane}
    SpecialFunctions.IsHeunNormalFormSolOn α β heunGamma δ Y S ∧
      IsPartialFractionAngularODESolOn (α - 1 / 8) (β + 1 / 8) (δ - 3 / 16)
        (fun η ↦ η ^ (-(1 / 4 : ℂ)) * (η - 1) ^ (-(1 / 4 : ℂ)) * Y η) S := by
  intro Y S; have hS : IsOpen S := Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)))
  have hY : SpecialFunctions.IsHeunNormalFormSolOn α β heunGamma δ Y S :=
    (SpecialFunctions.confluentHeunC_normalForm_sol (α := α) (β := β)
      (by rw [heunGamma_eq]; norm_num : (1 / 2 : ℂ) ^ 2 = 1 - 4 * heunGamma) (angS2_sq δ)
      (fun n ↦ nonneg_add_re_pos_ne_zero (by norm_num) n) (fun n ↦ nonneg_add_re_pos_ne_zero
        (by norm_num) n) c₁ c₂).congr hS fun _ _ ↦ by dsimp only [Y]; norm_num; ring_nf
  refine ⟨hY, (isPartialFractionAngularODESolOn_iff_isHeunNormalFormSolOn (α - 1 / 8)
    (β + 1 / 8) (δ - 3 / 16) _ hS inter_subset_right).mpr ?_⟩
  simpa using hY.congr hS fun η hη ↦ (gauge_cancel_quarter
    (Complex.slitPlane_ne_zero hη.2.1) (Complex.slitPlane_ne_zero hη.2.2)).symm
/-- `angThetaSol` solves Eq. (68) on `angPhysicalDomain` for all $c_1, c_2 \in \mathbb{C}$. -/
theorem isPartialFractionAngularODESolOn_angThetaSol (α β δ c₁ c₂ : ℂ) :
    IsPartialFractionAngularODESolOn (α - 1 / 8) (β + 1 / 8) (δ - 3 / 16)
      (angThetaSol α β δ c₁ c₂) angPhysicalDomain :=
  (isPartialFractionAngularODESolOn_iff_isHeunNormalFormSolOn_one_sub (α - 1 / 8) (β + 1 / 8)
    (δ - 3 / 16) _ isOpen_angPhysicalDomain inter_subset_right).mpr (by
      simpa [angThetaSol_def] using (isHeunNormalFormSolOn_angYSol α β δ c₁ c₂).congr
        isOpen_angPhysicalDomain fun η hη ↦ (gauge_cancel_quarter
          (Complex.slitPlane_ne_zero hη.2.1) (Complex.slitPlane_ne_zero hη.2.2)).symm)
/-- `angThetaSol` solves Eq. (67) on `angPhysicalDomain` for all $c_1, c_2 \in \mathbb{C}$. -/
theorem isEtaODESolOn_angThetaSol (α β δ c₁ c₂ : ℂ) :
    IsEtaODESolOn (4 * (α + β)) (3 / 4 - 4 * δ) (4 * α - 4 * δ + 1 / 4)
      (angThetaSol α β δ c₁ c₂) angPhysicalDomain := by
  refine (isEtaODESolOn_iff_isPartialFractionAngularODESolOn _ _ _ _ _).mpr ?_
  rw [show angA (3 / 4 - 4 * δ) (4 * α - 4 * δ + 1 / 4) = α - 1 / 8 by simp; ring,
    show angB (4 * (α + β)) (3 / 4 - 4 * δ) (4 * α - 4 * δ + 1 / 4) = β + 1 / 8 by simp; ring,
    show angC (3 / 4 - 4 * δ) = δ - 3 / 16 by simp; ring]
  exact isPartialFractionAngularODESolOn_angThetaSol α β δ c₁ c₂
/-- Pulled-back `angThetaSol` solves Eq. (65) on `(0, π / 2)` for all $c_1, c_2$. -/
theorem isAngularComplexODESolOn_angThetaSol (α β δ c₁ c₂ : ℂ) :
    IsAngularComplexODESolOn (4 * (α + β)) (3 / 4 - 4 * δ) (4 * α - 4 * δ + 1 / 4)
      (fun θ ↦ angThetaSol α β δ c₁ c₂ ((Real.sin θ : ℂ) ^ 2)) (Ioo 0 (Real.pi / 2)) :=
  isAngularComplexODESolOn_of_isEtaODESolOn (fun _ hη ↦ mem_angPhysicalDomain_of_Ioo hη)
    (isEtaODESolOn_angThetaSol α β δ c₁ c₂)
/-- Confluent Heun solution of Eq. (65) in terms of $(k_1, k_2, k_3)$. -/
theorem isAngularComplexODESolOn_angThetaSol_params (k₁ k₂ k₃ c₁ c₂ : ℂ) :
    IsAngularComplexODESolOn k₁ k₂ k₃
      (fun θ ↦ angThetaSol (heunAlpha (angA k₂ k₃)) (heunBeta (angB k₁ k₂ k₃))
        (heunDelta (angC k₂)) c₁ c₂ ((Real.sin θ : ℂ) ^ 2)) (Ioo 0 (Real.pi / 2)) := by
  have h := isAngularComplexODESolOn_angThetaSol (heunAlpha (angA k₂ k₃))
    (heunBeta (angB k₁ k₂ k₃)) (heunDelta (angC k₂)) c₁ c₂
  rwa [show 4 * (heunAlpha (angA k₂ k₃) + heunBeta (angB k₁ k₂ k₃)) = k₁ by simp; ring,
    show 3 / 4 - 4 * heunDelta (angC k₂) = k₂ by simp; ring,
    show 4 * heunAlpha (angA k₂ k₃) - 4 * heunDelta (angC k₂) + 1 / 4 = k₃ by simp; ring] at h
private def angH1 (α β δ η : ℂ) : ℂ := SpecialFunctions.confluentHeunC
  (α - (3 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (3 / 2) (1 + angS2 δ) 0 η
private def angH2 (α β δ η : ℂ) : ℂ := SpecialFunctions.confluentHeunC
  (α - (1 / 4 : ℂ) * (1 + angS2 δ)) (α + β) (1 / 2) (1 + angS2 δ) 0 η
private lemma tendsto_confluentHeunC_zero (q a₂ γ δ : ℂ)
    (hγ : ∀ n : ℕ, (n : ℂ) + γ ≠ 0) : Tendsto (fun η : ℝ ↦
    SpecialFunctions.confluentHeunC q a₂ γ δ 0 (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa only [Function.comp_def, SpecialFunctions.confluentHeunC_zero] using
    (SpecialFunctions.analyticOnNhd_confluentHeunC q a₂ γ δ 0 hγ 0
      (by simp)).continuousAt.tendsto.comp Complex.continuous_ofReal.continuousWithinAt
private lemma tendsto_angH1 (α β δ : ℂ) : Tendsto (fun η : ℝ ↦ angH1 α β δ η) (𝓝[>] (0 : ℝ))
    (𝓝 1) := tendsto_confluentHeunC_zero _ _ _ _ fun n ↦ nonneg_add_re_pos_ne_zero (by norm_num) n
private lemma tendsto_angH2 (α β δ : ℂ) : Tendsto (fun η : ℝ ↦ angH2 α β δ η) (𝓝[>] (0 : ℝ))
    (𝓝 1) := tendsto_confluentHeunC_zero _ _ _ _ fun n ↦ nonneg_add_re_pos_ne_zero (by norm_num) n
private lemma tendsto_ofReal_sqrt_zero : Tendsto (fun η : ℝ ↦ ((Real.sqrt η : ℝ) : ℂ))
    (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa only [Function.comp_def, Real.sqrt_zero,
  Complex.ofReal_zero] using ((Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
    (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
private lemma ofReal_one_sub_ne_zero {η : ℝ} (hη : η < 1) : 1 - (η : ℂ) ≠ 0 := by
  simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (sub_pos.mpr hη).ne'
private lemma ofReal_cpow_ne_zero {η : ℝ} (hη : 0 < η) (e : ℂ) : (η : ℂ) ^ e ≠ 0 :=
  (Complex.cpow_ne_zero_iff).mpr (Or.inl (Complex.ofReal_ne_zero.mpr hη.ne'))
private lemma one_sub_ofReal_cpow_ne_zero {η : ℝ} (hη : η < 1) (e : ℂ) : (1 - (η : ℂ)) ^ e ≠ 0 :=
  (Complex.cpow_ne_zero_iff).mpr (Or.inl (ofReal_one_sub_ne_zero hη))
private lemma angYSol_eq_of_Ioo (α β δ c₁ c₂ : ℂ) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    angYSol α β δ c₁ c₂ (η : ℂ) = (η : ℂ) ^ (1 / 4 : ℂ) * (1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2) *
      (c₁ * ((Real.sqrt η : ℝ) : ℂ) * angH1 α β δ η + c₂ * angH2 α β δ η) := by
  have h34 : (η : ℂ) ^ (3 / 4 : ℂ) = (η : ℂ) ^ (1 / 4 : ℂ) * ((Real.sqrt η : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hη.1.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hη.1.ne')]; norm_num
  dsimp only [angYSol, angBranch1, angBranch2, angH1, angH2]; rw [h34]; ring
/-- Asymptotic branch ratio $\eta^{-1/2} Y_1(\eta) / Y_2(\eta) \to 1$ as $\eta \to 0^+$. -/
theorem tendsto_angBranch1_div_angBranch2 (α β δ : ℂ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) ^ (-(1 / 2 : ℂ)) *
        (angBranch1 α β δ (η : ℂ) / angBranch2 α β δ (η : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlim : Tendsto (fun η : ℝ ↦ angH1 α β δ η / angH2 α β δ η) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using
      (tendsto_angH1 α β δ).div (tendsto_angH2 α β δ) one_ne_zero
  refine hlim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun η hη ↦ ?_)
  have h0 := Complex.ofReal_ne_zero.mpr hη.1.ne'
  have hp : (η : ℂ) ^ (-(1 / 2 : ℂ)) * ((η : ℂ) ^ (3 / 4 : ℂ) / (η : ℂ) ^ (1 / 4 : ℂ)) = 1 := by
    rw [← Complex.cpow_sub _ _ h0, ← Complex.cpow_add _ _ h0]; norm_num
  dsimp only
  rw [show (η : ℂ) ^ (-(1 / 2 : ℂ)) * (angBranch1 α β δ (η : ℂ) / angBranch2 α β δ (η : ℂ)) =
      ((η : ℂ) ^ (-(1 / 2 : ℂ)) * ((η : ℂ) ^ (3 / 4 : ℂ) / (η : ℂ) ^ (1 / 4 : ℂ))) *
      ((1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2) / (1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2)) *
      (angH1 α β δ η / angH2 α β δ η) by dsimp only [angBranch1, angBranch2, angH1, angH2]; ring,
    hp, div_self (one_sub_ofReal_cpow_ne_zero hη.2 _), one_mul, one_mul]
/-- Exact linear independence of `angBranch1` and `angBranch2` on `(0, 1)`. -/
theorem angYSol_eq_zero_on_Ioo_iff (α β δ c₁ c₂ : ℂ) :
    (∀ η ∈ Ioo (0 : ℝ) 1, angYSol α β δ c₁ c₂ (η : ℂ) = 0) ↔ c₁ = 0 ∧ c₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ η _ ↦ by simp [h1, h2]⟩
  have hred : ∀ η ∈ Ioo (0 : ℝ) 1, c₁ * ((Real.sqrt η : ℝ) : ℂ) * angH1 α β δ η +
      c₂ * angH2 α β δ η = 0 := fun η hη ↦ (mul_eq_zero.mp (by
        rw [← angYSol_eq_of_Ioo α β δ c₁ c₂ hη]; exact h η hη)).resolve_left
    (mul_ne_zero (ofReal_cpow_ne_zero hη.1 _) (one_sub_ofReal_cpow_ne_zero hη.2 _))
  have hc₂ : c₂ = 0 := by simpa using tendsto_nhds_unique (((tendsto_const_nhds (x := c₁).mul
    tendsto_ofReal_sqrt_zero).mul (tendsto_angH1 α β δ)).add (tendsto_const_nhds (x := c₂).mul
      (tendsto_angH2 α β δ))) (tendsto_const_nhds.congr' (Filter.eventually_of_mem
        (Ioo_mem_nhdsGT one_pos) fun η hη ↦ (hred η hη).symm))
  have hz1 : Tendsto (fun η : ℝ ↦ c₁ * angH1 α β δ η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun η hη ↦ by
      have h1 := hred η hη; rw [hc₂, zero_mul, add_zero] at h1
      exact ((mul_eq_zero.mp (by linear_combination h1)).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hη.1).ne')).symm)
  exact ⟨by simpa using tendsto_nhds_unique (tendsto_const_nhds (x := c₁).mul
    (tendsto_angH1 α β δ)) hz1, hc₂⟩
/-- Exact linear independence of the pulled-back branches on `(0, π / 2)`. -/
theorem angThetaSol_comp_sin_sq_eq_zero_on_Ioo_iff (α β δ c₁ c₂ : ℂ) :
    (∀ θ ∈ Ioo 0 (Real.pi / 2),
      angThetaSol α β δ c₁ c₂ ((Real.sin θ : ℂ) ^ 2) = 0) ↔ c₁ = 0 ∧ c₂ = 0 := by
  refine ⟨fun h ↦ (angYSol_eq_zero_on_Ioo_iff α β δ c₁ c₂).mp fun η hη ↦ ?_,
    fun ⟨h1, h2⟩ θ _ ↦ by simp [h1, h2]⟩
  have h0 := h (Real.arcsin (Real.sqrt η)) (arcsin_sqrt_mem_Ioo hη)
  rw [show (Real.sin (Real.arcsin (Real.sqrt η)) : ℂ) ^ 2 = (η : ℂ) by
    exact_mod_cast sin_sq_arcsin_sqrt hη, angThetaSol_def] at h0
  exact (mul_eq_zero.mp h0).resolve_left
    (mul_ne_zero (ofReal_cpow_ne_zero hη.1 _) (one_sub_ofReal_cpow_ne_zero hη.2 _))
/-- Nontriviality witness: both branches are simultaneously nonzero at some $\eta \in (0, 1)$. -/
theorem exists_angBranch_ne_zero (α β δ : ℂ) :
    ∃ η ∈ Ioo (0 : ℝ) 1, angBranch1 α β δ (η : ℂ) ≠ 0 ∧ angBranch2 α β δ (η : ℂ) ≠ 0 := by
  obtain ⟨η, hη, hH1, hH2⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))
    (((tendsto_angH1 α β δ).eventually_ne one_ne_zero).and
      ((tendsto_angH2 α β δ).eventually_ne one_ne_zero))).exists
  exact ⟨η, hη, mul_ne_zero (mul_ne_zero (ofReal_cpow_ne_zero hη.1 _)
    (one_sub_ofReal_cpow_ne_zero hη.2 _)) hH1, mul_ne_zero (mul_ne_zero (ofReal_cpow_ne_zero
      hη.1 _) (one_sub_ofReal_cpow_ne_zero hη.2 _)) hH2⟩
private lemma tendsto_angThetaSol_zero (α β δ c₁ c₂ : ℂ) :
    Tendsto (fun η : ℝ ↦ angThetaSol α β δ c₁ c₂ (η : ℂ)) (𝓝[>] 0) (𝓝 c₂) := by
  have hpow : Tendsto (fun η : ℝ ↦ (1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2 - (1 / 4 : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa only [Function.comp_def, Complex.ofReal_zero, sub_zero,
    Complex.one_cpow] using (Complex.hasStrictDerivAt_cpow_const (c := (1 + angS2 δ) / 2 -
      (1 / 4 : ℂ)) (by simp)).hasDerivAt.continuousAt.tendsto.comp ((tendsto_const_nhds
        (x := (1 : ℂ))).sub (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)))
  have hlim : Tendsto (fun η : ℝ ↦ (1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2 - (1 / 4 : ℂ)) *
      (c₁ * ((Real.sqrt η : ℝ) : ℂ) * angH1 α β δ η + c₂ * angH2 α β δ η)) (𝓝[>] 0) (𝓝 c₂) := by
    simpa using hpow.mul (((tendsto_const_nhds (x := c₁).mul tendsto_ofReal_sqrt_zero).mul
      (tendsto_angH1 α β δ)).add (tendsto_const_nhds (x := c₂).mul (tendsto_angH2 α β δ)))
  refine hlim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun η hη ↦ ?_)
  have hc : (η : ℂ) ^ (-(1 / 4 : ℂ)) * (η : ℂ) ^ (1 / 4 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hη.1.ne')]; simp
  have hp : (1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2 - (1 / 4 : ℂ)) = (1 - (η : ℂ)) ^ (-(1 / 4 : ℂ)) *
      (1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2) := by
    rw [← Complex.cpow_add _ _ (ofReal_one_sub_ne_zero hη.2)]; ring_nf
  dsimp only [angThetaSol]; rw [angYSol_eq_of_Ioo _ _ _ _ _ hη, hp]
  linear_combination -((1 - (η : ℂ)) ^ (-(1 / 4 : ℂ)) * (1 - (η : ℂ)) ^ ((1 + angS2 δ) / 2) *
    (c₁ * ((Real.sqrt η : ℝ) : ℂ) * angH1 α β δ η + c₂ * angH2 α β δ η)) * hc
/-- Figure parameter witness for $\alpha = 1, \beta = 1, \gamma = 3 / 16, \delta = 1$. -/
theorem figAngParam_witness :
    heunAlpha (angA (-13 / 4) (1 / 4)) = 1 ∧ heunBeta (angB 8 (-13 / 4) (1 / 4)) = 1 ∧
      heunGamma = 3 / 16 ∧ heunDelta (angC (-13 / 4)) = 1 ∧ (angS2 1) ^ 2 = -3 ∧
      (∀ c₁ c₂ : ℂ, SpecialFunctions.IsHeunNormalFormSolOn 1 1 heunGamma 1
        (angYSol 1 1 1 c₁ c₂) angPhysicalDomain ∧ IsAngularComplexODESolOn 8 (-13 / 4) (1 / 4)
          (fun θ ↦ angThetaSol 1 1 1 c₁ c₂ ((Real.sin θ : ℂ) ^ 2)) (Ioo 0 (Real.pi / 2))) ∧
      (∀ c₁ c₂ : ℂ, (∀ θ ∈ Ioo 0 (Real.pi / 2),
        angThetaSol 1 1 1 c₁ c₂ ((Real.sin θ : ℂ) ^ 2) = 0) → c₁ = 0 ∧ c₂ = 0) ∧
      Tendsto (fun η : ℝ ↦ ‖angThetaSol 1 1 1 1 0 (η : ℂ)‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun η : ℝ ↦ ‖angThetaSol 1 1 1 0 1 (η : ℂ)‖ ^ 2) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨by norm_num [heunAlpha, angA], by norm_num [heunBeta, angB], heunGamma_eq,
    by norm_num [heunDelta, angC], by rw [angS2_sq]; norm_num, fun c₁ c₂ ↦
    ⟨isHeunNormalFormSolOn_angYSol 1 1 1 c₁ c₂, by
      have h := isAngularComplexODESolOn_angThetaSol 1 1 1 c₁ c₂
      rwa [show (4 : ℂ) * (1 + 1) = 8 by norm_num, show (3 / 4 : ℂ) - 4 * 1 = -13 / 4 by norm_num,
        show (4 : ℂ) * 1 - 4 * 1 + 1 / 4 = 1 / 4 by norm_num] at h⟩,
    fun c₁ c₂ h ↦ (angThetaSol_comp_sin_sq_eq_zero_on_Ioo_iff 1 1 1 c₁ c₂).mp h,
    by simpa using (tendsto_angThetaSol_zero 1 1 1 1 0).norm.pow 2,
    by simpa using (tendsto_angThetaSol_zero 1 1 1 0 1).norm.pow 2⟩
end Papers.arxiv_2507_07690
end
