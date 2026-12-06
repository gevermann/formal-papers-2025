module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Sushch, "On a semi-discrete model
   of Maxwell's equations in three and two dimensions", arXiv:2510.26427 (v1),
   https://arxiv.org/abs/2510.26427, DOI: https://doi.org/10.3390/sym17122123. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2510_26427.ChainComplex3D
public import Papers.arxiv_2510_26427.Maxwell3D

/-!
# Three-Dimensional Semi-Discrete Maxwell Extensions and Non-Vacuity Witnesses

Formalization of the component-wise constitutive relations (Eqs. (3.11)–(3.14),
`Maxwell_arxiv.tex:462–476`), their discrete non-equivalence, constructive existence of
electromagnetic potentials (Eqs. (3.21)–(3.22), `Maxwell_arxiv.tex:570–580`), component-wise
Lorentz-gauge wave equations, and unconditional non-degenerate joint-hypothesis witnesses for the
Section 3 theorems of Volodymyr Sushch, *On a semi-discrete model of Maxwell's equations in three
and two dimensions* (`arXiv:2510.26427v1`).

## Main declarations

- `Papers.arxiv_2510_26427.constitutive_B_3d_iff`, `constitutive_D_3d_iff`,
  `dual_constitutive_B_3d_iff`, `dual_constitutive_D_3d_iff`: component-wise forms of the 3D
  constitutive relations $B = \mu_0 \ast H$, $D = \varepsilon_0 \ast E$, $\ast B = \mu_0 H$, and
  $\ast D = \varepsilon_0 E$.
- `Papers.arxiv_2510_26427.constitutive_3d_not_equivalent`: non-equivalence of
  $B = \mu_0 \ast H$ and $\ast B = \mu_0 H$ for $\mu_0 \neq 0$.
- `Papers.arxiv_2510_26427.exists_potentials_of_homogeneous_maxwell`: constructive existence of
  potentials $(A, \Phi)$ with $B = d^c A$ and $E = -d^c \Phi - \frac{dA}{dt}$ from $d^c B = 0$
  and $d^c E = -\frac{dB}{dt}$.
- `Papers.arxiv_2510_26427.vector_potential_wave_eq_3d_components` and
  `scalar_potential_wave_eq_3d_components`: component-wise difference-differential wave
  equations for the discrete potentials in the Lorentz gauge.
- `Papers.arxiv_2510_26427.poynting_theorem_3d_nonvacuous`, `electric_wave_eq_3d_nonvacuous`,
  `potential_wave_eqs_3d_nonvacuous`: unconditional non-degenerate joint-hypothesis witnesses.

## Source correspondence

- `Maxwell_arxiv.tex`, Section 3, Eqs. (3.11)–(3.26) (`Maxwell_arxiv.tex:462–652`).
-/

public section

namespace Papers.arxiv_2510_26427

/-! ### Component-wise Constitutive Relations and Non-Equivalence -/

/-- Component-wise representation of the 3D constitutive relation $B = \mu_0 \ast H$. -/
theorem constitutive_B_3d_iff (H : ℝ → Form3D1) (B : ℝ → Form3D2) (μ₀ : ℝ) :
    (∀ t, B t = μ₀ • star1 (H t)) ↔
      ∀ t (k s m : ℤ),
        (B t).c12 (k, s, m) = μ₀ * (H t).c3 (k, s, m - 1) ∧
        (B t).c13 (k, s, m) = -μ₀ * (H t).c2 (k, s - 1, m) ∧
        (B t).c23 (k, s, m) = μ₀ * (H t).c1 (k - 1, s, m) := by
  constructor
  · intro h t k s m
    have ht := h t
    refine ⟨?_, ?_, ?_⟩
    · have h12 := congr_fun (congr_arg Form3D2.c12 ht) (k, s, m)
      simpa [Form3D2.smul_c12, star1_c12, sigma3_apply, smul_eq_mul] using h12
    · have h13 := congr_fun (congr_arg Form3D2.c13 ht) (k, s, m)
      simp only [Form3D2.smul_c13, star1_c13, sigma2_apply, Pi.smul_apply, smul_eq_mul] at h13
      linarith
    · have h23 := congr_fun (congr_arg Form3D2.c23 ht) (k, s, m)
      simpa [Form3D2.smul_c23, star1_c23, sigma1_apply, smul_eq_mul] using h23
  · intro h t
    ext ⟨k, s, m⟩
    · obtain ⟨h12, _, _⟩ := h t k s m
      simpa [Form3D2.smul_c12, star1_c12, sigma3_apply, smul_eq_mul] using h12
    · obtain ⟨_, h13, _⟩ := h t k s m
      simp only [Form3D2.smul_c13, star1_c13, sigma2_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · obtain ⟨_, _, h23⟩ := h t k s m
      simpa [Form3D2.smul_c23, star1_c23, sigma1_apply, smul_eq_mul] using h23

/-- Component-wise representation of the 3D constitutive relation $D = \varepsilon_0 \ast E$. -/
theorem constitutive_D_3d_iff (E : ℝ → Form3D1) (D : ℝ → Form3D2) (ε₀ : ℝ) :
    (∀ t, D t = ε₀ • star1 (E t)) ↔
      ∀ t (k s m : ℤ),
        (D t).c12 (k, s, m) = ε₀ * (E t).c3 (k, s, m - 1) ∧
        (D t).c13 (k, s, m) = -ε₀ * (E t).c2 (k, s - 1, m) ∧
        (D t).c23 (k, s, m) = ε₀ * (E t).c1 (k - 1, s, m) :=
  constitutive_B_3d_iff E D ε₀

/-- Component-wise representation of the dual 3D constitutive relation $\ast B = \mu_0 H$. -/
theorem dual_constitutive_B_3d_iff (H : ℝ → Form3D1) (B : ℝ → Form3D2) (μ₀ : ℝ) :
    (∀ t, star2 (B t) = μ₀ • H t) ↔
      ∀ t (k s m : ℤ),
        (B t).c12 (k - 1, s - 1, m) = μ₀ * (H t).c3 (k, s, m) ∧
        (B t).c13 (k - 1, s, m - 1) = -μ₀ * (H t).c2 (k, s, m) ∧
        (B t).c23 (k, s - 1, m - 1) = μ₀ * (H t).c1 (k, s, m) := by
  constructor
  · intro h t k s m
    have ht := h t
    refine ⟨?_, ?_, ?_⟩
    · have h3 := congr_fun (congr_arg Form3D1.c3 ht) (k, s, m)
      simpa [star2_c3, Form3D1.smul_c3, sigma1_apply, sigma2_apply, smul_eq_mul] using h3
    · have h2 := congr_fun (congr_arg Form3D1.c2 ht) (k, s, m)
      simp only [star2_c2, Form3D1.smul_c2, sigma1_apply, sigma3_apply, Pi.smul_apply,
        smul_eq_mul] at h2
      linarith
    · have h1 := congr_fun (congr_arg Form3D1.c1 ht) (k, s, m)
      simpa [star2_c1, Form3D1.smul_c1, sigma2_apply, sigma3_apply, smul_eq_mul] using h1
  · intro h t
    ext ⟨k, s, m⟩
    · obtain ⟨_, _, h23⟩ := h t k s m
      simpa [star2_c1, Form3D1.smul_c1, sigma2_apply, sigma3_apply, smul_eq_mul] using h23
    · obtain ⟨_, h13, _⟩ := h t k s m
      simp only [star2_c2, Form3D1.smul_c2, sigma1_apply, sigma3_apply, Pi.smul_apply,
        smul_eq_mul]
      linarith
    · obtain ⟨h12, _, _⟩ := h t k s m
      simpa [star2_c3, Form3D1.smul_c3, sigma1_apply, sigma2_apply, smul_eq_mul] using h12

/-- Component-wise representation of the dual 3D constitutive relation
$\ast D = \varepsilon_0 E$. -/
theorem dual_constitutive_D_3d_iff (E : ℝ → Form3D1) (D : ℝ → Form3D2) (ε₀ : ℝ) :
    (∀ t, star2 (D t) = ε₀ • E t) ↔
      ∀ t (k s m : ℤ),
        (D t).c12 (k - 1, s - 1, m) = ε₀ * (E t).c3 (k, s, m) ∧
        (D t).c13 (k - 1, s, m - 1) = -ε₀ * (E t).c2 (k, s, m) ∧
        (D t).c23 (k, s - 1, m - 1) = ε₀ * (E t).c1 (k, s, m) :=
  dual_constitutive_B_3d_iff E D ε₀

/-- Unlike the continuous setting, the discrete constitutive relations $B = \mu_0 \ast H$ and
$\ast B = \mu_0 H$ are not equivalent whenever $\mu_0 \neq 0$. -/
theorem constitutive_3d_not_equivalent {μ₀ : ℝ} (hμ : μ₀ ≠ 0) :
    ∃ (H : ℝ → Form3D1) (B : ℝ → Form3D2),
      (∀ t, B t = μ₀ • star1 (H t)) ∧ ¬ (∀ t, star2 (B t) = μ₀ • H t) := by
  let H : ℝ → Form3D1 := fun _ => ⟨fun p => if p = (0, 0, 0) then 1 else 0, 0, 0⟩
  let B : ℝ → Form3D2 := fun t => μ₀ • star1 (H t)
  refine ⟨H, B, fun _ => rfl, fun hdual => ?_⟩
  have h0 := congr_fun (congr_arg Form3D1.c1 (hdual 0)) (0, 0, 0)
  simp [H, B, star2_c1, star1_c23] at h0
  exact hμ h0.symm

/-! ### Constructive Existence of Electromagnetic Potentials -/

private theorem deriv_sub_fun {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) : deriv (fun s => f s - g s) t = deriv f t - deriv g t :=
  deriv_fun_sub (hf t) (hg t)

/-- Constructive existence of 3D electromagnetic potentials: if $B$ is time-differentiable and
$(E, B)$ satisfies the homogeneous semi-discrete Maxwell equations $d^c B = 0$ and
$d^c E = -\frac{dB}{dt}$, then there exist a differentiable vector potential $A \in K^1(3)$ and a
scalar potential $\Phi \in K^0(3)$ such that $B = d^c A$ and
$E = -d^c \Phi - \frac{dA}{dt}$. -/
theorem exists_potentials_of_homogeneous_maxwell {E : ℝ → Form3D1} {B : ℝ → Form3D2}
    (hBdiff : Differentiable3D2 B)
    (hgauss : ∀ t, dc2 (B t) = 0)
    (hfar : ∀ t, dc1 (E t) = -dt3D2 B t) :
    ∃ (A : ℝ → Form3D1) (Φ : ℝ → Form3D0),
      Differentiable3D1 A ∧ (∀ t, B t = dc1 (A t)) ∧ (∀ t, E t = -dc0 (Φ t) - dt3D1 A t) := by
  let A : ℝ → Form3D1 := fun t => potential1OfClosed2 (B t)
  have hAdiff : Differentiable3D1 A :=
    potential1OfClosed2_differentiable B hBdiff.1 hBdiff.2.1 hBdiff.2.2
  have hBA : ∀ t, dc1 (A t) = B t := fun t => dc1_potential1OfClosed2 (hgauss t)
  have hdc1_dt : ∀ t, dc1 (dt3D1 A t) = dt3D2 B t := by
    intro t
    ext p
    · have hc : (fun s => (B s).c12 p) =
          fun s => ((A s).c2 (tau1 p) - (A s).c2 p) - ((A s).c1 (tau2 p) - (A s).c1 p) := by
        ext s; exact congr_fun (congr_arg Form3D2.c12 (hBA s).symm) p
      change (delta1 (dt3D1 A t).c2 p - delta2 (dt3D1 A t).c1 p) = deriv (fun s => (B s).c12 p) t
      rw [hc,
        deriv_sub_fun ((hAdiff.2.1 (tau1 p)).fun_sub (hAdiff.2.1 p))
          ((hAdiff.1 (tau2 p)).fun_sub (hAdiff.1 p)) t,
        deriv_sub_fun (hAdiff.2.1 (tau1 p)) (hAdiff.2.1 p) t,
        deriv_sub_fun (hAdiff.1 (tau2 p)) (hAdiff.1 p) t]
      rfl
    · have hc : (fun s => (B s).c13 p) =
          fun s => ((A s).c3 (tau1 p) - (A s).c3 p) - ((A s).c1 (tau3 p) - (A s).c1 p) := by
        ext s; exact congr_fun (congr_arg Form3D2.c13 (hBA s).symm) p
      change (delta1 (dt3D1 A t).c3 p - delta3 (dt3D1 A t).c1 p) = deriv (fun s => (B s).c13 p) t
      rw [hc,
        deriv_sub_fun ((hAdiff.2.2 (tau1 p)).fun_sub (hAdiff.2.2 p))
          ((hAdiff.1 (tau3 p)).fun_sub (hAdiff.1 p)) t,
        deriv_sub_fun (hAdiff.2.2 (tau1 p)) (hAdiff.2.2 p) t,
        deriv_sub_fun (hAdiff.1 (tau3 p)) (hAdiff.1 p) t]
      rfl
    · have hc : (fun s => (B s).c23 p) =
          fun s => ((A s).c3 (tau2 p) - (A s).c3 p) - ((A s).c2 (tau3 p) - (A s).c2 p) := by
        ext s; exact congr_fun (congr_arg Form3D2.c23 (hBA s).symm) p
      change (delta2 (dt3D1 A t).c3 p - delta3 (dt3D1 A t).c2 p) = deriv (fun s => (B s).c23 p) t
      rw [hc,
        deriv_sub_fun ((hAdiff.2.2 (tau2 p)).fun_sub (hAdiff.2.2 p))
          ((hAdiff.2.1 (tau3 p)).fun_sub (hAdiff.2.1 p)) t,
        deriv_sub_fun (hAdiff.2.2 (tau2 p)) (hAdiff.2.2 p) t,
        deriv_sub_fun (hAdiff.2.1 (tau3 p)) (hAdiff.2.1 p) t]
      rfl
  let F : ℝ → Form3D1 := fun t => -(E t + dt3D1 A t)
  have hFclosed : ∀ t, dc1 (F t) = 0 := by
    intro t
    change dc1 (-(E t + dt3D1 A t)) = 0
    rw [map_neg, map_add, hfar t, hdc1_dt t, neg_add_cancel, neg_zero]
  let Φ : ℝ → Form3D0 := fun t => potential0OfClosed1 (F t)
  refine ⟨A, Φ, hAdiff, fun t => (hBA t).symm, fun t => ?_⟩
  have hΦ : dc0 (Φ t) = -(E t + dt3D1 A t) := dc0_potential0OfClosed1 (hFclosed t)
  rw [hΦ]
  abel

/-! ### Component-wise Wave Equations for the Discrete Potentials -/

private theorem laplacian1_components (A : Form3D1) (k s m : ℤ) :
    (laplacian1 A).c1 (k, s, m) =
      -delta1 (delta1 A.c1) (k - 1, s, m) - delta2 (delta2 A.c1) (k, s - 1, m) -
        delta3 (delta3 A.c1) (k, s, m - 1) ∧
    (laplacian1 A).c2 (k, s, m) =
      -delta1 (delta1 A.c2) (k - 1, s, m) - delta2 (delta2 A.c2) (k, s - 1, m) -
        delta3 (delta3 A.c2) (k, s, m - 1) ∧
    (laplacian1 A).c3 (k, s, m) =
      -delta1 (delta1 A.c3) (k - 1, s, m) - delta2 (delta2 A.c3) (k, s - 1, m) -
        delta3 (delta3 A.c3) (k, s, m - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [laplacian1_def, LinearMap.add_apply, LinearMap.comp_apply, Form3D1.add_c1,
      Pi.add_apply, Pi.sub_apply, dc0_c1, deltac2_c1, delta1_apply, delta2_apply, delta3_apply,
      deltac1_apply, dc1_c12, dc1_c13, tau1_apply, tau2_apply, tau3_apply, sigma1_apply,
      sigma2_apply, sigma3_apply, sub_add_cancel, add_sub_cancel_right]
    ring
  · simp only [laplacian1_def, LinearMap.add_apply, LinearMap.comp_apply, Form3D1.add_c2,
      Pi.add_apply, Pi.sub_apply, dc0_c2, deltac2_c2, delta1_apply, delta2_apply, delta3_apply,
      deltac1_apply, dc1_c12, dc1_c23, tau1_apply, tau2_apply, tau3_apply, sigma1_apply,
      sigma2_apply, sigma3_apply, sub_add_cancel, add_sub_cancel_right]
    ring
  · simp only [laplacian1_def, LinearMap.add_apply, LinearMap.comp_apply, Form3D1.add_c3,
      Pi.add_apply, Pi.sub_apply, dc0_c3, deltac2_c3, delta1_apply, delta2_apply, delta3_apply,
      deltac1_apply, dc1_c13, dc1_c23, tau1_apply, tau2_apply, tau3_apply, sigma1_apply,
      sigma2_apply, sigma3_apply, sub_add_cancel, add_sub_cancel_right]
    ring

/-- Component-wise difference-differential system for the 3D semi-discrete vector potential wave
equation in the discrete Lorentz gauge. -/
theorem vector_potential_wave_eq_3d_components {A H : ℝ → Form3D1} {Φ : ℝ → Form3D0}
    {D B J : ℝ → Form3D2} {Q : ℝ → Form3D3} {ε₀ μ₀ c : ℝ} (hc : μ₀ * ε₀ = 1 / c ^ 2)
    (hmax : IsSemiDiscreteMaxwell3D (fun s => -dc0 (Φ s) - dt3D1 A s) H D B J Q)
    (hD : ∀ t, D t = ε₀ • star1 (-dc0 (Φ t) - dt3D1 A t))
    (hB : ∀ t, B t = dc1 (A t))
    (hBstar : ∀ t, star2 (B t) = μ₀ • H t)
    (hgauge : IsDiscreteLorentzGauge3D A Φ c)
    (hAdt : Differentiable3D1 (dt3D1 A))
    (hΦ : Differentiable3D0 Φ) (t : ℝ) (k s m : ℤ) :
    (-delta1 (delta1 (A t).c1) (k - 1, s, m) - delta2 (delta2 (A t).c1) (k, s - 1, m) -
      delta3 (delta3 (A t).c1) (k, s, m - 1) +
      (1 / c ^ 2) * (dt3D1 (dt3D1 A) t).c1 (k, s, m) = μ₀ * (J t).c23 (k + 1, s, m)) ∧
    (-delta1 (delta1 (A t).c2) (k - 1, s, m) - delta2 (delta2 (A t).c2) (k, s - 1, m) -
      delta3 (delta3 (A t).c2) (k, s, m - 1) +
      (1 / c ^ 2) * (dt3D1 (dt3D1 A) t).c2 (k, s, m) = -μ₀ * (J t).c13 (k, s + 1, m)) ∧
    (-delta1 (delta1 (A t).c3) (k - 1, s, m) - delta2 (delta2 (A t).c3) (k, s - 1, m) -
      delta3 (delta3 (A t).c3) (k, s, m - 1) +
      (1 / c ^ 2) * (dt3D1 (dt3D1 A) t).c3 (k, s, m) = μ₀ * (J t).c12 (k, s, m + 1)) := by
  have hwave := vector_potential_wave_eq_3d hc hmax hD hB hBstar hgauge hAdt hΦ t
  obtain ⟨hl1, hl2, hl3⟩ := laplacian1_components (A t) k s m
  have hw1 := congr_fun (congr_arg Form3D1.c1 hwave) (k, s, m)
  have hw2 := congr_fun (congr_arg Form3D1.c2 hwave) (k, s, m)
  have hw3 := congr_fun (congr_arg Form3D1.c3 hwave) (k, s, m)
  simp only [Form3D1.add_c1, Form3D1.add_c2, Form3D1.add_c3, Form3D1.smul_c1, Form3D1.smul_c2,
    Form3D1.smul_c3, starInv1_c1, starInv1_c2, starInv1_c3, tau1_apply, tau2_apply, tau3_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl1, hl2, hl3] at hw1 hw2 hw3
  refine ⟨hw1, ?_, hw3⟩
  linarith

/-- Component-wise difference-differential form of the 3D semi-discrete scalar potential wave
equation in the discrete Lorentz gauge. -/
theorem scalar_potential_wave_eq_3d_components {A H : ℝ → Form3D1} {Φ : ℝ → Form3D0}
    {D B J : ℝ → Form3D2} {Q : ℝ → Form3D3} {ε₀ c : ℝ} (hε : ε₀ ≠ 0)
    (hmax : IsSemiDiscreteMaxwell3D (fun s => -dc0 (Φ s) - dt3D1 A s) H D B J Q)
    (hD : ∀ t, D t = ε₀ • star1 (-dc0 (Φ t) - dt3D1 A t))
    (hgauge : IsDiscreteLorentzGauge3D A Φ c)
    (hA : Differentiable3D1 A) (hΦdt : Differentiable3D0 (dt3D0 Φ)) (t : ℝ) (k s m : ℤ) :
    -delta1 (delta1 (Φ t)) (k - 1, s, m) - delta2 (delta2 (Φ t)) (k, s - 1, m) -
      delta3 (delta3 (Φ t)) (k, s, m - 1) +
      (1 / c ^ 2) * dt3D0 (dt3D0 Φ) t (k, s, m) = (1 / ε₀) * Q t (k, s, m) := by
  have hwave := congr_fun (scalar_potential_wave_eq_3d hε hmax hD hgauge hA hΦdt t) (k, s, m)
  simp only [laplacian0_apply, deltac1_apply, dc0_c1, dc0_c2, dc0_c3, delta1_apply,
    delta2_apply, delta3_apply, tau1_apply, tau2_apply, tau3_apply, sigma1_apply, sigma2_apply,
    sigma3_apply, starInv0_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel,
    add_sub_cancel_right] at hwave ⊢
  linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate joint-hypothesis witness for `poynting_theorem_3d` and
`poynting_theorem_3d_components`, with all six electromagnetic fields nonzero at $t = 0$. -/
theorem poynting_theorem_3d_nonvacuous :
    ∃ (E H : ℝ → Form3D1) (D B J : ℝ → Form3D2) (Q : ℝ → Form3D3) (ε₀ μ₀ : ℝ),
      ε₀ > 0 ∧ μ₀ > 0 ∧
      IsSemiDiscreteMaxwell3D E H D B J Q ∧
      (∀ t, D t = ε₀ • star1 (E t)) ∧
      (∀ t, star2 (B t) = μ₀ • H t) ∧
      Differentiable3D1 E ∧
      Differentiable3D2 B ∧
      E 0 ≠ 0 ∧ H 0 ≠ 0 ∧ D 0 ≠ 0 ∧ B 0 ≠ 0 ∧ J 0 ≠ 0 ∧ Q 0 ≠ 0 := by
  let A : ℝ → Form3D1 := fun t => ⟨0, 0, fun p => (p.1 : ℝ) * Real.cos t⟩
  let Φ : ℝ → Form3D0 := fun _ p => -((p.1 : ℝ) ^ 2)
  let E : ℝ → Form3D1 := fun t => -dc0 (Φ t) - dt3D1 A t
  let B : ℝ → Form3D2 := fun t => dc1 (A t)
  let H : ℝ → Form3D1 := fun t => star2 (B t)
  let D : ℝ → Form3D2 := fun t => (1 : ℝ) • star1 (E t)
  let Q : ℝ → Form3D3 := fun t => dc2 (D t)
  let J : ℝ → Form3D2 := fun t => dc1 (H t) - dt3D2 D t
  have hAdiff : Differentiable3D1 A :=
    ⟨fun _ => differentiable_const 0, fun _ => differentiable_const 0,
      fun p => Real.differentiable_cos.const_mul (p.1 : ℝ)⟩
  have hB_c12 : ∀ t p, (B t).c12 p = 0 := fun _ ⟨_, _, _⟩ => by simp [B, A]
  have hB_c13 : ∀ t p, (B t).c13 p = Real.cos t := by
    intro t ⟨k, s, m⟩
    simp only [B, A, dc1_c13, delta1_apply, delta3_apply, tau1_apply, Pi.sub_apply, Pi.zero_apply,
      Int.cast_add, Int.cast_one]
    ring
  have hB_c23 : ∀ t p, (B t).c23 p = 0 := fun _ ⟨_, _, _⟩ => by simp [B, A]
  have hBdiff : Differentiable3D2 B := by
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · simp only [hB_c12]; exact differentiable_const 0
    · simp only [hB_c13]; exact Real.differentiable_cos
    · simp only [hB_c23]; exact differentiable_const 0
  have hE_c1 : ∀ t (k s m : ℤ), (E t).c1 (k, s, m) = 2 * (k : ℝ) + 1 := by
    intro t k s m
    simp only [E, Φ, A, Form3D1.sub_c1, Form3D1.neg_c1, dc0_c1, delta1_apply, tau1_apply, dt3D1_c1,
      Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, deriv_const, Int.cast_add, Int.cast_one]
    ring
  have hE_c2 : ∀ t p, (E t).c2 p = 0 := by
    intro t ⟨k, s, m⟩
    simp [E, Φ, A]
  have hE_c3 : ∀ t (k s m : ℤ), (E t).c3 (k, s, m) = (k : ℝ) * Real.sin t := by
    intro t k s m
    have hd : deriv (fun u => (k : ℝ) * Real.cos u) t = -(k : ℝ) * Real.sin t := by
      rw [deriv_const_mul (k : ℝ) Real.differentiable_cos.differentiableAt, Real.deriv_cos]
      ring
    simp only [E, Φ, A, Form3D1.sub_c3, Form3D1.neg_c3, dc0_c3, delta3_apply, tau3_apply, dt3D1_c3,
      Pi.sub_apply, Pi.neg_apply, hd]
    ring
  have hEdiff : Differentiable3D1 E := by
    refine ⟨fun ⟨k, s, m⟩ => ?_, fun p => ?_, fun ⟨k, s, m⟩ => ?_⟩
    · simp only [hE_c1]; exact differentiable_const _
    · simp only [hE_c2]; exact differentiable_const 0
    · simp only [hE_c3]; exact Real.differentiable_sin.const_mul (k : ℝ)
  refine ⟨E, H, D, B, J, Q, 1, 1, zero_lt_one, zero_lt_one, ?_, fun _ => rfl,
    fun t => (one_smul ℝ (H t)).symm, hEdiff, hBdiff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t => (potentials_satisfy_homogeneous_maxwell hAdiff t).2,
      fun t => by simp [J], fun _ => rfl, fun t => dc2_dc1 (A t)⟩
  · intro h0
    have hc := congr_fun (congr_arg Form3D1.c1 h0) (0, 0, 0)
    rw [hE_c1] at hc
    norm_num at hc
  · intro h0
    have hc := congr_fun (congr_arg Form3D1.c2 h0) (0, 0, 0)
    simp only [H, star2_c2, hB_c13, Real.cos_zero, Form3D1.zero_c2, Pi.zero_apply] at hc
    norm_num at hc
  · intro h0
    have hc := congr_fun (congr_arg Form3D2.c23 h0) (1, 0, 0)
    simp only [D, one_smul, star1_c23, sigma1_apply, Form3D2.zero_c23, Pi.zero_apply] at hc
    rw [hE_c1] at hc
    norm_num at hc
  · intro h0
    have hc := congr_fun (congr_arg Form3D2.c13 h0) (0, 0, 0)
    rw [hB_c13] at hc
    simp at hc
  · intro h0
    have hc := congr_fun (congr_arg Form3D2.c12 h0) (1, 0, 0)
    have hdc : (dc1 (H 0)).c12 (1, 0, 0) = 0 := by
      simp [H, dc1_c12, star2_c1, star2_c2, hB_c23, hB_c13]
    have hD12 : (fun u => (D u).c12 (1, 0, 0)) = Real.sin := by
      ext u
      simp only [D, one_smul, star1_c12, sigma3_apply]
      rw [hE_c3]
      simp
    have hdt : (dt3D2 D 0).c12 (1, 0, 0) = 1 := by
      change deriv (fun u => (D u).c12 (1, 0, 0)) 0 = 1
      rw [hD12, Real.deriv_sin, Real.cos_zero]
    simp only [J, Form3D2.sub_c12, Pi.sub_apply, hdc, hdt, Form3D2.zero_c12, Pi.zero_apply] at hc
    norm_num at hc
  · intro h0
    have hc := congr_fun h0 (0, 0, 0)
    simp only [Q, D, one_smul, dc2_apply, delta1_apply, delta2_apply, delta3_apply,
      star1_c23, star1_c13, star1_c12, tau1_apply, tau2_apply, tau3_apply, sigma1_apply,
      sigma2_apply, sigma3_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hc
    rw [hE_c1, hE_c1, hE_c2, hE_c2, hE_c3, hE_c3] at hc
    simp at hc

/-- Unconditional non-degenerate joint-hypothesis witness for `electric_wave_eq_3d` and
`electric_wave_eq_3d_components`, with all five fields nonzero. -/
theorem electric_wave_eq_3d_nonvacuous :
    ∃ (E H : ℝ → Form3D1) (D B J : ℝ → Form3D2) (ε₀ μ₀ c : ℝ),
      ε₀ > 0 ∧ μ₀ > 0 ∧ c > 0 ∧ μ₀ * ε₀ = 1 / c ^ 2 ∧
      IsSemiDiscreteMaxwell3D E H D B J 0 ∧
      (∀ t, D t = ε₀ • star1 (E t)) ∧
      (∀ t, B t = μ₀ • star1 (H t)) ∧
      Differentiable3D1 E ∧
      Differentiable3D1 (dt3D1 E) ∧
      Differentiable3D1 H ∧
      Differentiable3D2 J ∧
      E ≠ 0 ∧ H ≠ 0 ∧ D ≠ 0 ∧ B ≠ 0 ∧ J ≠ 0 := by
  let H : ℝ → Form3D1 := fun t => ⟨0, fun _ => Real.cos t, 0⟩
  let E : ℝ → Form3D1 := fun t => ⟨0, 0, fun p => -(p.1 : ℝ) * Real.sin t⟩
  let D : ℝ → Form3D2 := fun t => (1 : ℝ) • star1 (E t)
  let B : ℝ → Form3D2 := fun t => (1 : ℝ) • star1 (H t)
  let J : ℝ → Form3D2 := fun t => dc1 (H t) - dt3D2 D t
  have hHdiff : Differentiable3D1 H :=
    ⟨fun _ => differentiable_const 0, fun _ => Real.differentiable_cos,
      fun _ => differentiable_const 0⟩
  have hEdiff : Differentiable3D1 E :=
    ⟨fun _ => differentiable_const 0, fun _ => differentiable_const 0,
      fun p => Real.differentiable_sin.const_mul (-(p.1 : ℝ))⟩
  have hdtE_c1 : ∀ t p, (dt3D1 E t).c1 p = 0 := fun t _ => deriv_const t (0 : ℝ)
  have hdtE_c2 : ∀ t p, (dt3D1 E t).c2 p = 0 := fun t _ => deriv_const t (0 : ℝ)
  have hdtE_c3 : ∀ t p, (dt3D1 E t).c3 p = -(p.1 : ℝ) * Real.cos t := by
    intro t p
    change deriv (fun u => -(p.1 : ℝ) * Real.sin u) t = -(p.1 : ℝ) * Real.cos t
    rw [deriv_const_mul (-(p.1 : ℝ)) Real.differentiable_sin.differentiableAt, Real.deriv_sin]
  have hEdtdiff : Differentiable3D1 (dt3D1 E) := by
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · simp only [hdtE_c1]; exact differentiable_const 0
    · simp only [hdtE_c2]; exact differentiable_const 0
    · simp only [hdtE_c3]; exact Real.differentiable_cos.const_mul (-(p.1 : ℝ))
  have hJ_c12 : ∀ t p, (J t).c12 p = (p.1 : ℝ) * Real.cos t := by
    intro t ⟨k, s, m⟩
    have hdc : (dc1 (H t)).c12 (k, s, m) = 0 := by simp [H, dc1_c12]
    have hD12 : (fun u => (D u).c12 (k, s, m)) = fun u => -(k : ℝ) * Real.sin u := by
      ext u; simp [D, E, star1_c12]
    have hdt : (dt3D2 D t).c12 (k, s, m) = -(k : ℝ) * Real.cos t := by
      change deriv (fun u => (D u).c12 (k, s, m)) t = -(k : ℝ) * Real.cos t
      rw [hD12, deriv_const_mul (-(k : ℝ)) Real.differentiable_sin.differentiableAt, Real.deriv_sin]
    simp only [J, Form3D2.sub_c12, Pi.sub_apply, hdc, hdt]
    ring
  have hJ_c13 : ∀ t p, (J t).c13 p = 0 := by
    intro t p
    simp [J, H, D, E]
  have hJ_c23 : ∀ t p, (J t).c23 p = 0 := by
    intro t p
    simp [J, H, D, E]
  have hJdiff : Differentiable3D2 J := by
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · simp only [hJ_c12]; exact Real.differentiable_cos.const_mul (p.1 : ℝ)
    · simp only [hJ_c13]; exact differentiable_const 0
    · simp only [hJ_c23]; exact differentiable_const 0
  refine ⟨E, H, D, B, J, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, ?_,
    fun _ => rfl, fun _ => rfl, hEdiff, hEdtdiff, hHdiff, hJdiff, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t => ?_, fun t => by simp [J], fun t => ?_, fun t => ?_⟩
    · ext ⟨k, s, m⟩
      · simp [E, B, H]
      · have hB13 : (fun u => (B u).c13 (k, s, m)) = fun u => (-1 : ℝ) * Real.cos u := by
          ext u; simp [B, H, star1_c13]
        have hdt : (dt3D2 B t).c13 (k, s, m) = Real.sin t := by
          change deriv (fun u => (B u).c13 (k, s, m)) t = Real.sin t
          rw [hB13, deriv_const_mul (-1 : ℝ) Real.differentiable_cos.differentiableAt,
            Real.deriv_cos]
          ring
        simp only [E, dc1_c13, delta1_apply, delta3_apply, tau1_apply, Form3D2.neg_c13,
          Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, hdt, Int.cast_add, Int.cast_one]
        ring
      · simp [E, B, H]
    · ext ⟨k, s, m⟩
      simp [D, E, dc2_apply]
    · ext ⟨k, s, m⟩
      simp [B, H, dc2_apply]
  · intro hE0
    have hc := congr_fun (congr_arg Form3D1.c3 (congr_fun hE0 (Real.pi / 2))) (1, 0, 0)
    simp [E] at hc
  · intro hH0
    have hc := congr_fun (congr_arg Form3D1.c2 (congr_fun hH0 0)) (0, 0, 0)
    simp [H] at hc
  · intro hD0
    have hc := congr_fun (congr_arg Form3D2.c12 (congr_fun hD0 (Real.pi / 2))) (1, 0, 1)
    simp [D, E] at hc
  · intro hB0
    have hc := congr_fun (congr_arg Form3D2.c13 (congr_fun hB0 0)) (0, 0, 0)
    simp [B, H] at hc
  · intro hJ0
    have hc := congr_fun (congr_arg Form3D2.c12 (congr_fun hJ0 0)) (1, 0, 0)
    rw [hJ_c12] at hc
    simp at hc

/-- Unconditional non-degenerate joint-hypothesis witness for `potential_wave_eqs_3d` and
`potential_wave_eqs_3d_components`, satisfying the discrete Lorentz gauge and Maxwell's
equations simultaneously with every field nonzero. -/
theorem potential_wave_eqs_3d_nonvacuous :
    ∃ (A H : ℝ → Form3D1) (Φ : ℝ → Form3D0) (D B J : ℝ → Form3D2) (Q : ℝ → Form3D3)
      (ε₀ μ₀ c : ℝ),
      ε₀ > 0 ∧ μ₀ > 0 ∧ c > 0 ∧ μ₀ * ε₀ = 1 / c ^ 2 ∧
      IsSemiDiscreteMaxwell3D (fun s => -dc0 (Φ s) - dt3D1 A s) H D B J Q ∧
      (∀ t, D t = ε₀ • star1 (-dc0 (Φ t) - dt3D1 A t)) ∧
      (∀ t, B t = dc1 (A t)) ∧
      (∀ t, star2 (B t) = μ₀ • H t) ∧
      IsDiscreteLorentzGauge3D A Φ c ∧
      Differentiable3D1 A ∧
      Differentiable3D1 (dt3D1 A) ∧
      Differentiable3D0 Φ ∧
      Differentiable3D0 (dt3D0 Φ) ∧
      A 0 ≠ 0 ∧ Φ 1 ≠ 0 ∧ H 0 ≠ 0 ∧ B 0 ≠ 0 ∧ D 0 ≠ 0 ∧ J 0 ≠ 0 ∧ Q 0 ≠ 0 := by
  let Φ : ℝ → Form3D0 := fun t p => t - (p.1 : ℝ) ^ 2
  let A : ℝ → Form3D1 :=
    fun t => ⟨fun p => -(p.1 : ℝ), 0, fun p => (p.1 : ℝ) * Real.cos t⟩
  let B : ℝ → Form3D2 := fun t => dc1 (A t)
  let H : ℝ → Form3D1 := fun t => star2 (B t)
  let D : ℝ → Form3D2 := fun t => (1 : ℝ) • star1 (-dc0 (Φ t) - dt3D1 A t)
  let Q : ℝ → Form3D3 := fun t => dc2 (D t)
  let J : ℝ → Form3D2 := fun t => dc1 (H t) - dt3D2 D t
  have hΦdiff : Differentiable3D0 Φ :=
    fun p => differentiable_id.sub (differentiable_const ((p.1 : ℝ) ^ 2))
  have hdtΦ : ∀ t p, dt3D0 Φ t p = 1 := by
    intro t p
    change deriv (fun u => u - (p.1 : ℝ) ^ 2) t = 1
    simp
  have hΦdtdiff : Differentiable3D0 (dt3D0 Φ) := by
    intro p; simp only [hdtΦ]; exact differentiable_const 1
  have hAdiff : Differentiable3D1 A :=
    ⟨fun p => differentiable_const (-(p.1 : ℝ)), fun _ => differentiable_const 0,
      fun p => Real.differentiable_cos.const_mul (p.1 : ℝ)⟩
  have hdtA_c1 : ∀ t p, (dt3D1 A t).c1 p = 0 := fun t p => deriv_const t (-(p.1 : ℝ))
  have hdtA_c2 : ∀ t p, (dt3D1 A t).c2 p = 0 := fun t _ => deriv_const t (0 : ℝ)
  have hdtA_c3 : ∀ t p, (dt3D1 A t).c3 p = -(p.1 : ℝ) * Real.sin t := by
    intro t p
    change deriv (fun u => (p.1 : ℝ) * Real.cos u) t = -(p.1 : ℝ) * Real.sin t
    rw [deriv_const_mul (p.1 : ℝ) Real.differentiable_cos.differentiableAt, Real.deriv_cos]
    ring
  have hAdtdiff : Differentiable3D1 (dt3D1 A) := by
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · simp only [hdtA_c1]; exact differentiable_const 0
    · simp only [hdtA_c2]; exact differentiable_const 0
    · simp only [hdtA_c3]; exact Real.differentiable_sin.const_mul (-(p.1 : ℝ))
  have hB_c12 : ∀ t p, (B t).c12 p = 0 := fun _ ⟨_, _, _⟩ => by simp [B, A]
  have hB_c13 : ∀ t p, (B t).c13 p = Real.cos t := by
    intro t ⟨k, s, m⟩
    simp only [B, A, dc1_c13, delta1_apply, delta3_apply, tau1_apply, tau3_apply, Pi.sub_apply,
      Int.cast_add, Int.cast_one]
    ring
  have hB_c23 : ∀ t p, (B t).c23 p = 0 := fun _ ⟨_, _, _⟩ => by simp [B, A]
  have hE_c1 : ∀ t (k s m : ℤ), (-dc0 (Φ t) - dt3D1 A t).c1 (k, s, m) = 2 * (k : ℝ) + 1 := by
    intro t k s m
    simp only [Φ, Form3D1.sub_c1, Form3D1.neg_c1, dc0_c1, delta1_apply, tau1_apply, hdtA_c1,
      Pi.sub_apply, Pi.neg_apply, Int.cast_add, Int.cast_one]
    ring
  have hE_c2 : ∀ t p, (-dc0 (Φ t) - dt3D1 A t).c2 p = 0 := by
    intro t ⟨k, s, m⟩
    rw [Form3D1.sub_c2, Pi.sub_apply, hdtA_c2 t (k, s, m), sub_zero]
    simp [Φ]
  have hE_c3 : ∀ t (k s m : ℤ),
      (-dc0 (Φ t) - dt3D1 A t).c3 (k, s, m) = (k : ℝ) * Real.sin t := by
    intro t k s m
    simp only [Φ, Form3D1.sub_c3, Form3D1.neg_c3, dc0_c3, delta3_apply, tau3_apply, hdtA_c3,
      Pi.sub_apply, Pi.neg_apply]
    ring
  refine ⟨A, H, Φ, D, B, J, Q, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    ?_, fun _ => rfl, fun _ => rfl, fun t => (one_smul ℝ (H t)).symm, ?_, hAdiff, hAdtdiff,
    hΦdiff, hΦdtdiff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t => (potentials_satisfy_homogeneous_maxwell hAdiff t).2,
      fun t => by simp [J], fun _ => rfl, fun t => dc2_dc1 (A t)⟩
  · intro t
    ext ⟨k, s, m⟩
    simp only [A, deltac1_apply, delta1_apply, delta2_apply, delta3_apply, tau1_apply, tau3_apply,
      sigma1_apply, sigma3_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, hdtΦ, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring
  · intro hA0
    have hc := congr_fun (congr_arg Form3D1.c1 hA0) (1, 0, 0)
    simp [A] at hc
  · intro hΦ1
    have hc := congr_fun hΦ1 (0, 0, 0)
    simp [Φ] at hc
  · intro hH0
    have hc := congr_fun (congr_arg Form3D1.c2 hH0) (0, 0, 0)
    simp only [H, star2_c2, hB_c13, Real.cos_zero, Form3D1.zero_c2, Pi.zero_apply] at hc
    norm_num at hc
  · intro hB0
    have hc := congr_fun (congr_arg Form3D2.c13 hB0) (0, 0, 0)
    rw [hB_c13] at hc
    simp at hc
  · intro hD0
    have hc := congr_fun (congr_arg Form3D2.c23 hD0) (1, 0, 0)
    simp only [D, one_smul, star1_c23, sigma1_apply, Form3D2.zero_c23, Pi.zero_apply] at hc
    rw [hE_c1] at hc
    norm_num at hc
  · intro hJ0
    have hc := congr_fun (congr_arg Form3D2.c12 hJ0) (1, 0, 0)
    have hdc : (dc1 (H 0)).c12 (1, 0, 0) = 0 := by
      simp [H, dc1_c12, star2_c1, star2_c2, hB_c23, hB_c13]
    have hD12 : (fun u => (D u).c12 (1, 0, 0)) = Real.sin := by
      ext u
      simp only [D, one_smul, star1_c12, sigma3_apply]
      rw [hE_c3]
      simp
    have hdt : (dt3D2 D 0).c12 (1, 0, 0) = 1 := by
      change deriv (fun u => (D u).c12 (1, 0, 0)) 0 = 1
      rw [hD12, Real.deriv_sin, Real.cos_zero]
    simp only [J, Form3D2.sub_c12, Pi.sub_apply, hdc, hdt, Form3D2.zero_c12, Pi.zero_apply] at hc
    norm_num at hc
  · intro hQ0
    have hc := congr_fun hQ0 (0, 0, 0)
    simp only [Q, D, one_smul, dc2_apply, delta1_apply, delta2_apply, delta3_apply,
      star1_c23, star1_c13, star1_c12, tau1_apply, tau2_apply, tau3_apply, sigma1_apply,
      sigma2_apply, sigma3_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hc
    rw [hE_c1, hE_c1, hE_c2, hE_c2, hE_c3, hE_c3] at hc
    simp at hc

end Papers.arxiv_2510_26427
