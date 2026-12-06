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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Papers.arxiv_2510_26427.Complex3D

/-!
# Three-Dimensional Semi-Discrete Maxwell's Equations

Formalization of the three-dimensional semi-discrete Maxwell's equations, discrete Poynting's
theorem, charge-free electric wave equation, electromagnetic potentials, gauge invariance, and
Lorentz-gauge potential wave equations from Section 3 of Volodymyr Sushch, *On a semi-discrete
model of Maxwell's equations in three and two dimensions* (`arXiv:2510.26427v1`).

## Main declarations

- `Papers.arxiv_2510_26427.IsSemiDiscreteMaxwell3D`: 3D semi-discrete Maxwell's equations
  $d^c E = -\frac{dB}{dt}$, $d^c H = \frac{dD}{dt} + J$, $d^c D = Q$, $d^c B = 0$, together with
  component-wise difference-differential equivalences (`faraday_3d_iff_components`,
  `ampere_3d_iff_components`, `gauss_electric_3d_iff`, `gauss_magnetic_3d_iff`).
- `Papers.arxiv_2510_26427.poynting_theorem_3d` and `poynting_theorem_3d_components`: discrete
  Poynting's theorem $d^c(E \cup H) = -\frac{1}{2}\frac{d}{dt}(E \cup D + B \cup H) - E \cup J$
  and its component form.
- `Papers.arxiv_2510_26427.electric_wave_eq_3d` and `electric_wave_eq_3d_components`:
  charge-free 3D semi-discrete wave equation $\Delta^c E + \frac{1}{c^2}\frac{d^2(\ast\ast E)}{dt^2}
  = -\mu_0 \ast \frac{dJ}{dt}$.
- `Papers.arxiv_2510_26427.electric_gauge_invariant`: gauge invariance of $E = -d^c \Phi -
  \frac{dA}{dt}$ under $A' = A + d^c \Psi$, $\Phi' = \Phi - \frac{d\Psi}{dt}$.
- `Papers.arxiv_2510_26427.vector_potential_wave_eq_3d` and `scalar_potential_wave_eq_3d`:
  3D semi-discrete wave equations for the vector and scalar potentials in the discrete Lorentz
  gauge $-\delta^c A + \frac{1}{c^2}\frac{d\Phi}{dt} = 0$.

## Source correspondence

- `Maxwell_arxiv.tex`, Section 3, Eqs. (3.1)–(3.26) (`Maxwell_arxiv.tex:397–652`).
-/

public section

namespace Papers.arxiv_2510_26427

/-- Pointwise time derivative $\frac{d\Phi}{dt}$ of a time-dependent 3D $0$-form. -/
@[expose] noncomputable def dt3D0 (Φ : ℝ → Form3D0) (t : ℝ) : Form3D0 :=
  fun p => deriv (fun s => Φ s p) t

/-- Pointwise time derivative $\frac{dA}{dt}$ of a time-dependent 3D $1$-form. -/
@[expose] noncomputable def dt3D1 (A : ℝ → Form3D1) (t : ℝ) : Form3D1 where
  c1 p := deriv (fun s => (A s).c1 p) t
  c2 p := deriv (fun s => (A s).c2 p) t
  c3 p := deriv (fun s => (A s).c3 p) t

/-- Pointwise time derivative $\frac{dB}{dt}$ of a time-dependent 3D $2$-form. -/
@[expose] noncomputable def dt3D2 (B : ℝ → Form3D2) (t : ℝ) : Form3D2 where
  c12 p := deriv (fun s => (B s).c12 p) t
  c13 p := deriv (fun s => (B s).c13 p) t
  c23 p := deriv (fun s => (B s).c23 p) t

/-- Pointwise time derivative $\frac{d\Psi}{dt}$ of a time-dependent 3D $3$-form. -/
@[expose] noncomputable def dt3D3 (Ψ : ℝ → Form3D3) (t : ℝ) : Form3D3 :=
  fun p => deriv (fun s => Ψ s p) t

@[simp] theorem dt3D0_apply (Φ : ℝ → Form3D0) (t : ℝ) (p : Grid3) :
    dt3D0 Φ t p = deriv (fun s => Φ s p) t := rfl

@[simp] theorem dt3D1_c1 (A : ℝ → Form3D1) (t : ℝ) (p : Grid3) :
    (dt3D1 A t).c1 p = deriv (fun s => (A s).c1 p) t := rfl

@[simp] theorem dt3D1_c2 (A : ℝ → Form3D1) (t : ℝ) (p : Grid3) :
    (dt3D1 A t).c2 p = deriv (fun s => (A s).c2 p) t := rfl

@[simp] theorem dt3D1_c3 (A : ℝ → Form3D1) (t : ℝ) (p : Grid3) :
    (dt3D1 A t).c3 p = deriv (fun s => (A s).c3 p) t := rfl

@[simp] theorem dt3D2_c12 (B : ℝ → Form3D2) (t : ℝ) (p : Grid3) :
    (dt3D2 B t).c12 p = deriv (fun s => (B s).c12 p) t := rfl

@[simp] theorem dt3D2_c13 (B : ℝ → Form3D2) (t : ℝ) (p : Grid3) :
    (dt3D2 B t).c13 p = deriv (fun s => (B s).c13 p) t := rfl

@[simp] theorem dt3D2_c23 (B : ℝ → Form3D2) (t : ℝ) (p : Grid3) :
    (dt3D2 B t).c23 p = deriv (fun s => (B s).c23 p) t := rfl

@[simp] theorem dt3D3_apply (Ψ : ℝ → Form3D3) (t : ℝ) (p : Grid3) :
    dt3D3 Ψ t p = deriv (fun s => Ψ s p) t := rfl

/-- Pointwise differentiability in time of a 3D discrete $0$-form. -/
@[expose] def Differentiable3D0 (Φ : ℝ → Form3D0) : Prop :=
  ∀ p, Differentiable ℝ (fun t => Φ t p)

/-- Pointwise differentiability in time of a 3D discrete $1$-form. -/
@[expose] def Differentiable3D1 (A : ℝ → Form3D1) : Prop :=
  (∀ p, Differentiable ℝ (fun t => (A t).c1 p)) ∧
    (∀ p, Differentiable ℝ (fun t => (A t).c2 p)) ∧
    (∀ p, Differentiable ℝ (fun t => (A t).c3 p))

/-- Pointwise differentiability in time of a 3D discrete $2$-form. -/
@[expose] def Differentiable3D2 (B : ℝ → Form3D2) : Prop :=
  (∀ p, Differentiable ℝ (fun t => (B t).c12 p)) ∧
    (∀ p, Differentiable ℝ (fun t => (B t).c13 p)) ∧
    (∀ p, Differentiable ℝ (fun t => (B t).c23 p))

/-- Pointwise differentiability in time of a 3D discrete $3$-form. -/
@[expose] def Differentiable3D3 (Ψ : ℝ → Form3D3) : Prop :=
  ∀ p, Differentiable ℝ (fun t => Ψ t p)

/-- Semi-discrete Maxwell's equations in three dimensions:
$d^c E = -\frac{dB}{dt}$, $d^c H = \frac{dD}{dt} + J$, $d^c D = Q$, and $d^c B = 0$. -/
structure IsSemiDiscreteMaxwell3D (E H : ℝ → Form3D1) (D B J : ℝ → Form3D2)
    (Q : ℝ → Form3D3) : Prop where
  /-- 3D semi-discrete Faraday's law $d^c E = -\frac{dB}{dt}$. -/
  faraday : ∀ t, dc1 (E t) = -dt3D2 B t
  /-- 3D semi-discrete Ampère's law $d^c H = \frac{dD}{dt} + J$. -/
  ampere : ∀ t, dc1 (H t) = dt3D2 D t + J t
  /-- 3D discrete Gauss's law $d^c D = Q$. -/
  gaussElectric : ∀ t, dc2 (D t) = Q t
  /-- 3D discrete magnetic Gauss's law $d^c B = 0$. -/
  gaussMagnetic : ∀ t, dc2 (B t) = 0

/-- Component-wise difference-differential equivalence for 3D Faraday's law. -/
theorem faraday_3d_iff_components (E : ℝ → Form3D1) (B : ℝ → Form3D2) :
    (∀ t, dc1 (E t) = -dt3D2 B t) ↔
      (∀ t (k s m : ℤ),
        (delta1 (E t).c2 (k, s, m) - delta2 (E t).c1 (k, s, m) = -(dt3D2 B t).c12 (k, s, m)) ∧
        (delta1 (E t).c3 (k, s, m) - delta3 (E t).c1 (k, s, m) = -(dt3D2 B t).c13 (k, s, m)) ∧
        (delta2 (E t).c3 (k, s, m) - delta3 (E t).c2 (k, s, m) = -(dt3D2 B t).c23 (k, s, m))) := by
  constructor
  · intro h t k s m
    have ht := h t
    refine ⟨?_, ?_, ?_⟩
    · exact congr_fun (congr_arg Form3D2.c12 ht) (k, s, m)
    · exact congr_fun (congr_arg Form3D2.c13 ht) (k, s, m)
    · exact congr_fun (congr_arg Form3D2.c23 ht) (k, s, m)
  · intro h t
    ext p
    · rcases p with ⟨k, s, m⟩; exact (h t k s m).1
    · rcases p with ⟨k, s, m⟩; exact (h t k s m).2.1
    · rcases p with ⟨k, s, m⟩; exact (h t k s m).2.2

/-- Component-wise difference-differential equivalence for 3D Ampère's law. -/
theorem ampere_3d_iff_components (H : ℝ → Form3D1) (D J : ℝ → Form3D2) :
    (∀ t, dc1 (H t) = dt3D2 D t + J t) ↔
      (∀ t (k s m : ℤ),
        (delta1 (H t).c2 (k, s, m) - delta2 (H t).c1 (k, s, m) =
          (dt3D2 D t).c12 (k, s, m) + (J t).c12 (k, s, m)) ∧
        (delta1 (H t).c3 (k, s, m) - delta3 (H t).c1 (k, s, m) =
          (dt3D2 D t).c13 (k, s, m) + (J t).c13 (k, s, m)) ∧
        (delta2 (H t).c3 (k, s, m) - delta3 (H t).c2 (k, s, m) =
          (dt3D2 D t).c23 (k, s, m) + (J t).c23 (k, s, m))) := by
  constructor
  · intro h t k s m
    have ht := h t
    refine ⟨?_, ?_, ?_⟩
    · exact congr_fun (congr_arg Form3D2.c12 ht) (k, s, m)
    · exact congr_fun (congr_arg Form3D2.c13 ht) (k, s, m)
    · exact congr_fun (congr_arg Form3D2.c23 ht) (k, s, m)
  · intro h t
    ext p
    · rcases p with ⟨k, s, m⟩; exact (h t k s m).1
    · rcases p with ⟨k, s, m⟩; exact (h t k s m).2.1
    · rcases p with ⟨k, s, m⟩; exact (h t k s m).2.2

/-- Component-wise representation of 3D discrete Gauss's law $d^c D = Q$. -/
theorem gauss_electric_3d_iff (D : ℝ → Form3D2) (Q : ℝ → Form3D3) :
    (∀ t, dc2 (D t) = Q t) ↔
      (∀ t (k s m : ℤ),
        delta1 (D t).c23 (k, s, m) - delta2 (D t).c13 (k, s, m) + delta3 (D t).c12 (k, s, m) =
          Q t (k, s, m)) := by
  constructor
  · intro h t k s m
    exact congr_fun (h t) (k, s, m)
  · intro h t
    ext p
    rcases p with ⟨k, s, m⟩
    exact h t k s m

/-- Component-wise representation of 3D discrete magnetic Gauss's law $d^c B = 0$. -/
theorem gauss_magnetic_3d_iff (B : ℝ → Form3D2) :
    (∀ t, dc2 (B t) = 0) ↔
      (∀ t (k s m : ℤ),
        delta1 (B t).c23 (k, s, m) - delta2 (B t).c13 (k, s, m) +
          delta3 (B t).c12 (k, s, m) = 0) := by
  constructor
  · intro h t k s m
    exact congr_fun (h t) (k, s, m)
  · intro h t
    ext p
    rcases p with ⟨k, s, m⟩
    exact h t k s m

private theorem differentiable_sq_fun {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun s => f s ^ 2) := by
  have h1 : (fun s => f s ^ 2) = fun s => f s * f s := by ext s; ring
  rw [h1]
  exact fun s => (hf s).fun_mul (hf s)

private theorem deriv_sq_fun {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s => f s ^ 2) t = 2 * f t * deriv f t := by
  have h1 : (fun s => f s ^ 2) = fun s => f s * f s := by ext s; ring
  rw [h1, ((hf t).hasDerivAt.fun_mul (hf t).hasDerivAt).deriv]
  ring

private theorem deriv_const_mul3 (a : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s => a * f s) t = a * deriv f t :=
  deriv_const_mul a (hf t)

private theorem deriv_neg3 (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => -f s) t = -deriv f t := by
  have h1 : (fun s => -f s) = fun s => (-1 : ℝ) * f s := by ext s; ring
  rw [h1]
  have h2 : deriv (fun s => (-1 : ℝ) * f s) t = (-1 : ℝ) * deriv f t := by
    by_cases hf : DifferentiableAt ℝ f t
    · exact deriv_const_mul (-1 : ℝ) hf
    · rw [deriv_zero_of_not_differentiableAt hf]
      have hnot : ¬ DifferentiableAt ℝ (fun s => (-1 : ℝ) * f s) t := by
        intro hmul
        have h3 : f = fun s => (-1 : ℝ) * ((-1 : ℝ) * f s) := by ext s; ring
        rw [h3] at hf
        exact hf (hmul.const_mul (-1 : ℝ))
      rw [deriv_zero_of_not_differentiableAt hnot, mul_zero]
  linarith

private theorem deriv_add3 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) : deriv (fun s => f s + g s) t = deriv f t + deriv g t :=
  deriv_fun_add (hf t) (hg t)

private theorem deriv_sub3 {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) : deriv (fun s => f s - g s) t = deriv f t - deriv g t :=
  deriv_fun_sub (hf t) (hg t)

/-- Quadratic cup-product time-derivative identity
$\frac{d}{dt}(E \cup \ast E) = 2 \, E \cup \frac{d(\ast E)}{dt}$ for a differentiable 3D
$1$-form. -/
theorem deriv_cup12_star1 {E : ℝ → Form3D1} (hE : Differentiable3D1 E) (t : ℝ) :
    dt3D3 (fun s => cup12 (E s) (star1 (E s))) t =
      (2 : ℝ) • cup12 (E t) (dt3D2 (fun s => star1 (E s)) t) := by
  ext p
  have hquad : (fun s => cup12 (E s) (star1 (E s)) p) =
      fun s => (E s).c1 p ^ 2 + (E s).c2 p ^ 2 + (E s).c3 p ^ 2 := by
    ext s; simp [cup12_apply]; ring
  have hdiff1 := differentiable_sq_fun (hE.1 p)
  have hdiff2 := differentiable_sq_fun (hE.2.1 p)
  have hdiff3 := differentiable_sq_fun (hE.2.2 p)
  change deriv (fun s => cup12 (E s) (star1 (E s)) p) t =
    2 * cup12 (E t) (dt3D2 (fun s => star1 (E s)) t) p
  rw [hquad, deriv_add3 (fun s => (hdiff1 s).fun_add (hdiff2 s)) hdiff3 t,
    deriv_add3 hdiff1 hdiff2 t,
    deriv_sq_fun (hE.1 p) t, deriv_sq_fun (hE.2.1 p) t, deriv_sq_fun (hE.2.2 p) t]
  have h1 : (dt3D2 (fun s => star1 (E s)) t).c23 (tau1 p) = deriv (fun s => (E s).c1 p) t := by
    change deriv (fun s => (E s).c1 (sigma1 (tau1 p))) t = deriv (fun s => (E s).c1 p) t
    simp
  have h2 : (dt3D2 (fun s => star1 (E s)) t).c13 (tau2 p) = -deriv (fun s => (E s).c2 p) t := by
    change deriv (fun s => -(E s).c2 (sigma2 (tau2 p))) t = -deriv (fun s => (E s).c2 p) t
    simp only [sigma2_tau2]
    exact deriv_neg3 _ t
  have h3 : (dt3D2 (fun s => star1 (E s)) t).c12 (tau3 p) = deriv (fun s => (E s).c3 p) t := by
    change deriv (fun s => (E s).c3 (sigma3 (tau3 p))) t = deriv (fun s => (E s).c3 p) t
    simp
  simp only [cup12_apply, h1, h2, h3]
  ring

/-- Quadratic cup-product time-derivative identity
$\frac{d}{dt}(B \cup \ast B) = 2 \, \frac{dB}{dt} \cup \ast B$ for a differentiable 3D
$2$-form. -/
theorem deriv_cup21_star2 {B : ℝ → Form3D2} (hB : Differentiable3D2 B) (t : ℝ) :
    dt3D3 (fun s => cup21 (B s) (star2 (B s))) t =
      (2 : ℝ) • cup21 (dt3D2 B t) (star2 (B t)) := by
  ext p
  have hquad : (fun s => cup21 (B s) (star2 (B s)) p) =
      fun s => (B s).c12 p ^ 2 + (B s).c13 p ^ 2 + (B s).c23 p ^ 2 := by
    ext s
    simp [cup21_apply, sigma1_sigma2, sigma1_sigma3, sigma2_sigma3]
    ring
  have hdiff1 := differentiable_sq_fun (hB.1 p)
  have hdiff2 := differentiable_sq_fun (hB.2.1 p)
  have hdiff3 := differentiable_sq_fun (hB.2.2 p)
  change deriv (fun s => cup21 (B s) (star2 (B s)) p) t =
    2 * cup21 (dt3D2 B t) (star2 (B t)) p
  rw [hquad, deriv_add3 (fun s => (hdiff1 s).fun_add (hdiff2 s)) hdiff3 t,
    deriv_add3 hdiff1 hdiff2 t,
    deriv_sq_fun (hB.1 p) t, deriv_sq_fun (hB.2.1 p) t, deriv_sq_fun (hB.2.2 p) t]
  simp [cup21_apply, dt3D2, sigma1_sigma2, sigma1_sigma3, sigma2_sigma3]
  ring

/-- Discrete Poynting's theorem in three dimensions:
$d^c(E \cup H) = -\frac{1}{2} \frac{d}{dt}(E \cup D + B \cup H) - E \cup J$. -/
theorem poynting_theorem_3d {E H : ℝ → Form3D1} {D B J : ℝ → Form3D2} {Q : ℝ → Form3D3}
    {ε₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hmax : IsSemiDiscreteMaxwell3D E H D B J Q)
    (hD : ∀ t, D t = ε₀ • star1 (E t))
    (hBstar : ∀ t, star2 (B t) = μ₀ • H t)
    (hE : Differentiable3D1 E) (hB : Differentiable3D2 B) (t : ℝ) :
    dc2 (cup11 (E t) (H t)) =
      -((1 / 2 : ℝ) • dt3D3 (fun s => cup12 (E s) (D s) + cup21 (B s) (H s)) t) -
        cup12 (E t) (J t) := by
  have hleib := dc3_cup11 (E t) (H t)
  have hH : ∀ s, H s = (1 / μ₀) • star2 (B s) := by
    intro s
    have hs := hBstar s
    calc
      H s = (1 / μ₀) • (μ₀ • H s) := by rw [smul_smul, one_div_mul_cancel hμ, one_smul]
      _ = (1 / μ₀) • star2 (B s) := by rw [← hs]
  have hterm1 : cup21 (dc1 (E t)) (H t) =
      -((1 / 2 : ℝ) • dt3D3 (fun s => cup21 (B s) (H s)) t) := by
    rw [hmax.faraday t, hH t]
    have hquadB := deriv_cup21_star2 hB t
    have hdiffB : ∀ (p : Grid3), Differentiable ℝ (fun s => cup21 (B s) (star2 (B s)) p) := by
      intro p
      have hq : (fun s => cup21 (B s) (star2 (B s)) p) =
          fun s => (B s).c12 p ^ 2 + (B s).c13 p ^ 2 + (B s).c23 p ^ 2 := by
        ext s; simp [cup21_apply, sigma1_sigma2, sigma1_sigma3, sigma2_sigma3]; ring
      rw [hq]
      exact (((differentiable_sq_fun (hB.1 p)).add (differentiable_sq_fun (hB.2.1 p))).add
        (differentiable_sq_fun (hB.2.2 p)))
    ext p
    have hBHp : (fun s => cup21 (B s) (H s) p) =
        fun s => (1 / μ₀) * cup21 (B s) (star2 (B s)) p := by
      ext s
      rw [hH s]
      simp [cup21_apply]
      ring
    change cup21 (-dt3D2 B t) ((1 / μ₀) • star2 (B t)) p =
      -((1 / 2) * deriv (fun s => cup21 (B s) (H s) p) t)
    rw [hBHp, deriv_const_mul3 (1 / μ₀) (hdiffB p) t]
    have hqp := congr_fun hquadB p
    change deriv (fun s => cup21 (B s) (star2 (B s)) p) t =
      2 * cup21 (dt3D2 B t) (star2 (B t)) p at hqp
    rw [hqp]
    simp [cup21_apply]
    ring
  have hterm2 : cup12 (E t) (dc1 (H t)) =
      (1 / 2 : ℝ) • dt3D3 (fun s => cup12 (E s) (D s)) t + cup12 (E t) (J t) := by
    rw [hmax.ampere t]
    have hquadE := deriv_cup12_star1 hE t
    have hdiffE : ∀ (p : Grid3), Differentiable ℝ (fun s => cup12 (E s) (star1 (E s)) p) := by
      intro p
      have hq : (fun s => cup12 (E s) (star1 (E s)) p) =
          fun s => (E s).c1 p ^ 2 + (E s).c2 p ^ 2 + (E s).c3 p ^ 2 := by
        ext s; simp [cup12_apply]; ring
      rw [hq]
      exact (((differentiable_sq_fun (hE.1 p)).add (differentiable_sq_fun (hE.2.1 p))).add
        (differentiable_sq_fun (hE.2.2 p)))
    have hdtD : dt3D2 D t = ε₀ • dt3D2 (fun s => star1 (E s)) t := by
      ext p
      · have h1 : (fun s => (D s).c12 p) = fun s => ε₀ * (E s).c3 (sigma3 p) := by
          ext s; simp [hD s]
        change deriv (fun s => (D s).c12 p) t = ε₀ * deriv (fun s => (E s).c3 (sigma3 p)) t
        rw [h1]; exact deriv_const_mul3 ε₀ (hE.2.2 (sigma3 p)) t
      · have h2 : (fun s => (D s).c13 p) = fun s => ε₀ * -(E s).c2 (sigma2 p) := by
          ext s; simp [hD s]
        change deriv (fun s => (D s).c13 p) t = ε₀ * deriv (fun s => -(E s).c2 (sigma2 p)) t
        rw [h2]; exact deriv_const_mul3 ε₀ ((hE.2.1 (sigma2 p)).neg) t
      · have h3 : (fun s => (D s).c23 p) = fun s => ε₀ * (E s).c1 (sigma1 p) := by
          ext s; simp [hD s]
        change deriv (fun s => (D s).c23 p) t = ε₀ * deriv (fun s => (E s).c1 (sigma1 p)) t
        rw [h3]; exact deriv_const_mul3 ε₀ (hE.1 (sigma1 p)) t
    ext p
    have hEDp : (fun s => cup12 (E s) (D s) p) =
        fun s => ε₀ * cup12 (E s) (star1 (E s)) p := by
      ext s
      rw [hD s]
      simp [cup12_apply]
      ring
    change cup12 (E t) (dt3D2 D t + J t) p =
      (1 / 2) * deriv (fun s => cup12 (E s) (D s) p) t + cup12 (E t) (J t) p
    rw [hEDp, deriv_const_mul3 ε₀ (hdiffE p) t, hdtD]
    have hqp := congr_fun hquadE p
    change deriv (fun s => cup12 (E s) (star1 (E s)) p) t =
      2 * cup12 (E t) (dt3D2 (fun s => star1 (E s)) t) p at hqp
    rw [hqp]
    simp [cup12_apply]
    ring
  have hdtSum : dt3D3 (fun s => cup12 (E s) (D s) + cup21 (B s) (H s)) t =
      dt3D3 (fun s => cup12 (E s) (D s)) t + dt3D3 (fun s => cup21 (B s) (H s)) t := by
    have hdiffED : ∀ p, Differentiable ℝ (fun s => cup12 (E s) (D s) p) := by
      intro p
      have hEDp : (fun s => cup12 (E s) (D s) p) =
          fun s => ε₀ * ((E s).c1 p ^ 2 + (E s).c2 p ^ 2 + (E s).c3 p ^ 2) := by
        ext s; rw [hD s]; simp [cup12_apply]; ring
      rw [hEDp]
      exact (((differentiable_sq_fun (hE.1 p)).add (differentiable_sq_fun (hE.2.1 p))).add
        (differentiable_sq_fun (hE.2.2 p))).const_mul ε₀
    have hdiffBH : ∀ p, Differentiable ℝ (fun s => cup21 (B s) (H s) p) := by
      intro p
      have hBHp : (fun s => cup21 (B s) (H s) p) =
          fun s => (1 / μ₀) * ((B s).c12 p ^ 2 + (B s).c13 p ^ 2 + (B s).c23 p ^ 2) := by
        ext s; rw [hH s]; simp [cup21_apply, sigma1_sigma2, sigma1_sigma3, sigma2_sigma3]; ring
      rw [hBHp]
      exact (((differentiable_sq_fun (hB.1 p)).add (differentiable_sq_fun (hB.2.1 p))).add
        (differentiable_sq_fun (hB.2.2 p))).const_mul (1 / μ₀)
    ext p
    exact deriv_add3 (hdiffED p) (hdiffBH p) t
  rw [hleib, hterm1, hterm2, hdtSum]
  ext p
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Component-wise form of the three-dimensional discrete Poynting's theorem at $(k, s, m)$. -/
theorem poynting_theorem_3d_components {E H : ℝ → Form3D1} {D B J : ℝ → Form3D2}
    {Q : ℝ → Form3D3} {ε₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hmax : IsSemiDiscreteMaxwell3D E H D B J Q)
    (hD : ∀ t, D t = ε₀ • star1 (E t))
    (hBstar : ∀ t, star2 (B t) = μ₀ • H t)
    (hE : Differentiable3D1 E) (hB : Differentiable3D2 B) (t : ℝ) (k s m : ℤ) :
    delta3 (fun p => (E t).c1 p * (H t).c2 (tau1 p) - (E t).c2 p * (H t).c1 (tau2 p)) (k, s, m) -
      delta2 (fun p => (E t).c1 p * (H t).c3 (tau1 p) - (E t).c3 p * (H t).c1 (tau3 p)) (k, s, m) +
      delta1 (fun p => (E t).c2 p * (H t).c3 (tau2 p) - (E t).c3 p * (H t).c2 (tau3 p)) (k, s, m) =
    -(1 / 2 : ℝ) * dt3D3 (fun u p =>
      (E u).c1 p * (D u).c23 (tau1 p) - (E u).c2 p * (D u).c13 (tau2 p) +
        (E u).c3 p * (D u).c12 (tau3 p)) t (k, s, m) -
    (1 / 2 : ℝ) * dt3D3 (fun u p =>
      (B u).c12 p * (H u).c3 (tau1 (tau2 p)) - (B u).c13 p * (H u).c2 (tau1 (tau3 p)) +
        (B u).c23 p * (H u).c1 (tau2 (tau3 p))) t (k, s, m) -
    ((E t).c1 (k, s, m) * (J t).c23 (tau1 (k, s, m)) -
      (E t).c2 (k, s, m) * (J t).c13 (tau2 (k, s, m)) +
      (E t).c3 (k, s, m) * (J t).c12 (tau3 (k, s, m))) := by
  have hpoy := congr_fun (poynting_theorem_3d hμ hmax hD hBstar hE hB t) (k, s, m)
  have hH : ∀ u, H u = (1 / μ₀) • star2 (B u) := by
    intro u
    calc
      H u = (1 / μ₀) • (μ₀ • H u) := by rw [smul_smul, one_div_mul_cancel hμ, one_smul]
      _ = (1 / μ₀) • star2 (B u) := by rw [← hBstar u]
  have hdiffED : Differentiable ℝ (fun u =>
      (E u).c1 (k, s, m) * (D u).c23 (tau1 (k, s, m)) -
      (E u).c2 (k, s, m) * (D u).c13 (tau2 (k, s, m)) +
      (E u).c3 (k, s, m) * (D u).c12 (tau3 (k, s, m))) := by
    have hq : (fun u =>
        (E u).c1 (k, s, m) * (D u).c23 (tau1 (k, s, m)) -
        (E u).c2 (k, s, m) * (D u).c13 (tau2 (k, s, m)) +
        (E u).c3 (k, s, m) * (D u).c12 (tau3 (k, s, m))) =
        fun u => ε₀ * ((E u).c1 (k, s, m) ^ 2 + (E u).c2 (k, s, m) ^ 2 +
          (E u).c3 (k, s, m) ^ 2) := by
      ext u; simp [hD u]; ring
    rw [hq]
    exact (((differentiable_sq_fun (hE.1 (k, s, m))).add
      (differentiable_sq_fun (hE.2.1 (k, s, m)))).add
      (differentiable_sq_fun (hE.2.2 (k, s, m)))).const_mul ε₀
  have hdiffBH : Differentiable ℝ (fun u =>
      (B u).c12 (k, s, m) * (H u).c3 (tau1 (tau2 (k, s, m))) -
      (B u).c13 (k, s, m) * (H u).c2 (tau1 (tau3 (k, s, m))) +
      (B u).c23 (k, s, m) * (H u).c1 (tau2 (tau3 (k, s, m)))) := by
    have hq : (fun u =>
        (B u).c12 (k, s, m) * (H u).c3 (tau1 (tau2 (k, s, m))) -
        (B u).c13 (k, s, m) * (H u).c2 (tau1 (tau3 (k, s, m))) +
        (B u).c23 (k, s, m) * (H u).c1 (tau2 (tau3 (k, s, m)))) =
        fun u => (1 / μ₀) * ((B u).c12 (k, s, m) ^ 2 + (B u).c13 (k, s, m) ^ 2 +
          (B u).c23 (k, s, m) ^ 2) := by
      ext u; rw [hH u]; simp; ring
    rw [hq]
    exact (((differentiable_sq_fun (hB.1 (k, s, m))).add
      (differentiable_sq_fun (hB.2.1 (k, s, m)))).add
      (differentiable_sq_fun (hB.2.2 (k, s, m)))).const_mul (1 / μ₀)
  simp only [dc2_apply, delta1_apply, delta2_apply, delta3_apply, cup11_c23, cup11_c13,
    cup11_c12, cup12_apply, cup21_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, dt3D3] at hpoy ⊢
  rw [deriv_add3 hdiffED hdiffBH t] at hpoy
  ring_nf at hpoy ⊢
  linarith

/-- In a charge-free region ($Q = 0$) with $D = \varepsilon_0 \ast E$ ($\varepsilon_0 \neq 0$), the
discrete electric field $1$-form is co-closed: $\delta^c E = 0$. -/
theorem deltac1_eq_zero_of_charge_free {E H : ℝ → Form3D1} {D B J : ℝ → Form3D2}
    {ε₀ : ℝ} (hε : ε₀ ≠ 0) (hmax : IsSemiDiscreteMaxwell3D E H D B J 0)
    (hD : ∀ t, D t = ε₀ • star1 (E t)) (t : ℝ) :
    deltac1 (E t) = 0 := by
  have hg := hmax.gaussElectric t
  rw [hD t, map_smul] at hg
  simp only [Pi.zero_apply] at hg
  have hzero : dc2 (star1 (E t)) = 0 := (smul_eq_zero.mp hg).resolve_left hε
  rw [deltac1_def]
  simp [hzero]

/-- Three-dimensional semi-discrete wave equation for the electric $1$-form $E$ in a charge-free
region ($Q = 0$) with $\mu_0 \varepsilon_0 = 1 / c^2$:
$\Delta^c E + \frac{1}{c^2} \frac{d^2(\ast\ast E)}{dt^2} = -\mu_0 \ast \frac{dJ}{dt}$. -/
theorem electric_wave_eq_3d {E H : ℝ → Form3D1} {D B J : ℝ → Form3D2}
    {ε₀ μ₀ c : ℝ} (hε : ε₀ ≠ 0) (hc : μ₀ * ε₀ = 1 / c ^ 2)
    (hmax : IsSemiDiscreteMaxwell3D E H D B J 0)
    (hD : ∀ t, D t = ε₀ • star1 (E t))
    (hB : ∀ t, B t = μ₀ • star1 (H t))
    (hE : Differentiable3D1 E) (hEdt : Differentiable3D1 (dt3D1 E))
    (hH : Differentiable3D1 H) (hJ : Differentiable3D2 J) (t : ℝ) :
    laplacian1 (E t) + (1 / c ^ 2) • dt3D1 (dt3D1 (fun s => star2 (star1 (E s)))) t =
      -(μ₀ • star2 (dt3D2 J t)) := by
  have hdelE := deltac1_eq_zero_of_charge_free hε hmax hD t
  have hlap : laplacian1 (E t) = deltac2 (dc1 (E t)) := by
    rw [laplacian1_def]
    simp [hdelE]
  have hdtB : dt3D2 B t = μ₀ • star1 (dt3D1 H t) := by
    ext p
    · have h1 : (fun s => (B s).c12 p) = fun s => μ₀ * (H s).c3 (sigma3 p) := by
        ext s; simp [hB s]
      change deriv (fun s => (B s).c12 p) t = μ₀ * deriv (fun s => (H s).c3 (sigma3 p)) t
      rw [h1]; exact deriv_const_mul3 μ₀ (hH.2.2 (sigma3 p)) t
    · have h2 : (fun s => (B s).c13 p) = fun s => μ₀ * -(H s).c2 (sigma2 p) := by
        ext s; simp [hB s]
      change deriv (fun s => (B s).c13 p) t = μ₀ * -(deriv (fun s => (H s).c2 (sigma2 p)) t)
      rw [h2, deriv_const_mul3 μ₀ (fun s => (hH.2.1 (sigma2 p) s).fun_neg) t, deriv_neg3 _ t]
    · have h3 : (fun s => (B s).c23 p) = fun s => μ₀ * (H s).c1 (sigma1 p) := by
        ext s; simp [hB s]
      change deriv (fun s => (B s).c23 p) t = μ₀ * deriv (fun s => (H s).c1 (sigma1 p)) t
      rw [h3]; exact deriv_const_mul3 μ₀ (hH.1 (sigma1 p)) t
  have hfar := hmax.faraday t
  rw [hdtB] at hfar
  have hstep1 : deltac2 (dc1 (E t)) = -(μ₀ • star2 (dc1 (dt3D1 H t))) := by
    rw [hfar, deltac2_def]
    simp only [map_neg, map_smul, LinearMap.comp_apply]
    rw [dc1_star2_star1 (dt3D1 H t)]
    simp [starInv1_star1]
  have hdtD_c12 : ∀ p, (fun s => (dt3D2 D s).c12 p) =
      fun s => ε₀ * (dt3D1 E s).c3 (sigma3 p) := by
    intro p; ext s
    have h1 : (fun u => (D u).c12 p) = fun u => ε₀ * (E u).c3 (sigma3 p) := by
      ext u; simp [hD u]
    change deriv (fun u => (D u).c12 p) s = ε₀ * deriv (fun u => (E u).c3 (sigma3 p)) s
    rw [h1]; exact deriv_const_mul3 ε₀ (hE.2.2 (sigma3 p)) s
  have hdtD_c13 : ∀ p, (fun s => (dt3D2 D s).c13 p) =
      fun s => -ε₀ * (dt3D1 E s).c2 (sigma2 p) := by
    intro p; ext s
    have h2 : (fun u => (D u).c13 p) = fun u => (-ε₀) * (E u).c2 (sigma2 p) := by
      ext u; simp [hD u]
    change deriv (fun u => (D u).c13 p) s = -ε₀ * deriv (fun u => (E u).c2 (sigma2 p)) s
    rw [h2, deriv_const_mul3 (-ε₀) (hE.2.1 (sigma2 p)) s, neg_mul]
  have hdtD_c23 : ∀ p, (fun s => (dt3D2 D s).c23 p) =
      fun s => ε₀ * (dt3D1 E s).c1 (sigma1 p) := by
    intro p; ext s
    have h3 : (fun u => (D u).c23 p) = fun u => ε₀ * (E u).c1 (sigma1 p) := by
      ext u; simp [hD u]
    change deriv (fun u => (D u).c23 p) s = ε₀ * deriv (fun u => (E u).c1 (sigma1 p)) s
    rw [h3]; exact deriv_const_mul3 ε₀ (hE.1 (sigma1 p)) s
  have hdtH : dc1 (dt3D1 H t) = dt3D2 (dt3D2 D) t + dt3D2 J t := by
    have hdiffD : Differentiable3D2 (dt3D2 D) := by
      refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
      · rw [hdtD_c12 p]; exact (hEdt.2.2 (sigma3 p)).const_mul ε₀
      · rw [hdtD_c13 p]; exact (hEdt.2.1 (sigma2 p)).const_mul (-ε₀)
      · rw [hdtD_c23 p]; exact (hEdt.1 (sigma1 p)).const_mul ε₀
    ext p
    · have hc : (fun s => (dc1 (H s)).c12 p) = fun s => (dt3D2 D s).c12 p + (J s).c12 p := by
        ext s; exact congr_fun (congr_arg Form3D2.c12 (hmax.ampere s)) p
      have hd := congr_arg (fun f => deriv f t) hc
      change deriv (fun s => ((H s).c2 (tau1 p) - (H s).c2 p) -
        ((H s).c1 (tau2 p) - (H s).c1 p)) t =
        deriv (fun s => (dt3D2 D s).c12 p + (J s).c12 p) t at hd
      rw [deriv_sub3 (fun s => (hH.2.1 (tau1 p) s).fun_sub (hH.2.1 p s))
          (fun s => (hH.1 (tau2 p) s).fun_sub (hH.1 p s)) t,
        deriv_sub3 (hH.2.1 (tau1 p)) (hH.2.1 p) t, deriv_sub3 (hH.1 (tau2 p)) (hH.1 p) t,
        deriv_add3 (hdiffD.1 p) (hJ.1 p) t] at hd
      exact hd
    · have hc : (fun s => (dc1 (H s)).c13 p) = fun s => (dt3D2 D s).c13 p + (J s).c13 p := by
        ext s; exact congr_fun (congr_arg Form3D2.c13 (hmax.ampere s)) p
      have hd := congr_arg (fun f => deriv f t) hc
      change deriv (fun s => ((H s).c3 (tau1 p) - (H s).c3 p) -
        ((H s).c1 (tau3 p) - (H s).c1 p)) t =
        deriv (fun s => (dt3D2 D s).c13 p + (J s).c13 p) t at hd
      rw [deriv_sub3 (fun s => (hH.2.2 (tau1 p) s).fun_sub (hH.2.2 p s))
          (fun s => (hH.1 (tau3 p) s).fun_sub (hH.1 p s)) t,
        deriv_sub3 (hH.2.2 (tau1 p)) (hH.2.2 p) t, deriv_sub3 (hH.1 (tau3 p)) (hH.1 p) t,
        deriv_add3 (hdiffD.2.1 p) (hJ.2.1 p) t] at hd
      exact hd
    · have hc : (fun s => (dc1 (H s)).c23 p) = fun s => (dt3D2 D s).c23 p + (J s).c23 p := by
        ext s; exact congr_fun (congr_arg Form3D2.c23 (hmax.ampere s)) p
      have hd := congr_arg (fun f => deriv f t) hc
      change deriv (fun s => ((H s).c3 (tau2 p) - (H s).c3 p) -
        ((H s).c2 (tau3 p) - (H s).c2 p)) t =
        deriv (fun s => (dt3D2 D s).c23 p + (J s).c23 p) t at hd
      rw [deriv_sub3 (fun s => (hH.2.2 (tau2 p) s).fun_sub (hH.2.2 p s))
          (fun s => (hH.2.1 (tau3 p) s).fun_sub (hH.2.1 p s)) t,
        deriv_sub3 (hH.2.2 (tau2 p)) (hH.2.2 p) t, deriv_sub3 (hH.2.1 (tau3 p)) (hH.2.1 p) t,
        deriv_add3 (hdiffD.2.2 p) (hJ.2.2 p) t] at hd
      exact hd
  have hdtD2 : dt3D2 (dt3D2 D) t = ε₀ • star1 (dt3D1 (dt3D1 E) t) := by
    ext p
    · change deriv (fun s => (dt3D2 D s).c12 p) t = (ε₀ • star1 (dt3D1 (dt3D1 E) t)).c12 p
      rw [hdtD_c12 p, deriv_const_mul3 ε₀ (hEdt.2.2 (sigma3 p)) t]
      rfl
    · change deriv (fun s => (dt3D2 D s).c13 p) t = (ε₀ • star1 (dt3D1 (dt3D1 E) t)).c13 p
      rw [hdtD_c13 p, deriv_const_mul3 (-ε₀) (hEdt.2.1 (sigma2 p)) t]
      simp only [Form3D2.smul_c13, star1_c13, dt3D1, Pi.smul_apply, smul_eq_mul]
      ring
    · change deriv (fun s => (dt3D2 D s).c23 p) t = (ε₀ • star1 (dt3D1 (dt3D1 E) t)).c23 p
      rw [hdtD_c23 p, deriv_const_mul3 ε₀ (hEdt.1 (sigma1 p)) t]
      rfl
  have hstar2dt : dt3D1 (dt3D1 (fun s => star2 (star1 (E s)))) t =
      star2 (star1 (dt3D1 (dt3D1 E) t)) := by
    ext p
    · change deriv (fun s => deriv (fun u => (star2 (star1 (E u))).c1 p) s) t =
        (star2 (star1 (dt3D1 (dt3D1 E) t))).c1 p
      simp [star2_star1_eq, dt3D1]
    · change deriv (fun s => deriv (fun u => (star2 (star1 (E u))).c2 p) s) t =
        (star2 (star1 (dt3D1 (dt3D1 E) t))).c2 p
      simp [star2_star1_eq, dt3D1]
    · change deriv (fun s => deriv (fun u => (star2 (star1 (E u))).c3 p) s) t =
        (star2 (star1 (dt3D1 (dt3D1 E) t))).c3 p
      simp [star2_star1_eq, dt3D1]
  rw [hlap, hstep1, hdtH, hdtD2, hstar2dt, ← hc]
  ext p
  · simp [star2_star1_eq]; ring
  · simp [star2_star1_eq]; ring
  · simp [star2_star1_eq]; ring

/-- Component-wise difference-differential system for the 3D semi-discrete electric wave
equation in a charge-free region ($Q = 0$). -/
theorem electric_wave_eq_3d_components {E H : ℝ → Form3D1} {D B J : ℝ → Form3D2}
    {ε₀ μ₀ c : ℝ} (hε : ε₀ ≠ 0) (hc : μ₀ * ε₀ = 1 / c ^ 2)
    (hmax : IsSemiDiscreteMaxwell3D E H D B J 0)
    (hD : ∀ t, D t = ε₀ • star1 (E t))
    (hB : ∀ t, B t = μ₀ • star1 (H t))
    (hE : Differentiable3D1 E) (hEdt : Differentiable3D1 (dt3D1 E))
    (hH : Differentiable3D1 H) (hJ : Differentiable3D2 J) (t : ℝ) (k s m : ℤ) :
    (-delta1 (delta1 (E t).c1) (k - 1, s, m) - delta2 (delta2 (E t).c1) (k, s - 1, m) -
      delta3 (delta3 (E t).c1) (k, s, m - 1) +
      (1 / c ^ 2) * (dt3D1 (dt3D1 E) t).c1 (k - 1, s - 1, m - 1) =
      -μ₀ * (dt3D2 J t).c23 (k, s - 1, m - 1)) ∧
    (-delta1 (delta1 (E t).c2) (k - 1, s, m) - delta2 (delta2 (E t).c2) (k, s - 1, m) -
      delta3 (delta3 (E t).c2) (k, s, m - 1) +
      (1 / c ^ 2) * (dt3D1 (dt3D1 E) t).c2 (k - 1, s - 1, m - 1) =
      μ₀ * (dt3D2 J t).c13 (k - 1, s, m - 1)) ∧
    (-delta1 (delta1 (E t).c3) (k - 1, s, m) - delta2 (delta2 (E t).c3) (k, s - 1, m) -
      delta3 (delta3 (E t).c3) (k, s, m - 1) +
      (1 / c ^ 2) * (dt3D1 (dt3D1 E) t).c3 (k - 1, s - 1, m - 1) =
      -μ₀ * (dt3D2 J t).c12 (k - 1, s - 1, m)) := by
  have hwave := electric_wave_eq_3d hε hc hmax hD hB hE hEdt hH hJ t
  have hdel := deltac1_eq_zero_of_charge_free hε hmax hD t
  have hdiv : ∀ a b d : ℤ,
      ((E t).c1 (a, b, d) - (E t).c1 (a - 1, b, d)) +
      ((E t).c2 (a, b, d) - (E t).c2 (a, b - 1, d)) +
      ((E t).c3 (a, b, d) - (E t).c3 (a, b, d - 1)) = 0 := by
    intro a b d
    have h0 := congr_fun hdel (a, b, d)
    rw [deltac1_apply] at h0
    simp only [delta1_apply, delta2_apply, delta3_apply, tau1_apply, tau2_apply, tau3_apply,
      sigma1_apply, sigma2_apply, sigma3_apply, Pi.zero_apply, add_sub_cancel_right] at h0
    linarith
  have hd_k0 := hdiv k s m
  have hd_k1 := hdiv (k + 1) s m
  have hd_s0 := hdiv k s m
  have hd_s1 := hdiv k (s + 1) m
  have hd_m0 := hdiv k s m
  have hd_m1 := hdiv k s (m + 1)
  simp only [add_sub_cancel_right] at hd_k1 hd_s1 hd_m1
  have hw1 := congr_fun (congr_arg Form3D1.c1 hwave) (k, s, m)
  have hw2 := congr_fun (congr_arg Form3D1.c2 hwave) (k, s, m)
  have hw3 := congr_fun (congr_arg Form3D1.c3 hwave) (k, s, m)
  simp only [laplacian1_def, deltac2_def, LinearMap.add_apply, LinearMap.comp_apply, Form3D1.add_c1,
    Form3D1.add_c2, Form3D1.add_c3, Form3D1.smul_c1, Form3D1.smul_c2, Form3D1.smul_c3,
    Form3D1.neg_c1, Form3D1.neg_c2, Form3D1.neg_c3, hdel, map_zero, zero_add, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starInv1_c1, starInv1_c2, starInv1_c3, dc1_c12,
    dc1_c13, dc1_c23, star2_c1, star2_c2, star2_c3, star2_star1_eq, dt3D1, delta1_apply,
    delta2_apply, delta3_apply, tau1_apply, tau2_apply, tau3_apply, sigma1_apply, sigma2_apply,
    sigma3_apply, Pi.neg_apply, sub_add_cancel, add_sub_cancel_right] at hw1 hw2 hw3 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Electromagnetic potential representation in 3D: $B = d^c A$ and $E = -d^c \Phi - \frac{dA}{dt}$.
Every pair of potentials $(A, \Phi)$ automatically satisfies the homogeneous Maxwell equations
$d^c B = 0$ and $d^c E = -\frac{dB}{dt}$. -/
theorem potentials_satisfy_homogeneous_maxwell {A : ℝ → Form3D1} {Φ : ℝ → Form3D0}
    (hA : Differentiable3D1 A) (t : ℝ) :
    let B : ℝ → Form3D2 := fun s => dc1 (A s)
    let E : ℝ → Form3D1 := fun s => -dc0 (Φ s) - dt3D1 A s
    dc2 (B t) = 0 ∧ dc1 (E t) = -dt3D2 B t := by
  refine ⟨dc2_dc1 (A t), ?_⟩
  ext p
  · have h1 : (fun s => (dc1 (A s)).c12 p) =
        fun s => ((A s).c2 (tau1 p) - (A s).c2 p) - ((A s).c1 (tau2 p) - (A s).c1 p) := rfl
    change (dc1 (-dc0 (Φ t) - dt3D1 A t)).c12 p = -deriv (fun s => (dc1 (A s)).c12 p) t
    rw [h1, deriv_sub3 ((hA.2.1 (tau1 p)).fun_sub (hA.2.1 p)) ((hA.1 (tau2 p)).fun_sub (hA.1 p)) t,
      deriv_sub3 (hA.2.1 (tau1 p)) (hA.2.1 p) t, deriv_sub3 (hA.1 (tau2 p)) (hA.1 p) t]
    have h0 := congr_fun (congr_arg Form3D2.c12 (dc1_dc0 (Φ t))) p
    simp only [dc1_c12, dc0_c2, dc0_c1, Form3D2.zero_c12, delta1_apply, delta2_apply,
      Form3D1.sub_c1, Form3D1.sub_c2, Form3D1.neg_c1, Form3D1.neg_c2, dt3D1, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] at h0 ⊢
    linarith
  · have h2 : (fun s => (dc1 (A s)).c13 p) =
        fun s => ((A s).c3 (tau1 p) - (A s).c3 p) - ((A s).c1 (tau3 p) - (A s).c1 p) := rfl
    change (dc1 (-dc0 (Φ t) - dt3D1 A t)).c13 p = -deriv (fun s => (dc1 (A s)).c13 p) t
    rw [h2, deriv_sub3 ((hA.2.2 (tau1 p)).fun_sub (hA.2.2 p)) ((hA.1 (tau3 p)).fun_sub (hA.1 p)) t,
      deriv_sub3 (hA.2.2 (tau1 p)) (hA.2.2 p) t, deriv_sub3 (hA.1 (tau3 p)) (hA.1 p) t]
    have h0 := congr_fun (congr_arg Form3D2.c13 (dc1_dc0 (Φ t))) p
    simp only [dc1_c13, dc0_c3, dc0_c1, Form3D2.zero_c13, delta1_apply, delta3_apply,
      Form3D1.sub_c1, Form3D1.sub_c3, Form3D1.neg_c1, Form3D1.neg_c3, dt3D1, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] at h0 ⊢
    linarith
  · have h3 : (fun s => (dc1 (A s)).c23 p) =
        fun s => ((A s).c3 (tau2 p) - (A s).c3 p) - ((A s).c2 (tau3 p) - (A s).c2 p) := rfl
    change (dc1 (-dc0 (Φ t) - dt3D1 A t)).c23 p = -deriv (fun s => (dc1 (A s)).c23 p) t
    rw [h3,
      deriv_sub3 ((hA.2.2 (tau2 p)).fun_sub (hA.2.2 p)) ((hA.2.1 (tau3 p)).fun_sub (hA.2.1 p)) t,
      deriv_sub3 (hA.2.2 (tau2 p)) (hA.2.2 p) t, deriv_sub3 (hA.2.1 (tau3 p)) (hA.2.1 p) t]
    have h0 := congr_fun (congr_arg Form3D2.c23 (dc1_dc0 (Φ t))) p
    simp only [dc1_c23, dc0_c3, dc0_c2, Form3D2.zero_c23, delta2_apply, delta3_apply,
      Form3D1.sub_c2, Form3D1.sub_c3, Form3D1.neg_c2, Form3D1.neg_c3, dt3D1, Pi.sub_apply,
      Pi.neg_apply, Pi.zero_apply] at h0 ⊢
    linarith

/-- Gauge invariance of the discrete electric $1$-form $E = -d^c \Phi - \frac{dA}{dt}$ and magnetic
flux $2$-form $B = d^c A$ under the semi-discrete gauge transformation
$A' = A + d^c \Psi$, $\Phi' = \Phi - \frac{d\Psi}{dt}$. -/
theorem electric_gauge_invariant {A : ℝ → Form3D1} {Φ Ψ : ℝ → Form3D0}
    (hA : Differentiable3D1 A) (hΨ : Differentiable3D0 Ψ) (t : ℝ) :
    let A' : ℝ → Form3D1 := fun s => A s + dc0 (Ψ s)
    let Φ' : ℝ → Form3D0 := fun s => Φ s - dt3D0 Ψ s
    dc1 (A' t) = dc1 (A t) ∧ (-dc0 (Φ' t) - dt3D1 A' t = -dc0 (Φ t) - dt3D1 A t) := by
  refine ⟨by simp [dc1_dc0], ?_⟩
  have hcomm : dc0 (dt3D0 Ψ t) = dt3D1 (fun s => dc0 (Ψ s)) t := by
    ext p
    · change deriv (fun s => Ψ s (tau1 p)) t - deriv (fun s => Ψ s p) t =
        deriv (fun s => Ψ s (tau1 p) - Ψ s p) t
      exact (deriv_sub3 (hΨ (tau1 p)) (hΨ p) t).symm
    · change deriv (fun s => Ψ s (tau2 p)) t - deriv (fun s => Ψ s p) t =
        deriv (fun s => Ψ s (tau2 p) - Ψ s p) t
      exact (deriv_sub3 (hΨ (tau2 p)) (hΨ p) t).symm
    · change deriv (fun s => Ψ s (tau3 p)) t - deriv (fun s => Ψ s p) t =
        deriv (fun s => Ψ s (tau3 p) - Ψ s p) t
      exact (deriv_sub3 (hΨ (tau3 p)) (hΨ p) t).symm
  have hdtA : dt3D1 (fun s => A s + dc0 (Ψ s)) t = dt3D1 A t + dt3D1 (fun s => dc0 (Ψ s)) t := by
    ext p
    · exact deriv_add3 (hA.1 p) ((hΨ (tau1 p)).fun_sub (hΨ p)) t
    · exact deriv_add3 (hA.2.1 p) ((hΨ (tau2 p)).fun_sub (hΨ p)) t
    · exact deriv_add3 (hA.2.2 p) ((hΨ (tau3 p)).fun_sub (hΨ p)) t
  dsimp only
  rw [map_sub, hdtA, hcomm]
  abel

/-- Semi-discrete Lorentz gauge condition $-\delta^c A + \frac{1}{c^2} \frac{d\Phi}{dt} = 0$. -/
@[expose] def IsDiscreteLorentzGauge3D (A : ℝ → Form3D1) (Φ : ℝ → Form3D0) (c : ℝ) : Prop :=
  ∀ t, -deltac1 (A t) + (1 / c ^ 2) • dt3D0 Φ t = 0

/-- Three-dimensional semi-discrete wave equation for the vector potential $1$-form $A$ in the
discrete Lorentz gauge: $\Delta^c A + \frac{1}{c^2} \frac{d^2 A}{dt^2} = \mu_0 \ast^{-1} J$. -/
theorem vector_potential_wave_eq_3d {A H : ℝ → Form3D1} {Φ : ℝ → Form3D0} {D B J : ℝ → Form3D2}
    {Q : ℝ → Form3D3} {ε₀ μ₀ c : ℝ} (hc : μ₀ * ε₀ = 1 / c ^ 2)
    (hmax : IsSemiDiscreteMaxwell3D (fun s => -dc0 (Φ s) - dt3D1 A s) H D B J Q)
    (hD : ∀ t, D t = ε₀ • star1 (-dc0 (Φ t) - dt3D1 A t))
    (hB : ∀ t, B t = dc1 (A t))
    (hBstar : ∀ t, star2 (B t) = μ₀ • H t)
    (hgauge : IsDiscreteLorentzGauge3D A Φ c)
    (hAdt : Differentiable3D1 (dt3D1 A))
    (hΦ : Differentiable3D0 Φ) (t : ℝ) :
    laplacian1 (A t) + (1 / c ^ 2) • dt3D1 (dt3D1 A) t = μ₀ • starInv1 (J t) := by
  have hdtD : dt3D2 D t = ε₀ • star1 (-dc0 (dt3D0 Φ t) - dt3D1 (dt3D1 A) t) := by
    have hcomm : dc0 (dt3D0 Φ t) = dt3D1 (fun s => dc0 (Φ s)) t := by
      ext p
      · exact (deriv_sub3 (hΦ (tau1 p)) (hΦ p) t).symm
      · exact (deriv_sub3 (hΦ (tau2 p)) (hΦ p) t).symm
      · exact (deriv_sub3 (hΦ (tau3 p)) (hΦ p) t).symm
    ext p
    · have h1 : (fun s => (D s).c12 p) =
          fun s => ε₀ * (-(Φ s (tau3 (sigma3 p)) - Φ s (sigma3 p)) -
            (dt3D1 A s).c3 (sigma3 p)) := by
        ext s; simp [hD s]
      change deriv (fun s => (D s).c12 p) t =
        (ε₀ • star1 (-dc0 (dt3D0 Φ t) - dt3D1 (dt3D1 A) t)).c12 p
      rw [h1,
        deriv_const_mul3 ε₀
          ((((hΦ (tau3 (sigma3 p))).fun_sub (hΦ (sigma3 p))).fun_neg).fun_sub
            (hAdt.2.2 (sigma3 p))) t,
        deriv_sub3 (((hΦ (tau3 (sigma3 p))).fun_sub (hΦ (sigma3 p))).fun_neg)
          (hAdt.2.2 (sigma3 p)) t,
        deriv_neg3 _ t]
      have hc3 := congr_fun (congr_arg Form3D1.c3 hcomm) (sigma3 p)
      simp only [Form3D2.smul_c12, star1_c12, Form3D1.sub_c3, Form3D1.neg_c3, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply, Pi.neg_apply]
      rw [hc3]
      simp only [dt3D1, dc0_c3, delta3_apply]
    · have h2 : (fun s => (D s).c13 p) =
          fun s => (-ε₀) * (-(Φ s (tau2 (sigma2 p)) - Φ s (sigma2 p)) -
            (dt3D1 A s).c2 (sigma2 p)) := by
        ext s; simp [hD s]; ring
      change deriv (fun s => (D s).c13 p) t =
        (ε₀ • star1 (-dc0 (dt3D0 Φ t) - dt3D1 (dt3D1 A) t)).c13 p
      rw [h2,
        deriv_const_mul3 (-ε₀)
          ((((hΦ (tau2 (sigma2 p))).fun_sub (hΦ (sigma2 p))).fun_neg).fun_sub
            (hAdt.2.1 (sigma2 p))) t,
        deriv_sub3 (((hΦ (tau2 (sigma2 p))).fun_sub (hΦ (sigma2 p))).fun_neg)
          (hAdt.2.1 (sigma2 p)) t,
        deriv_neg3 _ t]
      have hc2 := congr_fun (congr_arg Form3D1.c2 hcomm) (sigma2 p)
      simp only [Form3D2.smul_c13, star1_c13, Form3D1.sub_c2, Form3D1.neg_c2, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply, Pi.neg_apply]
      rw [hc2]
      simp only [dt3D1, dc0_c2, delta2_apply]
      ring
    · have h3 : (fun s => (D s).c23 p) =
          fun s => ε₀ * (-(Φ s (tau1 (sigma1 p)) - Φ s (sigma1 p)) -
            (dt3D1 A s).c1 (sigma1 p)) := by
        ext s; simp [hD s]
      change deriv (fun s => (D s).c23 p) t =
        (ε₀ • star1 (-dc0 (dt3D0 Φ t) - dt3D1 (dt3D1 A) t)).c23 p
      rw [h3,
        deriv_const_mul3 ε₀
          ((((hΦ (tau1 (sigma1 p))).fun_sub (hΦ (sigma1 p))).fun_neg).fun_sub
            (hAdt.1 (sigma1 p))) t,
        deriv_sub3 (((hΦ (tau1 (sigma1 p))).fun_sub (hΦ (sigma1 p))).fun_neg)
          (hAdt.1 (sigma1 p)) t,
        deriv_neg3 _ t]
      have hc1 := congr_fun (congr_arg Form3D1.c1 hcomm) (sigma1 p)
      simp only [Form3D2.smul_c23, star1_c23, Form3D1.sub_c1, Form3D1.neg_c1, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply, Pi.neg_apply]
      rw [hc1]
      simp only [dt3D1, dc0_c1, delta1_apply]
  have hamp := hmax.ampere t
  rw [hdtD] at hamp
  have hmul : dc1 (star2 (dc1 (A t))) =
      (μ₀ * ε₀) • star1 (-dc0 (dt3D0 Φ t) - dt3D1 (dt3D1 A) t) + μ₀ • J t := by
    rw [← hB t, hBstar t, map_smul, hamp, smul_add, smul_smul]
  have hinv := congr_arg starInv1 hmul
  simp only [map_add, map_smul, starInv1_star1] at hinv
  have hg := hgauge t
  have hφ : (1 / c ^ 2) • dt3D0 Φ t = deltac1 (A t) := by
    have hg' := congr_arg (fun x => x + deltac1 (A t)) hg
    simp only [zero_add] at hg'
    ext p
    have hgp := congr_fun hg' p
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hgp ⊢
    linarith
  have hdcφ : dc0 ((1 / c ^ 2) • dt3D0 Φ t) = dc0 (deltac1 (A t)) := congr_arg dc0 hφ
  rw [map_smul] at hdcφ
  rw [laplacian1_def, deltac2_def]
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rw [hinv, ← hdcφ]
  ext p
  · simp [hc]; ring
  · simp [hc]; ring
  · simp [hc]; ring

/-- Three-dimensional semi-discrete wave equation for the scalar potential $0$-form $\Phi$ in the
discrete Lorentz gauge: $\Delta^c \Phi + \frac{1}{c^2} \frac{d^2 \Phi}{dt^2} =
\frac{1}{\varepsilon_0} \ast^{-1} Q$. -/
theorem scalar_potential_wave_eq_3d {A H : ℝ → Form3D1} {Φ : ℝ → Form3D0} {D B J : ℝ → Form3D2}
    {Q : ℝ → Form3D3} {ε₀ c : ℝ} (hε : ε₀ ≠ 0)
    (hmax : IsSemiDiscreteMaxwell3D (fun s => -dc0 (Φ s) - dt3D1 A s) H D B J Q)
    (hD : ∀ t, D t = ε₀ • star1 (-dc0 (Φ t) - dt3D1 A t))
    (hgauge : IsDiscreteLorentzGauge3D A Φ c)
    (hA : Differentiable3D1 A) (hΦdt : Differentiable3D0 (dt3D0 Φ)) (t : ℝ) :
    laplacian0 (Φ t) + (1 / c ^ 2) • dt3D0 (dt3D0 Φ) t = (1 / ε₀) • starInv0 (Q t) := by
  have hgauss := hmax.gaussElectric t
  rw [hD t, map_smul] at hgauss
  have hinv := congr_arg starInv0 hgauss
  simp only [map_smul, map_sub] at hinv
  have hdtA : dt3D0 (fun s => deltac1 (A s)) t = deltac1 (dt3D1 A t) := by
    ext p
    have h1 : (fun s => deltac1 (A s) p) =
        fun s => -(((A s).c1 p - (A s).c1 (sigma1 p)) +
          ((A s).c2 p - (A s).c2 (sigma2 p)) +
          ((A s).c3 p - (A s).c3 (sigma3 p))) := by
      ext s
      rw [deltac1_apply]
      simp only [delta1_apply, delta2_apply, delta3_apply, sigma1_tau1, sigma2_tau2, sigma3_tau3]
    change deriv (fun s => deltac1 (A s) p) t = deltac1 (dt3D1 A t) p
    rw [h1, deriv_neg3 _ t,
      deriv_add3 (((hA.1 p).fun_sub (hA.1 (sigma1 p))).fun_add
        ((hA.2.1 p).fun_sub (hA.2.1 (sigma2 p))))
        ((hA.2.2 p).fun_sub (hA.2.2 (sigma3 p))) t,
      deriv_add3 ((hA.1 p).fun_sub (hA.1 (sigma1 p)))
        ((hA.2.1 p).fun_sub (hA.2.1 (sigma2 p))) t,
      deriv_sub3 (hA.1 p) (hA.1 (sigma1 p)) t,
      deriv_sub3 (hA.2.1 p) (hA.2.1 (sigma2 p)) t,
      deriv_sub3 (hA.2.2 p) (hA.2.2 (sigma3 p)) t, deltac1_apply]
    simp only [delta1_apply, delta2_apply, delta3_apply, sigma1_tau1, sigma2_tau2, sigma3_tau3,
      dt3D1]
  have hg : ∀ s, (1 / c ^ 2) • dt3D0 Φ s = deltac1 (A s) := by
    intro s
    have hgs := congr_arg (fun x => x + deltac1 (A s)) (hgauge s)
    simp only [zero_add] at hgs
    ext p
    have hgp := congr_fun hgs p
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hgp ⊢
    linarith
  have hdt2 : (1 / c ^ 2) • dt3D0 (dt3D0 Φ) t = deltac1 (dt3D1 A t) := by
    rw [← hdtA]
    ext p
    have hp : (fun s => deltac1 (A s) p) = fun s => (1 / c ^ 2) * dt3D0 Φ s p := by
      ext s; rw [← hg s]; rfl
    change (1 / c ^ 2) * deriv (fun s => dt3D0 Φ s p) t = deriv (fun s => deltac1 (A s) p) t
    rw [hp, deriv_const_mul3 (1 / c ^ 2) (hΦdt p) t]
  have hdelA : dc2 (star1 (dt3D1 A t)) = -deltac1 (dt3D1 A t) := by
    ext p; simp [deltac1_apply]; ring
  rw [hdelA] at hinv
  have hmul := congr_arg (fun x => (1 / ε₀) • x) hinv
  simp only [smul_sub, smul_smul, one_div_mul_cancel hε, one_smul] at hmul
  rw [hdt2]
  ext p
  have hp := congr_fun hmul p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    starInv0_apply, map_neg] at hp ⊢
  change -dc2 (star1 (dc0 (Φ t))) p + deltac1 (dt3D1 A t) p = 1 / ε₀ * Q t p
  linarith

attribute [nolint defsWithUnderscore] dt3D0 dt3D1 dt3D2 dt3D3
  Differentiable3D0 Differentiable3D1 Differentiable3D2 Differentiable3D3
  IsDiscreteLorentzGauge3D

end Papers.arxiv_2510_26427
