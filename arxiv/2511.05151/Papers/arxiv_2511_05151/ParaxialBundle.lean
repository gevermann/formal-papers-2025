module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ornigotti, "The Geometry of Paraxial
   Vector Beams", arXiv:2511.05151 (v1), https://arxiv.org/abs/2511.05151v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.FiberBundle.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# Paraxial $SU(2)$ Principal Bundle and Non-Abelian Vector Beam Frames

Formalizes the geometric setup of Marco Ornigotti, *"The Geometry of Paraxial Vector Beams"*
(`arXiv:2511.05151v1`), covering the bipartite polarization-OAM Hilbert space
$\mathcal{H}_4 = \mathcal{H}_+ \oplus \mathcal{H}_-$, Laguerre--Gaussian modes, the high-order
Poincar\'e sphere (HOPS) spinor, Stokes vector, and Abelian Berry connection, the three
compactifications of $\mathbb{R}^{2+1}$ ($S^3$ and two $S^2 \times S^1$ constructions), the
paraxial $SU(2)$ principal bundle $\mathcal{P}(\mathbb{R}^{2+1}, SU(2), \pi)$ with local gauge
transformations, and the orthonormal spinor frame and local $SU(2)$ section $U(\mathbf{r})$.

## Main declarations

- `Papers.arxiv_2511_05151.projPlus`, `projMinus`: orthogonal projectors decomposing
  $\mathcal{H}_4 \cong \mathbb{C}^4$ into $\mathcal{H}_+ \oplus \mathcal{H}_-$.
- `Papers.arxiv_2511_05151.laguerreGaussianMode`: Laguerre--Gaussian mode
  $LG_0^\ell(r,\varphi,z) = f_{|\ell|}(r,z) e^{i\ell\varphi} e^{i\zeta_\ell(z)}$.
- `Papers.arxiv_2511_05151.hopsSpinor`, `stokesVector`, `berryConnectionPhi`: HOPS state
  $\ket{E_+(\theta,\phi)}$, Stokes vector $\mathbf{n}_+ \in S^2$, and Berry connection
  $A^+_\phi = \sin^2(\theta/2)$.
- `Papers.arxiv_2511_05151.hypersphereCompactificationHomeo`,
  `rayleighCompactificationHomeo`, `vortexCompactificationHomeo`: topological homeomorphisms for
  the hypersphere ($S^3$), Rayleigh-range ($S^2 \times S^1$), and vortex ($S^2 \times S^1$)
  compactifications of $\mathbb{R}^{2+1}$.
- `Papers.arxiv_2511_05151.ParaxialBundle`: trivial $SU(2)$ principal bundle over
  $\mathbb{R}^{2+1}$ with `TauCeti.PrincipalBundle` instance and gauge transformation laws.
- `Papers.arxiv_2511_05151.framePsi`, `framePhi`, `paraxialSection`: orthonormal spinor frame
  and local $SU(2)$ matrix section $U(\theta, \phi_\ell, \phi_m) \in SU(2)$.

## Source correspondence

- `main.tex` lines 104--125: $\mathcal{H}_4 = \mathcal{H}_+ \oplus
  \mathcal{H}_-$, $LG_0^\ell$, $\ket{E_+}$, $\mathbf{n}_+$, $A^+_\mu$, Figure 2, and
  $\mathcal{P}(\mathbb{R}^{2+1}, SU(2), \pi)$.
- `main.tex` lines 131--149:
  orthonormal spinors $\ket{\Psi(\mathbf{r})}, \ket{\Phi(\mathbf{r})}$ and local section
  $U(\mathbf{r}) \in SU(2)$.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the sign/factor comparison in
the $\mathfrak{su}(2)$ connection components.
-/

public section

namespace Papers.arxiv_2511_05151

open Complex Matrix
open scoped Matrix

/-! ### Bipartite Polarization-OAM Hilbert Space and Laguerre--Gaussian Modes -/

/-- The four-dimensional bipartite polarization-OAM Hilbert space
$\mathcal{H}_4 = \mathrm{span}\{\ket{L,\ell}, \ket{R,m}, \ket{L,-m}, \ket{R,-\ell}\}$
represented as `EuclideanSpace ℂ (Fin 4)`. -/
abbrev BipartiteSpace : Type := EuclideanSpace ℂ (Fin 4)

/-- Orthogonal projector onto the $\mathcal{H}_+ = \mathrm{span}\{\ket{L,\ell}, \ket{R,m}\}$
subspace (coordinates `0` and `1` of $\mathcal{H}_4$). -/
noncomputable def projPlus : BipartiteSpace →ₗ[ℂ] BipartiteSpace where
  toFun v := WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1, 0, 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Orthogonal projector onto the $\mathcal{H}_- = \mathrm{span}\{\ket{L,-m}, \ket{R,-\ell}\}$
subspace (coordinates `2` and `3` of $\mathcal{H}_4$). -/
noncomputable def projMinus : BipartiteSpace →ₗ[ℂ] BipartiteSpace where
  toFun v := WithLp.toLp 2 ![0, 0, v.ofLp 2, v.ofLp 3]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

theorem projPlus_apply (v : BipartiteSpace) :
    projPlus v = WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1, 0, 0] := by
  unfold projPlus
  rfl

theorem projMinus_apply (v : BipartiteSpace) :
    projMinus v = WithLp.toLp 2 ![0, 0, v.ofLp 2, v.ofLp 3] := by
  unfold projMinus
  rfl

/-- Direct-sum decomposition $\mathcal{H}_4 = \mathcal{H}_+ \oplus \mathcal{H}_-$ at the level of
orthogonal projectors: `projPlus v + projMinus v = v`. -/
theorem projPlus_add_projMinus (v : BipartiteSpace) : projPlus v + projMinus v = v := by
  ext i
  fin_cases i <;> simp [projPlus_apply, projMinus_apply]

/-- Mutual orthogonality of the subspaces $\mathcal{H}_+$ and $\mathcal{H}_-$:
`projPlus (projMinus v) = 0`. -/
@[simp]
theorem projPlus_projMinus (v : BipartiteSpace) : projPlus (projMinus v) = 0 := by
  ext i
  fin_cases i <;> simp [projPlus_apply, projMinus_apply]

/-- Mutual orthogonality of the subspaces $\mathcal{H}_-$ and $\mathcal{H}_+$:
`projMinus (projPlus v) = 0`. -/
@[simp]
theorem projMinus_projPlus (v : BipartiteSpace) : projMinus (projPlus v) = 0 := by
  ext i
  fin_cases i <;> simp [projPlus_apply, projMinus_apply]

/-- Idempotence of `projPlus`. -/
@[simp]
theorem projPlus_projPlus (v : BipartiteSpace) : projPlus (projPlus v) = projPlus v := by
  ext i
  fin_cases i <;> simp [projPlus_apply]

/-- Idempotence of `projMinus`. -/
@[simp]
theorem projMinus_projMinus (v : BipartiteSpace) : projMinus (projMinus v) = projMinus v := by
  ext i
  fin_cases i <;> simp [projMinus_apply]

/-- Laguerre--Gaussian mode $LG_0^\ell(r,\varphi,z) = f_{|\ell|}(r,z) \exp(i\ell\varphi)
\exp(i\zeta_\ell(z))$ with radial amplitude profile $f_{|\ell|}(r,z) \in \mathbb{R}$ and Gouy
phase $\zeta_\ell(z) \in \mathbb{R}$. -/
noncomputable def laguerreGaussianMode (f : ℕ → ℝ → ℝ → ℝ) (ζ : ℤ → ℝ → ℝ)
    (ℓ : ℤ) (r φ z : ℝ) : ℂ :=
  (f ℓ.natAbs r z : ℂ) * Complex.exp (I * (ℓ : ℂ) * (φ : ℂ)) *
    Complex.exp (I * (ζ ℓ z : ℂ))

theorem laguerreGaussianMode_def (f : ℕ → ℝ → ℝ → ℝ) (ζ : ℤ → ℝ → ℝ)
    (ℓ : ℤ) (r φ z : ℝ) :
    laguerreGaussianMode f ζ ℓ r φ z =
      (f ℓ.natAbs r z : ℂ) * Complex.exp (I * (ℓ : ℂ) * (φ : ℂ)) *
        Complex.exp (I * (ζ ℓ z : ℂ)) := by
  unfold laguerreGaussianMode
  rfl

/-- The modulus of $LG_0^\ell(r,\varphi,z)$ equals $|f_{|\ell|}(r,z)|$. -/
theorem norm_laguerreGaussianMode (f : ℕ → ℝ → ℝ → ℝ) (ζ : ℤ → ℝ → ℝ)
    (ℓ : ℤ) (r φ z : ℝ) :
    ‖laguerreGaussianMode f ζ ℓ r φ z‖ = |f ℓ.natAbs r z| := by
  rw [laguerreGaussianMode_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖Complex.exp (I * (ℓ : ℂ) * (φ : ℂ))‖ = 1 := by
    have : I * (ℓ : ℂ) * (φ : ℂ) = (((ℓ : ℝ) * φ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (I * (ζ ℓ z : ℂ))‖ = 1 := by
    have : I * (ζ ℓ z : ℂ) = ((ζ ℓ z : ℂ)) * I := by ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, h2, mul_one, mul_one]

/-- Conjugation symmetry between opposite OAM modes $LG_0^{-\ell}$ and $LG_0^\ell$ when the Gouy
phase is even in $\ell$ (`ζ (-ℓ) z = ζ ℓ z`): their ratio of phases reverses azimuthal winding. -/
theorem laguerreGaussianMode_neg_eq (f : ℕ → ℝ → ℝ → ℝ) (ζ : ℤ → ℝ → ℝ)
    (hζ : ∀ ℓ z, ζ (-ℓ) z = ζ ℓ z) (ℓ : ℤ) (r φ z : ℝ) :
    laguerreGaussianMode f ζ (-ℓ) r φ z =
      (f ℓ.natAbs r z : ℂ) * Complex.exp (-(I * (ℓ : ℂ) * (φ : ℂ))) *
        Complex.exp (I * (ζ ℓ z : ℂ)) := by
  simp only [laguerreGaussianMode_def, Int.natAbs_neg, Int.cast_neg, hζ]
  ring_nf

/-! ### High-Order Poincar\'e Sphere (HOPS) Spinor, Stokes Vector, and Berry Connection -/

/-- General normalized beam state $\ket{E_+(\theta,\phi)} = \cos(\theta/2)\ket{L,\ell} +
\sin(\theta/2) e^{i\phi}\ket{R,m}$ on the high-order Poincar\'e sphere in $\mathcal{H}_+$. -/
noncomputable def hopsSpinor (θ φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (I * (φ : ℂ))]

theorem hopsSpinor_def (θ φ : ℝ) :
    hopsSpinor θ φ =
      ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (I * (φ : ℂ))] := by
  unfold hopsSpinor
  rfl

@[simp]
theorem hopsSpinor_zero (θ φ : ℝ) : hopsSpinor θ φ 0 = (Real.cos (θ / 2) : ℂ) := by
  unfold hopsSpinor
  rfl

@[simp]
theorem hopsSpinor_one (θ φ : ℝ) :
    hopsSpinor θ φ 1 = (Real.sin (θ / 2) : ℂ) * Complex.exp (I * (φ : ℂ)) := by
  unfold hopsSpinor
  rfl

/-- Normalization $\langle E_+ | E_+ \rangle = 1$ of the HOPS spinor for all $(\theta, \phi)$. -/
theorem hopsSpinor_normSq (θ φ : ℝ) :
    star (hopsSpinor θ φ 0) * hopsSpinor θ φ 0 +
      star (hopsSpinor θ φ 1) * hopsSpinor θ φ 1 = 1 := by
  simp only [hopsSpinor_zero, hopsSpinor_one, star_def, conj_ofReal, map_mul]
  have hexp : starRingEnd ℂ (Complex.exp (I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, conj_ofReal, ← Complex.exp_add]
    have : -I * (φ : ℂ) + I * (φ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc
    (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (Real.sin (θ / 2) : ℂ) * starRingEnd ℂ (Complex.exp (I * (φ : ℂ))) *
          ((Real.sin (θ / 2) : ℂ) * Complex.exp (I * (φ : ℂ)))
      = (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 *
          (starRingEnd ℂ (Complex.exp (I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ))) := by ring
    _ = ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
          rw [hexp, mul_one]
          push_cast
          ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_num

/-- Stokes vector $\mathbf{n}_+(\theta,\phi) = \langle E_+ | \boldsymbol{\sigma} | E_+ \rangle
\in \mathbb{R}^3$ built via `TauCeti.pauli`. -/
noncomputable def stokesVector (θ φ : ℝ) (a : Fin 3) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    star (hopsSpinor θ φ i) * TauCeti.pauli (Pi.single a 1) i j * hopsSpinor θ φ j).re

/-- Explicit spherical-coordinate formula $\mathbf{n}_+(\theta,\phi) =
(\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta)$ for the HOPS Stokes vector. -/
theorem stokesVector_eq (θ φ : ℝ) :
    stokesVector θ φ = ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  have heuler : Complex.exp (I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I := by
    have : I * (φ : ℂ) = (φ : ℂ) * I := mul_comm _ _
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2half : 2 * (θ / 2) = θ := mul_div_cancel₀ θ two_ne_zero
  have h0 : stokesVector θ φ 0 = Real.sin θ * Real.cos φ := by
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [h2half] using Real.sin_two_mul (θ / 2)
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        star (hopsSpinor θ φ i) * TauCeti.pauli (Pi.single 0 1) i j * hopsSpinor θ φ j) =
        ((Real.sin θ * Real.cos φ : ℝ) : ℂ) := by
      simp only [Fin.sum_univ_two, TauCeti.pauli_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Fin.reduceEq,
        ↓reduceIte, ofReal_one, ofReal_zero, Matrix.cons_val_fin_one,
        hopsSpinor_zero, hopsSpinor_one, star_def, conj_ofReal, map_mul, map_add,
        Complex.conj_I, heuler]
      rw [hsin]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    unfold stokesVector
    rw [hsum, Complex.ofReal_re]
  have h1 : stokesVector θ φ 1 = Real.sin θ * Real.sin φ := by
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [h2half] using Real.sin_two_mul (θ / 2)
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        star (hopsSpinor θ φ i) * TauCeti.pauli (Pi.single 1 1) i j * hopsSpinor θ φ j) =
        ((Real.sin θ * Real.sin φ : ℝ) : ℂ) := by
      simp only [Fin.sum_univ_two, TauCeti.pauli_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Fin.reduceEq,
        ↓reduceIte, ofReal_one, ofReal_zero, Matrix.cons_val_fin_one,
        hopsSpinor_zero, hopsSpinor_one, star_def, conj_ofReal, map_mul, map_add,
        Complex.conj_I, heuler]
      rw [hsin]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination
        -(2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) * (Real.sin φ : ℂ)) *
          (by simp [I_sq] : I ^ 2 + 1 = 0)
    unfold stokesVector
    rw [hsum, Complex.ofReal_re]
  have h2 : stokesVector θ φ 2 = Real.cos θ := by
    have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      simpa [h2half] using Real.cos_two_mul' (θ / 2)
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        star (hopsSpinor θ φ i) * TauCeti.pauli (Pi.single 2 1) i j * hopsSpinor θ φ j) =
        ((Real.cos θ : ℝ) : ℂ) := by
      simp only [Fin.sum_univ_two, TauCeti.pauli_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Fin.reduceEq,
        ↓reduceIte, ofReal_one, ofReal_zero, Matrix.cons_val_fin_one,
        hopsSpinor_zero, hopsSpinor_one, star_def, conj_ofReal, map_mul, map_add,
        Complex.conj_I, heuler]
      rw [hcos]
      simp only [Complex.ofReal_sub, Complex.ofReal_pow]
      have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq φ
      linear_combination
        (Real.sin (θ / 2) : ℂ) ^ 2 * (Real.sin φ : ℂ) ^ 2 *
          (by simp [I_sq] : I ^ 2 + 1 = 0) -
        (Real.sin (θ / 2) : ℂ) ^ 2 * hcs
    unfold stokesVector
    rw [hsum, Complex.ofReal_re]
  ext a
  fin_cases a <;> simp [h0, h1, h2]

/-- The HOPS Stokes vector lies on the unit Poincar\'e sphere $S^2$: $\|\mathbf{n}_+\|^2 = 1$. -/
theorem stokesVector_normSq (θ φ : ℝ) :
    (stokesVector θ φ 0) ^ 2 + (stokesVector θ φ 1) ^ 2 + (stokesVector θ φ 2) ^ 2 = 1 := by
  rw [stokesVector_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  calc
    (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
      = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = 1 := Real.sin_sq_add_cos_sq θ

/-- Azimuthal component $A^+_\phi(\theta) = -i \langle E_+ | \partial_\phi E_+ \rangle =
\sin^2(\theta/2) = \frac{1 - \cos\theta}{2}$ of the Abelian Berry connection on the HOPS. -/
noncomputable def berryConnectionPhi (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ 2

theorem berryConnectionPhi_eq (θ : ℝ) :
    berryConnectionPhi θ = (1 - Real.cos θ) / 2 := by
  unfold berryConnectionPhi
  have h2 : 2 * (θ / 2) = θ := mul_div_cancel₀ θ two_ne_zero
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [h2] using Real.cos_two_mul' (θ / 2)
  have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  linarith

/-- Berry curvature component $F^+_{\theta\phi} = \partial_\theta A^+_\phi = \frac{1}{2}\sin\theta$
on the high-order Poincar\'e sphere. -/
theorem hasDerivAt_berryConnectionPhi (θ : ℝ) :
    HasDerivAt berryConnectionPhi (Real.sin θ / 2) θ := by
  have h := ((Real.hasDerivAt_cos θ).const_sub 1).div_const 2
  have heq : (fun x ↦ (1 - Real.cos x) / 2) = berryConnectionPhi := by
    ext x
    exact (berryConnectionPhi_eq x).symm
  rw [heq] at h
  convert h using 1
  ring

/-! ### Three Topological Compactifications of $\mathbb{R}^{2+1}$ (Figure 2) -/

/-- **(a) Hypersphere compactification**: one-point compactification of $\mathbb{R}^{2+1}$ at
infinity is homeomorphic to the 3-sphere $S^3 \subset \mathbb{R}^4$. -/
noncomputable def hypersphereCompactificationHomeo :
    OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

/-- **(b) Rayleigh-range compactification**: one-point compactification of the transverse plane
$(x,y)$ to $S^2$ times the compactified propagation circle $[-n z_R, n z_R]/{\sim} \cong S^1$,
yielding $S^2 \times S^1$. -/
noncomputable def rayleighCompactificationHomeo (n zR : ℝ) :
    OnePoint (EuclideanSpace ℝ (Fin 2)) × AddCircle (2 * n * zR) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (2 * n * zR) :=
  Homeomorph.prodCongr (onePointEquivSphereOfFinrankEq (by simp))
    (Homeomorph.refl (AddCircle (2 * n * zR)))

/-- **(c) Vortex compactification**: azimuthal circle $\varphi \in [0,2\pi]/{\sim} \cong S^1$
threading the OAM vortex line times the one-point compactification of the $(r,z)$-plane to $S^2$,
homeomorphic to $S^2 \times S^1$. -/
noncomputable def vortexCompactificationHomeo :
    AddCircle (2 * Real.pi) × OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (2 * Real.pi) :=
  (Homeomorph.prodCongr (Homeomorph.refl (AddCircle (2 * Real.pi)))
    (onePointEquivSphereOfFinrankEq (by simp))).trans (Homeomorph.prodComm _ _)

/-! ### Paraxial $SU(2)$ Principal Bundle and Gauge Transformations -/

/-- Base space $\mathbb{R}^{2+1}$ of the paraxial bundle, parameterized by transverse and
longitudinal coordinates. -/
abbrev ParaxialBase : Type := Fin 3 → ℝ

/-- The paraxial principal bundle $\mathcal{P}(\mathbb{R}^{2+1}, SU(2), \pi)$ over
$\mathbb{R}^{2+1}$ with structure group `TauCeti.SU2`. -/
abbrev ParaxialBundle : ParaxialBase → Type := Bundle.Trivial ParaxialBase TauCeti.SU2

/-- Local gauge transformation $\eta'(\mathbf{r}) = g(\mathbf{r}) \eta(\mathbf{r})$ of a
two-component spinor field $\eta : \mathbb{R}^{2+1} \to \mathbb{C}^2$ by $g : \mathbb{R}^{2+1}
\to SU(2)$. -/
def gaugeTransformSpinor (g : ParaxialBase → TauCeti.SU2) (η : ParaxialBase → Fin 2 → ℂ)
    (r : ParaxialBase) : Fin 2 → ℂ :=
  ((g r : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ η r

/-- Local $SU(2)$ gauge transformations preserve the Euclidean inner product and unit norm of a
spinor field $\eta(\mathbf{r})$. -/
theorem gaugeTransformSpinor_inner (g : ParaxialBase → TauCeti.SU2)
    (η₁ η₂ : ParaxialBase → Fin 2 → ℂ) (r : ParaxialBase) :
    star (gaugeTransformSpinor g η₁ r) ⬝ᵥ gaugeTransformSpinor g η₂ r =
      star (η₁ r) ⬝ᵥ η₂ r := by
  unfold gaugeTransformSpinor
  have hgU : ((g r : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (g r).2
  have hstar : star ((g r : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((g r : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hgU
  simp only [Matrix.star_eq_conjTranspose] at hstar
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hstar, Matrix.vecMul_one]

/-- Gauge transformation law $M'_\mu = g^\dagger M_\mu g + g^\dagger \partial_\mu g$ for an
$\mathfrak{su}(2)$ connection 1-form under right principal bundle gauge transformations
$U' = U g$. -/
def gaugeTransformConnectionRight (g dg M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  star g * M * g + star g * dg

/-- Left-covariant gauge transformation law $M'_\mu = g^\dagger M_\mu g - g^\dagger \partial_\mu g$
for $M = dU \cdot U^\dagger$ under $U' = g^\dagger U$ (using
$dg^\dagger \cdot g = -g^\dagger dg$). -/
def gaugeTransformConnectionLeft (g dg M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  star g * M * g - star g * dg

/-- Algebraic identity $(U g)^\dagger (\partial_\mu U \cdot g + U \partial_\mu g) =
g^\dagger (U^\dagger \partial_\mu U) g + g^\dagger \partial_\mu g$ for unitary $U, g$. -/
theorem pureGauge_right_transform {U g dU dg : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : star U * U = 1) :
    star (U * g) * (dU * g + U * dg) =
      gaugeTransformConnectionRight g dg (star U * dU) := by
  unfold gaugeTransformConnectionRight
  rw [star_mul, mul_add]
  have h1 : star g * star U * (dU * g) = star g * (star U * dU) * g := by simp [mul_assoc]
  have h2 : star g * star U * (U * dg) = star g * dg := by
    calc
      star g * star U * (U * dg) = star g * (star U * U) * dg := by simp [mul_assoc]
      _ = star g * 1 * dg := by rw [hU]
      _ = star g * dg := by simp
  rw [h1, h2]

/-- Algebraic identity $(\partial_\mu g^\dagger \cdot U + g^\dagger \partial_\mu U)
(g^\dagger U)^\dagger = g^\dagger (\partial_\mu U \cdot U^\dagger) g - g^\dagger \partial_\mu g$
when $U U^\dagger = 1$ and $\partial_\mu g^\dagger \cdot g + g^\dagger \partial_\mu g = 0$. -/
theorem pureGauge_left_transform {U g dU dg dStarG : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U * star U = 1) (hdg : dStarG * g + star g * dg = 0) :
    (dStarG * U + star g * dU) * star (star g * U) =
      gaugeTransformConnectionLeft g dg (dU * star U) := by
  unfold gaugeTransformConnectionLeft
  rw [star_mul, star_star, add_mul]
  have h1 : dStarG * U * (star U * g) = -(star g * dg) := by
    calc
      dStarG * U * (star U * g) = dStarG * (U * star U) * g := by simp [mul_assoc]
      _ = dStarG * g := by rw [hU, mul_one]
      _ = -(star g * dg) := eq_neg_of_add_eq_zero_left hdg
  have h2 : star g * dU * (star U * g) = star g * (dU * star U) * g := by simp [mul_assoc]
  rw [h1, h2]
  abel_nf

/-- Non-Abelian curvature components $F_{\mu\nu} = \partial_\mu M_\nu - \partial_\nu M_\mu +
[M_\mu, M_\nu]$ of an $\mathfrak{su}(2)$ connection 1-form $M = M_\mu dx^\mu$. -/
def nonAbelianCurvature (Mμ Mν dμMν dνMμ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  dμMν - dνMμ + (Mμ * Mν - Mν * Mμ)

/-- Maurer--Cartan zero-curvature identity: for any smooth pure-gauge connection
$M_\mu = U^\dagger \partial_\mu U$ with $\partial_\mu U^\dagger = -U^\dagger \partial_\mu U
U^\dagger$ and mixed partials $\partial_\mu\partial_\nu U = \partial_\nu\partial_\mu U$, the
non-Abelian curvature $F = dM + M \wedge M$ vanishes identically. -/
theorem maurerCartan_curvature_eq_zero
    {U dμU dνU dμνU : Matrix (Fin 2) (Fin 2) ℂ} :
    let Mμ := star U * dμU
    let Mν := star U * dνU
    let dμMν := -(star U * dμU * star U) * dνU + star U * dμνU
    let dνMμ := -(star U * dνU * star U) * dμU + star U * dμνU
    nonAbelianCurvature Mμ Mν dμMν dνMμ = 0 := by
  intro Mμ Mν dμMν dνMμ
  unfold nonAbelianCurvature
  dsimp only [Mμ, Mν, dμMν, dνMμ]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, neg_mul, mul_assoc]
  abel

/-- Covariant transformation $F'_{\mu\nu} = g^\dagger F_{\mu\nu} g$ of the non-Abelian curvature
2-form under right gauge transformations $M'_\mu = g^\dagger M_\mu g + g^\dagger \partial_\mu g$
when $g^\dagger g = 1$ and $\partial_\mu\partial_\nu g = \partial_\nu\partial_\mu g$. -/
theorem nonAbelianCurvature_gaugeTransform
    {g dμg dνg dμνg Mμ Mν dμMν dνMμ : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : star g * g = 1) :
    let dμStarG := -(star g * dμg * star g)
    let dνStarG := -(star g * dνg * star g)
    let Mμ' := gaugeTransformConnectionRight g dμg Mμ
    let Mν' := gaugeTransformConnectionRight g dνg Mν
    let dμMν' := dμStarG * Mν * g + star g * dμMν * g + star g * Mν * dμg +
      dμStarG * dνg + star g * dμνg
    let dνMμ' := dνStarG * Mμ * g + star g * dνMμ * g + star g * Mμ * dνg +
      dνStarG * dμg + star g * dμνg
    nonAbelianCurvature Mμ' Mν' dμMν' dνMμ' =
      star g * nonAbelianCurvature Mμ Mν dμMν dνMμ * g := by
  intro dμStarG dνStarG Mμ' Mν' dμMν' dνMμ'
  unfold nonAbelianCurvature
  dsimp only [dμStarG, dνStarG, Mμ', Mν', dμMν', dνMμ', gaugeTransformConnectionRight]
  have h1 : star g * Mμ * g * (star g * Mν * g) = star g * Mμ * (g * star g) * Mν * g := by
    simp [mul_assoc]
  have h2 : star g * Mν * g * (star g * Mμ * g) = star g * Mν * (g * star g) * Mμ * g := by
    simp [mul_assoc]
  have h3 : star g * Mμ * g * (star g * dνg) = star g * Mμ * (g * star g) * dνg := by
    simp [mul_assoc]
  have h4 : star g * Mν * g * (star g * dμg) = star g * Mν * (g * star g) * dμg := by
    simp [mul_assoc]
  have hg' : g * star g = 1 := mul_eq_one_comm.mp hg
  simp only [mul_add, add_mul]
  rw [h1, h2, h3, h4, hg']
  simp only [mul_one, sub_eq_add_neg, neg_add_rev, neg_neg, mul_add, add_mul, neg_mul, mul_neg,
    mul_assoc]
  abel

/-! ### Orthonormal Spinor Frame and Paraxial $SU(2)$ Section (Eqs. 1--2) -/

/-- First local HOPS basis spinor
$\ket{\Psi} = (\cos(\theta/2) e^{i\phi_\ell}, \sin(\theta/2) e^{i\phi_m})^T$
spanning $\mathcal{H}_+ = \mathrm{span}\{\ket{L,\ell}, \ket{R,m}\}$. -/
noncomputable def framePsi (θ φℓ φm : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (θ / 2) : ℂ) * Complex.exp (I * (φℓ : ℂ)),
    (Real.sin (θ / 2) : ℂ) * Complex.exp (I * (φm : ℂ))]

/-- Second local HOPS basis spinor
$\ket{\Phi} = (-\sin(\theta/2) e^{-i\phi_m}, \cos(\theta/2) e^{-i\phi_\ell})^T$
spanning $\mathcal{H}_- = \mathrm{span}\{\ket{L,-m}, \ket{R,-\ell}\}$. -/
noncomputable def framePhi (θ φℓ φm : ℝ) : Fin 2 → ℂ :=
  ![-(Real.sin (θ / 2) : ℂ) * Complex.exp (-I * (φm : ℂ)),
    (Real.cos (θ / 2) : ℂ) * Complex.exp (-I * (φℓ : ℂ))]

private theorem conj_exp_I_mul_real (x : ℝ) :
    starRingEnd ℂ (Complex.exp (I * (x : ℂ))) * Complex.exp (I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, conj_ofReal, ← Complex.exp_add]
  have : -I * (x : ℂ) + I * (x : ℂ) = 0 := by ring
  rw [this, Complex.exp_zero]

private theorem conj_exp_neg_I_mul_real (x : ℝ) :
    starRingEnd ℂ (Complex.exp (-I * (x : ℂ))) * Complex.exp (-I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, conj_ofReal, ← Complex.exp_add]
  have : -(-I) * (x : ℂ) + -I * (x : ℂ) = 0 := by ring
  rw [this, Complex.exp_zero]

/-- Unit normalization $\langle \Psi | \Psi \rangle = 1$ of the first frame spinor. -/
theorem framePsi_normSq (θ φℓ φm : ℝ) :
    star (framePsi θ φℓ φm 0) * framePsi θ φℓ φm 0 +
      star (framePsi θ φℓ φm 1) * framePsi θ φℓ φm 1 = 1 := by
  simp only [framePsi, Matrix.cons_val_zero, Matrix.cons_val_one, star_def, conj_ofReal, map_mul]
  calc
    (Real.cos (θ / 2) : ℂ) * starRingEnd ℂ (Complex.exp (I * (φℓ : ℂ))) *
        ((Real.cos (θ / 2) : ℂ) * Complex.exp (I * (φℓ : ℂ))) +
      (Real.sin (θ / 2) : ℂ) * starRingEnd ℂ (Complex.exp (I * (φm : ℂ))) *
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (I * (φm : ℂ)))
      = (Real.cos (θ / 2) : ℂ) ^ 2 *
          (starRingEnd ℂ (Complex.exp (I * (φℓ : ℂ))) * Complex.exp (I * (φℓ : ℂ))) +
        (Real.sin (θ / 2) : ℂ) ^ 2 *
          (starRingEnd ℂ (Complex.exp (I * (φm : ℂ))) * Complex.exp (I * (φm : ℂ))) := by ring
    _ = ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
          rw [conj_exp_I_mul_real, conj_exp_I_mul_real, mul_one, mul_one]
          push_cast
          ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_num

/-- Unit normalization $\langle \Phi | \Phi \rangle = 1$ of the second frame spinor. -/
theorem framePhi_normSq (θ φℓ φm : ℝ) :
    star (framePhi θ φℓ φm 0) * framePhi θ φℓ φm 0 +
      star (framePhi θ φℓ φm 1) * framePhi θ φℓ φm 1 = 1 := by
  simp only [framePhi, Matrix.cons_val_zero, Matrix.cons_val_one, star_def, conj_ofReal, map_mul,
    map_neg]
  calc
    -(Real.sin (θ / 2) : ℂ) * starRingEnd ℂ (Complex.exp (-I * (φm : ℂ))) *
        (-(Real.sin (θ / 2) : ℂ) * Complex.exp (-I * (φm : ℂ))) +
      (Real.cos (θ / 2) : ℂ) * starRingEnd ℂ (Complex.exp (-I * (φℓ : ℂ))) *
        ((Real.cos (θ / 2) : ℂ) * Complex.exp (-I * (φℓ : ℂ)))
      = (Real.sin (θ / 2) : ℂ) ^ 2 *
          (starRingEnd ℂ (Complex.exp (-I * (φm : ℂ))) * Complex.exp (-I * (φm : ℂ))) +
        (Real.cos (θ / 2) : ℂ) ^ 2 *
          (starRingEnd ℂ (Complex.exp (-I * (φℓ : ℂ))) * Complex.exp (-I * (φℓ : ℂ))) := by ring
    _ = ((Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
          rw [conj_exp_neg_I_mul_real, conj_exp_neg_I_mul_real, mul_one, mul_one]
          push_cast
          ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq]; norm_num

/-- Orthogonality $\langle \Psi | \Phi \rangle = 0$ of the local spinor frame $\{\ket{\Psi},
\ket{\Phi}\}$ for all $(\theta, \phi_\ell, \phi_m)$. -/
theorem framePsi_inner_framePhi (θ φℓ φm : ℝ) :
    star (framePsi θ φℓ φm 0) * framePhi θ φℓ φm 0 +
      star (framePsi θ φℓ φm 1) * framePhi θ φℓ φm 1 = 0 := by
  simp only [framePsi, framePhi, Matrix.cons_val_zero, Matrix.cons_val_one, star_def,
    conj_ofReal, map_mul]
  have hc1 : starRingEnd ℂ (Complex.exp (I * (φℓ : ℂ))) = Complex.exp (-I * (φℓ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, conj_ofReal]
  have hc2 : starRingEnd ℂ (Complex.exp (I * (φm : ℂ))) = Complex.exp (-I * (φm : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, conj_ofReal]
  rw [hc1, hc2]
  ring

/-- Local $SU(2)$ matrix section
$U(\theta, \phi_\ell, \phi_m) = \begin{pmatrix} \cos\theta e^{i\phi_\ell} &
-\sin\theta e^{-i\phi_m} \\ \sin\theta e^{i\phi_m} & \cos\theta e^{-i\phi_\ell} \end{pmatrix}$
of the paraxial bundle. -/
noncomputable def paraxialMatrix (θ φℓ φm : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ) * Complex.exp (I * (φℓ : ℂ)),
     -(Real.sin θ : ℂ) * Complex.exp (-I * (φm : ℂ));
     (Real.sin θ : ℂ) * Complex.exp (I * (φm : ℂ)),
     (Real.cos θ : ℂ) * Complex.exp (-I * (φℓ : ℂ))]

theorem paraxialMatrix_def (θ φℓ φm : ℝ) :
    paraxialMatrix θ φℓ φm =
      !![(Real.cos θ : ℂ) * Complex.exp (I * (φℓ : ℂ)),
         -(Real.sin θ : ℂ) * Complex.exp (-I * (φm : ℂ));
         (Real.sin θ : ℂ) * Complex.exp (I * (φm : ℂ)),
         (Real.cos θ : ℂ) * Complex.exp (-I * (φℓ : ℂ))] := by
  unfold paraxialMatrix
  rfl

/-- The columns of `paraxialMatrix θ φℓ φm` coincide with the orthonormal frame spinors
`framePsi (2 * θ) φℓ φm` and `framePhi (2 * θ) φℓ φm`. -/
theorem paraxialMatrix_col_eq_frame (θ φℓ φm : ℝ) :
    (fun i ↦ paraxialMatrix θ φℓ φm i 0) = framePsi (2 * θ) φℓ φm ∧
      (fun i ↦ paraxialMatrix θ φℓ φm i 1) = framePhi (2 * θ) φℓ φm := by
  have h2 : 2 * θ / 2 = θ := mul_div_cancel_left₀ θ two_ne_zero
  constructor <;> (ext i; fin_cases i <;> simp [paraxialMatrix, framePsi, framePhi, h2])

/-- Determinant $\det U(\theta, \phi_\ell, \phi_m) = 1$ for all real angles $(\theta, \phi_\ell,
\phi_m)$. -/
theorem det_paraxialMatrix (θ φℓ φm : ℝ) : (paraxialMatrix θ φℓ φm).det = 1 := by
  simp only [paraxialMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have he1 : Complex.exp (I * (φℓ : ℂ)) * Complex.exp (-I * (φℓ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : I * (φℓ : ℂ) + -I * (φℓ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have he2 : Complex.exp (I * (φm : ℂ)) * Complex.exp (-I * (φm : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : I * (φm : ℂ) + -I * (φm : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc
    (Real.cos θ : ℂ) * Complex.exp (I * (φℓ : ℂ)) *
        ((Real.cos θ : ℂ) * Complex.exp (-I * (φℓ : ℂ))) -
      -(Real.sin θ : ℂ) * Complex.exp (-I * (φm : ℂ)) *
        ((Real.sin θ : ℂ) * Complex.exp (I * (φm : ℂ)))
      = (Real.cos θ : ℂ) ^ 2 * (Complex.exp (I * (φℓ : ℂ)) * Complex.exp (-I * (φℓ : ℂ))) +
        (Real.sin θ : ℂ) ^ 2 * (Complex.exp (I * (φm : ℂ)) * Complex.exp (-I * (φm : ℂ))) := by ring
    _ = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
          rw [he1, he2, mul_one, mul_one]
          push_cast
          ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_num

/-- Unitarity $U(\theta, \phi_\ell, \phi_m)^\dagger U(\theta, \phi_\ell, \phi_m) = 1$. -/
theorem star_mul_paraxialMatrix (θ φℓ φm : ℝ) :
    star (paraxialMatrix θ φℓ φm) * paraxialMatrix θ φℓ φm = 1 := by
  have hc1 : starRingEnd ℂ (Complex.exp (I * (φℓ : ℂ))) = Complex.exp (-I * (φℓ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, conj_ofReal]
  have hc2 : starRingEnd ℂ (Complex.exp (I * (φm : ℂ))) = Complex.exp (-I * (φm : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, conj_ofReal]
  have hc3 : starRingEnd ℂ (Complex.exp (-I * (φℓ : ℂ))) = Complex.exp (I * (φℓ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, conj_ofReal]
    ring_nf
  have hc4 : starRingEnd ℂ (Complex.exp (-I * (φm : ℂ))) = Complex.exp (I * (φm : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, conj_ofReal]
    ring_nf
  have he1 : Complex.exp (-I * (φℓ : ℂ)) * Complex.exp (I * (φℓ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -I * (φℓ : ℂ) + I * (φℓ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have he2 : Complex.exp (-I * (φm : ℂ)) * Complex.exp (I * (φm : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -I * (φm : ℂ) + I * (φm : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [paraxialMatrix, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      star_def, conj_ofReal, map_mul, map_neg, hc1, hc2, hc3, hc4]
  · calc
      (Real.cos θ : ℂ) * Complex.exp (-I * (φℓ : ℂ)) *
          ((Real.cos θ : ℂ) * Complex.exp (I * (φℓ : ℂ))) +
        (Real.sin θ : ℂ) * Complex.exp (-I * (φm : ℂ)) *
          ((Real.sin θ : ℂ) * Complex.exp (I * (φm : ℂ)))
        = (Real.cos θ : ℂ) ^ 2 *
            (Complex.exp (-I * (φℓ : ℂ)) * Complex.exp (I * (φℓ : ℂ))) +
          (Real.sin θ : ℂ) ^ 2 *
            (Complex.exp (-I * (φm : ℂ)) * Complex.exp (I * (φm : ℂ))) := by ring
      _ = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
            rw [he1, he2, mul_one, mul_one]
            push_cast
            ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_num
  · ring
  · ring
  · calc
      -(Real.sin θ : ℂ) * Complex.exp (I * (φm : ℂ)) *
          (-(Real.sin θ : ℂ) * Complex.exp (-I * (φm : ℂ))) +
        (Real.cos θ : ℂ) * Complex.exp (I * (φℓ : ℂ)) *
          ((Real.cos θ : ℂ) * Complex.exp (-I * (φℓ : ℂ)))
        = (Real.sin θ : ℂ) ^ 2 *
            (Complex.exp (-I * (φm : ℂ)) * Complex.exp (I * (φm : ℂ))) +
          (Real.cos θ : ℂ) ^ 2 *
            (Complex.exp (-I * (φℓ : ℂ)) * Complex.exp (I * (φℓ : ℂ))) := by ring
      _ = ((Real.sin θ ^ 2 + Real.cos θ ^ 2 : ℝ) : ℂ) := by
            rw [he1, he2, mul_one, mul_one]
            push_cast
            ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq]; norm_num

/-- `paraxialMatrix θ φℓ φm` belongs to `TauCeti.SU2` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`)
for all real $(\theta, \phi_\ell, \phi_m)$. -/
theorem paraxialMatrix_mem_SU2 (θ φℓ φm : ℝ) :
    paraxialMatrix θ φℓ φm ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, det_paraxialMatrix θ φℓ φm⟩
  rw [Matrix.mem_unitaryGroup_iff']
  exact star_mul_paraxialMatrix θ φℓ φm

/-- Local section $U : \mathbb{R}^{2+1} \to SU(2)$ of the paraxial principal bundle defined by
smooth angle and phase fields $\theta, \phi_\ell, \phi_m : \mathbb{R}^{2+1} \to \mathbb{R}$. -/
noncomputable def paraxialSection (θ φℓ φm : ParaxialBase → ℝ) (r : ParaxialBase) :
    TauCeti.SU2 :=
  ⟨paraxialMatrix (θ r) (φℓ r) (φm r), paraxialMatrix_mem_SU2 (θ r) (φℓ r) (φm r)⟩

@[simp]
theorem coe_paraxialSection (θ φℓ φm : ParaxialBase → ℝ) (r : ParaxialBase) :
    ((paraxialSection θ φℓ φm r : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      paraxialMatrix (θ r) (φℓ r) (φm r) := by
  unfold paraxialSection
  rfl

end Papers.arxiv_2511_05151
