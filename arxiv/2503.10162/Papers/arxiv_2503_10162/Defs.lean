module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana, Hunduma
   Legesse Geleta, "Bounded Composition Operators on Hilbert Space of Complex-Valued Harmonic
   Functions", arXiv:2503.10162 (v1), https://arxiv.org/abs/2503.10162. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Hilbert Space of Complex-Valued Harmonic Functions $H_h^2(\mathbb{D})$

Formalizes the Hilbert space $H_h^2(\mathbb{D})$ of complex-valued harmonic functions
$f(z) = h(z) + \overline{g(z)}$ on the open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$
with square-summable Taylor coefficients, its reproducing kernels $K_\alpha$, its integral means,
the anti-unitary coordinate-swap involution, and bounded composition operators $C_\phi$.

## Main declarations

* `Papers.arxiv_2503_10162.HarmonicHardySpace`: the Hilbert space $H_h^2(\mathbb{D})$, realized
  as $H^2(\mathbb{D}) \oplus \overline{H^2(\mathbb{D})}$ with pointwise complex scalar action
  $c \cdot (h, g) = (c h, \bar{c} g)$ and inner product
  $\langle (h_1, g_1), (h_2, g_2) \rangle = \langle h_1, h_2 \rangle + \langle g_2, g_1 \rangle$.
* `Papers.arxiv_2503_10162.ofPair`, `holoPart`, `antiHoloPart`, `holoCoeff`, `antiHoloCoeff`:
  constructors, projections, and Taylor coefficients of $h$ and $g$.
* `Papers.arxiv_2503_10162.eval`, `eval_smul`: $\mathbb{C}$-linear evaluation
  $f(z) = h(z) + \overline{g(z)}$ on $\mathbb{D}$.
* `Papers.arxiv_2503_10162.norm_sq_eq_tsum`: squared-norm coefficient formula
  $\|f\|^2 = \sum_{n=0}^\infty (|a_n|^2 + |b_n|^2)$.
* `Papers.arxiv_2503_10162.integralMeanSq`: radial $L^2$ integral mean $M_2^2(f, r)$.
* `Papers.arxiv_2503_10162.reproducingKernel`, `inner_reproducingKernel`,
  `norm_reproducingKernel_sq`, `norm_reproducingKernel`: reproducing kernel $K_\alpha$ on
  $H_h^2(\mathbb{D})$ satisfying $\langle K_\alpha, f \rangle = f(\alpha)$.
* `Papers.arxiv_2503_10162.conjugationSwap`: anti-unitary involution $J(h, g) = (g, h)$.
* `Papers.arxiv_2503_10162.compHardySpace`, `compOp`: composition operators $C_\phi$ on
  `TauCeti.HardySpace` and `HarmonicHardySpace` for analytic self-maps
  $\phi : \mathbb{D} \to \mathbb{D}$.

## Source correspondence

In `main.tex` (`arXiv:2503.10162v1`):
- Definition 2.1 (`main.tex:132-137`): `HarmonicHardySpace`, `ofPair`, `eval`, `norm_sq_eq_tsum`.
- Theorem 2.2 (`main.tex:139-145`): `integralMeanSq`, `integralMeanSq_eq_add_re`,
  `tendsto_integralMeanSq`, `tendsto_integralMeanSq_of_antiHoloCoeff_zero`,
  `integralMeanSq_le_two_mul_norm_sq`, `integralMeanSq_basis_zero_sub_zero`,
  `not_forall_integralMeanSq_eq_norm_sq`, `not_forall_tendsto_integralMeanSq_norm_sq`.
- Theorem 2.3 (`main.tex:146-152`): `reproducingKernel`, `eval_reproducingKernel`,
  `inner_reproducingKernel`, `norm_reproducingKernel_sq`, `norm_reproducingKernel`.
- Theorems 2.4–2.6 & Corollary 2.7 (`main.tex:154-195`): `mean_value_circleAverage`,
  `poissonKernel_harmonicOnNhd`, `poissonKernel_nonneg_of_mem_ball`,
  `circleAverage_poissonKernel_eq_one`, `poissonDirichletExtension`,
  `poissonDirichletExtension_spec`, `poissonDirichletExtension_unique`,
  `poissonIntegral_eq_of_harmonicOnNhd`, `herglotzRieszIntegral`,
  `analyticOnNhd_herglotzRieszIntegral`, `re_herglotzRieszIntegral_eq_of_harmonicOnNhd`.

## Formalization notes

In Theorem 2.2 (`main.tex:139-145`), the radial integral mean $M_2^2(f, r)$ satisfies
$M_2^2(f, r) \to \|f\|_{H_h^2(\mathbb{D})}^2 + 2\mathrm{Re}(a_0 b_0)$ as $r \to 1^-$
(`tendsto_integralMeanSq`), differing from $\|f\|_{H_h^2(\mathbb{D})}^2$ by
$2\mathrm{Re}(a_0 b_0)$ because $1$ and $\overline{1}$ are non-orthogonal on $\partial\mathbb{D}$
(`integralMeanSq_basis_zero_sub_zero`, `not_forall_tendsto_integralMeanSq_norm_sq`). When
$b_0 = 0$, $\lim_{r \to 1^-} M_2^2(f, r) = \|f\|_{H_h^2(\mathbb{D})}^2$
(`tendsto_integralMeanSq_of_antiHoloCoeff_zero`), and unconditionally
$M_2^2(f, r) \le 2 \|f\|_{H_h^2(\mathbb{D})}^2$ for $0 \le r < 1$
(`integralMeanSq_le_two_mul_norm_sq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10162

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Carrier Space $H_h^2(\mathbb{D})$ and Coefficient Representation -/

/-- The Hilbert space $H_h^2(\mathbb{D})$ of complex-valued harmonic functions
$f(z) = h(z) + \overline{g(z)}$ on the open unit disc with square-summable Taylor coefficients,
modeled as $H^2(\mathbb{D}) \oplus \overline{H^2(\mathbb{D})}$ with pointwise complex scalar
multiplication $(c f)(z) = c \cdot f(z)$ and Hilbert space inner product
$\langle f_1, f_2 \rangle = \langle h_1, h_2 \rangle_{H^2} + \langle g_2, g_1 \rangle_{H^2}$. -/
structure HarmonicHardySpace : Type where
  /-- The holomorphic component $h \in H^2(\mathbb{D})$ of $f(z) = h(z) + \overline{g(z)}$. -/
  toHolo : TauCeti.HardySpace
  /-- The anti-holomorphic conjugate component $g \in H^2(\mathbb{D})$ of
  $f(z) = h(z) + \overline{g(z)}$. -/
  toAntiHolo : TauCeti.HardySpace

/-- Construct an element of `HarmonicHardySpace` from its holomorphic part `h` and
anti-holomorphic conjugate part `g` (representing `z ↦ h(z) + conj (g(z))`). -/
@[expose] def ofPair (h g : TauCeti.HardySpace) : HarmonicHardySpace :=
  ⟨h, g⟩

/-- The holomorphic component $h \in H^2(\mathbb{D})$ of $f \in H_h^2(\mathbb{D})$. -/
@[expose] def holoPart (f : HarmonicHardySpace) : TauCeti.HardySpace :=
  f.toHolo

/-- The anti-holomorphic conjugate component $g \in H^2(\mathbb{D})$ of
$f \in H_h^2(\mathbb{D})$. -/
@[expose] def antiHoloPart (f : HarmonicHardySpace) : TauCeti.HardySpace :=
  f.toAntiHolo

@[simp]
theorem holoPart_ofPair (h g : TauCeti.HardySpace) : holoPart (ofPair h g) = h := rfl

@[simp]
theorem antiHoloPart_ofPair (h g : TauCeti.HardySpace) : antiHoloPart (ofPair h g) = g := rfl

@[simp]
theorem ofPair_holoPart_antiHoloPart (f : HarmonicHardySpace) :
    ofPair (holoPart f) (antiHoloPart f) = f := by
  cases f; rfl

@[ext]
theorem harmonicHardySpace_ext {f₁ f₂ : HarmonicHardySpace}
    (hh : holoPart f₁ = holoPart f₂) (hg : antiHoloPart f₁ = antiHoloPart f₂) : f₁ = f₂ := by
  cases f₁; cases f₂
  simp only [holoPart, antiHoloPart] at hh hg
  subst hh; subst hg; rfl

/-- Zero element of `HarmonicHardySpace`. -/
instance instZeroHarmonicHardySpace : Zero HarmonicHardySpace where
  zero := ⟨0, 0⟩

/-- Pointwise addition on `HarmonicHardySpace`. -/
instance instAddHarmonicHardySpace : Add HarmonicHardySpace where
  add f₁ f₂ := ⟨f₁.toHolo + f₂.toHolo, f₁.toAntiHolo + f₂.toAntiHolo⟩

/-- Pointwise negation on `HarmonicHardySpace`. -/
instance instNegHarmonicHardySpace : Neg HarmonicHardySpace where
  neg f := ⟨-f.toHolo, -f.toAntiHolo⟩

/-- Pointwise subtraction on `HarmonicHardySpace`. -/
instance instSubHarmonicHardySpace : Sub HarmonicHardySpace where
  sub f₁ f₂ := ⟨f₁.toHolo - f₂.toHolo, f₁.toAntiHolo - f₂.toAntiHolo⟩

/-- Pointwise $\mathbb{C}$-scalar multiplication on `HarmonicHardySpace`:
$c \cdot (h + \overline{g}) = (c h) + \overline{(\overline{c} g)}$. -/
instance instSMulComplexHarmonicHardySpace : SMul ℂ HarmonicHardySpace where
  smul c f := ⟨c • f.toHolo, starRingEnd ℂ c • f.toAntiHolo⟩

/-- Additive commutative group structure on `HarmonicHardySpace`. -/
instance instAddCommGroupHarmonicHardySpace : AddCommGroup HarmonicHardySpace where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f₁ f₂ f₃ := by
    apply harmonicHardySpace_ext <;> exact add_assoc _ _ _
  zero_add f := by
    apply harmonicHardySpace_ext <;> exact zero_add _
  add_zero f := by
    apply harmonicHardySpace_ext <;> exact add_zero _
  neg_add_cancel f := by
    apply harmonicHardySpace_ext <;> exact neg_add_cancel _
  add_comm f₁ f₂ := by
    apply harmonicHardySpace_ext <;> exact add_comm _ _
  sub_eq_add_neg f₁ f₂ := by
    apply harmonicHardySpace_ext <;> exact sub_eq_add_neg _ _

/-- Complex vector space structure on `HarmonicHardySpace`. -/
instance instModuleComplexHarmonicHardySpace : Module ℂ HarmonicHardySpace where
  one_smul f := by
    apply harmonicHardySpace_ext
    · exact one_smul ℂ _
    · change starRingEnd ℂ (1 : ℂ) • f.toAntiHolo = f.toAntiHolo
      rw [map_one, one_smul]
  mul_smul c₁ c₂ f := by
    apply harmonicHardySpace_ext
    · exact mul_smul c₁ c₂ _
    · change starRingEnd ℂ (c₁ * c₂) • f.toAntiHolo =
        starRingEnd ℂ c₁ • (starRingEnd ℂ c₂ • f.toAntiHolo)
      rw [map_mul, mul_smul]
  smul_zero c := by
    apply harmonicHardySpace_ext <;> exact smul_zero _
  smul_add c f₁ f₂ := by
    apply harmonicHardySpace_ext <;> exact smul_add _ _ _
  add_smul c₁ c₂ f := by
    apply harmonicHardySpace_ext
    · exact add_smul c₁ c₂ _
    · change starRingEnd ℂ (c₁ + c₂) • f.toAntiHolo =
        starRingEnd ℂ c₁ • f.toAntiHolo + starRingEnd ℂ c₂ • f.toAntiHolo
      rw [map_add, add_smul]
  zero_smul f := by
    apply harmonicHardySpace_ext
    · exact zero_smul ℂ _
    · change starRingEnd ℂ (0 : ℂ) • f.toAntiHolo = 0
      rw [map_zero, zero_smul]

@[simp]
theorem holoPart_zero : holoPart 0 = 0 := rfl

@[simp]
theorem antiHoloPart_zero : antiHoloPart 0 = 0 := rfl

@[simp]
theorem holoPart_add (f₁ f₂ : HarmonicHardySpace) :
    holoPart (f₁ + f₂) = holoPart f₁ + holoPart f₂ := rfl

@[simp]
theorem antiHoloPart_add (f₁ f₂ : HarmonicHardySpace) :
    antiHoloPart (f₁ + f₂) = antiHoloPart f₁ + antiHoloPart f₂ := rfl

@[simp]
theorem holoPart_neg (f : HarmonicHardySpace) : holoPart (-f) = -holoPart f := rfl

@[simp]
theorem antiHoloPart_neg (f : HarmonicHardySpace) : antiHoloPart (-f) = -antiHoloPart f := rfl

@[simp]
theorem holoPart_sub (f₁ f₂ : HarmonicHardySpace) :
    holoPart (f₁ - f₂) = holoPart f₁ - holoPart f₂ := rfl

@[simp]
theorem antiHoloPart_sub (f₁ f₂ : HarmonicHardySpace) :
    antiHoloPart (f₁ - f₂) = antiHoloPart f₁ - antiHoloPart f₂ := rfl

@[simp]
theorem holoPart_smul (c : ℂ) (f : HarmonicHardySpace) :
    holoPart (c • f) = c • holoPart f := rfl

@[simp]
theorem antiHoloPart_smul (c : ℂ) (f : HarmonicHardySpace) :
    antiHoloPart (c • f) = starRingEnd ℂ c • antiHoloPart f := rfl

@[simp]
theorem ofPair_zero : ofPair 0 0 = (0 : HarmonicHardySpace) := rfl

@[simp]
theorem ofPair_add (h₁ g₁ h₂ g₂ : TauCeti.HardySpace) :
    ofPair h₁ g₁ + ofPair h₂ g₂ = ofPair (h₁ + h₂) (g₁ + g₂) := rfl

@[simp]
theorem ofPair_neg (h g : TauCeti.HardySpace) :
    -ofPair h g = ofPair (-h) (-g) := rfl

@[simp]
theorem ofPair_sub (h₁ g₁ h₂ g₂ : TauCeti.HardySpace) :
    ofPair h₁ g₁ - ofPair h₂ g₂ = ofPair (h₁ - h₂) (g₁ - g₂) := rfl

@[simp]
theorem ofPair_smul (c : ℂ) (h g : TauCeti.HardySpace) :
    c • ofPair h g = ofPair (c • h) (starRingEnd ℂ c • g) := rfl

/-- Canonical `InnerProductSpace.Core` structure on `HarmonicHardySpace`. -/
@[expose, instance_reducible]
def harmonicHardyCore : InnerProductSpace.Core ℂ HarmonicHardySpace where
  inner f₁ f₂ := ⟪f₁.toHolo, f₂.toHolo⟫_ℂ + ⟪f₂.toAntiHolo, f₁.toAntiHolo⟫_ℂ
  conj_inner_symm f₁ f₂ := by
    rw [map_add, inner_conj_symm, inner_conj_symm]
  re_inner_nonneg f := by
    rw [map_add, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f.toHolo,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f.toAntiHolo]
    positivity
  add_left f₁ f₂ f₃ := by
    change ⟪f₁.toHolo + f₂.toHolo, f₃.toHolo⟫_ℂ +
        ⟪f₃.toAntiHolo, f₁.toAntiHolo + f₂.toAntiHolo⟫_ℂ =
      (⟪f₁.toHolo, f₃.toHolo⟫_ℂ + ⟪f₃.toAntiHolo, f₁.toAntiHolo⟫_ℂ) +
        (⟪f₂.toHolo, f₃.toHolo⟫_ℂ + ⟪f₃.toAntiHolo, f₂.toAntiHolo⟫_ℂ)
    rw [inner_add_left, inner_add_right]
    ring
  smul_left f₁ f₂ c := by
    change ⟪c • f₁.toHolo, f₂.toHolo⟫_ℂ +
        ⟪f₂.toAntiHolo, starRingEnd ℂ c • f₁.toAntiHolo⟫_ℂ =
      starRingEnd ℂ c * (⟪f₁.toHolo, f₂.toHolo⟫_ℂ + ⟪f₂.toAntiHolo, f₁.toAntiHolo⟫_ℂ)
    rw [inner_smul_left, inner_smul_right]
    ring
  definite f hf := by
    have hre : RCLike.re (⟪f.toHolo, f.toHolo⟫_ℂ + ⟪f.toAntiHolo, f.toAntiHolo⟫_ℂ) = 0 := by
      rw [hf, map_zero]
    rw [map_add, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f.toHolo,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f.toAntiHolo] at hre
    have h1 : ‖f.toHolo‖ = 0 := by nlinarith [norm_nonneg f.toHolo, norm_nonneg f.toAntiHolo]
    have h2 : ‖f.toAntiHolo‖ = 0 := by nlinarith [norm_nonneg f.toHolo, norm_nonneg f.toAntiHolo]
    apply harmonicHardySpace_ext
    · exact norm_eq_zero.mp h1
    · exact norm_eq_zero.mp h2

/-- Normed additive commutative group structure on `HarmonicHardySpace`. -/
instance instNormedAddCommGroupHarmonicHardySpace :
    NormedAddCommGroup HarmonicHardySpace :=
  harmonicHardyCore.toNormedAddCommGroup

/-- Complex inner product space structure on `HarmonicHardySpace`. -/
instance instInnerProductSpaceHarmonicHardySpace :
    InnerProductSpace ℂ HarmonicHardySpace :=
  InnerProductSpace.ofCore harmonicHardyCore.toCore

/-- Complex inner product on `HarmonicHardySpace` decomposes as
`⟪h₁, h₂⟫_ℂ + ⟪g₂, g₁⟫_ℂ`. -/
theorem inner_eq (f₁ f₂ : HarmonicHardySpace) :
    ⟪f₁, f₂⟫_ℂ = ⟪holoPart f₁, holoPart f₂⟫_ℂ + ⟪antiHoloPart f₂, antiHoloPart f₁⟫_ℂ := rfl

/-- Squared norm on `HarmonicHardySpace` decomposes orthogonally as `‖h‖ ^ 2 + ‖g‖ ^ 2`. -/
@[simp]
theorem norm_sq_eq (f : HarmonicHardySpace) :
    ‖f‖ ^ 2 = ‖holoPart f‖ ^ 2 + ‖antiHoloPart f‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq, map_add,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (holoPart f),
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (antiHoloPart f)]

private def harmonicHardyToProdL2 :
    HarmonicHardySpace ≃ᵢ WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) where
  toFun f := WithLp.toLp 2 (holoPart f, antiHoloPart f)
  invFun p := ofPair (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv f := ofPair_holoPart_antiHoloPart f
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun f₁ f₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 (holoPart f₁, antiHoloPart f₁) -
        WithLp.toLp 2 (holoPart f₂, antiHoloPart f₂)‖ ^ 2 = ‖f₁ - f₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_eq]
      simp [holoPart_sub, antiHoloPart_sub]
    have hA := norm_nonneg (WithLp.toLp 2 (holoPart f₁, antiHoloPart f₁) -
      WithLp.toLp 2 (holoPart f₂, antiHoloPart f₂))
    have hB := norm_nonneg (f₁ - f₂)
    exact (sq_eq_sq₀ hA hB).mp hsq

/-- `HarmonicHardySpace` is a complete metric space (Hilbert space). -/
instance instCompleteSpaceHarmonicHardySpace : CompleteSpace HarmonicHardySpace :=
  harmonicHardyToProdL2.completeSpace_iff.mpr inferInstance

/-- The `n`-th Taylor coefficient $a_n$ of the holomorphic component $h$. -/
def holoCoeff (f : HarmonicHardySpace) (n : ℕ) : ℂ :=
  TauCeti.hardyBasis.repr (holoPart f) n

/-- The `n`-th Taylor coefficient $b_n$ of the anti-holomorphic conjugate component $g$. -/
def antiHoloCoeff (f : HarmonicHardySpace) (n : ℕ) : ℂ :=
  TauCeti.hardyBasis.repr (antiHoloPart f) n

theorem holoCoeff_def (f : HarmonicHardySpace) (n : ℕ) :
    holoCoeff f n = TauCeti.hardyBasis.repr (holoPart f) n := by
  simp only [holoCoeff]

theorem antiHoloCoeff_def (f : HarmonicHardySpace) (n : ℕ) :
    antiHoloCoeff f n = TauCeti.hardyBasis.repr (antiHoloPart f) n := by
  simp only [antiHoloCoeff]

@[simp]
theorem holoCoeff_ofPair (h g : TauCeti.HardySpace) (n : ℕ) :
    holoCoeff (ofPair h g) n = TauCeti.hardyBasis.repr h n := by
  simp only [holoCoeff_def, holoPart_ofPair]

@[simp]
theorem antiHoloCoeff_ofPair (h g : TauCeti.HardySpace) (n : ℕ) :
    antiHoloCoeff (ofPair h g) n = TauCeti.hardyBasis.repr g n := by
  simp only [antiHoloCoeff_def, antiHoloPart_ofPair]

/-- Pointwise evaluation $f(z) = h(z) + \overline{g(z)}$ on the open unit disc. -/
def eval (f : HarmonicHardySpace) (z : ℂ) : ℂ :=
  (holoPart f).diskFunction z + starRingEnd ℂ ((antiHoloPart f).diskFunction z)

theorem eval_def (f : HarmonicHardySpace) (z : ℂ) :
    eval f z = (holoPart f).diskFunction z + starRingEnd ℂ ((antiHoloPart f).diskFunction z) := by
  simp only [eval]

@[simp]
theorem eval_ofPair (h g : TauCeti.HardySpace) (z : ℂ) :
    eval (ofPair h g) z = h.diskFunction z + starRingEnd ℂ (g.diskFunction z) := by
  simp only [eval_def, holoPart_ofPair, antiHoloPart_ofPair]

@[simp]
theorem eval_zero (z : ℂ) : eval 0 z = 0 := by
  rw [← ofPair_zero, eval_ofPair]
  simp

theorem eval_add (f₁ f₂ : HarmonicHardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval (f₁ + f₂) z = eval f₁ z + eval f₂ z := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [eval_def, holoPart_add, antiHoloPart_add]
  rw [(holoPart f₁).diskFunction_add _ hz', (antiHoloPart f₁).diskFunction_add _ hz', map_add]
  ring

@[simp]
theorem eval_smul (c : ℂ) (f : HarmonicHardySpace) (z : ℂ) :
    eval (c • f) z = c * eval f z := by
  simp only [eval_def, holoPart_smul, antiHoloPart_smul]
  rw [(holoPart f).diskFunction_smul c, (antiHoloPart f).diskFunction_smul (starRingEnd ℂ c),
    map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Definition 2.1: Squared norm in $H_h^2(\mathbb{D})$ equals
$\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2)$. -/
theorem norm_sq_eq_tsum (f : HarmonicHardySpace) :
    ‖f‖ ^ 2 = ∑' n : ℕ, (‖holoCoeff f n‖ ^ 2 + ‖antiHoloCoeff f n‖ ^ 2) := by
  have h1 : Summable fun n : ℕ ↦ ‖holoCoeff f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, holoCoeff_def] using
      (lp.memℓp (TauCeti.hardyBasis.repr (holoPart f))).summable (by norm_num)
  have h2 : Summable fun n : ℕ ↦ ‖antiHoloCoeff f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, antiHoloCoeff_def] using
      (lp.memℓp (TauCeti.hardyBasis.repr (antiHoloPart f))).summable (by norm_num)
  have hn1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr (holoPart f))
  have hn2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (TauCeti.hardyBasis.repr (antiHoloPart f))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hn1 hn2
  simp_rw [← holoCoeff_def] at hn1
  simp_rw [← antiHoloCoeff_def] at hn2
  rw [norm_sq_eq, hn1, hn2, ← h1.tsum_add h2]

/-- Every element `eval f` of $H_h^2(\mathbb{D})$ is harmonic on the open unit disc. -/
theorem harmonicOnNhd_eval (f : HarmonicHardySpace) :
    InnerProductSpace.HarmonicOnNhd (eval f) (Metric.ball (0 : ℂ) 1) := by
  have hh : InnerProductSpace.HarmonicOnNhd (holoPart f).diskFunction (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ ((holoPart f).analyticOnNhd_diskFunction z hz).harmonicAt
  have hg : InnerProductSpace.HarmonicOnNhd (antiHoloPart f).diskFunction
      (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ ((antiHoloPart f).analyticOnNhd_diskFunction z hz).harmonicAt
  have hgc : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ starRingEnd ℂ ((antiHoloPart f).diskFunction z)) (Metric.ball (0 : ℂ) 1) :=
    (InnerProductSpace.harmonicOnNhd_comp_CLE_iff Complex.conjCLE).mpr hg
  exact hh.add hgc

/-- Pointwise growth bound $|f(z)| \le \sqrt{2}(1 - |z|^2)^{-1/2} \|f\|$ on $\mathbb{D}$. -/
theorem norm_eval_le (f : HarmonicHardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖eval f z‖ ≤ Real.sqrt 2 * (‖f‖ / Real.sqrt (1 - ‖z‖ ^ 2)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hh := (holoPart f).norm_diskFunction_le hz1
  have hg := (antiHoloPart f).norm_diskFunction_le hz1
  have hsum_le : ‖holoPart f‖ + ‖antiHoloPart f‖ ≤ Real.sqrt 2 * ‖f‖ := by
    have hsq : (‖holoPart f‖ + ‖antiHoloPart f‖) ^ 2 ≤ (Real.sqrt 2 * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_eq]
      nlinarith [sq_nonneg (‖holoPart f‖ - ‖antiHoloPart f‖)]
    have hA : 0 ≤ ‖holoPart f‖ + ‖antiHoloPart f‖ := by positivity
    have hB : 0 ≤ Real.sqrt 2 * ‖f‖ := by positivity
    nlinarith [sq_nonneg (Real.sqrt 2 * ‖f‖ - (‖holoPart f‖ + ‖antiHoloPart f‖))]
  calc ‖eval f z‖
      ≤ ‖(holoPart f).diskFunction z‖ + ‖starRingEnd ℂ ((antiHoloPart f).diskFunction z)‖ :=
        norm_add_le _ _
    _ = ‖(holoPart f).diskFunction z‖ + ‖(antiHoloPart f).diskFunction z‖ := by
        rw [Complex.norm_conj]
    _ ≤ ‖holoPart f‖ / Real.sqrt (1 - ‖z‖ ^ 2) +
          ‖antiHoloPart f‖ / Real.sqrt (1 - ‖z‖ ^ 2) := add_le_add hh hg
    _ = (‖holoPart f‖ + ‖antiHoloPart f‖) / Real.sqrt (1 - ‖z‖ ^ 2) := (add_div _ _ _).symm
    _ ≤ (Real.sqrt 2 * ‖f‖) / Real.sqrt (1 - ‖z‖ ^ 2) :=
        div_le_div_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * (‖f‖ / Real.sqrt (1 - ‖z‖ ^ 2)) := mul_div_assoc _ _ _

/-! ### 2. Integral Means, Reproducing Kernels, and Swap Involution (Section 2) -/

private lemma circleAverage_diskFunction_le_norm_sq (x : TauCeti.HardySpace) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r ≤ ‖x‖ ^ 2 := by
  have hrad : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 s =
        Complex.DiskHardySpace.radialMean 2 x.diskFunction s := by
    intro s _
    rw [Complex.DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
    have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 s
    simp only [add_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    dsimp only
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, Real.rpow_two]
  have hmono : MonotoneOn
      (fun s ↦ Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 s)
      (Set.Ico 0 1) := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    dsimp only
    rw [hrad s₁ hs₁, hrad s₂ hs₂]
    exact Complex.DiskHardySpace.radialMean_mono zero_lt_two
      x.differentiableOn_diskFunction hs₁.1 hs₁₂ hs₂.2
  refine ge_of_tendsto x.tendsto_circleAverage_norm_sq_diskFunction ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
  exact hmono ⟨hr0, hr1⟩ ⟨le_trans hr0 hs.1.le, hs.2⟩ hs.1.le

/-- Theorem 2.2: The radial $L^2$ integral mean
$M_2^2(f, r) = \frac{1}{2\pi} \int_{-\pi}^{\pi} |f(re^{i\theta})|^2 \, d\theta$. -/
def integralMeanSq (f : HarmonicHardySpace) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, ‖eval f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2

theorem integralMeanSq_def (f : HarmonicHardySpace) (r : ℝ) :
    integralMeanSq f r = (2 * Real.pi)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, ‖eval f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
  simp only [integralMeanSq]

/-- Integral mean $M_2^2(f, r)$ rewritten via `Real.circleAverage`. -/
theorem integralMeanSq_eq_circleAverage (f : HarmonicHardySpace) (r : ℝ) :
    integralMeanSq f r = Real.circleAverage (fun w ↦ ‖eval f w‖ ^ 2) 0 r := by
  have hper : Function.Periodic
      (fun θ : ℝ ↦ ‖eval f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
      (2 * Real.pi) := fun θ ↦ by
    dsimp only
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hint := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hint
  rw [integralMeanSq_def, Real.circleAverage_def, hint, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [zero_add, circleMap, mul_comm Complex.I (θ : ℂ)]

/-- Uniform upper bound $M_2^2(f, r) \le 2 \|f\|_{H_h^2(\mathbb{D})}^2$ for $0 \le r < 1$. -/
theorem integralMeanSq_le_two_mul_norm_sq (f : HarmonicHardySpace) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    integralMeanSq f r ≤ 2 * ‖f‖ ^ 2 := by
  rw [integralMeanSq_eq_circleAverage]
  have hpt : ∀ w ∈ Metric.sphere (0 : ℂ) |r|,
      ‖eval f w‖ ^ 2 ≤
        2 * (‖(holoPart f).diskFunction w‖ ^ 2 + ‖(antiHoloPart f).diskFunction w‖ ^ 2) := by
    intro w _
    have h1 : ‖eval f w‖ ≤
        ‖(holoPart f).diskFunction w‖ + ‖(antiHoloPart f).diskFunction w‖ := by
      simpa [eval_def, Complex.norm_conj] using
        norm_add_le ((holoPart f).diskFunction w)
          (starRingEnd ℂ ((antiHoloPart f).diskFunction w))
    nlinarith [norm_nonneg (eval f w), norm_nonneg ((holoPart f).diskFunction w),
      norm_nonneg ((antiHoloPart f).diskFunction w),
      sq_nonneg (‖(holoPart f).diskFunction w‖ - ‖(antiHoloPart f).diskFunction w‖)]
  have hcont_h : ContinuousOn (fun w ↦ ‖(holoPart f).diskFunction w‖ ^ 2)
      (Metric.sphere (0 : ℂ) |r|) :=
    (((holoPart f).analyticOnNhd_diskFunction.continuousOn.mono
      (Metric.sphere_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1))).norm).pow 2
  have hcont_g : ContinuousOn (fun w ↦ ‖(antiHoloPart f).diskFunction w‖ ^ 2)
      (Metric.sphere (0 : ℂ) |r|) :=
    (((antiHoloPart f).analyticOnNhd_diskFunction.continuousOn.mono
      (Metric.sphere_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1))).norm).pow 2
  have hcont_f : ContinuousOn (fun w ↦ ‖eval f w‖ ^ 2) (Metric.sphere (0 : ℂ) |r|) :=
    (((harmonicOnNhd_eval f).continuousOn.mono
      (Metric.sphere_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1))).norm).pow 2
  have havg_le : Real.circleAverage (fun w ↦ ‖eval f w‖ ^ 2) 0 r ≤
      Real.circleAverage (fun w ↦
        2 * (‖(holoPart f).diskFunction w‖ ^ 2 + ‖(antiHoloPart f).diskFunction w‖ ^ 2)) 0 r :=
    Real.circleAverage_mono hcont_f.circleIntegrable'
      ((hcont_h.add hcont_g).const_mul 2).circleIntegrable' hpt
  have havg_eq : Real.circleAverage (fun w ↦
      2 * (‖(holoPart f).diskFunction w‖ ^ 2 + ‖(antiHoloPart f).diskFunction w‖ ^ 2)) 0 r =
      2 * (Real.circleAverage (fun w ↦ ‖(holoPart f).diskFunction w‖ ^ 2) 0 r +
        Real.circleAverage (fun w ↦ ‖(antiHoloPart f).diskFunction w‖ ^ 2) 0 r) := by
    rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hcont_h.circleIntegrable' hcont_g.circleIntegrable',
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [norm_sq_eq]
  linarith [havg_le, havg_eq,
    circleAverage_diskFunction_le_norm_sq (holoPart f) hr0 hr1,
    circleAverage_diskFunction_le_norm_sq (antiHoloPart f) hr0 hr1]

/-- Counterexample to the unguarded norm-vs-integral-mean identity in Theorem 2.2
(`main.tex:139-145`) and Theorem 3.6 (`main.tex:374`): for $f = (1, -1)$,
$\|f\|_{H_h^2(\mathbb{D})}^2 = 2$ while $M_2^2(f, r) = 0$ for every $r \in \mathbb{R}$. -/
theorem integralMeanSq_basis_zero_sub_zero (r : ℝ) :
    ‖ofPair (TauCeti.hardyBasis 0) (-TauCeti.hardyBasis 0)‖ ^ 2 = 2 ∧
      integralMeanSq (ofPair (TauCeti.hardyBasis 0) (-TauCeti.hardyBasis 0)) r = 0 := by
  refine ⟨?_, ?_⟩
  · simp [norm_sq_eq, TauCeti.hardyBasis.orthonormal.1 0]
    norm_num
  · rw [integralMeanSq_def]
    have heval0 : ∀ w : ℂ, eval (ofPair (TauCeti.hardyBasis 0) (-TauCeti.hardyBasis 0)) w = 0 := by
      intro w
      rw [eval_ofPair,
        show -TauCeti.hardyBasis 0 = (-1 : ℂ) • TauCeti.hardyBasis 0 by simp,
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis]
      simp
    simp [heval0]

private lemma diskFunction_at_zero_eq_repr (x : TauCeti.HardySpace) :
    x.diskFunction 0 = TauCeti.hardyBasis.repr x 0 := by
  rw [TauCeti.HardySpace.diskFunction_def, tsum_eq_single 0]
  · simp [TauCeti.hardyBasis_repr]
  · intro n hn
    simp [zero_pow hn]

/-- Exact radial $L^2$ integral mean formula for $f = h + \overline{g} \in H_h^2(\mathbb{D})$ and
$0 \le r < 1$: $M_2^2(f, r) = M_2^2(h, r) + M_2^2(g, r) + 2\,\mathrm{Re}(a_0 b_0)$. -/
theorem integralMeanSq_eq_add_re (f : HarmonicHardySpace) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    integralMeanSq f r =
      Real.circleAverage (fun w ↦ ‖(holoPart f).diskFunction w‖ ^ 2) 0 r +
        Real.circleAverage (fun w ↦ ‖(antiHoloPart f).diskFunction w‖ ^ 2) 0 r +
        2 * (holoCoeff f 0 * antiHoloCoeff f 0).re := by
  rw [integralMeanSq_eq_circleAverage]
  have hsub_cl : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1)
  have hsub_sph : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.sphere_subset_ball (by rw [abs_of_nonneg hr0]; exact hr1)
  have hpt : ∀ w : ℂ, ‖eval f w‖ ^ 2 =
      ‖(holoPart f).diskFunction w‖ ^ 2 + ‖(antiHoloPart f).diskFunction w‖ ^ 2 +
        2 * ((holoPart f).diskFunction w * (antiHoloPart f).diskFunction w).re := fun w ↦ by
    rw [eval_def]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.mul_re]
    ring
  have hcont_h : ContinuousOn (fun w ↦ ‖(holoPart f).diskFunction w‖ ^ 2)
      (Metric.sphere (0 : ℂ) |r|) :=
    (((holoPart f).analyticOnNhd_diskFunction.continuousOn.mono hsub_sph).norm).pow 2
  have hcont_g : ContinuousOn (fun w ↦ ‖(antiHoloPart f).diskFunction w‖ ^ 2)
      (Metric.sphere (0 : ℂ) |r|) :=
    (((antiHoloPart f).analyticOnNhd_diskFunction.continuousOn.mono hsub_sph).norm).pow 2
  have hprod_an : AnalyticOnNhd ℂ
      (fun w ↦ (holoPart f).diskFunction w * (antiHoloPart f).diskFunction w)
      (Metric.ball (0 : ℂ) 1) :=
    (holoPart f).analyticOnNhd_diskFunction.mul (antiHoloPart f).analyticOnNhd_diskFunction
  have hre_harm : InnerProductSpace.HarmonicOnNhd
      (fun w ↦ ((holoPart f).diskFunction w * (antiHoloPart f).diskFunction w).re)
      (Metric.closedBall (0 : ℂ) |r|) :=
    fun w hw ↦ (hprod_an w (hsub_cl hw)).harmonicAt_re
  have hcont_re : ContinuousOn
      (fun w ↦ 2 * ((holoPart f).diskFunction w * (antiHoloPart f).diskFunction w).re)
      (Metric.sphere (0 : ℂ) |r|) :=
    (hre_harm.continuousOn.mono Metric.sphere_subset_closedBall).const_mul 2
  have havg_split :
      Real.circleAverage (fun w ↦ ‖eval f w‖ ^ 2) 0 r =
        Real.circleAverage (fun w ↦ ‖(holoPart f).diskFunction w‖ ^ 2) 0 r +
          Real.circleAverage (fun w ↦ ‖(antiHoloPart f).diskFunction w‖ ^ 2) 0 r +
          2 * Real.circleAverage
            (fun w ↦ ((holoPart f).diskFunction w * (antiHoloPart f).diskFunction w).re) 0 r := by
    have hcongr : Real.circleAverage (fun w ↦ ‖eval f w‖ ^ 2) 0 r =
        Real.circleAverage (fun w ↦
          (‖(holoPart f).diskFunction w‖ ^ 2 + ‖(antiHoloPart f).diskFunction w‖ ^ 2) +
            2 * ((holoPart f).diskFunction w * (antiHoloPart f).diskFunction w).re) 0 r :=
      Real.circleAverage_congr_sphere fun w _ ↦ hpt w
    rw [hcongr, Real.circleAverage_def,
      intervalIntegral.integral_add
        (f := fun θ ↦ ‖(holoPart f).diskFunction (circleMap 0 r θ)‖ ^ 2 +
          ‖(antiHoloPart f).diskFunction (circleMap 0 r θ)‖ ^ 2)
        (g := fun θ ↦ 2 * ((holoPart f).diskFunction (circleMap 0 r θ) *
          (antiHoloPart f).diskFunction (circleMap 0 r θ)).re)
        (IntervalIntegrable.add hcont_h.circleIntegrable' hcont_g.circleIntegrable')
        hcont_re.circleIntegrable',
      intervalIntegral.integral_add hcont_h.circleIntegrable' hcont_g.circleIntegrable',
      intervalIntegral.integral_const_mul 2]
    simp only [Real.circleAverage_def, smul_eq_mul]
    ring
  rw [havg_split, hre_harm.circleAverage_eq, diskFunction_at_zero_eq_repr,
    diskFunction_at_zero_eq_repr, holoCoeff_def, antiHoloCoeff_def]

/-- Sharp radial limit for Theorem 2.2 (`main.tex:139-145`):
$\lim_{r \to 1^-} M_2^2(f, r) = \|f\|_{H_h^2(\mathbb{D})}^2 + 2\,\mathrm{Re}(a_0 b_0)$. -/
theorem tendsto_integralMeanSq (f : HarmonicHardySpace) :
    Tendsto (integralMeanSq f) (𝓝[<] (1 : ℝ))
      (𝓝 (‖f‖ ^ 2 + 2 * (holoCoeff f 0 * antiHoloCoeff f 0).re)) := by
  have htend := (((holoPart f).tendsto_circleAverage_norm_sq_diskFunction.add
    (antiHoloPart f).tendsto_circleAverage_norm_sq_diskFunction).add
    (tendsto_const_nhds (x := 2 * (holoCoeff f 0 * antiHoloCoeff f 0).re)))
  rw [← norm_sq_eq f] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (integralMeanSq_eq_add_re f hr.1.le hr.2).symm

/-- Repaired Theorem 2.2 under the standard normalization $b_0 = g(0) = 0$:
$\lim_{r \to 1^-} M_2^2(f, r) = \|f\|_{H_h^2(\mathbb{D})}^2$. -/
theorem tendsto_integralMeanSq_of_antiHoloCoeff_zero (f : HarmonicHardySpace)
    (hg0 : antiHoloCoeff f 0 = 0) :
    Tendsto (integralMeanSq f) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ 2)) := by
  simpa [hg0] using tendsto_integralMeanSq f

/-- Explicit negation of the unguarded radial-norm equality in Theorem 2.2
(`main.tex:139-145`) at any fixed $0 \le r < 1$. -/
theorem not_forall_integralMeanSq_eq_norm_sq :
    ¬ ∀ (f : HarmonicHardySpace) {r : ℝ}, 0 ≤ r → r < 1 → integralMeanSq f r = ‖f‖ ^ 2 := by
  intro hall
  have h0 := integralMeanSq_basis_zero_sub_zero 0
  have heq := hall (ofPair (TauCeti.hardyBasis 0) (-TauCeti.hardyBasis 0)) le_rfl zero_lt_one
  linarith [h0.1, h0.2]

/-- Explicit negation of the unguarded radial-limit norm equality in Theorem 2.2
(`main.tex:139-145`) and Theorem 3.6 (`main.tex:374`). -/
theorem not_forall_tendsto_integralMeanSq_norm_sq :
    ¬ ∀ f : HarmonicHardySpace, Tendsto (integralMeanSq f) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ 2)) := by
  intro hall
  let f₀ := ofPair (TauCeti.hardyBasis 0) (-TauCeti.hardyBasis 0)
  have ht1 := hall f₀
  have ht0 : Tendsto (integralMeanSq f₀) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr fun r ↦ (integralMeanSq_basis_zero_sub_zero r).2.symm
  have heq : ‖f₀‖ ^ 2 = 0 := tendsto_nhds_unique ht1 ht0
  linarith [(integralMeanSq_basis_zero_sub_zero 0).1]

/-- Theorem 2.3: Reproducing kernel
$K_\alpha(z) = (1 - \bar{\alpha}z)^{-1} + (1 - \alpha\bar{z})^{-1}$ for
$\alpha \in \mathbb{D}$. -/
def reproducingKernel (w : Metric.ball (0 : ℂ) 1) : HarmonicHardySpace :=
  ofPair (TauCeti.HardySpace.reproducingKernel w) (TauCeti.HardySpace.reproducingKernel w)

theorem reproducingKernel_def (w : Metric.ball (0 : ℂ) 1) :
    reproducingKernel w =
      ofPair (TauCeti.HardySpace.reproducingKernel w) (TauCeti.HardySpace.reproducingKernel w) := by
  simp only [reproducingKernel]

@[simp]
theorem holoPart_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    holoPart (reproducingKernel w) = TauCeti.HardySpace.reproducingKernel w := by
  rw [reproducingKernel_def, holoPart_ofPair]

@[simp]
theorem antiHoloPart_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    antiHoloPart (reproducingKernel w) = TauCeti.HardySpace.reproducingKernel w := by
  rw [reproducingKernel_def, antiHoloPart_ofPair]

/-- Explicit formula
$K_\alpha(z) = (1 - \bar{\alpha} z)^{-1} + (1 - \alpha \bar{z})^{-1}$ on $\mathbb{D}$. -/
theorem eval_reproducingKernel (w : Metric.ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval (reproducingKernel w) z =
      (1 - starRingEnd ℂ (w : ℂ) * z)⁻¹ + (1 - (w : ℂ) * starRingEnd ℂ z)⁻¹ := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [reproducingKernel_def, eval_ofPair,
    TauCeti.HardySpace.diskFunction_reproducingKernel (w := w) hz']
  congr 1
  rw [map_inv₀, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Theorem 2.3: Reproducing property $\langle K_\alpha, f \rangle = f(\alpha)$ on
$H_h^2(\mathbb{D})$ (conjugate-linear in the first inner-product argument). -/
theorem inner_reproducingKernel (w : Metric.ball (0 : ℂ) 1) (f : HarmonicHardySpace) :
    ⟪reproducingKernel w, f⟫_ℂ = eval f w := by
  simp only [inner_eq, holoPart_reproducingKernel, antiHoloPart_reproducingKernel, eval_def]
  rw [TauCeti.HardySpace.inner_reproducingKernel (w := w) (holoPart f),
    ← inner_conj_symm (antiHoloPart f) (TauCeti.HardySpace.reproducingKernel w),
    TauCeti.HardySpace.inner_reproducingKernel (w := w) (antiHoloPart f)]

/-- Squared norm of $K_\alpha$: $\|K_\alpha\|_{H_h^2(\mathbb{D})}^2 = \frac{2}{1 - |\alpha|^2}$. -/
theorem norm_reproducingKernel_sq (w : Metric.ball (0 : ℂ) 1) :
    ‖reproducingKernel w‖ ^ 2 = 2 / (1 - ‖(w : ℂ)‖ ^ 2) := by
  simp only [norm_sq_eq, holoPart_reproducingKernel, antiHoloPart_reproducingKernel]
  rw [TauCeti.HardySpace.norm_reproducingKernel_sq]
  ring

/-- Norm of $K_\alpha$:
$\|K_\alpha\|_{H_h^2(\mathbb{D})} = \frac{\sqrt{2}}{\sqrt{1 - |\alpha|^2}}$. -/
theorem norm_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    ‖reproducingKernel w‖ = Real.sqrt 2 / Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) := by
  have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  have h1w : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  have hsq : ‖reproducingKernel w‖ ^ 2 = (Real.sqrt 2 / Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2)) ^ 2 := by
    rw [norm_reproducingKernel_sq, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h1w.le]
  have hA := norm_nonneg (reproducingKernel w)
  have hB : 0 ≤ Real.sqrt 2 / Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) := by positivity
  nlinarith [sq_nonneg (Real.sqrt 2 / Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) - ‖reproducingKernel w‖)]

/-- Anti-unitary coordinate-swap involution $J(h, g) = (g, h)$ (representing
$f \mapsto \overline{f}$). -/
def conjugationSwap : HarmonicHardySpace ≃ₗᵢ⋆[ℂ] HarmonicHardySpace where
  toFun f := ofPair (antiHoloPart f) (holoPart f)
  invFun f := ofPair (antiHoloPart f) (holoPart f)
  left_inv f := by
    apply harmonicHardySpace_ext <;> simp
  right_inv f := by
    apply harmonicHardySpace_ext <;> simp
  map_add' f₁ f₂ := by
    apply harmonicHardySpace_ext <;> simp
  map_smul' c f := by
    apply harmonicHardySpace_ext <;> simp
  norm_map' f := by
    change ‖ofPair (antiHoloPart f) (holoPart f)‖ = ‖f‖
    have hsq : ‖ofPair (antiHoloPart f) (holoPart f)‖ ^ 2 = ‖f‖ ^ 2 := by
      simp only [norm_sq_eq, holoPart_ofPair, antiHoloPart_ofPair]
      ring
    have hA := norm_nonneg (ofPair (antiHoloPart f) (holoPart f))
    have hB := norm_nonneg f
    nlinarith [sq_nonneg (‖f‖ - ‖ofPair (antiHoloPart f) (holoPart f)‖)]

theorem conjugationSwap_apply (f : HarmonicHardySpace) :
    conjugationSwap f = ofPair (antiHoloPart f) (holoPart f) := by
  simp only [conjugationSwap, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]

@[simp]
theorem conjugationSwap_ofPair (h g : TauCeti.HardySpace) :
    conjugationSwap (ofPair h g) = ofPair g h := by
  rw [conjugationSwap_apply, holoPart_ofPair, antiHoloPart_ofPair]

@[simp]
theorem holoPart_conjugationSwap (f : HarmonicHardySpace) :
    holoPart (conjugationSwap f) = antiHoloPart f := by
  rw [conjugationSwap_apply, holoPart_ofPair]

@[simp]
theorem antiHoloPart_conjugationSwap (f : HarmonicHardySpace) :
    antiHoloPart (conjugationSwap f) = holoPart f := by
  rw [conjugationSwap_apply, antiHoloPart_ofPair]

@[simp]
theorem conjugationSwap_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    conjugationSwap (reproducingKernel w) = reproducingKernel w := by
  rw [reproducingKernel_def, conjugationSwap_ofPair]

@[simp]
theorem eval_conjugationSwap (f : HarmonicHardySpace) (z : ℂ) :
    eval (conjugationSwap f) z = starRingEnd ℂ (eval f z) := by
  rw [eval_def, holoPart_conjugationSwap, antiHoloPart_conjugationSwap, eval_def, map_add,
    RingHomCompTriple.comp_apply, RingHom.id_apply, add_comm]

/-- `conjugationSwap` is an anti-unitary involution:
$\langle J f_1, J f_2 \rangle = \langle f_2, f_1 \rangle$. -/
theorem inner_conjugationSwap (f₁ f₂ : HarmonicHardySpace) :
    ⟪conjugationSwap f₁, conjugationSwap f₂⟫_ℂ = ⟪f₂, f₁⟫_ℂ := by
  simp only [inner_eq, holoPart_conjugationSwap, antiHoloPart_conjugationSwap]
  ring

/-! ### 3. Preliminaries on Mean-Value Property and Poisson Kernel (Section 2) -/

/-- Theorem 2.4 (Mean-Value Theorem): circle average of a harmonic function equals its center
value. -/
theorem mean_value_circleAverage {u : ℂ → ℝ} {a : ℂ} {r : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall a |r|)) :
    Real.circleAverage u a r = u a :=
  hu.circleAverage_eq

/-- Theorem 2.5 (i): For a boundary point $\zeta \in \partial\mathbb{D}$, the Poisson kernel
$z \mapsto P_z(\zeta) = \frac{1 - |z|^2}{|\zeta - z|^2}$ is harmonic on $\mathbb{D}$. -/
theorem poissonKernel_harmonicOnNhd {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ poissonKernel 0 z ζ) (Metric.ball (0 : ℂ) 1) := by
  have heq : (fun z ↦ poissonKernel 0 z ζ) =
      Complex.reCLM ∘ (fun z ↦ herglotzRieszKernel 0 z ζ) := by
    ext z
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    rfl
  rw [heq]
  refine InnerProductSpace.HarmonicOnNhd.comp_CLM ?_ Complex.reCLM
  intro z hz
  have hsub : ∀ w ∈ Metric.ball (0 : ℂ) 1, (ζ - 0) - (w - 0) ≠ 0 := fun w hw h0 ↦ by
    have hζw : ζ = w := by simpa using sub_eq_zero.mp h0
    subst hζw
    have hnorm1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hnormlt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hw
    linarith
  have hdiff : DifferentiableOn ℂ (fun w ↦ ((ζ - 0) + (w - 0)) / ((ζ - 0) - (w - 0)))
      (Metric.ball (0 : ℂ) 1) :=
    ((differentiable_const _).add
      (differentiable_id.sub (differentiable_const _))).differentiableOn.div
      ((differentiable_const _).sub
        (differentiable_id.sub (differentiable_const _))).differentiableOn
      hsub
  have han : AnalyticAt ℂ (fun w ↦ ((ζ - 0) + (w - 0)) / ((ζ - 0) - (w - 0))) z :=
    hdiff.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hfun : (fun w ↦ herglotzRieszKernel 0 w ζ) =
      (fun w ↦ ((ζ - 0) + (w - 0)) / ((ζ - 0) - (w - 0))) := by
    ext w; exact herglotzRieszKernel_def 0 w ζ
  rw [hfun]
  exact han.harmonicAt

/-- Theorem 2.5 (ii): $P_z(\zeta) \ge 0$ for $z \in \mathbb{D}$ and $|\zeta| = 1$. -/
theorem poissonKernel_nonneg_of_mem_ball {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    0 ≤ poissonKernel 0 z ζ := by
  refine TauCeti.poissonKernel_nonneg ?_
  rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hζ]
  exact (mem_ball_zero_iff.mp hz).le

/-- Theorem 2.5 (iii): $\frac{1}{2\pi} \int_0^{2\pi} P_z(e^{i\theta}) \, d\theta = 1$ for
$z \in \mathbb{D}$. -/
theorem circleAverage_poissonKernel_eq_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.circleAverage (poissonKernel 0 z) 0 1 = 1 :=
  TauCeti.circleAverage_poissonKernel (by simpa [abs_one] using hz)

/-- Theorem 2.6: Poisson integral extension of a continuous boundary function
$f : \partial \mathbb{D} \to \mathbb{R}$ to $\overline{\mathbb{D}}$. -/
def poissonDirichletExtension (f : ℂ → ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) 1 then TauCeti.planarPoissonIntegral f 0 1 z else f z

theorem poissonDirichletExtension_apply_ball (f : ℂ → ℝ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    poissonDirichletExtension f w = Real.circleAverage (poissonKernel 0 w • f) 0 1 := by
  simp [poissonDirichletExtension, hw, TauCeti.planarPoissonIntegral_def]

theorem poissonDirichletExtension_apply_sphere (f : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    poissonDirichletExtension f z = f z := by
  have hnot : z ∉ Metric.ball (0 : ℂ) 1 := Set.disjoint_left.mp sphere_disjoint_ball hz
  simp [poissonDirichletExtension, hnot]

/-- Theorem 2.6: For $f : \partial \mathbb{D} \to \mathbb{R}$ continuous on $\partial \mathbb{D}$,
`poissonDirichletExtension f` is continuous on $\overline{\mathbb{D}}$, agrees with $f$ on
$\partial \mathbb{D}$, is harmonic on $\mathbb{D}$, and equals
$\frac{1}{2\pi} \int_0^{2\pi} P_w(e^{it}) f(e^{it}) \, dt$ for $w \in \mathbb{D}$. -/
theorem poissonDirichletExtension_spec {f : ℂ → ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (poissonDirichletExtension f) (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn (poissonDirichletExtension f) f (Metric.sphere (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicOnNhd (poissonDirichletExtension f) (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        poissonDirichletExtension f w = Real.circleAverage (poissonKernel 0 w • f) 0 1 := by
  have hci : CircleIntegrable f 0 1 := by
    rw [CircleIntegrable]
    exact (hf.comp_continuous (continuous_circleMap 0 1)
      (fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ)).intervalIntegrable 0 (2 * Real.pi)
  have hharm_ball : InnerProductSpace.HarmonicOnNhd (poissonDirichletExtension f)
      (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_not_sph : w ∉ Metric.sphere (0 : ℂ) |1| :=
      Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hw
    have hev : poissonDirichletExtension f =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral f 0 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
      simp [poissonDirichletExtension, hy]
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hci w hw_not_sph)
  have heq_sphere : Set.EqOn (poissonDirichletExtension f) f (Metric.sphere (0 : ℂ) 1) :=
    fun _ hz ↦ poissonDirichletExtension_apply_sphere f hz
  refine ⟨?_, heq_sphere, hharm_ball, fun w hw ↦ poissonDirichletExtension_apply_ball f hw⟩
  intro z hz
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hz) with hlt | heq
  · have hbz : z ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball.mpr hlt
    exact (hharm_ball z hbz).1.continuousAt.continuousWithinAt
  · have hsz : z ∈ Metric.sphere (0 : ℂ) 1 := Metric.mem_sphere.mpr heq
    have hcl_eq : Metric.closedBall (0 : ℂ) 1 =
        Metric.sphere (0 : ℂ) 1 ∪ Metric.ball (0 : ℂ) 1 := by
      ext y
      simp only [Metric.mem_closedBall, Metric.mem_sphere, Metric.mem_ball, Set.mem_union]
      exact le_iff_eq_or_lt
    rw [ContinuousWithinAt, heq_sphere hsz, hcl_eq, nhdsWithin_union]
    refine Filter.Tendsto.sup ?_ ?_
    · exact (hf z hsz).congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun w hw ↦
        (heq_sphere hw).symm)
    · have htend : Tendsto (TauCeti.planarPoissonIntegral f 0 1)
          (𝓝[Metric.ball (0 : ℂ) 1] z) (𝓝 (f z)) := by
        simpa [abs_one] using TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1)
          (by simpa [abs_one] using hf) (by simpa [abs_one] using hsz)
      exact htend.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun w hw ↦ by
        simp [poissonDirichletExtension, hw])

/-- Corollary 2.7: Poisson integral formula on $\mathbb{D}$ for functions continuous on
$\overline{\mathbb{D}}$ and harmonic on $\mathbb{D}$. -/
theorem poissonIntegral_eq_of_harmonicOnNhd {u : ℂ → ℝ}
    (hcont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1))
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Real.circleAverage (poissonKernel 0 w • u) 0 1 = u w := by
  have hcl : InnerProductSpace.HarmonicContOnCl u (Metric.ball (0 : ℂ) 1) :=
    ⟨hharm, by simpa [closure_ball (0 : ℂ) one_ne_zero] using hcont⟩
  exact hcl.circleAverage_poissonKernel_smul (by simpa [abs_one] using hw)

/-- Uniqueness for the Dirichlet extension on the closed unit disc: any continuous function on
$\overline{\mathbb{D}}$ that agrees with $f$ on $\partial\mathbb{D}$ and is harmonic on
$\mathbb{D}$ coincides with `poissonDirichletExtension f` on $\overline{\mathbb{D}}$. -/
theorem poissonDirichletExtension_unique {f u : ℂ → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1))
    (hu_eq : Set.EqOn u f (Metric.sphere (0 : ℂ) 1))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) :
    Set.EqOn u (poissonDirichletExtension f) (Metric.closedBall (0 : ℂ) 1) := by
  intro w hw
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hw) with hlt | heq
  · have hwb : w ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball.mpr hlt
    rw [poissonDirichletExtension_apply_ball f hwb,
      ← poissonIntegral_eq_of_harmonicOnNhd hu_cont hu_harm hwb]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζ1 : ζ ∈ Metric.sphere (0 : ℂ) 1 := by simpa [abs_one] using hζ
    simp [smul_eq_mul, hu_eq hζ1]
  · have hws : w ∈ Metric.sphere (0 : ℂ) 1 := Metric.mem_sphere.mpr heq
    rw [poissonDirichletExtension_apply_sphere f hws, hu_eq hws]

/-- The Herglotz–Riesz integral
$F(z) = \frac{1}{2\pi} \int_0^{2\pi} \frac{e^{it} + z}{e^{it} - z} u(e^{it})\,dt$ on
$\mathbb{D}$. -/
def herglotzRieszIntegral (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (u ζ : ℂ)) 0 1

theorem herglotzRieszIntegral_def (u : ℂ → ℝ) (z : ℂ) :
    herglotzRieszIntegral u z =
      Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (u ζ : ℂ)) 0 1 := by
  simp only [herglotzRieszIntegral]

/-- For a continuous boundary function $u : \partial\mathbb{D} \to \mathbb{R}$, its
Herglotz–Riesz integral `herglotzRieszIntegral u` is complex analytic on $\mathbb{D}$. -/
theorem analyticOnNhd_herglotzRieszIntegral {u : ℂ → ℝ}
    (hcont : ContinuousOn u (Metric.sphere (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (herglotzRieszIntegral u) (Metric.ball (0 : ℂ) 1) := by
  have hci : CircleIntegrable (fun ζ ↦ (u ζ : ℂ)) 0 1 := by
    rw [CircleIntegrable]
    exact ((Complex.continuous_ofReal.comp_continuousOn hcont).comp_continuous
      (continuous_circleMap 0 1)
      (fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ)).intervalIntegrable 0 (2 * Real.pi)
  have han := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hci
  have hfun : herglotzRieszIntegral u =
      fun w ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (u ζ : ℂ)) 0 1 :=
    funext (herglotzRieszIntegral_def u)
  rw [hfun]
  exact han.mono (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball))

/-- Any real-valued function continuous on $\overline{\mathbb{D}}$ and harmonic on $\mathbb{D}$
is the real part of the analytic function `herglotzRieszIntegral u` on $\mathbb{D}$. -/
theorem re_herglotzRieszIntegral_eq_of_harmonicOnNhd {u : ℂ → ℝ}
    (hcont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1))
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (herglotzRieszIntegral u w).re = u w := by
  have hci : CircleIntegrable u 0 1 := by
    rw [CircleIntegrable]
    exact ((hcont.mono sphere_subset_closedBall).comp_continuous
      (continuous_circleMap 0 1)
      (fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ)).intervalIntegrable 0 (2 * Real.pi)
  have hw_not_sph : w ∉ Metric.sphere (0 : ℂ) |1| :=
    Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hw
  rw [herglotzRieszIntegral_def, re_circleAverage_herglotzRieszKernel_smul hci hw_not_sph,
    ← poissonKernel_eq_re_herglotzRieszKernel]
  exact poissonIntegral_eq_of_harmonicOnNhd hcont hharm hw

/-! ### 4. Isometric Bridge to `Complex.DiskHardySpace 2` and Composition Operators -/

private lemma tauCeti_satisfiesHardyBound_two (x : TauCeti.HardySpace) :
    Complex.DiskHardySpace.SatisfiesHardyBound 2 x.diskFunction := by
  refine (Complex.DiskHardySpace.satisfiesHardyBound_iff 2 _).mpr ⟨‖x‖ ^ 2, fun r hr ↦ ?_⟩
  have hrad : Complex.DiskHardySpace.radialMean 2 x.diskFunction r =
      Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r := by
    rw [Complex.DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
    have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r
    simp only [add_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    dsimp only
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, Real.rpow_two]
  rw [hrad]
  exact circleAverage_diskFunction_le_norm_sq x hr.1 hr.2

private lemma diskHardySpace_to_tauCeti_aux (f : Complex.DiskHardySpace 2) :
    ∃ x : TauCeti.HardySpace, (∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = f z) ∧
      ‖x‖ = ‖f‖ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let c : ℕ → ℂ := fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 n f
  have hsum : Summable fun n : ℕ ↦ ‖c n‖ ^ 2 :=
    (Complex.DiskHardySpace.parseval_diskHardySpace_two f).summable
  have hc_lp : Memℓp c 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  have hx_coeff : ∀ n : ℕ,
      fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n = c n := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    exact congrFun
      (congrArg Subtype.val (TauCeti.hardyBasis.repr.apply_symm_apply ⟨c, hc_lp⟩)) n
  have hx_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = f z := fun z hz ↦ by
    rw [TauCeti.HardySpace.diskFunction_def]; simp_rw [hx_coeff]
    exact (Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq
  refine ⟨x, hx_disk, ?_⟩
  have htsum := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    TauCeti.hardyBasis_repr, hx_coeff] at htsum
  have hsq : ‖x‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [htsum, (Complex.DiskHardySpace.parseval_diskHardySpace_two f).tsum_eq]
  nlinarith [norm_nonneg x, norm_nonneg f]

private lemma diskHardySpace_choose_eq (x : TauCeti.HardySpace) :
    (diskHardySpace_to_tauCeti_aux (Complex.DiskHardySpace.mkOfDifferentiableOn
      x.diskFunction x.differentiableOn_diskFunction
      (tauCeti_satisfiesHardyBound_two x))).choose = x := by
  let f := Complex.DiskHardySpace.mkOfDifferentiableOn x.diskFunction
    x.differentiableOn_diskFunction (tauCeti_satisfiesHardyBound_two x)
  have hdiff : Set.EqOn ((diskHardySpace_to_tauCeti_aux f).choose - x).diskFunction 0
      (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [show (diskHardySpace_to_tauCeti_aux f).choose - x =
        (diskHardySpace_to_tauCeti_aux f).choose + (-1 : ℂ) • x by simp [sub_eq_add_neg],
      TauCeti.HardySpace.diskFunction_add _ _ hz',
      TauCeti.HardySpace.diskFunction_smul,
      (diskHardySpace_to_tauCeti_aux f).choose_spec.1 z hz]
    simp [f, hz]
  exact sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp hdiff)

/-- Canonical linear isometric equivalence between `TauCeti.HardySpace` and
`Complex.DiskHardySpace 2`. -/
def toDiskHardySpace : TauCeti.HardySpace ≃ₗᵢ[ℂ] Complex.DiskHardySpace 2 where
  toFun x := Complex.DiskHardySpace.mkOfDifferentiableOn x.diskFunction
    x.differentiableOn_diskFunction (tauCeti_satisfiesHardyBound_two x)
  invFun f := (diskHardySpace_to_tauCeti_aux f).choose
  left_inv x := diskHardySpace_choose_eq x
  right_inv f := by
    ext z hz
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
    exact (diskHardySpace_to_tauCeti_aux f).choose_spec.1 z hz
  map_add' x y := by
    ext z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    simp only [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      Complex.DiskHardySpace.add_apply]
    exact x.diskFunction_add y hz'
  map_smul' c x := by
    ext z hz
    simp only [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      Complex.DiskHardySpace.smul_apply, RingHom.id_apply]
    exact x.diskFunction_smul c
  norm_map' x := by
    change ‖Complex.DiskHardySpace.mkOfDifferentiableOn x.diskFunction
      x.differentiableOn_diskFunction (tauCeti_satisfiesHardyBound_two x)‖ = ‖x‖
    conv_rhs => rw [← diskHardySpace_choose_eq x]
    exact ((diskHardySpace_to_tauCeti_aux _).choose_spec.2).symm

@[simp]
theorem toDiskHardySpace_apply_of_mem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    toDiskHardySpace x z = x.diskFunction z := by
  change Complex.DiskHardySpace.mkOfDifferentiableOn x.diskFunction
    x.differentiableOn_diskFunction (tauCeti_satisfiesHardyBound_two x) z = x.diskFunction z
  exact Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem diskFunction_toDiskHardySpace_symm (f : Complex.DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (toDiskHardySpace.symm f).diskFunction z = f z :=
  (diskHardySpace_to_tauCeti_aux f).choose_spec.1 z hz

/-- Bounded composition operator $C_\phi : H^2(\mathbb{D}) \to H^2(\mathbb{D})$ on
`TauCeti.HardySpace` induced by a holomorphic self-map $\phi : \mathbb{D} \to \mathbb{D}$. -/
def compHardySpace {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  (toDiskHardySpace.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Complex.DiskHardySpace.compOp 2 hφ hmaps)).comp
    toDiskHardySpace.toContinuousLinearEquiv.toContinuousLinearMap

theorem compHardySpace_def {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    compHardySpace hφ hmaps =
      (toDiskHardySpace.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (Complex.DiskHardySpace.compOp 2 hφ hmaps)).comp
        toDiskHardySpace.toContinuousLinearEquiv.toContinuousLinearMap := by
  simp only [compHardySpace]

theorem compHardySpace_apply {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (x : TauCeti.HardySpace) :
    compHardySpace hφ hmaps x =
      toDiskHardySpace.symm (Complex.DiskHardySpace.compOp 2 hφ hmaps (toDiskHardySpace x)) := by
  simp only [compHardySpace_def, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]

@[simp]
theorem diskFunction_compHardySpace {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (x : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (compHardySpace hφ hmaps x).diskFunction z = x.diskFunction (φ z) := by
  simp only [compHardySpace, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  rw [diskFunction_toDiskHardySpace_symm _ hz,
    Complex.DiskHardySpace.compOp_apply_of_mem 2 hφ hmaps _ hz,
    toDiskHardySpace_apply_of_mem _ (hmaps hz)]

/-- Bounded composition operator $C_\phi : H_h^2(\mathbb{D}) \to H_h^2(\mathbb{D})$
given by $C_\phi(h + \overline{g}) = h \circ \phi + \overline{g \circ \phi}$. -/
def compOp {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    HarmonicHardySpace →L[ℂ] HarmonicHardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofPair (compHardySpace hφ hmaps (holoPart f))
        (compHardySpace hφ hmaps (antiHoloPart f))
      map_add' := fun f₁ f₂ ↦ by
        apply harmonicHardySpace_ext <;> simp
      map_smul' := fun c f ↦ by
        apply harmonicHardySpace_ext <;> simp }
    ‖compHardySpace hφ hmaps‖
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := (compHardySpace hφ hmaps).le_opNorm (holoPart f)
      have h2 := (compHardySpace hφ hmaps).le_opNorm (antiHoloPart f)
      have hsq : ‖ofPair (compHardySpace hφ hmaps (holoPart f))
            (compHardySpace hφ hmaps (antiHoloPart f))‖ ^ 2 ≤
          (‖compHardySpace hφ hmaps‖ * ‖f‖) ^ 2 := by
        simp only [norm_sq_eq, holoPart_ofPair, antiHoloPart_ofPair]
        rw [mul_pow, norm_sq_eq]
        nlinarith [norm_nonneg (compHardySpace hφ hmaps (holoPart f)),
          norm_nonneg (compHardySpace hφ hmaps (antiHoloPart f)),
          norm_nonneg (compHardySpace hφ hmaps), norm_nonneg (holoPart f),
          norm_nonneg (antiHoloPart f)]
      have hA := norm_nonneg (ofPair (compHardySpace hφ hmaps (holoPart f))
        (compHardySpace hφ hmaps (antiHoloPart f)))
      have hB : 0 ≤ ‖compHardySpace hφ hmaps‖ * ‖f‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [sq_nonneg (‖compHardySpace hφ hmaps‖ * ‖f‖ -
        ‖ofPair (compHardySpace hφ hmaps (holoPart f))
          (compHardySpace hφ hmaps (antiHoloPart f))‖)])

theorem compOp_apply {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : HarmonicHardySpace) :
    compOp hφ hmaps f =
      ofPair (compHardySpace hφ hmaps (holoPart f))
        (compHardySpace hφ hmaps (antiHoloPart f)) := by
  simp only [compOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem holoPart_compOp {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : HarmonicHardySpace) :
    holoPart (compOp hφ hmaps f) = compHardySpace hφ hmaps (holoPart f) := by
  rw [compOp_apply, holoPart_ofPair]

@[simp]
theorem antiHoloPart_compOp {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : HarmonicHardySpace) :
    antiHoloPart (compOp hφ hmaps f) = compHardySpace hφ hmaps (antiHoloPart f) := by
  rw [compOp_apply, antiHoloPart_ofPair]

@[simp]
theorem eval_compOp {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : HarmonicHardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eval (compOp hφ hmaps f) z = eval f (φ z) := by
  simp only [eval_def, holoPart_compOp, antiHoloPart_compOp, diskFunction_compHardySpace _ _ _ hz]

/-- Every composition operator commutes with the unitary swap involution `conjugationSwap`. -/
theorem compOp_comm_conjugationSwap {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (f : HarmonicHardySpace) :
    compOp hφ hmaps (conjugationSwap f) = conjugationSwap (compOp hφ hmaps f) := by
  apply harmonicHardySpace_ext <;> simp

/-- Predicate asserting that a bounded linear operator `T` on `HarmonicHardySpace` is a
composition operator `compOp hφ hmaps` for some analytic self-map `φ` of the open unit disc. -/
def IsCompositionOperator (T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace) : Prop :=
  ∃ (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
    T = compOp hφ hmaps

theorem isCompositionOperator_iff (T : HarmonicHardySpace →L[ℂ] HarmonicHardySpace) :
    IsCompositionOperator T ↔
      ∃ (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
        (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)),
        T = compOp hφ hmaps := Iff.rfl

end Papers.arxiv_2503_10162
