module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21415.SemidirectLiePoisson

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lie-Poisson Structure on $\mathfrak{s}^*$ and Guillemin-Sternberg Collectivization

This module formalizes the dual Lie-Poisson structure on $\mathfrak{s}^* = \mathfrak{h}^* \times
\mathfrak{g}^*$ and the Guillemin-Sternberg collectivization map $\mathcal{C} :
\mathcal{P}_{\mathrm{VP}} \to \mathfrak{s}^*$ from Section II (`manuscript.tex:202-227`) of
`arXiv:2506.21415v2`:

1. **Duality pairing and functional derivatives on $\mathfrak{s}^*$** (`manuscript.tex:202-205`):
   the bilinear pairing $\langle (n, \bm{P}, f), (\psi, \bm{u}, \chi) \rangle$ between
   `AmbientTriple` and `SemidirectAlg`, bilinearity lemmas, Gateaux functional derivatives
   `HasSStarFuncDeriv` and `sStarFuncDeriv`, uniqueness, and derivatives of linear functionals.
2. **Lie-Poisson bracket on $\mathfrak{s}^*$** (`s_bracket`, `manuscript.tex:206-211`):
   `sStarBracketCovec` and `sStarBracket`, identification with the duality pairing against the
   semidirect-product Lie bracket $[\cdot, \cdot]_{\mathfrak{s}}$, skew-symmetry, and the
   Lie-Poisson Jacobi identity on linear functionals.
3. **Collectivization and Guillemin-Sternberg theorem** (`manuscript.tex:212-227`): the
   moment-plus-distribution map $\mathcal{C}(f) = (\int f\,d\bm{v}, \int \bm{v} f\,d\bm{v}, f)$,
   its intertwining with `sStarPairing`, the Poisson commutation relation and chain-rule Poisson
   map property $\{F \circ \mathcal{C}, G \circ \mathcal{C}\}_{\mathrm{VP}} =
   \{F, G\}_{\mathfrak{s}^*} \circ \mathcal{C}$, the collective Hamiltonian
   $\mathcal{H}_{\mathfrak{s}^*}$, and the Guillemin-Sternberg identity
   $\mathcal{H}_{\mathrm{VP}} = \mathcal{H}_{\mathfrak{s}^*} \circ \mathcal{C}$.

## Main declarations

* `Papers.«arxiv-2506.21415».sStarPairing`,
  `Papers.«arxiv-2506.21415».HasSStarFuncDeriv`,
  `Papers.«arxiv-2506.21415».sStarFuncDeriv`: duality pairing and functional derivatives on
  $\mathfrak{s}^*$.
* `Papers.«arxiv-2506.21415».sStarBracketCovec`,
  `Papers.«arxiv-2506.21415».sStarBracket`,
  `Papers.«arxiv-2506.21415».sStarBracketCovec_eq_sStarPairing_semidirectLieBracket`,
  `Papers.«arxiv-2506.21415».sStarBracket_linear_jacobi`: Lie-Poisson bracket on $\mathfrak{s}^*$
  and its algebraic properties.
* `Papers.«arxiv-2506.21415».collectivize`,
  `Papers.«arxiv-2506.21415».vpBracket_sStarPairing_collectivize`,
  `Papers.«arxiv-2506.21415».vpBracket_comp_collectivize`,
  `Papers.«arxiv-2506.21415».sStarHamiltonian`,
  `Papers.«arxiv-2506.21415».vpHamiltonian_eq_sStarHamiltonian_comp_collectivize`:
  collectivization Poisson map and Guillemin-Sternberg Hamiltonian factorization.

## Source correspondence

* `manuscript.tex:202-211` (`s_bracket`): duality pairing on $\mathfrak{s}^* \times \mathfrak{s}$
  and Lie-Poisson bracket $\{\cdot, \cdot\}_{\mathfrak{s}^*}$.
* `manuscript.tex:212-227`: collectivization map $\mathcal{C}$, Poisson commutation relation,
  collective Hamiltonian $\mathcal{H}_{\mathfrak{s}^*}$, and Guillemin-Sternberg identity
  $\mathcal{H}_{\mathrm{VP}} = \mathcal{H}_{\mathfrak{s}^*} \circ \mathcal{C}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-! ### 1. Regularity Closure, Duality Pairing, and Functional Derivatives on $\mathfrak{s}^*$ -/

theorem IsRegularAmbient.add {m₁ m₂ : AmbientTriple} (hm₁ : IsRegularAmbient m₁)
    (hm₂ : IsRegularAmbient m₂) : IsRegularAmbient (m₁ + m₂) := by
  rw [isRegularAmbient_iff] at hm₁ hm₂ ⊢
  exact ⟨hm₁.1.add hm₂.1, hm₁.2.1.add hm₂.2.1, hm₁.2.2.add hm₂.2.2⟩

theorem IsRegularAmbient.smul (c : ℝ) {m : AmbientTriple} (hm : IsRegularAmbient m) :
    IsRegularAmbient (c • m) := by
  rw [isRegularAmbient_iff] at hm ⊢
  exact ⟨hm.1.smul c, hm.2.1.const_smul c, hm.2.2.smul c⟩

theorem IsRegularCovec.add {X Y : SemidirectAlg} (hX : IsRegularCovec X)
    (hY : IsRegularCovec Y) : IsRegularCovec (X + Y) := by
  rw [isRegularCovec_iff] at hX hY ⊢
  exact ⟨hX.1.add hY.1, hX.2.1.add hY.2.1, hX.2.2.add hY.2.2⟩

theorem IsRegularCovec.neg {X : SemidirectAlg} (hX : IsRegularCovec X) :
    IsRegularCovec (-X) := by
  rw [isRegularCovec_iff] at hX ⊢
  exact ⟨hX.1.neg, hX.2.1.neg, hX.2.2.neg⟩

theorem IsRegularCovec.sub {X Y : SemidirectAlg} (hX : IsRegularCovec X)
    (hY : IsRegularCovec Y) : IsRegularCovec (X - Y) := by
  rw [isRegularCovec_iff] at hX hY ⊢
  exact ⟨hX.1.sub hY.1, hX.2.1.sub hY.2.1, hX.2.2.sub hY.2.2⟩

theorem IsRegularCovec.smul (c : ℝ) {X : SemidirectAlg} (hX : IsRegularCovec X) :
    IsRegularCovec (c • X) := by
  rw [isRegularCovec_iff] at hX ⊢
  exact ⟨hX.1.smul c, hX.2.1.const_smul c, hX.2.2.const_mul c⟩

/-- Duality pairing $\langle (n, \bm{P}, f), (\psi, \bm{u}, \chi) \rangle =
\int \psi\,n\,d\bm{q} + \int \bm{u}\cdot\bm{P}\,d\bm{q} + \int \chi\,f\,d\bm{q}\,d\bm{v}$
between $\mathfrak{s}^*$ and $\mathfrak{s}$ (`manuscript.tex:204`). -/
def sStarPairing (m : AmbientTriple) (X : SemidirectAlg) : ℝ :=
  ∫ z, X.1.1 z * m.1 z ∂torusMeasure +
    ∫ z, ⟪X.1.2 z, m.2.1 z⟫_ℝ ∂torusMeasure +
    ∫ z, ∫ v, X.2 z v * m.2.2 z v ∂volume ∂torusMeasure

theorem sStarPairing_def (m : AmbientTriple) (X : SemidirectAlg) :
    sStarPairing m X =
      ∫ z, X.1.1 z * m.1 z ∂torusMeasure +
        ∫ z, ⟪X.1.2 z, m.2.1 z⟫_ℝ ∂torusMeasure +
        ∫ z, ∫ v, X.2 z v * m.2.2 z v ∂volume ∂torusMeasure := by rfl

@[simp]
theorem sStarPairing_zero_left (X : SemidirectAlg) : sStarPairing 0 X = 0 := by
  simp [sStarPairing_def]

@[simp]
theorem sStarPairing_zero_right (m : AmbientTriple) : sStarPairing m 0 = 0 := by
  simp [sStarPairing_def]

theorem sStarPairing_smul_left (c : ℝ) (m : AmbientTriple) (X : SemidirectAlg) :
    sStarPairing (c • m) X = c * sStarPairing m X := by
  simp only [sStarPairing_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have h1 : (fun z ↦ X.1.1 z * (c * m.1 z)) = fun z ↦ c * (X.1.1 z * m.1 z) := by
    ext z; ring
  have h2 : (fun z ↦ ⟪X.1.2 z, c • m.2.1 z⟫_ℝ) = fun z ↦ c * ⟪X.1.2 z, m.2.1 z⟫_ℝ := by
    ext z; rw [inner_smul_right]
  have h3 : (fun z ↦ ∫ v, X.2 z v * (c * m.2.2 z v)) =
      fun z ↦ c * ∫ v, X.2 z v * m.2.2 z v := by
    ext z
    have hpt : (fun v ↦ X.2 z v * (c * m.2.2 z v)) = fun v ↦ c * (X.2 z v * m.2.2 z v) := by
      ext v; ring
    rw [hpt, integral_const_mul]
  rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

theorem sStarPairing_smul_right (c : ℝ) (m : AmbientTriple) (X : SemidirectAlg) :
    sStarPairing m (c • X) = c * sStarPairing m X := by
  simp only [sStarPairing_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  have h1 : (fun z ↦ (c * X.1.1 z) * m.1 z) = fun z ↦ c * (X.1.1 z * m.1 z) := by
    ext z; ring
  have h2 : (fun z ↦ ⟪c • X.1.2 z, m.2.1 z⟫_ℝ) = fun z ↦ c * ⟪X.1.2 z, m.2.1 z⟫_ℝ := by
    ext z; rw [inner_smul_left, RCLike.conj_to_real]
  have h3 : (fun z ↦ ∫ v, (c * X.2 z v) * m.2.2 z v) =
      fun z ↦ c * ∫ v, X.2 z v * m.2.2 z v := by
    ext z
    have hpt : (fun v ↦ (c * X.2 z v) * m.2.2 z v) = fun v ↦ c * (X.2 z v * m.2.2 z v) := by
      ext v; ring
    rw [hpt, integral_const_mul]
  rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

theorem sStarPairing_neg_right (m : AmbientTriple) (X : SemidirectAlg) :
    sStarPairing m (-X) = -sStarPairing m X := by
  simpa using sStarPairing_smul_right (-1) m X

theorem sStarPairing_add_left {m₁ m₂ : AmbientTriple} (hm₁ : IsRegularAmbient m₁)
    (hm₂ : IsRegularAmbient m₂) {X : SemidirectAlg} (hX : IsRegularCovec X) :
    sStarPairing (m₁ + m₂) X = sStarPairing m₁ X + sStarPairing m₂ X := by
  rw [isRegularAmbient_iff] at hm₁ hm₂
  rw [isRegularCovec_iff] at hX
  have ha1 : (fun z ↦ X.1.1 z * (m₁ + m₂).1 z) =
      fun z ↦ X.1.1 z * m₁.1 z + X.1.1 z * m₂.1 z := by
    ext z; simp [Pi.add_apply]; ring
  have ha2 : (fun z ↦ ⟪X.1.2 z, (m₁ + m₂).2.1 z⟫_ℝ) =
      fun z ↦ ⟪X.1.2 z, m₁.2.1 z⟫_ℝ + ⟪X.1.2 z, m₂.2.1 z⟫_ℝ := by
    ext z; simp [Pi.add_apply, inner_add_right]
  have hs1 := hX.2.2.mul_isSchwartzPhase hm₁.2.2
  have hs2 := hX.2.2.mul_isSchwartzPhase hm₂.2.2
  have ha3 : (fun z ↦ ∫ v, X.2 z v * (m₁ + m₂).2.2 z v) =
      fun z ↦ (∫ v, X.2 z v * m₁.2.2 z v) + ∫ v, X.2 z v * m₂.2.2 z v := by
    ext z
    have hpt : (fun v ↦ X.2 z v * (m₁ + m₂).2.2 z v) =
        fun v ↦ X.2 z v * m₁.2.2 z v + X.2 z v * m₂.2.2 z v := by
      ext v; simp [Pi.add_apply]; ring
    rw [hpt, integral_add (hs1.integrable_vel z) (hs2.integrable_vel z)]
  rw [sStarPairing_def, sStarPairing_def, sStarPairing_def, ha1, ha2, ha3,
    integral_add (hX.1.mul_fun hm₁.1).integrable (hX.1.mul_fun hm₂.1).integrable,
    integral_add (hX.2.1.inner_fun hm₁.2.1).integrable (hX.2.1.inner_fun hm₂.2.1).integrable,
    integral_add hs1.isSmoothTorus_integral.integrable hs2.isSmoothTorus_integral.integrable]
  ring

theorem sStarPairing_add_right {m : AmbientTriple} (hm : IsRegularAmbient m)
    {X Y : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y) :
    sStarPairing m (X + Y) = sStarPairing m X + sStarPairing m Y := by
  rw [isRegularAmbient_iff] at hm
  rw [isRegularCovec_iff] at hX hY
  have ha1 : (fun z ↦ (X + Y).1.1 z * m.1 z) =
      fun z ↦ X.1.1 z * m.1 z + Y.1.1 z * m.1 z := by
    ext z; simp [Pi.add_apply]; ring
  have ha2 : (fun z ↦ ⟪(X + Y).1.2 z, m.2.1 z⟫_ℝ) =
      fun z ↦ ⟪X.1.2 z, m.2.1 z⟫_ℝ + ⟪Y.1.2 z, m.2.1 z⟫_ℝ := by
    ext z; simp [Pi.add_apply, inner_add_left]
  have hs1 := hX.2.2.mul_isSchwartzPhase hm.2.2
  have hs2 := hY.2.2.mul_isSchwartzPhase hm.2.2
  have ha3 : (fun z ↦ ∫ v, (X + Y).2 z v * m.2.2 z v) =
      fun z ↦ (∫ v, X.2 z v * m.2.2 z v) + ∫ v, Y.2 z v * m.2.2 z v := by
    ext z
    have hpt : (fun v ↦ (X + Y).2 z v * m.2.2 z v) =
        fun v ↦ X.2 z v * m.2.2 z v + Y.2 z v * m.2.2 z v := by
      ext v; simp [Pi.add_apply]; ring
    rw [hpt, integral_add (hs1.integrable_vel z) (hs2.integrable_vel z)]
  rw [sStarPairing_def, sStarPairing_def, sStarPairing_def, ha1, ha2, ha3,
    integral_add (hX.1.mul_fun hm.1).integrable (hY.1.mul_fun hm.1).integrable,
    integral_add (hX.2.1.inner_fun hm.2.1).integrable (hY.2.1.inner_fun hm.2.1).integrable,
    integral_add hs1.isSmoothTorus_integral.integrable hs2.isSmoothTorus_integral.integrable]
  ring

theorem sStarPairing_sub_right {m : AmbientTriple} (hm : IsRegularAmbient m)
    {X Y : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y) :
    sStarPairing m (X - Y) = sStarPairing m X - sStarPairing m Y := by
  rw [sub_eq_add_neg, sStarPairing_add_right hm hX hY.neg, sStarPairing_neg_right, sub_eq_add_neg]

/-- Gateaux functional derivative $(\delta F / \delta n, \delta F / \delta \bm{P},
\delta F / \delta f) \in \mathfrak{s}$ of $F : \mathfrak{s}^* \to \mathbb{R}$ at $m$ along all
regular variations $\delta m \in \mathfrak{s}^*$. -/
def HasSStarFuncDeriv (F : AmbientTriple → ℝ) (m : AmbientTriple)
    (δF : SemidirectAlg) : Prop :=
  IsRegularCovec δF ∧ ∀ δm : AmbientTriple, IsRegularAmbient δm →
    HasDerivAt
      (fun s : ℝ ↦ F (m.1 + s • δm.1, m.2.1 + s • δm.2.1, m.2.2 + s • δm.2.2))
      (sStarPairing δm δF) 0

theorem hasSStarFuncDeriv_def (F : AmbientTriple → ℝ) (m : AmbientTriple)
    (δF : SemidirectAlg) :
    HasSStarFuncDeriv F m δF =
      (IsRegularCovec δF ∧ ∀ δm : AmbientTriple, IsRegularAmbient δm →
        HasDerivAt
          (fun s : ℝ ↦ F (m.1 + s • δm.1, m.2.1 + s • δm.2.1, m.2.2 + s • δm.2.2))
          (sStarPairing δm δF) 0) := by rfl

theorem hasSStarFuncDeriv_iff (F : AmbientTriple → ℝ) (m : AmbientTriple)
    (δF : SemidirectAlg) :
    HasSStarFuncDeriv F m δF ↔
      IsRegularCovec δF ∧ ∀ δm : AmbientTriple, IsRegularAmbient δm →
        HasDerivAt
          (fun s : ℝ ↦ F (m.1 + s • δm.1, m.2.1 + s • δm.2.1, m.2.2 + s • δm.2.2))
          (sStarPairing δm δF) 0 := by rfl

/-- Uniqueness of the functional derivative `HasSStarFuncDeriv` on $\mathfrak{s}^*$. -/
theorem HasSStarFuncDeriv.unique {F : AmbientTriple → ℝ} {m : AmbientTriple}
    {δF₁ δF₂ : SemidirectAlg}
    (h₁ : HasSStarFuncDeriv F m δF₁) (h₂ : HasSStarFuncDeriv F m δF₂) : δF₁ = δF₂ := by
  have hsub_reg := (isRegularCovec_iff _).mp (h₁.1.sub h₂.1)
  have horth : ∀ δm : AmbientTriple, IsRegularAmbient δm →
      sStarPairing δm (δF₁ - δF₂) = 0 := fun δm hδm ↦ by
    have heq := (h₁.2 δm hδm).unique (h₂.2 δm hδm)
    rw [sStarPairing_sub_right hδm h₁.1 h₂.1, heq, sub_self]
  have h1 : δF₁.1.1 = δF₂.1.1 := by
    ext z
    have hzero := eq_zero_of_integral_mul_eq_zero hsub_reg.1 fun δn hδn ↦ by
      have hreg : IsRegularAmbient (δn, (0 : Torus2 → Vec2), (0 : PhaseFn)) :=
        (isRegularAmbient_iff _).mpr ⟨hδn, isSmoothTorusVec_const 0, isSchwartzPhase_zero⟩
      simpa [sStarPairing_def] using horth _ hreg
    exact sub_eq_zero.mp (hzero z)
  have h2 : δF₁.1.2 = δF₂.1.2 := by
    ext z i
    have hzero := eq_zero_of_integral_inner_eq_zero hsub_reg.2.1 fun δP hδP ↦ by
      have hreg : IsRegularAmbient ((0 : Torus2 → ℝ), δP, (0 : PhaseFn)) :=
        (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const 0, hδP, isSchwartzPhase_zero⟩
      simpa [sStarPairing_def] using horth _ hreg
    exact sub_eq_zero.mp (congrArg (fun v : Vec2 ↦ v i) (hzero z))
  have h3 : δF₁.2 = δF₂.2 := by
    ext z v
    have hzero := eq_zero_of_phase_integral_mul_eq_zero hsub_reg.2.2 fun δf hδf ↦ by
      have hreg : IsRegularAmbient ((0 : Torus2 → ℝ), (0 : Torus2 → Vec2), δf) :=
        (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const 0, isSmoothTorusVec_const 0, hδf⟩
      simpa [sStarPairing_def] using horth _ hreg
    exact sub_eq_zero.mp (hzero z v)
  exact Prod.ext (Prod.ext h1 h2) h3

/-- Selected functional derivative $(\delta F / \delta n, \delta F / \delta \bm{P},
\delta F / \delta f)$ on $\mathfrak{s}^*$. -/
def sStarFuncDeriv (F : AmbientTriple → ℝ) (m : AmbientTriple) : SemidirectAlg :=
  Classical.epsilon (HasSStarFuncDeriv F m)

theorem sStarFuncDeriv_def (F : AmbientTriple → ℝ) (m : AmbientTriple) :
    sStarFuncDeriv F m = Classical.epsilon (HasSStarFuncDeriv F m) := by rfl

theorem HasSStarFuncDeriv.sStarFuncDeriv_eq {F : AmbientTriple → ℝ} {m : AmbientTriple}
    {δF : SemidirectAlg} (h : HasSStarFuncDeriv F m δF) :
    sStarFuncDeriv F m = δF :=
  (Classical.epsilon_spec (p := HasSStarFuncDeriv F m) ⟨δF, h⟩).unique h

/-- Functional derivative of a linear pairing functional $m \mapsto \langle m, X \rangle$ on
$\mathfrak{s}^*$ equals $X$. -/
theorem hasSStarFuncDeriv_sStarPairing {m : AmbientTriple} (hm : IsRegularAmbient m)
    {X : SemidirectAlg} (hX : IsRegularCovec X) :
    HasSStarFuncDeriv (fun n ↦ sStarPairing n X) m X := by
  refine ⟨hX, fun δm hδm ↦ ?_⟩
  have hlin : (fun s : ℝ ↦ sStarPairing (m + s • δm) X) =
      fun s : ℝ ↦ sStarPairing m X + s * sStarPairing δm X := by
    ext s
    rw [sStarPairing_add_left hm (hδm.smul s) hX, sStarPairing_smul_left]
  change HasDerivAt (fun s : ℝ ↦ sStarPairing (m + s • δm) X) (sStarPairing δm X) 0
  rw [hlin]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (sStarPairing δm X)).const_add
    (sStarPairing m X)

theorem sStarFuncDeriv_sStarPairing {m : AmbientTriple} (hm : IsRegularAmbient m)
    {X : SemidirectAlg} (hX : IsRegularCovec X) :
    sStarFuncDeriv (fun n ↦ sStarPairing n X) m = X :=
  (hasSStarFuncDeriv_sStarPairing hm hX).sStarFuncDeriv_eq

/-! ### 2. Lie-Poisson Bracket $\{\cdot, \cdot\}_{\mathfrak{s}^*}$ (`s_bracket`) -/

/-- Covector form of the Lie-Poisson bracket on $\mathfrak{s}^*$ (`s_bracket`,
`manuscript.tex:208-210`). -/
def sStarBracketCovec (ε : ℝ) (B : Torus2 → ℝ) (δF δG : SemidirectAlg)
    (m : AmbientTriple) : ℝ :=
  -∫ z, (ε * (⟪δF.1.2 z, torusGrad δG.1.1 z⟫_ℝ -
        ⟪δG.1.2 z, torusGrad δF.1.1 z⟫_ℝ) -
      B z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ) * m.1 z ∂torusMeasure -
    ∫ z, ε * ⟪vecBracket δF.1.2 δG.1.2 z, m.2.1 z⟫_ℝ ∂torusMeasure +
    ∫ z, ∫ v, (singleParticleBracket ε B δF.2 δG.2 z v +
        singleParticleBracket ε B (fluidEmbed δF.1) δG.2 z v -
        singleParticleBracket ε B (fluidEmbed δG.1) δF.2 z v) *
      m.2.2 z v ∂volume ∂torusMeasure

theorem sStarBracketCovec_def (ε : ℝ) (B : Torus2 → ℝ) (δF δG : SemidirectAlg)
    (m : AmbientTriple) :
    sStarBracketCovec ε B δF δG m =
      -∫ z, (ε * (⟪δF.1.2 z, torusGrad δG.1.1 z⟫_ℝ -
            ⟪δG.1.2 z, torusGrad δF.1.1 z⟫_ℝ) -
          B z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ) * m.1 z ∂torusMeasure -
        ∫ z, ε * ⟪vecBracket δF.1.2 δG.1.2 z, m.2.1 z⟫_ℝ ∂torusMeasure +
        ∫ z, ∫ v, (singleParticleBracket ε B δF.2 δG.2 z v +
            singleParticleBracket ε B (fluidEmbed δF.1) δG.2 z v -
            singleParticleBracket ε B (fluidEmbed δG.1) δF.2 z v) *
          m.2.2 z v ∂volume ∂torusMeasure := by rfl

/-- Lie-Poisson bracket $\{F, G\}_{\mathfrak{s}^*}(m)$ between functionals $F, G : \mathfrak{s}^*
\to \mathbb{R}$ (`manuscript.tex:208-210`). -/
def sStarBracket (ε : ℝ) (B : Torus2 → ℝ) (F G : AmbientTriple → ℝ)
    (m : AmbientTriple) : ℝ :=
  sStarBracketCovec ε B (sStarFuncDeriv F m) (sStarFuncDeriv G m) m

theorem sStarBracket_def (ε : ℝ) (B : Torus2 → ℝ) (F G : AmbientTriple → ℝ)
    (m : AmbientTriple) :
    sStarBracket ε B F G m =
      sStarBracketCovec ε B (sStarFuncDeriv F m) (sStarFuncDeriv G m) m := by rfl

/-- Identification of `sStarBracketCovec ε B X Y m` with the duality pairing
$\langle m, [X, Y]_{\mathfrak{s}} \rangle$. -/
theorem sStarBracketCovec_eq_sStarPairing_semidirectLieBracket (ε : ℝ) (B : Torus2 → ℝ)
    (X Y : SemidirectAlg) (m : AmbientTriple) :
    sStarBracketCovec ε B X Y m = sStarPairing m (semidirectLieBracket ε B X Y) := by
  have h1 : (∫ z, (semidirectLieBracket ε B X Y).1.1 z * m.1 z ∂torusMeasure) =
      -∫ z, (ε * (⟪X.1.2 z, torusGrad Y.1.1 z⟫_ℝ -
          ⟪Y.1.2 z, torusGrad X.1.1 z⟫_ℝ) -
        B z * ⟪X.1.2 z, rotJ (Y.1.2 z)⟫_ℝ) * m.1 z ∂torusMeasure := by
    have hpt : (fun z ↦ (semidirectLieBracket ε B X Y).1.1 z * m.1 z) =
        fun z ↦ -((ε * (⟪X.1.2 z, torusGrad Y.1.1 z⟫_ℝ -
            ⟪Y.1.2 z, torusGrad X.1.1 z⟫_ℝ) -
          B z * ⟪X.1.2 z, rotJ (Y.1.2 z)⟫_ℝ) * m.1 z) := by
      ext z
      simp only [semidirectLieBracket_def, fluidLieBracket_def, Pi.neg_apply, neg_mul]
    rw [hpt, integral_neg]
  have h2 : (∫ z, ⟪(semidirectLieBracket ε B X Y).1.2 z, m.2.1 z⟫_ℝ ∂torusMeasure) =
      -∫ z, ε * ⟪vecBracket X.1.2 Y.1.2 z, m.2.1 z⟫_ℝ ∂torusMeasure := by
    have hpt : (fun z ↦ ⟪(semidirectLieBracket ε B X Y).1.2 z, m.2.1 z⟫_ℝ) =
        fun z ↦ -(ε * ⟪vecBracket X.1.2 Y.1.2 z, m.2.1 z⟫_ℝ) := by
      ext z
      simp only [semidirectLieBracket_def, fluidLieBracket_def, Pi.neg_apply,
        inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    rw [hpt, integral_neg]
  rw [sStarPairing_def, h1, h2, sStarBracketCovec_def]
  simp only [semidirectLieBracket_def, fluidAction_def, Pi.add_apply, Pi.sub_apply]
  ring

theorem sStarBracketCovec_skew (ε : ℝ) (B : Torus2 → ℝ) (δF δG : SemidirectAlg)
    (m : AmbientTriple) :
    sStarBracketCovec ε B δF δG m = -sStarBracketCovec ε B δG δF m := by
  rw [sStarBracketCovec_eq_sStarPairing_semidirectLieBracket,
    sStarBracketCovec_eq_sStarPairing_semidirectLieBracket,
    semidirectLieBracket_skew, sStarPairing_neg_right]

theorem sStarBracket_skew (ε : ℝ) (B : Torus2 → ℝ) (F G : AmbientTriple → ℝ)
    (m : AmbientTriple) :
    sStarBracket ε B F G m = -sStarBracket ε B G F m :=
  sStarBracketCovec_skew ε B (sStarFuncDeriv F m) (sStarFuncDeriv G m) m

/-- Lie-Poisson Jacobi identity on linear functionals $m \mapsto \langle m, X \rangle$ on
$\mathfrak{s}^*$, deduced from `semidirectLieBracket_jacobi`. -/
theorem sStarBracket_linear_jacobi (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {X Y W : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y)
    (hW : IsRegularCovec W) {m : AmbientTriple} (hm : IsRegularAmbient m) :
    sStarBracket ε B
        (fun m' ↦ sStarBracket ε B (fun n ↦ sStarPairing n X)
          (fun n ↦ sStarPairing n Y) m')
        (fun n ↦ sStarPairing n W) m +
      sStarBracket ε B
        (fun m' ↦ sStarBracket ε B (fun n ↦ sStarPairing n Y)
          (fun n ↦ sStarPairing n W) m')
        (fun n ↦ sStarPairing n X) m +
      sStarBracket ε B
        (fun m' ↦ sStarBracket ε B (fun n ↦ sStarPairing n W)
          (fun n ↦ sStarPairing n X) m')
        (fun n ↦ sStarPairing n Y) m = 0 := by
  have hnest : ∀ {A B' C : SemidirectAlg},
      IsRegularCovec A → IsRegularCovec B' → IsRegularCovec C →
      sStarBracket ε B
        (fun m' ↦ sStarBracket ε B (fun n ↦ sStarPairing n A)
          (fun n ↦ sStarPairing n B') m')
        (fun n ↦ sStarPairing n C) m =
      sStarPairing m (semidirectLieBracket ε B (semidirectLieBracket ε B A B') C) := by
    intro A B' C hA hB' hC
    have hAB := hA.semidirectLieBracket ε hB hB'
    have hd1 : HasSStarFuncDeriv
        (fun m' ↦ sStarBracket ε B (fun n ↦ sStarPairing n A)
          (fun n ↦ sStarPairing n B') m')
        m (semidirectLieBracket ε B A B') := by
      refine ⟨hAB, fun δm hδm ↦ ?_⟩
      have hcurve :
          (fun s : ℝ ↦ sStarBracket ε B (fun n ↦ sStarPairing n A)
            (fun n ↦ sStarPairing n B')
            (m.1 + s • δm.1, m.2.1 + s • δm.2.1, m.2.2 + s • δm.2.2)) =
          fun s : ℝ ↦ sStarPairing
            (m.1 + s • δm.1, m.2.1 + s • δm.2.1, m.2.2 + s • δm.2.2)
            (semidirectLieBracket ε B A B') := by
        ext s
        have hreg : IsRegularAmbient (m + s • δm) := hm.add (hδm.smul s)
        change sStarBracket ε B (fun n ↦ sStarPairing n A)
          (fun n ↦ sStarPairing n B') (m + s • δm) =
          sStarPairing (m + s • δm) (semidirectLieBracket ε B A B')
        rw [sStarBracket_def, sStarFuncDeriv_sStarPairing hreg hA,
          sStarFuncDeriv_sStarPairing hreg hB',
          sStarBracketCovec_eq_sStarPairing_semidirectLieBracket]
      rw [hcurve]
      exact (hasSStarFuncDeriv_sStarPairing hm hAB).2 δm hδm
    rw [sStarBracket_def, hd1.sStarFuncDeriv_eq, sStarFuncDeriv_sStarPairing hm hC,
      sStarBracketCovec_eq_sStarPairing_semidirectLieBracket]
  have hXY := hX.semidirectLieBracket ε hB hY
  have hYW := hY.semidirectLieBracket ε hB hW
  have hWX := hW.semidirectLieBracket ε hB hX
  rw [hnest hX hY hW, hnest hY hW hX, hnest hW hX hY,
    ← sStarPairing_add_right hm (hXY.semidirectLieBracket ε hB hW)
      (hYW.semidirectLieBracket ε hB hX),
    ← sStarPairing_add_right hm
      ((hXY.semidirectLieBracket ε hB hW).add (hYW.semidirectLieBracket ε hB hX))
      (hWX.semidirectLieBracket ε hB hY),
    semidirectLieBracket_jacobi ε hB hX hY hW, sStarPairing_zero_right]

/-! ### 3. Collectivization Map $\mathcal{C}$ and Guillemin-Sternberg Theorem -/

/-- Collectivization map $\mathcal{C}(f) = (\int f\,d\bm{v}, \int \bm{v} f\,d\bm{v}, f)$ from
$\mathcal{P}_{\mathrm{VP}}$ to $\mathfrak{s}^*$ (`manuscript.tex:214`). -/
def collectivize (f : PhaseFn) : AmbientTriple :=
  (velDensity f, velMomentum f, f)

theorem collectivize_def (f : PhaseFn) :
    collectivize f = (velDensity f, velMomentum f, f) := by rfl

theorem isRegularAmbient_collectivize {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsRegularAmbient (collectivize f) :=
  (isRegularAmbient_iff _).mpr
    ⟨hf.isSmoothTorus_velDensity, hf.isSmoothTorusVec_velMomentum, hf⟩

private lemma collectivize_add_smul {f δf : PhaseFn} (hf : IsSchwartzPhase f)
    (hδf : IsSchwartzPhase δf) (s : ℝ) :
    collectivize (f + s • δf) =
      ((collectivize f).1 + s • (collectivize δf).1,
        (collectivize f).2.1 + s • (collectivize δf).2.1,
        (collectivize f).2.2 + s • (collectivize δf).2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · ext z
    simp only [collectivize_def, velDensity_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hf.integrable_vel z) ((hδf.integrable_vel z).const_mul s),
      integral_const_mul]
  · ext z i
    simp only [collectivize_def, velMomentum_apply, PiLp.add_apply, PiLp.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hi1 : Integrable (fun v ↦ v i * f z v) volume :=
      ((isPolyGrowthPhase_velCoord i).mul_isSchwartzPhase hf).integrable_vel z
    have hi2 : Integrable (fun v ↦ v i * δf z v) volume :=
      ((isPolyGrowthPhase_velCoord i).mul_isSchwartzPhase hδf).integrable_vel z
    have hpt : (fun v ↦ v i * (f z v + s * δf z v)) =
        fun v ↦ v i * f z v + s * (v i * δf z v) := by
      ext v; ring
    rw [hpt, integral_add hi1 (hi2.const_mul s), integral_const_mul]

/-- Pairing of `collectivize f` with $(\psi, \bm{u}, \chi) \in \mathfrak{s}$ equals the
phase-space pairing against $\psi(\bm{q}) + \bm{v} \cdot \bm{u}(\bm{q}) + \chi(\bm{q}, \bm{v})$. -/
theorem sStarPairing_collectivize {f : PhaseFn} (hf : IsSchwartzPhase f)
    {X : SemidirectAlg} (hX : IsRegularCovec X) :
    sStarPairing (collectivize f) X =
      ∫ z, ∫ v, (fluidEmbed X.1 z v + X.2 z v) * f z v ∂volume ∂torusMeasure := by
  rw [isRegularCovec_iff] at hX
  let g₁ : PhaseFn := fun z v ↦ X.1.1 z * f z v
  let g₂ : PhaseFn := fun z v ↦ ⟪v, X.1.2 z⟫_ℝ * f z v
  let g₃ : PhaseFn := fun z v ↦ X.2 z v * f z v
  have hg₁ : IsSchwartzPhase g₁ := hX.1.mul_isSchwartzPhase hf
  have hg₂ : IsSchwartzPhase g₂ := hX.2.1.isPolyGrowthPhase_inner.mul_isSchwartzPhase hf
  have hg₃ : IsSchwartzPhase g₃ := hX.2.2.mul_isSchwartzPhase hf
  have hterm1 : (∫ z, X.1.1 z * velDensity f z ∂torusMeasure) =
      ∫ z, ∫ v, g₁ z v ∂volume ∂torusMeasure := by
    congr 1; ext z
    simp only [g₁, velDensity_def, integral_const_mul]
  have hterm2 : (∫ z, ⟪X.1.2 z, velMomentum f z⟫_ℝ ∂torusMeasure) =
      ∫ z, ∫ v, g₂ z v ∂volume ∂torusMeasure := by
    congr 1; ext z
    have hpt : (fun v ↦ g₂ z v) =
        fun v ↦ X.1.2 z 0 * (v 0 * f z v) + X.1.2 z 1 * (v 1 * f z v) := by
      ext v; simp only [g₂, inner_vec2_eq]; ring
    have hi0 : Integrable (fun v ↦ v 0 * f z v) volume :=
      ((isPolyGrowthPhase_velCoord 0).mul_isSchwartzPhase hf).integrable_vel z
    have hi1 : Integrable (fun v ↦ v 1 * f z v) volume :=
      ((isPolyGrowthPhase_velCoord 1).mul_isSchwartzPhase hf).integrable_vel z
    rw [hpt, integral_add (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul, inner_vec2_eq,
      velMomentum_apply, velMomentum_apply]
  have hsum : (∫ z, ∫ v, g₁ z v ∂volume ∂torusMeasure) +
      (∫ z, ∫ v, g₂ z v ∂volume ∂torusMeasure) +
      (∫ z, ∫ v, g₃ z v ∂volume ∂torusMeasure) =
      ∫ z, ∫ v, (fluidEmbed X.1 z v + X.2 z v) * f z v ∂volume ∂torusMeasure := by
    have hg₁₂ : IsSchwartzPhase (fun z v ↦ g₁ z v + g₂ z v) := hg₁.add hg₂
    have h12_in : (fun z ↦ (∫ v, g₁ z v) + ∫ v, g₂ z v) =
        fun z ↦ ∫ v, (g₁ z v + g₂ z v) :=
      funext fun z ↦ (integral_add (hg₁.integrable_vel z) (hg₂.integrable_vel z)).symm
    rw [← integral_add hg₁.isSmoothTorus_integral.integrable hg₂.isSmoothTorus_integral.integrable,
      h12_in,
      ← integral_add hg₁₂.isSmoothTorus_integral.integrable hg₃.isSmoothTorus_integral.integrable]
    congr 1; ext z
    rw [← integral_add (hg₁₂.integrable_vel z) (hg₃.integrable_vel z)]
    congr 1; ext v
    simp only [g₁, g₂, g₃, fluidEmbed_apply]
    ring
  rw [sStarPairing_def, collectivize_def, hterm1, hterm2, hsum]

/-- Chain rule for the Gateaux functional derivative of $F \circ \mathcal{C}$ on
$\mathcal{P}_{\mathrm{VP}}$: $\delta (F \circ \mathcal{C}) / \delta f =
\delta F / \delta n + \bm{v} \cdot \delta F / \delta \bm{P} + \delta F / \delta f$. -/
theorem hasVPFuncDeriv_comp_collectivize {F : AmbientTriple → ℝ} {f : PhaseFn}
    (hf : IsSchwartzPhase f) {δF : SemidirectAlg}
    (hF : HasSStarFuncDeriv F (collectivize f) δF) :
    HasVPFuncDeriv (F ∘ collectivize) f
      (fun z v ↦ fluidEmbed δF.1 z v + δF.2 z v) := by
  have hδF := (isRegularCovec_iff δF).mp hF.1
  have hfl : IsSmoothFluid δF.1 := (isSmoothFluid_iff δF.1).mpr ⟨hδF.1, hδF.2.1⟩
  rw [hasVPFuncDeriv_def]
  refine ⟨hfl.isPolyGrowthPhase_fluidEmbed.add hδF.2.2, fun δf hδf ↦ ?_⟩
  have hcurve : (fun s : ℝ ↦ (F ∘ collectivize) (f + s • δf)) =
      fun s : ℝ ↦ F ((collectivize f).1 + s • (collectivize δf).1,
        (collectivize f).2.1 + s • (collectivize δf).2.1,
        (collectivize f).2.2 + s • (collectivize δf).2.2) := by
    ext s
    simp only [Function.comp_apply, collectivize_add_smul hf hδf s]
  rw [hcurve, ← sStarPairing_collectivize hδf hF.1]
  exact hF.2 (collectivize δf) (isRegularAmbient_collectivize hδf)

/-- Poisson commutation relation (`manuscript.tex:218`):
$\{\langle \mathcal{C}, X \rangle, \langle \mathcal{C}, Y \rangle\}_{\mathrm{VP}}(f) =
\langle \mathcal{C}(f), [X, Y]_{\mathfrak{s}} \rangle$. -/
theorem vpBracket_sStarPairing_collectivize (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {X Y : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y)
    {f : PhaseFn} (hf : IsSchwartzPhase f) :
    vpBracket ε B
        (fun g ↦ sStarPairing (collectivize g) X)
        (fun g ↦ sStarPairing (collectivize g) Y) f =
      sStarPairing (collectivize f) (semidirectLieBracket ε B X Y) := by
  have hXr := (isRegularCovec_iff X).mp hX
  have hYr := (isRegularCovec_iff Y).mp hY
  have hdX : vpFuncDeriv (fun g ↦ sStarPairing (collectivize g) X) f =
      fun z v ↦ fluidEmbed X.1 z v + X.2 z v := by
    have hcomp : (fun g ↦ sStarPairing (collectivize g) X) =
        (fun m ↦ sStarPairing m X) ∘ collectivize := rfl
    rw [hcomp]
    exact (hasVPFuncDeriv_comp_collectivize hf
      (hasSStarFuncDeriv_sStarPairing (isRegularAmbient_collectivize hf) hX)).vpFuncDeriv_eq
  have hdY : vpFuncDeriv (fun g ↦ sStarPairing (collectivize g) Y) f =
      fun z v ↦ fluidEmbed Y.1 z v + Y.2 z v := by
    have hcomp : (fun g ↦ sStarPairing (collectivize g) Y) =
        (fun m ↦ sStarPairing m Y) ∘ collectivize := rfl
    rw [hcomp]
    exact (hasVPFuncDeriv_comp_collectivize hf
      (hasSStarFuncDeriv_sStarPairing (isRegularAmbient_collectivize hf) hY)).vpFuncDeriv_eq
  rw [vpBracket_def, hdX, hdY, vpBracketCovec_def,
    sStarPairing_collectivize hf (hX.semidirectLieBracket ε hB hY)]
  congr 1; ext z; congr 1; ext v
  rw [fluidEmbed_add_semidirectLieBracket ε B (X := X) (Y := Y)
    ((isSmoothFluid_iff X.1).mpr ⟨hXr.1, hXr.2.1⟩) hXr.2.2.isSmoothPhase
    ((isSmoothFluid_iff Y.1).mpr ⟨hYr.1, hYr.2.1⟩) hYr.2.2.isSmoothPhase]

/-- General Poisson map property of $\mathcal{C}$ (`manuscript.tex:216`):
$\{F \circ \mathcal{C}, G \circ \mathcal{C}\}_{\mathrm{VP}}(f) =
\{F, G\}_{\mathfrak{s}^*}(\mathcal{C}(f))$. -/
theorem vpBracket_comp_collectivize (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {F G : AmbientTriple → ℝ} {f : PhaseFn} (hf : IsSchwartzPhase f)
    {δF δG : SemidirectAlg}
    (hF : HasSStarFuncDeriv F (collectivize f) δF)
    (hG : HasSStarFuncDeriv G (collectivize f) δG) :
    vpBracket ε B (F ∘ collectivize) (G ∘ collectivize) f =
      sStarBracketCovec ε B δF δG (collectivize f) := by
  have hFr := (isRegularCovec_iff δF).mp hF.1
  have hGr := (isRegularCovec_iff δG).mp hG.1
  rw [vpBracket_def, (hasVPFuncDeriv_comp_collectivize hf hF).vpFuncDeriv_eq,
    (hasVPFuncDeriv_comp_collectivize hf hG).vpFuncDeriv_eq, vpBracketCovec_def,
    sStarBracketCovec_eq_sStarPairing_semidirectLieBracket,
    sStarPairing_collectivize hf (hF.1.semidirectLieBracket ε hB hG.1)]
  congr 1; ext z; congr 1; ext v
  rw [fluidEmbed_add_semidirectLieBracket ε B (X := δF) (Y := δG)
    ((isSmoothFluid_iff δF.1).mpr ⟨hFr.1, hFr.2.1⟩) hFr.2.2.isSmoothPhase
    ((isSmoothFluid_iff δG.1).mpr ⟨hGr.1, hGr.2.1⟩) hGr.2.2.isSmoothPhase]

/-- Collective Hamiltonian $\mathcal{H}_{\mathfrak{s}^*}(n, \bm{P}, f)$ on $\mathfrak{s}^*$
(`manuscript.tex:222`). -/
def sStarHamiltonian (δ Λ : ℝ) (m : AmbientTriple) : ℝ :=
  2⁻¹ * (∫ z, ∫ v, ‖v - (m.1 z)⁻¹ • m.2.1 z‖ ^ 2 * m.2.2 z v ∂volume ∂torusMeasure) +
    2⁻¹ * (∫ z, ‖(m.1 z)⁻¹ • m.2.1 z‖ ^ 2 * m.1 z ∂torusMeasure) +
    δ ^ 2 * Λ ^ 2 * 2⁻¹ * ∫ z, ‖torusGrad (poissonPotential δ Λ m.1) z‖ ^ 2 ∂torusMeasure

theorem sStarHamiltonian_def (δ Λ : ℝ) (m : AmbientTriple) :
    sStarHamiltonian δ Λ m =
      2⁻¹ * (∫ z, ∫ v, ‖v - (m.1 z)⁻¹ • m.2.1 z‖ ^ 2 * m.2.2 z v ∂volume ∂torusMeasure) +
        2⁻¹ * (∫ z, ‖(m.1 z)⁻¹ • m.2.1 z‖ ^ 2 * m.1 z ∂torusMeasure) +
        δ ^ 2 * Λ ^ 2 * 2⁻¹ *
          ∫ z, ‖torusGrad (poissonPotential δ Λ m.1) z‖ ^ 2 ∂torusMeasure := by rfl

/-- Guillemin-Sternberg collectivization (`manuscript.tex:220-222`):
$\mathcal{H}_{\mathrm{VP}}(f) = (\mathcal{H}_{\mathfrak{s}^*} \circ \mathcal{C})(f)$ whenever
$n = \int f\,d\bm{v}$ is nowhere vanishing. -/
theorem vpHamiltonian_eq_sStarHamiltonian_comp_collectivize (δ Λ : ℝ)
    {f : PhaseFn} (hf : IsSchwartzPhase f) (hn : ∀ z, velDensity f z ≠ 0) :
    vpHamiltonian δ Λ f = sStarHamiltonian δ Λ (collectivize f) := by
  let n : Torus2 → ℝ := velDensity f
  let P : Torus2 → Vec2 := velMomentum f
  let u : Torus2 → Vec2 := fun z ↦ (n z)⁻¹ • P z
  have hn_sm : IsSmoothTorus n := hf.isSmoothTorus_velDensity
  have hP_sm : IsSmoothTorusVec P := hf.isSmoothTorusVec_velMomentum
  have hu_sm : IsSmoothTorusVec u := IsSmoothTorusVec.smul_fun (hn_sm.inv hn) hP_sm
  have hpt_vel : ∀ z : Torus2,
      (∫ v, ‖v - u z‖ ^ 2 * f z v) =
        (∫ v, ‖v‖ ^ 2 * f z v) - 2 * ⟪u z, P z⟫_ℝ + ‖u z‖ ^ 2 * n z := fun z ↦ by
    let t1 : Vec2 → ℝ := fun v ↦ ‖v‖ ^ 2 * f z v
    let t2 : Vec2 → ℝ := fun v ↦ (-2) * (⟪v, u z⟫_ℝ * f z v)
    let t3 : Vec2 → ℝ := fun v ↦ ‖u z‖ ^ 2 * f z v
    have ht1 : Integrable t1 volume :=
      (isPolyGrowthPhase_norm_sq.mul_isSchwartzPhase hf).integrable_vel z
    have hinner_int : Integrable (fun v ↦ ⟪v, u z⟫_ℝ * f z v) volume := by
      have heq : (fun v ↦ ⟪v, u z⟫_ℝ * f z v) =
          fun v ↦ u z 0 * (v 0 * f z v) + u z 1 * (v 1 * f z v) := by
        ext v; rw [inner_vec2_eq]; ring
      rw [heq]
      exact (((isPolyGrowthPhase_velCoord 0).mul_isSchwartzPhase hf).integrable_vel z |>.const_mul
        _).add
        (((isPolyGrowthPhase_velCoord 1).mul_isSchwartzPhase hf).integrable_vel z |>.const_mul _)
    have ht2 : Integrable t2 volume := hinner_int.const_mul (-2)
    have ht3 : Integrable t3 volume := (hf.integrable_vel z).const_mul (‖u z‖ ^ 2)
    have hsplit : (fun v ↦ ‖v - u z‖ ^ 2 * f z v) = fun v ↦ (t1 v + t2 v) + t3 v := by
      ext v
      dsimp [t1, t2, t3]
      rw [norm_sub_sq_real]
      ring
    have hinner_val : (∫ v, ⟪v, u z⟫_ℝ * f z v) = ⟪u z, P z⟫_ℝ := by
      have heq : (fun v ↦ ⟪v, u z⟫_ℝ * f z v) =
          fun v ↦ u z 0 * (v 0 * f z v) + u z 1 * (v 1 * f z v) := by
        ext v; rw [inner_vec2_eq]; ring
      rw [heq, integral_add
          (((isPolyGrowthPhase_velCoord 0).mul_isSchwartzPhase hf).integrable_vel z |>.const_mul _)
          (((isPolyGrowthPhase_velCoord 1).mul_isSchwartzPhase hf).integrable_vel z |>.const_mul _),
        integral_const_mul, integral_const_mul, inner_vec2_eq]
      simp [P, velMomentum_apply]
    rw [hsplit, integral_add (f := fun v ↦ t1 v + t2 v) (ht1.add ht2) ht3,
      integral_add (f := t1) (g := t2) ht1 ht2]
    dsimp [t1, t2, t3]
    rw [integral_const_mul, hinner_val, integral_const_mul]
    simp only [n, velDensity_def]
    ring
  have hcancel : ∀ z : Torus2,
      (∫ v, ‖v - u z‖ ^ 2 * f z v) + ‖u z‖ ^ 2 * n z = ∫ v, ‖v‖ ^ 2 * f z v := fun z ↦ by
    rw [hpt_vel z]
    have h1 : ⟪u z, P z⟫_ℝ = (n z)⁻¹ * ‖P z‖ ^ 2 := by
      simp only [u, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have h2 : ‖u z‖ ^ 2 * n z = (n z)⁻¹ * ‖P z‖ ^ 2 := by
      simp only [u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hnz := hn z
      field_simp [hnz]
    linarith
  have hsm1 : IsSmoothTorus (fun z ↦ ∫ v, ‖v - u z‖ ^ 2 * f z v) := by
    have heq : (fun z ↦ ∫ v, ‖v - u z‖ ^ 2 * f z v) =
        fun z ↦ (∫ v, ‖v‖ ^ 2 * f z v) - 2 * ⟪u z, P z⟫_ℝ +
          ⟪u z, u z⟫_ℝ * n z := by
      ext z
      rw [hpt_vel z, real_inner_self_eq_norm_sq]
    rw [heq]
    exact (((isPolyGrowthPhase_norm_sq.mul_isSchwartzPhase hf).isSmoothTorus_integral).sub_fun
      ((hu_sm.inner_fun hP_sm).const_mul 2)).add_fun
      ((hu_sm.inner_fun hu_sm).mul_fun hn_sm)
  have hsm2 : IsSmoothTorus (fun z ↦ ‖u z‖ ^ 2 * n z) := by
    have heq : (fun z ↦ ‖u z‖ ^ 2 * n z) = fun z ↦ ⟪u z, u z⟫_ℝ * n z := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact (hu_sm.inner_fun hu_sm).mul_fun hn_sm
  have hkin_int :
      (∫ z, ∫ v, ‖v - u z‖ ^ 2 * f z v ∂volume ∂torusMeasure) +
        (∫ z, ‖u z‖ ^ 2 * n z ∂torusMeasure) =
      ∫ z, ∫ v, ‖v‖ ^ 2 * f z v ∂volume ∂torusMeasure := by
    rw [← integral_add hsm1.integrable hsm2.integrable]
    congr 1; ext z
    exact hcancel z
  rw [vpHamiltonian_def, sStarHamiltonian_def, collectivize_def]
  change 2⁻¹ * (∫ z, ∫ v, ‖v‖ ^ 2 * f z v ∂volume ∂torusMeasure) +
      δ ^ 2 * Λ ^ 2 * 2⁻¹ *
        ∫ z, ‖torusGrad (poissonPotential δ Λ n) z‖ ^ 2 ∂torusMeasure =
    2⁻¹ * (∫ z, ∫ v, ‖v - u z‖ ^ 2 * f z v ∂volume ∂torusMeasure) +
      2⁻¹ * (∫ z, ‖u z‖ ^ 2 * n z ∂torusMeasure) +
      δ ^ 2 * Λ ^ 2 * 2⁻¹ *
        ∫ z, ‖torusGrad (poissonPotential δ Λ n) z‖ ^ 2 ∂torusMeasure
  linarith

end Papers.arxiv_2506_21415
