module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.ContextSpace
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# N-Layer: Context Laplacian, Global Action, and Discrete Field Equations (`arXiv:2512.12944v1`, §5)

Formalizes Section 5 of Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A
Riemannian-Style Framework for Quantum Channels* (`arXiv:2512.12944v1`):

- **Context Laplacian** (`contextLaplacian`): `(Δ f)(C) = ∑_{C' ~ C} w_{CC'} (f(C) - f(C'))` on
  context fields `f : V → E`, together with its Dirichlet energy identity, symmetry, positive
  semidefiniteness, and kernel characterization (`contextLaplacian C f = 0` iff `f` is constant
  across every positive-weight edge).
- **Global self-preservation action** (`globalAction`, `globalActionGeneral`):
  `S[q] = ∑_C F_C(q(C); {q(C')}_{C' ~ C}) + (1/4) ∑_{C, C'} w_{CC'} ‖q(C) - q(C')‖²`
  (counting each unordered edge `{C, C'}` with weight `(1/2) w_{CC'}`), formulated both for
  purely on-site local potentials `F : V → (Fin r → ℝ) → ℝ` (`globalAction`) and for general
  neighbour-dependent potentials `F : V → (V → (Fin r → ℝ)) → ℝ` (`globalActionGeneral`).
- **Discrete self-consistency equations** (`hasFDerivAt_globalAction`,
  `fderiv_globalAction_eq_zero_iff`, `hasFDerivAt_globalActionGeneral`,
  `fderiv_globalActionGeneral_eq_zero_iff`): exact Fréchet derivative of `S[q]` and equivalence
  between stationarity `D S[q★] = 0` and the discrete Euler–Lagrange system. When each `F_C`
  depends only on `q(C)`, stationarity reduces literally to eqs. (5.3)–(5.4),
  `∂_{q_a(C)} F_C(q★) + (Δ q★)_a(C) = 0`; when `F_C` depends on neighbour charges
  `{q(C')}_{C' ~ C}`, stationarity includes the cross-neighbour derivative sum
  `∑_{v ≠ u} ∂_{q_a(u)} F_v(q)` (see `README.md` `## Formalization Notes` #5 and
  `ErrataGeometry.lean`).

## Main declarations

- `contextLaplacian`: weighted graph Laplacian on a `ContextGraph V`.
- `sum_inner_contextLaplacian`, `contextLaplacian_selfAdjoint`,
  `sum_inner_contextLaplacian_nonneg`: Dirichlet energy, symmetry, and non-negativity of `Δ`.
- `contextLaplacian_eq_zero_iff`: kernel characterization of `Δ`.
- `globalAction`, `globalActionGeneral`: on-site and general neighbour-dependent global
  self-preservation action functionals on charge fields.
- `hasFDerivAt_globalAction`, `fderiv_globalAction_eq_zero_iff`: discrete self-consistency
  Euler–Lagrange characterization for on-site `F_C(q(C))` (Proposition 5.4, eqs. (5.3)–(5.4)).
- `hasFDerivAt_globalActionGeneral`, `fderiv_globalActionGeneral_eq_zero_iff`,
  `fderiv_globalActionGeneral_eq_zero_iff_split`: exact Fréchet derivative and stationarity
  characterization for general neighbour-dependent `F_C(q)` including the cross-neighbour sum.

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`, Section 5):
- `\label{eq:context-Laplacian}`: `contextLaplacian`.
- Definition 5.3 (`\label{eq:global-action}`): `globalActionGeneral` (general
  neighbour-dependent form) and `globalAction` (on-site specialization).
- Proposition 5.4 (`\label{eq:discrete-EL}`, `\label{eq:EL-compact}`):
  `hasFDerivAt_globalAction`, `fderiv_globalAction_eq_zero_iff` (exact under on-site `F_C`), and
  `hasFDerivAt_globalActionGeneral`, `fderiv_globalActionGeneral_eq_zero_iff` (exact with
  cross-neighbour terms for general neighbour-dependent `F_C`).

## Formalization notes

See `README.md` (`## Formalization Notes` #5) and `ErrataGeometry.lean`: Proposition 5.4 omits the
cross-neighbour sum `∑_{v ≠ u} ∂_{q_a(u)} F_v(q)` when `F_v` depends on neighbour charges
`{q(C')}_{C' ~ C}` as allowed in Definition 5.3 eq. (5.2).
-/

public section

namespace Papers.arxiv_2512_12944

/-! ### Section 5.1: Context Laplacian and Dirichlet Energy -/

section ContextLaplacian

variable {V : Type*} [Fintype V] (C : ContextGraph V)

/-- The context Laplacian `(Δ f)(u) = ∑ v, w_{uv} • (f u - f v)` acting on vector-valued fields
`f : V → E` over a context graph `C`. -/
def contextLaplacian {E : Type*} [AddCommGroup E] [Module ℝ E] (f : V → E) (u : V) : E :=
  ∑ v : V, C.weight u v • (f u - f v)

theorem contextLaplacian_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : V → E) (u : V) :
    contextLaplacian C f u = ∑ v : V, C.weight u v • (f u - f v) := by rfl

@[simp]
theorem contextLaplacian_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (f : V → E) (u : V) :
    contextLaplacian C f u = ∑ v : V, C.weight u v • (f u - f v) := by rfl

@[simp]
theorem contextLaplacian_zero {E : Type*} [AddCommGroup E] [Module ℝ E] :
    contextLaplacian C (0 : V → E) = 0 := by
  ext u
  simp

@[simp]
theorem contextLaplacian_const {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    contextLaplacian C (fun _ : V ↦ x) = 0 := by
  ext u
  simp

theorem contextLaplacian_add {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : V → E) :
    contextLaplacian C (f + g) = contextLaplacian C f + contextLaplacian C g := by
  ext u
  simp only [contextLaplacian_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [add_sub_add_comm, smul_add]

theorem contextLaplacian_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (f : V → E) :
    contextLaplacian C (c • f) = c • contextLaplacian C f := by
  ext u
  simp only [contextLaplacian_def, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← smul_sub, smul_comm]

/-- **Dirichlet energy / Green's identity** for the context Laplacian on a real inner product
space `E`: `∑ u, ⟪f u, (Δ h) u⟫ = (1/2) ∑ u, ∑ v, w_{uv} ⟪f u - f v, h u - h v⟫`. -/
theorem sum_inner_contextLaplacian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f h : V → E) :
    ∑ u : V, inner (𝕜 := ℝ) (f u) (contextLaplacian C h u) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        C.weight u v * inner (𝕜 := ℝ) (f u - f v) (h u - h v) := by
  have h1 :
      ∑ u : V, inner (𝕜 := ℝ) (f u) (contextLaplacian C h u) =
        ∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [contextLaplacian_def, inner_sum, inner_smul_right]
  have h2 :
      ∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v) =
        ∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f v) (h v - h u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [C.weight_symm v u]
  have h3 :
      (2 : ℝ) * ∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v) =
        ∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u - f v) (h u - h v) := by
    calc
      (2 : ℝ) * ∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v)
        = (∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v)) +
            (∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v)) := two_mul _
      _ = (∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v)) +
            (∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f v) (h v - h u)) := by
          rw [h2]
      _ = ∑ u : V, ∑ v : V,
            (C.weight u v * inner (𝕜 := ℝ) (f u) (h u - h v) +
              C.weight u v * inner (𝕜 := ℝ) (f v) (h v - h u)) := by
          simp only [← Finset.sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, C.weight u v * inner (𝕜 := ℝ) (f u - f v) (h u - h v) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← neg_sub (h u) (h v), inner_neg_right, inner_sub_left]
          ring
  linarith

/-- Symmetry (self-adjointness) of the context Laplacian with respect to the vertex-summed
inner product. -/
theorem contextLaplacian_selfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f h : V → E) :
    ∑ u : V, inner (𝕜 := ℝ) (f u) (contextLaplacian C h u) =
      ∑ u : V, inner (𝕜 := ℝ) (contextLaplacian C f u) (h u) := by
  have hrhs :
      ∑ u : V, inner (𝕜 := ℝ) (contextLaplacian C f u) (h u) =
        ∑ u : V, inner (𝕜 := ℝ) (h u) (contextLaplacian C f u) :=
    Finset.sum_congr rfl fun u _ ↦ real_inner_comm _ _
  rw [hrhs, sum_inner_contextLaplacian C f h, sum_inner_contextLaplacian C h f]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [real_inner_comm]

/-- Positive semidefiniteness of the context Laplacian: `0 ≤ ∑ u, ⟪f u, (Δ f) u⟫`. -/
theorem sum_inner_contextLaplacian_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E) :
    0 ≤ ∑ u : V, inner (𝕜 := ℝ) (f u) (contextLaplacian C f u) := by
  rw [sum_inner_contextLaplacian]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  exact mul_nonneg (C.weight_nonneg u v) real_inner_self_nonneg

/-- Kernel characterization of the context Laplacian: `Δ f = 0` iff `f u = f v` whenever
`w_{uv} > 0`. -/
theorem contextLaplacian_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E) :
    contextLaplacian C f = 0 ↔ ∀ u v : V, 0 < C.weight u v → f u = f v := by
  constructor
  · intro hΔ u v hw
    have hsum : ∑ x : V, ∑ y : V,
        C.weight x y * inner (𝕜 := ℝ) (f x - f y) (f x - f y) = 0 := by
      have h0 : ∑ x : V, inner (𝕜 := ℝ) (f x) (contextLaplacian C f x) = 0 := by
        simp only [hΔ, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero]
      rw [sum_inner_contextLaplacian] at h0
      linarith
    have hterm :
        C.weight u v * inner (𝕜 := ℝ) (f u - f v) (f u - f v) = 0 := by
      have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦
          mul_nonneg (C.weight_nonneg x y) real_inner_self_nonneg).mp hsum u (Finset.mem_univ u)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (C.weight_nonneg u y) real_inner_self_nonneg).mp houter v (Finset.mem_univ v)
    rcases mul_eq_zero.mp hterm with hw0 | hinner
    · exact absurd hw0 hw.ne'
    · exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
  · intro hconst
    ext u
    simp only [contextLaplacian_def, Pi.zero_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rcases lt_or_eq_of_le (C.weight_nonneg u v) with hw | hw
    · simp [hconst u v hw]
    · simp [← hw]

end ContextLaplacian

/-! ### Section 5.2: Global Self-Preservation Action and Discrete Euler–Lagrange Equations -/

section GlobalAction

variable {V : Type*} [Fintype V] (C : ContextGraph V)

/-- Coordinate evaluation continuous linear functional `p ↦ p u a` on `V → (Fin r → ℝ)`. -/
noncomputable def coordCLM {r : ℕ} (u : V) (a : Fin r) : (V → (Fin r → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ (Fin r → ℝ)) u)

omit [Fintype V] in
@[simp]
theorem coordCLM_apply {r : ℕ} (u : V) (a : Fin r) (p : V → (Fin r → ℝ)) :
    coordCLM u a p = p u a := by rfl

/-- Linear functional pairing a variation `h : V → (Fin r → ℝ)` against `contextLaplacian C q`. -/
noncomputable def laplacianDualCLM {r : ℕ} (q : V → (Fin r → ℝ)) :
    (V → (Fin r → ℝ)) →L[ℝ] ℝ :=
  ∑ u : V, ∑ a : Fin r, contextLaplacian C q u a • coordCLM u a

@[simp]
theorem laplacianDualCLM_apply {r : ℕ} (q h : V → (Fin r → ℝ)) :
    laplacianDualCLM C q h = ∑ u : V, ∑ a : Fin r, contextLaplacian C q u a * h u a := by
  simp [laplacianDualCLM, smul_eq_mul]

/-- Global self-preservation action on a charge field `q : V → (Fin r → ℝ)`:
`S[q] = ∑_u F_u(q(u)) + (1/4) ∑_{u, v} w_{uv} ‖q(u) - q(v)‖²`
(where `(1/4) ∑_{u, v}` counts each unordered coupled pair `{u, v}` with weight `(1/2) w_{uv}`). -/
noncomputable def globalAction {r : ℕ} (F : V → (Fin r → ℝ) → ℝ) (q : V → (Fin r → ℝ)) : ℝ :=
  ∑ u : V, F u (q u) +
    (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, (q u a - q v a) ^ 2

theorem globalAction_def {r : ℕ} (F : V → (Fin r → ℝ) → ℝ) (q : V → (Fin r → ℝ)) :
    globalAction C F q =
      ∑ u : V, F u (q u) +
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, (q u a - q v a) ^ 2 := by
  rfl

private theorem hasFDerivAt_finset_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    {f : ι → E → F} {f' : ι → E →L[ℝ] F} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    · ext y
      simp [Finset.sum_insert ha]
    · simp [Finset.sum_insert ha]

/-- Exact Fréchet derivative of the coupling energy `(1/4) ∑_{u, v} w_{uv} ‖q(u) - q(v)‖²` at `q`,
identifying its gradient with the context Laplacian `Δ q`. -/
private theorem hasFDerivAt_couplingEnergy {r : ℕ} (q : V → (Fin r → ℝ)) :
    HasFDerivAt
      (fun p : V → (Fin r → ℝ) ↦
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, (p u a - p v a) ^ 2)
      (laplacianDualCLM C q) q := by
  have hdiff : ∀ u v : V, ∀ a : Fin r,
      HasFDerivAt (fun p : V → (Fin r → ℝ) ↦ (p u a - p v a) ^ 2)
        ((2 * (q u a - q v a)) • (coordCLM u a - coordCLM v a)) q := by
    intro u v a
    have hu : HasFDerivAt (fun p : V → (Fin r → ℝ) ↦ p u a) (coordCLM u a) q :=
      (coordCLM u a).hasFDerivAt
    have hv : HasFDerivAt (fun p : V → (Fin r → ℝ) ↦ p v a) (coordCLM v a) q :=
      (coordCLM v a).hasFDerivAt
    convert (hu.sub hv).mul (hu.sub hv) using 1
    · ext p
      simp [pow_two]
    · ext h
      simp [smul_eq_mul]
      ring
  have hsum :
      HasFDerivAt
        (fun p : V → (Fin r → ℝ) ↦
          (1 / 4 : ℝ) * ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
            C.weight u v * ∑ a ∈ Finset.univ, (p u a - p v a) ^ 2)
        ((1 / 4 : ℝ) • ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, C.weight u v • ∑ a ∈ Finset.univ,
          (2 * (q u a - q v a)) • (coordCLM u a - coordCLM v a)) q := by
    refine HasFDerivAt.const_mul ?_ (1 / 4 : ℝ)
    refine hasFDerivAt_finset_sum Finset.univ fun u _ ↦
      hasFDerivAt_finset_sum Finset.univ fun v _ ↦ ?_
    refine HasFDerivAt.const_mul ?_ (C.weight u v)
    exact hasFDerivAt_finset_sum Finset.univ fun a _ ↦ hdiff u v a
  convert hsum using 1
  ext h
  simp only [laplacianDualCLM_apply, FunLike.coe_smul, sum_apply,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, coordCLM_apply, smul_eq_mul]
  have hswap :
      ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, 2 * (q u a - q v a) * h v a =
        -∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, 2 * (q u a - q v a) * h u a := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [C.weight_symm v u, ← mul_neg]
    congr 1
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hsplit :
      ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, 2 * (q u a - q v a) * (h u a - h v a) =
        (∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, 2 * (q u a - q v a) * h u a) -
          (∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, 2 * (q u a - q v a) * h v a) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← mul_sub]
    congr 1
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsplit, hswap, sub_neg_eq_add, ← two_mul]
  have hfactor :
      ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, 2 * (q u a - q v a) * h u a =
        2 * ∑ u : V, ∑ a : Fin r, contextLaplacian C q u a * h u a := by
    simp only [contextLaplacian_def, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc
      ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, 2 * (q u a - q v a) * h u a
        = ∑ u : V, ∑ v : V, ∑ a : Fin r, 2 * (C.weight u v * (q u a - q v a) * h u a) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ u : V, ∑ a : Fin r, ∑ v : V, 2 * (C.weight u v * (q u a - q v a) * h u a) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = 2 * ∑ u : V, ∑ a : Fin r, (∑ v : V, C.weight u v * (q u a - q v a)) * h u a := by
          simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hfactor]
  ring

/-- Exact Fréchet derivative of the global self-preservation action `globalAction C F` at `q`. -/
theorem hasFDerivAt_globalAction {r : ℕ} {F : V → (Fin r → ℝ) → ℝ}
    {F' : V → (Fin r → ℝ) →L[ℝ] ℝ} {q : V → (Fin r → ℝ)}
    (hF : ∀ u : V, HasFDerivAt (F u) (F' u) (q u)) :
    HasFDerivAt (globalAction C F)
      ((∑ u ∈ Finset.univ, (F' u).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ (Fin r → ℝ)) u)) +
        laplacianDualCLM C q) q := by
  have hlocal :
      HasFDerivAt (fun p : V → (Fin r → ℝ) ↦ ∑ u ∈ Finset.univ, F u (p u))
        (∑ u ∈ Finset.univ, (F' u).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ (Fin r → ℝ)) u)) q := by
    refine hasFDerivAt_finset_sum Finset.univ fun u _ ↦ ?_
    exact (hF u).comp q
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ (Fin r → ℝ)) u).hasFDerivAt
  exact hlocal.add (hasFDerivAt_couplingEnergy C q)

/-- **Discrete self-consistency equations** (Proposition 5.4, `\label{eq:discrete-EL}` and
`\label{eq:EL-compact}`): a charge configuration `q` is a stationary point of `globalAction C F`
iff for every context `u` and charge index `a`,
`∂_{q_a(u)} F_u(q(u)) + (Δ q)_a(u) = 0`. -/
theorem fderiv_globalAction_eq_zero_iff {r : ℕ} {F : V → (Fin r → ℝ) → ℝ}
    {q : V → (Fin r → ℝ)} (hF : ∀ u : V, DifferentiableAt ℝ (F u) (q u)) :
    fderiv ℝ (globalAction C F) q = 0 ↔
      ∀ (u : V) (a : Fin r),
        fderiv ℝ (F u) (q u) (Pi.single a 1) + contextLaplacian C q u a = 0 := by
  classical
  have hFD := (hasFDerivAt_globalAction C (fun u ↦ (hF u).hasFDerivAt)).fderiv
  rw [hFD]
  constructor
  · intro hzero u a
    have happ := DFunLike.congr_fun hzero
      (Pi.single (M := fun _ : V ↦ (Fin r → ℝ)) u (Pi.single a (1 : ℝ)))
    simp only [FunLike.coe_add, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, laplacianDualCLM_apply, Pi.add_apply,
      zero_apply] at happ
    have h1 :
        ∑ v : V, fderiv ℝ (F v) (q v)
            (Pi.single (M := fun _ : V ↦ (Fin r → ℝ)) u (Pi.single a (1 : ℝ)) v) =
          fderiv ℝ (F u) (q u) (Pi.single a 1) := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu
        simp [Pi.single_eq_of_ne hvu]
      · intro hu
        exact absurd (Finset.mem_univ u) hu
    have h2 :
        ∑ v : V, ∑ b : Fin r,
          contextLaplacian C q v b *
            (Pi.single (M := fun _ : V ↦ (Fin r → ℝ)) u (Pi.single a (1 : ℝ)) v b) =
          contextLaplacian C q u a := by
      rw [Finset.sum_eq_single u]
      · simp only [Pi.single_eq_same]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          simp [Pi.single_eq_of_ne hba]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · intro v _ hvu
        simp [Pi.single_eq_of_ne hvu]
      · intro hu
        exact absurd (Finset.mem_univ u) hu
    linarith
  · intro hEL
    ext h
    simp only [FunLike.coe_add, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, laplacianDualCLM_apply, Pi.add_apply,
      zero_apply]
    have hdecomp : ∀ u : V, h u = ∑ a : Fin r, h u a • Pi.single a (1 : ℝ) := by
      intro u
      ext b
      simp [Pi.single_apply]
    have hterm : ∀ u : V,
        fderiv ℝ (F u) (q u) (h u) + ∑ a : Fin r, contextLaplacian C q u a * h u a = 0 := by
      intro u
      calc
        fderiv ℝ (F u) (q u) (h u) + ∑ a : Fin r, contextLaplacian C q u a * h u a
          = fderiv ℝ (F u) (q u) (∑ a : Fin r, h u a • Pi.single a (1 : ℝ)) +
              ∑ a : Fin r, contextLaplacian C q u a * h u a := by
            conv_lhs => arg 1; rw [hdecomp u]
        _ = ∑ a : Fin r, (h u a * fderiv ℝ (F u) (q u) (Pi.single a 1) +
              contextLaplacian C q u a * h u a) := by
            rw [map_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [map_smul, smul_eq_mul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            have ha := hEL u a
            calc
              h u a * fderiv ℝ (F u) (q u) (Pi.single a 1) + contextLaplacian C q u a * h u a
                = h u a * (fderiv ℝ (F u) (q u) (Pi.single a 1) + contextLaplacian C q u a) := by
                  ring
              _ = 0 := by rw [ha, mul_zero]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun u _ ↦ hterm u

/-- General neighbour-dependent global self-preservation action on a charge field
`q : V → (Fin r → ℝ)` (Definition 5.3, `\label{eq:global-action}`):
`S[q] = ∑_u F_u(q) + (1/4) ∑_{u, v} w_{uv} ‖q(u) - q(v)‖²`,
where each local self-preservation functional `F_u` may depend on the full charge field `q`
(in particular on both `q(u)` and neighbour charges `{q(v)}_{v ~ u}`). -/
noncomputable def globalActionGeneral {r : ℕ} (F : V → (V → (Fin r → ℝ)) → ℝ)
    (q : V → (Fin r → ℝ)) : ℝ :=
  ∑ u : V, F u q +
    (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, (q u a - q v a) ^ 2

theorem globalActionGeneral_def {r : ℕ} (F : V → (V → (Fin r → ℝ)) → ℝ)
    (q : V → (Fin r → ℝ)) :
    globalActionGeneral C F q =
      ∑ u : V, F u q +
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, C.weight u v * ∑ a : Fin r, (q u a - q v a) ^ 2 := by
  rfl

/-- When each local functional depends only on the on-site charge `q u`, `globalActionGeneral`
coincides with `globalAction`. -/
theorem globalActionGeneral_eq_globalAction {r : ℕ} (F : V → (Fin r → ℝ) → ℝ)
    (q : V → (Fin r → ℝ)) :
    globalActionGeneral C (fun u p ↦ F u (p u)) q = globalAction C F q := by
  rfl

/-- Exact Fréchet derivative of the general neighbour-dependent global self-preservation action
`globalActionGeneral C F` at `q`. -/
theorem hasFDerivAt_globalActionGeneral {r : ℕ} {F : V → (V → (Fin r → ℝ)) → ℝ}
    {F' : V → (V → (Fin r → ℝ)) →L[ℝ] ℝ} {q : V → (Fin r → ℝ)}
    (hF : ∀ u : V, HasFDerivAt (F u) (F' u) q) :
    HasFDerivAt (globalActionGeneral C F)
      ((∑ u ∈ Finset.univ, F' u) + laplacianDualCLM C q) q := by
  have hlocal :
      HasFDerivAt (fun p : V → (Fin r → ℝ) ↦ ∑ u ∈ Finset.univ, F u p)
        (∑ u ∈ Finset.univ, F' u) q :=
    hasFDerivAt_finset_sum Finset.univ fun u _ ↦ hF u
  exact hlocal.add (hasFDerivAt_couplingEnergy C q)

/-- Exact discrete stationarity characterization for the general neighbour-dependent action
`globalActionGeneral C F`: `D S[q] = 0` iff for every context `u` and charge index `a`,
`(∑_v ∂_{q_a(u)} F_v(q)) + (Δ q)_a(u) = 0`. -/
theorem fderiv_globalActionGeneral_eq_zero_iff [DecidableEq V] {r : ℕ}
    {F : V → (V → (Fin r → ℝ)) → ℝ} {q : V → (Fin r → ℝ)}
    (hF : ∀ u : V, DifferentiableAt ℝ (F u) q) :
    fderiv ℝ (globalActionGeneral C F) q = 0 ↔
      ∀ (u : V) (a : Fin r),
        (∑ v : V, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1))) +
          contextLaplacian C q u a = 0 := by
  have hFD := (hasFDerivAt_globalActionGeneral C (fun u ↦ (hF u).hasFDerivAt)).fderiv
  rw [hFD]
  constructor
  · intro hzero u a
    have happ := DFunLike.congr_fun hzero
      (Pi.single (M := fun _ : V ↦ (Fin r → ℝ)) u (Pi.single a (1 : ℝ)))
    simp only [FunLike.coe_add, sum_apply, laplacianDualCLM_apply, Pi.add_apply,
      zero_apply] at happ
    have h2 :
        ∑ v : V, ∑ b : Fin r,
          contextLaplacian C q v b *
            (Pi.single (M := fun _ : V ↦ (Fin r → ℝ)) u (Pi.single a (1 : ℝ)) v b) =
          contextLaplacian C q u a := by
      rw [Finset.sum_eq_single u]
      · simp only [Pi.single_eq_same]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          simp [Pi.single_eq_of_ne hba]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · intro v _ hvu
        simp [Pi.single_eq_of_ne hvu]
      · intro hu
        exact absurd (Finset.mem_univ u) hu
    linarith
  · intro hEL
    ext h
    simp only [FunLike.coe_add, sum_apply, laplacianDualCLM_apply, Pi.add_apply, zero_apply]
    have hdecomp :
        h = ∑ u : V, ∑ a : Fin r,
          h u a • Pi.single (M := fun _ : V ↦ (Fin r → ℝ)) u (Pi.single a (1 : ℝ)) := by
      ext u a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single u]
      · simp only [Pi.single_eq_same]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          simp [Pi.single_eq_of_ne hba.symm]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · intro v _ hvu
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Pi.single_eq_of_ne hvu.symm]
      · intro hu
        exact absurd (Finset.mem_univ u) hu
    have hsumF :
        ∑ v : V, fderiv ℝ (F v) q h =
          ∑ u : V, ∑ a : Fin r,
            h u a * ∑ v : V, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1)) := by
      calc
        ∑ v : V, fderiv ℝ (F v) q h
          = ∑ v : V, ∑ u : V, ∑ a : Fin r,
              h u a * fderiv ℝ (F v) q (Pi.single u (Pi.single a 1)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            conv_lhs => rw [hdecomp]
            simp only [map_sum, map_smul, smul_eq_mul]
        _ = ∑ u : V, ∑ v : V, ∑ a : Fin r,
              h u a * fderiv ℝ (F v) q (Pi.single u (Pi.single a 1)) := Finset.sum_comm
        _ = ∑ u : V, ∑ a : Fin r, ∑ v : V,
              h u a * fderiv ℝ (F v) q (Pi.single u (Pi.single a 1)) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ u : V, ∑ a : Fin r,
              h u a * ∑ v : V, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1)) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hsumF, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha := hEL u a
    calc
      h u a * (∑ v : V, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1))) +
          contextLaplacian C q u a * h u a
        = h u a * ((∑ v : V, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1))) +
            contextLaplacian C q u a) := by ring
      _ = 0 := by rw [ha, mul_zero]

omit [Fintype V] in
/-- The partial derivative along `Pi.single u (Pi.single a 1)` agrees with the on-site partial
derivative with respect to the `u`-coordinate `x ↦ f (Function.update q u x)`. -/
theorem fderiv_update_single [Finite V] [DecidableEq V] {r : ℕ} {f : (V → (Fin r → ℝ)) → ℝ}
    {q : V → (Fin r → ℝ)} {u : V} (hf : DifferentiableAt ℝ f q) (a : Fin r) :
    fderiv ℝ (fun x ↦ f (Function.update q u x)) (q u) (Pi.single a 1) =
      fderiv ℝ f q (Pi.single u (Pi.single a 1)) := by
  have : Fintype V := Fintype.ofFinite V
  let L : (Fin r → ℝ) →L[ℝ] (V → (Fin r → ℝ)) :=
    ContinuousLinearMap.single ℝ (fun _ : V ↦ (Fin r → ℝ)) u
  have hupd : HasFDerivAt (fun x : Fin r → ℝ ↦ Function.update q u x) L (q u) := by
    have hfun :
        (fun x : Fin r → ℝ ↦ Function.update q u x) =
          fun x ↦ (q - Pi.single u (q u)) + L x := by
      ext x v b
      by_cases hv : v = u
      · subst hv
        simp [L]
      · simp [L, Function.update_of_ne hv, Pi.single_eq_of_ne hv]
    rw [hfun]
    simpa using (hasFDerivAt_const (q - Pi.single u (q u)) (q u)).add L.hasFDerivAt
  have hf' : HasFDerivAt f (fderiv ℝ f q) (Function.update q u (q u)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  have hcomp :
      HasFDerivAt (fun x : Fin r → ℝ ↦ f (Function.update q u x)) ((fderiv ℝ f q).comp L) (q u) :=
    hf'.comp (q u) hupd
  rw [hcomp.fderiv]
  rfl

/-- Splits the total derivative `∑_v ∂_{q_a(u)} F_v(q)` into the on-site partial derivative
`∂_{q_a(u)} F_u(q)` and the cross-neighbour contribution `∑_{v ≠ u} ∂_{q_a(u)} F_v(q)`. -/
theorem sum_fderiv_single_eq_update_add_erase [DecidableEq V] {r : ℕ}
    {F : V → (V → (Fin r → ℝ)) → ℝ} {q : V → (Fin r → ℝ)} {u : V}
    (hFu : DifferentiableAt ℝ (F u) q) (a : Fin r) :
    ∑ v : V, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1)) =
      fderiv ℝ (fun x ↦ F u (Function.update q u x)) (q u) (Pi.single a 1) +
        ∑ v ∈ Finset.univ.erase u, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1)) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), fderiv_update_single hFu a]

/-- Split form of `fderiv_globalActionGeneral_eq_zero_iff`, isolating the on-site term
`∂_{q_a(u)} F_u(q)` from the cross-neighbour sum `∑_{v ≠ u} ∂_{q_a(u)} F_v(q)`. -/
theorem fderiv_globalActionGeneral_eq_zero_iff_split [DecidableEq V] {r : ℕ}
    {F : V → (V → (Fin r → ℝ)) → ℝ} {q : V → (Fin r → ℝ)}
    (hF : ∀ u : V, DifferentiableAt ℝ (F u) q) :
    fderiv ℝ (globalActionGeneral C F) q = 0 ↔
      ∀ (u : V) (a : Fin r),
        fderiv ℝ (fun x ↦ F u (Function.update q u x)) (q u) (Pi.single a 1) +
          (∑ v ∈ Finset.univ.erase u, fderiv ℝ (F v) q (Pi.single u (Pi.single a 1))) +
          contextLaplacian C q u a = 0 := by
  rw [fderiv_globalActionGeneral_eq_zero_iff C hF]
  refine forall₂_congr fun u a ↦ ?_
  rw [sum_fderiv_single_eq_update_add_erase (hF u) a]

end GlobalAction

end Papers.arxiv_2512_12944
