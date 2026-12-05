module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Hitchin, "Remarks on the intersection
   of two quadrics", arXiv:2506.23671, https://arxiv.org/abs/2506.23671. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23671.ParabolicHiggs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Intersection of Two Quadrics as a Moduli Space

This module formalizes Section 7 of Nigel Hitchin, *Remarks on the intersection of two quadrics*
(`arXiv:2506.23671`), under standard Lean axioms.

## Main declarations

- `pencilBilinForm`, `isotropicLine`, `isotropicLinePerp`, `orthBundleFiber`: the pencil of
  quadratic forms `q_z = z q - q_1`, the isotropic line `L = K \cdot x`, its `q_z`-orthogonal
  complement `L^\perp(z)`, and the fiber `W(z) = L^\perp(z) / L` of rank `N - 2`.
- `trivialSubbundleFiber`, `annihilatorSubspace`, `kernelSubbundleU`, `wQuotU`: the trivial
  subbundle `L \otimes T_x X \subset W(z)` of rank `N - 3`, the kernel subbundle `U \subset W(z)`
  determined by the annihilator of `y`, and the rank-2 quotient `W(z) / U`.
- `shiftedVec`, `moduliMatrix`, `moduliEndW`, `psiHiggs`: the shifted vectors `v_z`, the
  meromorphic `q_z`-skew-adjoint rank-2 matrix `A(z)_{ij} = (x_i y_j - y_i x_j) / (z - \mu_i)`,
  and its induced Higgs endomorphisms on `W(z)` and `W(z) / U`.
- `wQuotUEquivV`, `psiHiggs_equiv_higgsField`, `wQuotUEquivV_maps_trivialSubbundle`,
  `hitchinFrameMap`, `psiHiggs_comp_hitchinFrameMap`, `hitchinFrameMap_bijective_iff`:
  Proposition 2 identifying `\Psi = A\,dz : W/U \to W/U \otimes K` with the parabolic Higgs
  field `\Phi` both unconditionally via the canonical isomorphism `W/U \simeq K^2` and via the
  explicit frame `e_1 = y_z`, `e_2 = -x_z`.

## Source correspondence

- `laumon12.tex`, Section 7 (lines 240–278), including
  Proposition 2 (lines 264–278).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators Matrix

section ModuliSpace

variable {K : Type*} [Field K]

/-! ### Pencil of quadrics `q_z`, `L^\perp(z)`, `W(z)`, and `U` -/

/-- The symmetric bilinear form `q_z(u, v) = \sum_i (z - \mu_i) u_i v_i` of the pencil
`z q - q_1` on `K^N`. -/
def pencilBilinForm {N : ℕ} (μ : Fin N → K) (z : K) : LinearMap.BilinForm K (Fin N → K) :=
  Matrix.toLinearMap₂' K (Matrix.diagonal fun i : Fin N ↦ z - μ i)

lemma pencilBilinForm_def {N : ℕ} (μ : Fin N → K) (z : K) :
    pencilBilinForm μ z =
      Matrix.toLinearMap₂' K (Matrix.diagonal fun i : Fin N ↦ z - μ i) := by rfl

@[simp]
lemma pencilBilinForm_apply {N : ℕ} (μ : Fin N → K) (z : K) (u v : Fin N → K) :
    pencilBilinForm μ z u v = ∑ i : Fin N, (z - μ i) * u i * v i := by
  simp only [pencilBilinForm, Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of the pencil bilinear form `q_z`. -/
lemma pencilBilinForm_symm {N : ℕ} (μ : Fin N → K) (z : K) (u v : Fin N → K) :
    pencilBilinForm μ z u v = pencilBilinForm μ z v u := by
  simp only [pencilBilinForm_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On the diagonal, `q_z(u, u) = z q(u) - q_1(u)`. -/
lemma pencilBilinForm_diag {N : ℕ} (μ : Fin N → K) (z : K) (u : Fin N → K) :
    pencilBilinForm μ z u u = z * quadricForm K N u - quadricForm1 μ u := by
  simp only [pencilBilinForm_apply, quadricForm_apply, quadricForm1_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every point `x \in X = Q \cap Q_1` is isotropic for `q_z`. -/
theorem pencilBilinForm_x_x {N : ℕ} {μ x : Fin N → K} (hx : OnQuadricIntersection μ x) (z : K) :
    pencilBilinForm μ z x x = 0 := by
  rcases (onQuadricIntersection_def μ x).mp hx with ⟨_, hq, hq1⟩
  rw [pencilBilinForm_diag, hq, hq1]
  ring

/-- The isotropic line `L = K \cdot x \subset K^N` determined by a point `x \in X`. -/
def isotropicLine {N : ℕ} (x : Fin N → K) : Submodule K (Fin N → K) :=
  Submodule.span K {x}

lemma isotropicLine_def {N : ℕ} (x : Fin N → K) :
    isotropicLine x = Submodule.span K {x} := by rfl

@[simp]
lemma mem_isotropicLine_iff {N : ℕ} {x u : Fin N → K} :
    u ∈ isotropicLine x ↔ ∃ c : K, c • x = u := by
  rw [isotropicLine_def, Submodule.mem_span_singleton]

/-- The isotropic line `L = K \cdot x` is 1-dimensional for `x \ne 0`. -/
theorem finrank_isotropicLine {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    Module.finrank K (isotropicLine x) = 1 := by
  rw [isotropicLine_def]
  exact finrank_span_singleton hx

/-- The `q_z`-orthogonal complement `L^\perp(z) = \{u \in K^N \mid \sum_i (z - \mu_i) x_i u_i = 0\}`
of `L = K \cdot x`. -/
def isotropicLinePerp {N : ℕ} (μ x : Fin N → K) (z : K) : Submodule K (Fin N → K) where
  carrier := {u | ∑ i : Fin N, (z - μ i) * x i * u i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin N, (z - μ i) * x i * (u i + v i) = 0
    have hu' : ∑ i : Fin N, (z - μ i) * x i * u i = 0 := hu
    have hv' : ∑ i : Fin N, (z - μ i) * x i * v i = 0 := hv
    simp only [mul_add, Finset.sum_add_distrib, hu', hv', add_zero]
  zero_mem' := by simp
  smul_mem' c u hu := by
    change ∑ i : Fin N, (z - μ i) * x i * (c * u i) = 0
    have hu' : ∑ i : Fin N, (z - μ i) * x i * u i = 0 := hu
    calc
      ∑ i : Fin N, (z - μ i) * x i * (c * u i)
        = c * ∑ i : Fin N, (z - μ i) * x i * u i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hu', mul_zero]

@[simp]
lemma mem_isotropicLinePerp_iff {N : ℕ} {μ x u : Fin N → K} {z : K} :
    u ∈ isotropicLinePerp μ x z ↔ ∑ i : Fin N, (z - μ i) * x i * u i = 0 := by rfl

lemma mem_isotropicLinePerp_iff_pencilBilinForm {N : ℕ} {μ x u : Fin N → K} {z : K} :
    u ∈ isotropicLinePerp μ x z ↔ pencilBilinForm μ z x u = 0 := by
  simp [mem_isotropicLinePerp_iff]

/-- On `Q \cap Q_1`, the isotropic line `L` lies inside the affine tangent space `T_x`. -/
theorem isotropicLine_le_tangentSubspace {N : ℕ} {μ x : Fin N → K}
    (hx : OnQuadricIntersection μ x) :
    isotropicLine x ≤ tangentSubspace μ x := by
  rcases (onQuadricIntersection_iff μ x).mp hx with ⟨_, hq, hq1⟩
  intro u hu
  rcases mem_isotropicLine_iff.mp hu with ⟨c, rfl⟩
  rw [mem_tangentSubspace_iff]
  refine ⟨?_, ?_⟩
  · calc
      ∑ i : Fin N, x i * (c * x i) = c * ∑ i : Fin N, x i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hq, mul_zero]
  · calc
      ∑ i : Fin N, μ i * x i * (c * x i) = c * ∑ i : Fin N, μ i * x i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hq1, mul_zero]

/-- The affine tangent subspace `T_x` is contained in `L^\perp(z)` for every `z`. -/
theorem tangentSubspace_le_isotropicLinePerp {N : ℕ} (μ x : Fin N → K) (z : K) :
    tangentSubspace μ x ≤ isotropicLinePerp μ x z := by
  intro u hu
  rw [mem_tangentSubspace_iff] at hu
  rw [mem_isotropicLinePerp_iff]
  calc
    ∑ i : Fin N, (z - μ i) * x i * u i
      = z * (∑ i : Fin N, x i * u i) - ∑ i : Fin N, μ i * x i * u i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [hu.1, hu.2]; ring

/-- On `Q \cap Q_1`, `L \subseteq L^\perp(z)` for every `z`. -/
theorem isotropicLine_le_isotropicLinePerp {N : ℕ} {μ x : Fin N → K}
    (hx : OnQuadricIntersection μ x) (z : K) :
    isotropicLine x ≤ isotropicLinePerp μ x z :=
  (isotropicLine_le_tangentSubspace hx).trans (tangentSubspace_le_isotropicLinePerp μ x z)

/-- Helper: every point on `Q \cap Q_1` with distinct `\mu_i` forces `3 \le N`. -/
private lemma three_le_of_onQuadricIntersection {N : ℕ} {μ x : Fin N → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) : 3 ≤ N := by
  obtain ⟨i, j, k, hij, hik, hjk, _⟩ := support_exists_three_ne_zero hμ hx
  have hcard : ({i, j, k} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]; simp [hij, hik]
  have hle := Finset.card_le_univ ({i, j, k} : Finset (Fin N))
  rw [hcard, Fintype.card_fin] at hle
  exact hle

/-- The linear functional `u \mapsto q_z(x, u) = \sum_i (z - \mu_i) x_i u_i`. -/
private def perpFunctional {N : ℕ} (μ x : Fin N → K) (z : K) : (Fin N → K) →ₗ[K] K where
  toFun u := ∑ i : Fin N, (z - μ i) * x i * u i
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For every `z \in K`, the hyperplane `L^\perp(z)` has dimension `N - 1`. -/
theorem finrank_isotropicLinePerp {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (z : K) :
    Module.finrank K (isotropicLinePerp μ x z) = N - 1 := by
  have hker : LinearMap.ker (perpFunctional μ x z) = isotropicLinePerp μ x z := by ext u; rfl
  obtain ⟨i, j, _, hij, _, _, hxi, hxj, _⟩ := support_exists_three_ne_zero hμ hx
  have hne : ∃ a : Fin N, (z - μ a) * x a ≠ 0 := by
    by_cases hzi : z - μ i = 0
    · refine ⟨j, mul_ne_zero (sub_ne_zero.mpr fun hzj ↦ ?_) hxj⟩
      exact hij (hμ (by linear_combination hzj - hzi))
    · exact ⟨i, mul_ne_zero hzi hxi⟩
  obtain ⟨a, ha⟩ := hne
  have hsurj : Function.Surjective (perpFunctional μ x z) := fun c ↦
    ⟨Pi.single a (c / ((z - μ a) * x a)), by
      simp only [perpFunctional, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_div_cancel₀ c ha⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (perpFunctional μ x z)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun, hker] at hrn
  omega

/-- The fiber `W(z) = L^\perp(z) / L` of the degenerate orthogonal bundle on `\mathbb{P}^1`. -/
abbrev orthBundleFiber {N : ℕ} (μ x : Fin N → K) (z : K) :=
  isotropicLinePerp μ x z ⧸ (isotropicLine x).comap (isotropicLinePerp μ x z).subtype

/-- Helper: for `P \le Q \le K^N`, `P.comap Q.subtype` has the same `finrank` as `P`. -/
private lemma finrank_comap_subtype_of_le {N : ℕ} {P Q : Submodule K (Fin N → K)} (h : P ≤ Q) :
    Module.finrank K (P.comap Q.subtype) = Module.finrank K P := by
  have heq : (P.comap Q.subtype).map Q.subtype = P := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h]
  have h1 := Submodule.finrank_map_subtype_eq Q (P.comap Q.subtype)
  rw [heq] at h1
  exact h1.symm

/-- The fiber `W(z) = L^\perp(z) / L` has dimension `N - 2`. -/
theorem finrank_orthBundleFiber {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (z : K) :
    Module.finrank K (orthBundleFiber μ x z) = N - 2 := by
  set L' := (isotropicLine x).comap (isotropicLinePerp μ x z).subtype
  have hL' : Module.finrank K L' = 1 := by
    rw [finrank_comap_subtype_of_le (isotropicLine_le_isotropicLinePerp hx z),
      finrank_isotropicLine ((onQuadricIntersection_iff μ x).mp hx).1]
  have hquot : Module.finrank K (orthBundleFiber μ x z) + Module.finrank K L' =
      Module.finrank K (isotropicLinePerp μ x z) :=
    Submodule.finrank_quotient_add_finrank L'
  rw [hL', finrank_isotropicLinePerp hμ hx z] at hquot
  have h3 := three_le_of_onQuadricIntersection hμ hx
  omega

/-- The trivial subbundle fiber `L \otimes T_x X \subset W(z)`, given by the image of `T_x`
in `W(z) = L^\perp(z) / L`. -/
def trivialSubbundleFiber {N : ℕ} (μ x : Fin N → K) (z : K) :
    Submodule K (orthBundleFiber μ x z) :=
  ((tangentSubspace μ x).comap (isotropicLinePerp μ x z).subtype).map
    (Submodule.mkQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype))

lemma trivialSubbundleFiber_def {N : ℕ} (μ x : Fin N → K) (z : K) :
    trivialSubbundleFiber μ x z =
      ((tangentSubspace μ x).comap (isotropicLinePerp μ x z).subtype).map
        (Submodule.mkQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype)) := by rfl

/-- Helper: dimension of the image in `Q / (L \cap Q)` of a submodule `L \le S \le Q`. -/
private lemma finrank_map_mkQ_of_le {N : ℕ} {L S Q : Submodule K (Fin N → K)}
    (hLS : L ≤ S) (hSQ : S ≤ Q) :
    Module.finrank K ((S.comap Q.subtype).map (Submodule.mkQ (L.comap Q.subtype))) +
      Module.finrank K L = Module.finrank K S := by
  set S' := S.comap Q.subtype
  set L' := L.comap Q.subtype
  let gRaw : S →ₗ[K] S'.map (Submodule.mkQ L') :=
    { toFun := fun u ↦ ⟨Submodule.Quotient.mk ⟨u.1, hSQ u.2⟩,
        Submodule.mem_map.mpr ⟨⟨u.1, hSQ u.2⟩, u.2, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g : (S ⧸ L.comap S.subtype) →ₗ[K] S'.map (Submodule.mkQ L') :=
    Submodule.liftQ (L.comap S.subtype) gRaw (fun u hu ↦ by
      rw [LinearMap.mem_ker]
      ext
      exact (Submodule.Quotient.mk_eq_zero L').mpr hu)
  have hbij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (L.comap S.subtype) w
      have h0 : Submodule.Quotient.mk (p := L') ⟨u.1, hSQ u.2⟩ = 0 := congr_arg Subtype.val hw
      exact (Submodule.Quotient.mk_eq_zero (L.comap S.subtype)).mpr
        ((Submodule.Quotient.mk_eq_zero L').mp h0)
    · rintro ⟨w, hw⟩
      rw [Submodule.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨u.1, hu⟩, rfl⟩
  have hquot : Module.finrank K (S ⧸ L.comap S.subtype) +
      Module.finrank K (L.comap S.subtype) = Module.finrank K S :=
    Submodule.finrank_quotient_add_finrank (L.comap S.subtype)
  rw [(LinearEquiv.ofBijective g hbij).finrank_eq, finrank_comap_subtype_of_le hLS] at hquot
  exact hquot

/-- The trivial subbundle `L \otimes T_x X \subset W(z)` has dimension `N - 3`. -/
theorem finrank_trivialSubbundleFiber {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (z : K) :
    Module.finrank K (trivialSubbundleFiber μ x z) = N - 3 := by
  have h : Module.finrank K (trivialSubbundleFiber μ x z) +
      Module.finrank K (isotropicLine x) = Module.finrank K (tangentSubspace μ x) :=
    finrank_map_mkQ_of_le (isotropicLine_le_tangentSubspace hx)
      (tangentSubspace_le_isotropicLinePerp μ x z)
  rw [finrank_isotropicLine ((onQuadricIntersection_iff μ x).mp hx).1,
    finrank_tangentSubspace hμ hx] at h
  have h3 := three_le_of_onQuadricIntersection hμ hx
  omega

/-- The quotient `W(z) / (L \otimes T_x X)` is 1-dimensional (matching the fiber of
`\mathcal{O}(-1)` in `0 \to L^* \otimes T_x X \to W \to \mathcal{O}(-1) \to 0`). -/
theorem finrank_orthBundleFiber_quot_trivialSubbundle {N : ℕ} {μ x : Fin N → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) (z : K) :
    Module.finrank K (orthBundleFiber μ x z ⧸ trivialSubbundleFiber μ x z) = 1 := by
  have hquot := Submodule.finrank_quotient_add_finrank (trivialSubbundleFiber μ x z)
  rw [finrank_trivialSubbundleFiber hμ hx z, finrank_orthBundleFiber hμ hx z] at hquot
  have h3 := three_le_of_onQuadricIntersection hμ hx
  omega

/-- The annihilator subspace `\{u \in T_x \mid \sum_i y_i u_i = 0\}` of the cotangent vector `y`
inside the affine tangent space `T_x`. -/
def annihilatorSubspace {N : ℕ} (μ x y : Fin N → K) : Submodule K (Fin N → K) where
  carrier := {u | u ∈ tangentSubspace μ x ∧ ∑ i : Fin N, y i * u i = 0}
  add_mem' {u v} hu hv :=
    ⟨(tangentSubspace μ x).add_mem hu.1 hv.1, by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨(tangentSubspace μ x).zero_mem, by simp⟩
  smul_mem' c u hu :=
    ⟨(tangentSubspace μ x).smul_mem c hu.1, by
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin N, y i * (c * u i) = c * ∑ i : Fin N, y i * u i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hu.2, mul_zero]⟩

@[simp]
lemma mem_annihilatorSubspace_iff {N : ℕ} {μ x y u : Fin N → K} :
    u ∈ annihilatorSubspace μ x y ↔ u ∈ tangentSubspace μ x ∧ ∑ i : Fin N, y i * u i = 0 := by rfl

lemma annihilatorSubspace_le_tangentSubspace {N : ℕ} (μ x y : Fin N → K) :
    annihilatorSubspace μ x y ≤ tangentSubspace μ x :=
  fun _ hu ↦ hu.1

/-- On `Q \cap Q_1` with `y \in T^*_{[x]} \mathbb{P}^{N-1}`, `L \subseteq \mathrm{ann}(y)`. -/
theorem isotropicLine_le_annihilatorSubspace {N : ℕ} {μ x y : Fin N → K}
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x) :
    isotropicLine x ≤ annihilatorSubspace μ x y := by
  intro u hu
  refine ⟨isotropicLine_le_tangentSubspace hx hu, ?_⟩
  rcases mem_isotropicLine_iff.mp hu with ⟨c, rfl⟩
  have hxy : ∑ i : Fin N, x i * y i = 0 := mem_cotangentAmbient_iff.mp hy
  calc
    ∑ i : Fin N, y i * (c * x i) = c * ∑ i : Fin N, x i * y i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [hxy, mul_zero]

/-- Duality characterization of the conormal subspace: `y \in \mathrm{span}\{x, \mu x\}` if and
only if `y` annihilates the affine tangent space `T_x`. -/
theorem mem_conormalSubspace_iff_forall_tangent_pairing_eq_zero {N : ℕ} {μ x y : Fin N → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) :
    y ∈ conormalSubspace μ x ↔ ∀ u ∈ tangentSubspace μ x, ∑ i : Fin N, y i * u i = 0 := by
  let ev : (Fin N → K) →ₗ[K] Module.Dual K (tangentSubspace μ x) :=
    { toFun := fun v ↦
        { toFun := fun u ↦ ∑ i : Fin N, v i * u.1 i
          map_add' := fun u₁ u₂ ↦ by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun v₁ v₂ ↦ by ext u; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hle : conormalSubspace μ x ≤ LinearMap.ker ev := by
    intro v hv
    rw [LinearMap.mem_ker]
    ext ⟨u, hu⟩
    rw [mem_tangentSubspace_iff] at hu
    rcases mem_conormalSubspace_iff.mp hv with ⟨t, s, rfl⟩
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, muScale_apply]
    calc
      ∑ i : Fin N, (t * x i + s * (μ i * x i)) * u i
        = t * (∑ i : Fin N, x i * u i) + s * (∑ i : Fin N, μ i * x i * u i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hu.1, hu.2]; ring
  have hsurj : Function.Surjective ev := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    refine ⟨fun i ↦ g (Pi.single i 1), ?_⟩
    ext ⟨u, hu⟩
    have hgu : g u = f ⟨u, hu⟩ := by simpa using LinearMap.congr_fun hg ⟨u, hu⟩
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hgu]
    have hu_sum : u = ∑ i : Fin N, u i • Pi.single (M := fun _ ↦ K) i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hker_dim : Module.finrank K (LinearMap.ker ev) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
      finrank_tangentSubspace hμ hx, Module.finrank_fin_fun] at hrn
    have h3 := three_le_of_onQuadricIntersection hμ hx
    omega
  have heq : conormalSubspace μ x = LinearMap.ker ev :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_conormalSubspace hμ hx, hker_dim])
  rw [heq, LinearMap.mem_ker]
  constructor
  · intro h u hu; simpa [ev] using LinearMap.congr_fun h ⟨u, hu⟩
  · intro h; ext ⟨u, hu⟩; exact h u hu

/-- Non-vanishing of `[y] \in T^*_{[x]} X` is equivalent to non-vanishing of its pairing with
some tangent vector `u \in T_x`. -/
theorem not_mem_conormalSubspace_iff_exists_tangent_pairing_ne_zero {N : ℕ} {μ x y : Fin N → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) :
    y ∉ conormalSubspace μ x ↔ ∃ u ∈ tangentSubspace μ x, ∑ i : Fin N, y i * u i ≠ 0 := by
  rw [mem_conormalSubspace_iff_forall_tangent_pairing_eq_zero hμ hx]
  push Not
  rfl

/-- The kernel subbundle `U \subset W(z)`, defined as the image of `annihilatorSubspace μ x y`
inside `W(z) = L^\perp(z) / L`. -/
def kernelSubbundleU {N : ℕ} (μ x y : Fin N → K) (z : K) :
    Submodule K (orthBundleFiber μ x z) :=
  ((annihilatorSubspace μ x y).comap (isotropicLinePerp μ x z).subtype).map
    (Submodule.mkQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype))

lemma kernelSubbundleU_def {N : ℕ} (μ x y : Fin N → K) (z : K) :
    kernelSubbundleU μ x y z =
      ((annihilatorSubspace μ x y).comap (isotropicLinePerp μ x z).subtype).map
        (Submodule.mkQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype)) := by rfl

/-- The quotient `W(z) / U`, carrying the rank-2 Higgs field `\Psi = A\,dz`. -/
abbrev wQuotU {N : ℕ} (μ x y : Fin N → K) (z : K) :=
  orthBundleFiber μ x z ⧸ kernelSubbundleU μ x y z

/-- The canonical projection `L^\perp(z) \to W(z) / U`. -/
def toWQuotU {N : ℕ} (μ x y : Fin N → K) (z : K) :
    isotropicLinePerp μ x z →ₗ[K] wQuotU μ x y z :=
  (Submodule.mkQ (kernelSubbundleU μ x y z)).comp
    (Submodule.mkQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype))

lemma toWQuotU_def {N : ℕ} (μ x y : Fin N → K) (z : K) :
    toWQuotU μ x y z =
      (Submodule.mkQ (kernelSubbundleU μ x y z)).comp
        (Submodule.mkQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype)) := by rfl

lemma toWQuotU_surjective {N : ℕ} (μ x y : Fin N → K) (z : K) :
    Function.Surjective (toWQuotU μ x y z) :=
  (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)

/-! ### Shifted vectors `v_z` and the meromorphic rank-2 matrix `A(z)` -/

/-- The shifted vector `v_z = (v_1 / (z - \mu_1), \dots, v_N / (z - \mu_N))`. -/
def shiftedVec {N : ℕ} (μ v : Fin N → K) (z : K) : Fin N → K :=
  fun i ↦ v i / (z - μ i)

lemma shiftedVec_def {N : ℕ} (μ v : Fin N → K) (z : K) :
    shiftedVec μ v z = fun i ↦ v i / (z - μ i) := by rfl

@[simp]
lemma shiftedVec_apply {N : ℕ} (μ v : Fin N → K) (z : K) (i : Fin N) :
    shiftedVec μ v z i = v i / (z - μ i) := by rfl

/-- If `\sum_i v_i x_i = 0` and `z \ne \mu_i` for all `i`, then `v_z \in L^\perp(z)`. -/
theorem shiftedVec_mem_isotropicLinePerp {N : ℕ} {μ x v : Fin N → K} {z : K}
    (hvx : ∑ i : Fin N, v i * x i = 0) (hz : ∀ i : Fin N, z ≠ μ i) :
    shiftedVec μ v z ∈ isotropicLinePerp μ x z := by
  rw [mem_isotropicLinePerp_iff]
  calc
    ∑ i : Fin N, (z - μ i) * x i * shiftedVec μ v z i
      = ∑ i : Fin N, v i * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hzi : z - μ i ≠ 0 := sub_ne_zero.mpr (hz i)
          simp only [shiftedVec_apply]
          field_simp [hzi]
    _ = 0 := hvx

/-- In particular, `x_z \in L^\perp(z)` for `x \in Q \cap Q_1` and `z \ne \mu_i`. -/
lemma shiftedVec_x_mem_isotropicLinePerp {N : ℕ} {μ x : Fin N → K} {z : K}
    (hx : OnQuadricIntersection μ x) (hz : ∀ i : Fin N, z ≠ μ i) :
    shiftedVec μ x z ∈ isotropicLinePerp μ x z :=
  shiftedVec_mem_isotropicLinePerp (by simpa [sq] using ((onQuadricIntersection_iff μ x).mp hx).2.1)
    hz

/-- In particular, `y_z \in L^\perp(z)` for `y \in T^*_{[x]} \mathbb{P}^{N-1}` and `z \ne \mu_i`. -/
lemma shiftedVec_y_mem_isotropicLinePerp {N : ℕ} {μ x y : Fin N → K} {z : K}
    (hy : y ∈ cotangentAmbient x) (hz : ∀ i : Fin N, z ≠ μ i) :
    shiftedVec μ y z ∈ isotropicLinePerp μ x z := by
  refine shiftedVec_mem_isotropicLinePerp ?_ hz
  rw [← mem_cotangentAmbient_iff.mp hy]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

/-- The meromorphic rank-2 matrix `A(z)_{ij} = (x_i y_j - y_i x_j) / (z - \mu_i)`. -/
def moduliMatrix {N : ℕ} (μ x y : Fin N → K) (z : K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦ (x i * y j - y i * x j) / (z - μ i)

lemma moduliMatrix_def {N : ℕ} (μ x y : Fin N → K) (z : K) :
    moduliMatrix μ x y z = Matrix.of fun i j ↦ (x i * y j - y i * x j) / (z - μ i) := by rfl

@[simp]
lemma moduliMatrix_apply {N : ℕ} (μ x y : Fin N → K) (z : K) (i j : Fin N) :
    moduliMatrix μ x y z i j = (x i * y j - y i * x j) / (z - μ i) := by rfl

/-- Explicit rank-2 action `A(z) u = (\sum_j y_j u_j) x_z - (\sum_j x_j u_j) y_z`. -/
theorem moduliMatrix_mulVec_eq {N : ℕ} (μ x y : Fin N → K) (z : K) (u : Fin N → K) :
    (moduliMatrix μ x y z).mulVec u =
      (∑ j : Fin N, y j * u j) • shiftedVec μ x z -
        (∑ j : Fin N, x j * u j) • shiftedVec μ y z := by
  ext i
  simp only [Matrix.mulVec, dotProduct, moduliMatrix_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, shiftedVec_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `A(z)` is skew-adjoint with respect to the pencil bilinear form `q_z`. -/
theorem moduliMatrix_skewAdjoint {N : ℕ} (μ x y : Fin N → K) {z : K}
    (hz : ∀ i : Fin N, z ≠ μ i) (u v : Fin N → K) :
    pencilBilinForm μ z ((moduliMatrix μ x y z).mulVec u) v =
      -pencilBilinForm μ z u ((moduliMatrix μ x y z).mulVec v) := by
  have hcancel : ∀ a b : Fin N → K,
      pencilBilinForm μ z ((moduliMatrix μ x y z).mulVec a) b =
        (∑ j : Fin N, y j * a j) * (∑ i : Fin N, x i * b i) -
          (∑ j : Fin N, x j * a j) * (∑ i : Fin N, y i * b i) := by
    intro a b
    rw [moduliMatrix_mulVec_eq, pencilBilinForm_apply]
    have hsum : ∑ i : Fin N, (z - μ i) *
          (((∑ j : Fin N, y j * a j) * (x i / (z - μ i)) -
            (∑ j : Fin N, x j * a j) * (y i / (z - μ i)))) * b i =
        ∑ i : Fin N, ((∑ j : Fin N, y j * a j) * (x i * b i) -
          (∑ j : Fin N, x j * a j) * (y i * b i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hzi : z - μ i ≠ 0 := sub_ne_zero.mpr (hz i)
      field_simp [hzi]
    simpa [Finset.sum_sub_distrib, Finset.mul_sum] using hsum
  rw [hcancel u v, pencilBilinForm_symm, hcancel v u]
  ring

/-- On `Q \cap Q_1` with `y \in T^*_{[x]} \mathbb{P}^{N-1}`, the line `L = K \cdot x` lies in
`\ker A(z)`. -/
theorem moduliMatrix_mulVec_x {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) (z : K) :
    (moduliMatrix μ x y z).mulVec x = 0 := by
  rw [moduliMatrix_mulVec_eq]
  have hxx : ∑ j : Fin N, x j * x j = 0 := by
    simpa [sq] using ((onQuadricIntersection_iff μ x).mp hx).2.1
  have hyx : ∑ j : Fin N, y j * x j = 0 := by
    rw [← mem_cotangentAmbient_iff.mp hy]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
  rw [hxx, hyx, zero_smul, zero_smul, sub_self]

/-- For every `u \in K^N`, `A(z) u \in L^\perp(z)`. -/
theorem moduliMatrix_mulVec_mem_isotropicLinePerp {N : ℕ} {μ x y : Fin N → K}
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x) {z : K}
    (hz : ∀ i : Fin N, z ≠ μ i) (u : Fin N → K) :
    (moduliMatrix μ x y z).mulVec u ∈ isotropicLinePerp μ x z := by
  rw [moduliMatrix_mulVec_eq]
  exact (isotropicLinePerp μ x z).sub_mem
    ((isotropicLinePerp μ x z).smul_mem _ (shiftedVec_x_mem_isotropicLinePerp hx hz))
    ((isotropicLinePerp μ x z).smul_mem _ (shiftedVec_y_mem_isotropicLinePerp hy hz))

/-- Restriction of `A(z)` to `u \in T_x`: `(A(z) u)_i = (\sum_j y_j u_j) x_i / (z - \mu_i)`. -/
theorem moduliMatrix_mulVec_tangent {N : ℕ} {μ x y u : Fin N → K} (z : K)
    (hu : u ∈ tangentSubspace μ x) (i : Fin N) :
    ((moduliMatrix μ x y z).mulVec u) i = (∑ j : Fin N, y j * u j) * (x i / (z - μ i)) := by
  rw [moduliMatrix_mulVec_eq]
  simp [(mem_tangentSubspace_iff.mp hu).1, shiftedVec_apply]

/-- `A(z)` annihilates the annihilator subspace `\{u \in T_x \mid \sum_j y_j u_j = 0\}`. -/
theorem moduliMatrix_mulVec_eq_zero_of_mem_annihilator {N : ℕ} {μ x y u : Fin N → K} (z : K)
    (hu : u ∈ annihilatorSubspace μ x y) :
    (moduliMatrix μ x y z).mulVec u = 0 := by
  ext i
  rw [moduliMatrix_mulVec_tangent z hu.1 i, hu.2, zero_mul]
  rfl

/-- For `u \in T_x`, `A(z) u \in L` if and only if `\sum_j y_j u_j = 0` (so `U = (L \otimes T_x)
\cap \ker A(z)` in `W(z)`). -/
theorem moduliMatrix_ker_inter_tangent {N : ℕ} {μ x y u : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i)
    (hu : u ∈ tangentSubspace μ x) :
    (moduliMatrix μ x y z).mulVec u ∈ isotropicLine x ↔ ∑ j : Fin N, y j * u j = 0 := by
  constructor
  · intro hmem
    rcases mem_isotropicLine_iff.mp hmem with ⟨c, hc⟩
    set s : K := ∑ j : Fin N, y j * u j
    obtain ⟨i, j, _, hij, _, _, hxi, hxj, _⟩ := support_exists_three_ne_zero hμ hx
    have hcoord : ∀ k : Fin N, x k ≠ 0 → c * (z - μ k) = s := fun k hxk ↦ by
      have hk := congr_fun hc k
      rw [moduliMatrix_mulVec_tangent z hu k] at hk
      simp only [Pi.smul_apply, smul_eq_mul] at hk
      have hzk : z - μ k ≠ 0 := sub_ne_zero.mpr (hz k)
      exact mul_right_cancel₀ hxk (by
        calc
          c * (z - μ k) * x k = (c * x k) * (z - μ k) := by ring
          _ = s * (x k / (z - μ k)) * (z - μ k) := by rw [hk]
          _ = s * x k := by field_simp [hzk])
    have hci := hcoord i hxi
    have hcj := hcoord j hxj
    have hc0 : c = 0 := by
      have hdiff : c * (μ j - μ i) = 0 := by linear_combination hci - hcj
      exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr fun h ↦ hij (hμ h.symm))
    rw [hc0, zero_mul] at hci
    exact hci.symm
  · intro hyu
    rw [moduliMatrix_mulVec_eq_zero_of_mem_annihilator z ⟨hu, hyu⟩]
    exact (isotropicLine x).zero_mem

/-- The image of `A(z)` is contained in `\mathrm{span}\{x_z, y_z\}`, hence has rank `\le 2`. -/
theorem moduliMatrix_range_le_span {N : ℕ} (μ x y : Fin N → K) (z : K) :
    LinearMap.range (moduliMatrix μ x y z).mulVecLin ≤
      Submodule.span K {shiftedVec μ x z, shiftedVec μ y z} := by
  rintro _ ⟨u, rfl⟩
  change (moduliMatrix μ x y z).mulVec u ∈ Submodule.span K {shiftedVec μ x z, shiftedVec μ y z}
  rw [moduliMatrix_mulVec_eq]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The matrix `A(z)` has rank at most `2`. -/
theorem moduliMatrix_rank_le_two {N : ℕ} (μ x y : Fin N → K) (z : K) :
    Module.finrank K (LinearMap.range (moduliMatrix μ x y z).mulVecLin) ≤ 2 := by
  classical
  calc
    Module.finrank K (LinearMap.range (moduliMatrix μ x y z).mulVecLin)
      ≤ Module.finrank K (Submodule.span K {shiftedVec μ x z, shiftedVec μ y z}) :=
        Submodule.finrank_mono (moduliMatrix_range_le_span μ x y z)
    _ ≤ 2 := by
        have h := finrank_span_le_card (R := K)
          ({shiftedVec μ x z, shiftedVec μ y z} : Set (Fin N → K))
        have hcard :
            ({shiftedVec μ x z, shiftedVec μ y z} : Set (Fin N → K)).toFinset.card ≤ 2 := by
          rw [Set.toFinset_insert, Set.toFinset_singleton]
          exact Finset.card_le_two
        exact h.trans (by simpa [Fintype.card_coe] using hcard)

/-- The restriction of `A(z)` to `L^\perp(z)`. -/
private def moduliEndPerp {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    Module.End K (isotropicLinePerp μ x z) where
  toFun u := ⟨(moduliMatrix μ x y z).mulVec u.1,
    moduliMatrix_mulVec_mem_isotropicLinePerp hx hy hz u.1⟩
  map_add' u v := by ext i; simp [Matrix.mulVec_add]
  map_smul' c u := by ext i; simp [Matrix.mulVec_smul]

/-- The meromorphic endomorphism of `W(z) = L^\perp(z) / L` induced by `A(z)`. -/
def moduliEndW {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    Module.End K (orthBundleFiber μ x z) :=
  Submodule.liftQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype)
    ((Submodule.mkQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype)).comp
      (moduliEndPerp hx hy hz))
    (by
      rintro ⟨u, hu⟩ hL
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rcases mem_isotropicLine_iff.mp hL with ⟨c, hc⟩
      simp only [Submodule.coe_subtype] at hc
      have hzero : (moduliMatrix μ x y z).mulVec u = 0 := by
        rw [← hc, Matrix.mulVec_smul, moduliMatrix_mulVec_x hx hy z, smul_zero]
      change (moduliMatrix μ x y z).mulVec u ∈ isotropicLine x
      rw [hzero]
      exact (isotropicLine x).zero_mem)

/-- The induced Higgs endomorphism `\Psi(z) : W(z)/U \to W(z)/U` descending from `A(z)`. -/
def psiHiggs {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    Module.End K (wQuotU μ x y z) :=
  Submodule.liftQ (kernelSubbundleU μ x y z)
    ((Submodule.mkQ (kernelSubbundleU μ x y z)).comp (moduliEndW hx hy hz))
    (by
      intro w hw
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rw [kernelSubbundleU_def, Submodule.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      have hzero : moduliEndPerp hx hy hz u = 0 := by
        ext i; exact congr_fun (moduliMatrix_mulVec_eq_zero_of_mem_annihilator z hu) i
      change Submodule.mkQ _ (moduliEndPerp hx hy hz u) ∈ kernelSubbundleU μ x y z
      rw [hzero, map_zero]
      exact (kernelSubbundleU μ x y z).zero_mem)

@[simp]
lemma psiHiggs_toWQuotU {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i)
    (u : isotropicLinePerp μ x z) :
    psiHiggs hx hy hz (toWQuotU μ x y z u) =
      toWQuotU μ x y z ⟨(moduliMatrix μ x y z).mulVec u.1,
        moduliMatrix_mulVec_mem_isotropicLinePerp hx hy hz u.1⟩ := by
  rfl

/-! ### Proposition 2: Equivalence of `\Psi = A\,dz` with `\Phi` -/

/-- Explicit action `A(z) x_z = (\sum x_i y_i / (z - \mu_i)) x_z - (\sum x_i^2 / (z - \mu_i)) y_z`
(Section 7, proof of Proposition 2). -/
theorem moduliMatrix_mulVec_xz {N : ℕ} (μ x y : Fin N → K) (z : K) :
    (moduliMatrix μ x y z).mulVec (shiftedVec μ x z) =
      (∑ i : Fin N, x i * y i / (z - μ i)) • shiftedVec μ x z -
        (∑ i : Fin N, x i ^ 2 / (z - μ i)) • shiftedVec μ y z := by
  rw [moduliMatrix_mulVec_eq]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [shiftedVec_apply]; ring
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [shiftedVec_apply]; ring

/-- Explicit action `A(z) y_z = (\sum y_i^2 / (z - \mu_i)) x_z - (\sum x_i y_i / (z - \mu_i)) y_z`
(Section 7, proof of Proposition 2). -/
theorem moduliMatrix_mulVec_yz {N : ℕ} (μ x y : Fin N → K) (z : K) :
    (moduliMatrix μ x y z).mulVec (shiftedVec μ y z) =
      (∑ i : Fin N, y i ^ 2 / (z - μ i)) • shiftedVec μ x z -
        (∑ i : Fin N, x i * y i / (z - μ i)) • shiftedVec μ y z := by
  rw [moduliMatrix_mulVec_eq]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [shiftedVec_apply]; ring
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [shiftedVec_apply]; ring

/-- Asymptotic expansion as `z \to \infty` of `\sum_i x_i (v_z)_i`: when `\sum_i x_i v_i = 0`,
the `z^{-1}` term vanishes and the leading `z^{-2}` coefficient is `\sum_i \mu_i x_i v_i`. -/
theorem shiftedVec_asymptotic {N : ℕ} {μ x v : Fin N → K} {z : K}
    (hxv : ∑ i : Fin N, x i * v i = 0) (hz0 : z ≠ 0) (hz : ∀ i : Fin N, z ≠ μ i) :
    ∑ i : Fin N, x i * shiftedVec μ v z i =
      (z ^ 2)⁻¹ * (∑ i : Fin N, μ i * x i * v i) +
        (z ^ 2)⁻¹ * ∑ i : Fin N, μ i ^ 2 * x i * v i / (z - μ i) := by
  have hterm : ∀ i : Fin N,
      x i * shiftedVec μ v z i =
        z⁻¹ * (x i * v i) + (z ^ 2)⁻¹ * (μ i * x i * v i) +
          (z ^ 2)⁻¹ * (μ i ^ 2 * x i * v i / (z - μ i)) := fun i ↦ by
    have hzi : z - μ i ≠ 0 := sub_ne_zero.mpr (hz i)
    simp only [shiftedVec_apply]
    field_simp [hz0, hzi]
    ring
  calc
    ∑ i : Fin N, x i * shiftedVec μ v z i
      = ∑ i : Fin N, (z⁻¹ * (x i * v i) + (z ^ 2)⁻¹ * (μ i * x i * v i) +
          (z ^ 2)⁻¹ * (μ i ^ 2 * x i * v i / (z - μ i))) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = z⁻¹ * (∑ i : Fin N, x i * v i) + (z ^ 2)⁻¹ * (∑ i : Fin N, μ i * x i * v i) +
          (z ^ 2)⁻¹ * ∑ i : Fin N, μ i ^ 2 * x i * v i / (z - μ i) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (z ^ 2)⁻¹ * (∑ i : Fin N, μ i * x i * v i) +
          (z ^ 2)⁻¹ * ∑ i : Fin N, μ i ^ 2 * x i * v i / (z - μ i) := by
        rw [hxv, mul_zero, zero_add]

/-- For `v = x` on `Q \cap Q_1`, the `z^{-2}` coefficient `\sum_i \mu_i x_i^2` vanishes too. -/
theorem shiftedVec_x_asymptotic {N : ℕ} {μ x : Fin N → K} {z : K}
    (hx : OnQuadricIntersection μ x) (hz0 : z ≠ 0) (hz : ∀ i : Fin N, z ≠ μ i) :
    ∑ i : Fin N, x i * shiftedVec μ x z i =
      (z ^ 2)⁻¹ * ∑ i : Fin N, μ i ^ 2 * x i ^ 2 / (z - μ i) := by
  rcases (onQuadricIntersection_iff μ x).mp hx with ⟨_, hq, hq1⟩
  have hxx : ∑ i : Fin N, x i * x i = 0 := by simpa [sq] using hq
  have hμxx : ∑ i : Fin N, μ i * x i * x i = 0 := by
    rw [← hq1]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [shiftedVec_asymptotic hxx hz0 hz, hμxx, mul_zero, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The pairing map `L^\perp(z) \to K^2`, `u \mapsto (\sum_i x_i u_i, \sum_i y_i u_i)`. -/
private def perpToV {N : ℕ} (μ x y : Fin N → K) (z : K) :
    isotropicLinePerp μ x z →ₗ[K] (Fin 2 → K) where
  toFun u := ![∑ i : Fin N, x i * u.1 i, ∑ i : Fin N, y i * u.1 i]
  map_add' u v := by
    ext k; match k with | 0 | 1 => simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext k
    match k with
    | 0 =>
      simp only [Matrix.cons_val_zero, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Descent of `perpToV` to `W(z) = L^\perp(z) / L`. -/
private def orthBundleToV {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) (z : K) :
    orthBundleFiber μ x z →ₗ[K] (Fin 2 → K) :=
  Submodule.liftQ ((isotropicLine x).comap (isotropicLinePerp μ x z).subtype)
    (perpToV μ x y z)
    (by
      rintro ⟨u, hu⟩ hL
      rw [LinearMap.mem_ker]
      rcases mem_isotropicLine_iff.mp hL with ⟨c, hc⟩
      simp only [Submodule.coe_subtype] at hc
      have hxx : ∑ i : Fin N, x i ^ 2 = 0 := ((onQuadricIntersection_iff μ x).mp hx).2.1
      have hxy : ∑ i : Fin N, x i * y i = 0 := mem_cotangentAmbient_iff.mp hy
      ext k
      match k with
      | 0 =>
        simp only [perpToV, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Pi.zero_apply,
          ← hc, Pi.smul_apply, smul_eq_mul]
        calc
          ∑ i : Fin N, x i * (c * x i) = c * ∑ i : Fin N, x i ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hxx, mul_zero]
      | 1 =>
        simp only [perpToV, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
          Matrix.cons_val_zero, Pi.zero_apply, ← hc, Pi.smul_apply, smul_eq_mul]
        calc
          ∑ i : Fin N, y i * (c * x i) = c * ∑ i : Fin N, x i * y i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hxy, mul_zero])

/-- Descent of `perpToV` to `W(z) / U`. -/
private def wQuotUToV {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) (z : K) :
    wQuotU μ x y z →ₗ[K] (Fin 2 → K) :=
  Submodule.liftQ (kernelSubbundleU μ x y z) (orthBundleToV hx hy z)
    (by
      intro w hw
      rw [LinearMap.mem_ker]
      rw [kernelSubbundleU_def, Submodule.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_annihilatorSubspace_iff,
        mem_tangentSubspace_iff] at hu
      ext k
      match k with
      | 0 => exact hu.1.1
      | 1 => exact hu.2)

private lemma wQuotUToV_toWQuotU {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) (z : K) (u : isotropicLinePerp μ x z) :
    wQuotUToV hx hy z (toWQuotU μ x y z u) =
      ![∑ i : Fin N, x i * u.1 i, ∑ i : Fin N, y i * u.1 i] := by rfl

private lemma wQuotUToV_injective {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) (z : K) :
    Function.Injective (wQuotUToV hx hy z) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨u, rfl⟩ := toWQuotU_surjective μ x y z w
  rw [wQuotUToV_toWQuotU] at hw
  have h0 : ∑ i : Fin N, x i * u.1 i = 0 := by simpa using congr_fun hw 0
  have h1 : ∑ i : Fin N, y i * u.1 i = 0 := by simpa using congr_fun hw 1
  have hμu : ∑ i : Fin N, μ i * x i * u.1 i = 0 := by
    have hperp : ∑ i : Fin N, (z - μ i) * x i * u.1 i = 0 := u.2
    have hsplit : ∑ i : Fin N, (z - μ i) * x i * u.1 i =
        z * (∑ i : Fin N, x i * u.1 i) - ∑ i : Fin N, μ i * x i * u.1 i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, h0, mul_zero, zero_sub, neg_eq_zero] at hperp
    exact hperp
  have hu_ann : u.1 ∈ annihilatorSubspace μ x y :=
    mem_annihilatorSubspace_iff.mpr ⟨mem_tangentSubspace_iff.mpr ⟨h0, hμu⟩, h1⟩
  rw [toWQuotU_def, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    kernelSubbundleU_def]
  exact Submodule.mem_map_of_mem hu_ann

private lemma wQuotUToV_surjective {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) (z : K) :
    Function.Surjective (wQuotUToV hx hy z) := by
  obtain ⟨u₀, hu₀T, hc₀⟩ :=
    (not_mem_conormalSubspace_iff_exists_tangent_pairing_ne_zero hμ hx).mp hy_ne
  let u₀' : isotropicLinePerp μ x z := ⟨u₀, tangentSubspace_le_isotropicLinePerp μ x z hu₀T⟩
  let w₂ : wQuotU μ x y z := toWQuotU μ x y z ((∑ i : Fin N, y i * u₀ i)⁻¹ • u₀')
  have he2 : wQuotUToV hx hy z w₂ = sympE2 := by
    rw [show w₂ = toWQuotU μ x y z ((∑ i : Fin N, y i * u₀ i)⁻¹ • u₀') from rfl,
      wQuotUToV_toWQuotU]
    ext k
    match k with
    | 0 =>
      simp only [Matrix.cons_val_zero, sympE2_zero, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin N, x i * ((∑ j : Fin N, y j * u₀ j)⁻¹ * u₀ i)
          = (∑ j : Fin N, y j * u₀ j)⁻¹ * ∑ i : Fin N, x i * u₀ i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [(mem_tangentSubspace_iff.mp hu₀T).1, mul_zero]
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sympE2_one, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin N, y i * ((∑ j : Fin N, y j * u₀ j)⁻¹ * u₀ i)
          = (∑ j : Fin N, y j * u₀ j)⁻¹ * ∑ i : Fin N, y i * u₀ i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := inv_mul_cancel₀ hc₀
  obtain ⟨a, b, _, hab, _, _, hxa, hxb, _⟩ := support_exists_three_ne_zero hμ hx
  let u₁ : Fin N → K :=
    Pi.single (M := fun _ ↦ K) a ((z - μ b) * x b) - Pi.single (M := fun _ ↦ K) b ((z - μ a) * x a)
  have hu₁_perp : u₁ ∈ isotropicLinePerp μ x z := by
    rw [mem_isotropicLinePerp_iff]
    simp only [u₁, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hc₁ : ∑ i : Fin N, x i * u₁ i ≠ 0 := by
    have hval : ∑ i : Fin N, x i * u₁ i = x a * x b * (μ a - μ b) := by
      simp only [u₁, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hval]
    exact mul_ne_zero (mul_ne_zero hxa hxb) (sub_ne_zero.mpr fun h ↦ hab (hμ h))
  let w₁raw : wQuotU μ x y z := toWQuotU μ x y z ⟨u₁, hu₁_perp⟩
  let c₁ : K := ∑ i : Fin N, x i * u₁ i
  let d₁ : K := ∑ i : Fin N, y i * u₁ i
  let w₁ : wQuotU μ x y z := c₁⁻¹ • (w₁raw - d₁ • w₂)
  have he1 : wQuotUToV hx hy z w₁ = sympE1 := by
    have hraw : wQuotUToV hx hy z w₁raw = ![c₁, d₁] := by rfl
    rw [show w₁ = c₁⁻¹ • (w₁raw - d₁ • w₂) from rfl, map_smul, map_sub, map_smul, hraw, he2]
    ext k
    match k with
    | 0 =>
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, sympE1_zero,
        sympE2_zero, mul_zero, sub_zero]
      exact inv_mul_cancel₀ hc₁
    | 1 =>
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, sympE1_one, sympE2_one, mul_one, sub_self, mul_zero]
  intro v
  refine ⟨v 0 • w₁ + v 1 • w₂, ?_⟩
  rw [map_add, LinearMap.map_smul (wQuotUToV hx hy z) (v 0) w₁,
    LinearMap.map_smul (wQuotUToV hx hy z) (v 1) w₂, he1, he2,
    ← fin2_eq_smul_sympE1_add_smul_sympE2]

/-- Canonical unconditional linear equivalence `W(z) / U \simeq K^2` sending
`[u] \mapsto (\sum_i x_i u_i, \sum_i y_i u_i)`. -/
noncomputable def wQuotUEquivV {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) (z : K) :
    wQuotU μ x y z ≃ₗ[K] (Fin 2 → K) :=
  LinearEquiv.ofBijective (wQuotUToV hx hy z)
    ⟨wQuotUToV_injective hx hy z, wQuotUToV_surjective hμ hx hy hy_ne z⟩

@[simp]
lemma wQuotUEquivV_apply_toWQuotU {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) (z : K) (u : isotropicLinePerp μ x z) :
    wQuotUEquivV hμ hx hy hy_ne z (toWQuotU μ x y z u) =
      ![∑ i : Fin N, x i * u.1 i, ∑ i : Fin N, y i * u.1 i] := by rfl

/-- The quotient `W(z) / U` is 2-dimensional for every non-zero cotangent vector `[y] \ne 0`
and every `z \in K`. -/
theorem finrank_wQuotU {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) (z : K) :
    Module.finrank K (wQuotU μ x y z) = 2 := by
  rw [(wQuotUEquivV hμ hx hy hy_ne z).finrank_eq, Module.finrank_fin_fun]

/-- Proposition 2 (unconditional form): under the canonical isomorphism `W(z)/U \simeq K^2`,
the Higgs endomorphism `\Psi(z)` coincides with the parabolic Higgs field `\Phi(z)`. -/
theorem psiHiggs_equiv_higgsField {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i)
    (w : wQuotU μ x y z) :
    wQuotUEquivV hμ hx hy hy_ne z (psiHiggs hx hy hz w) =
      (higgsField μ x y z).mulVec (wQuotUEquivV hμ hx hy hy_ne z w) := by
  obtain ⟨u, rfl⟩ := toWQuotU_surjective μ x y z w
  rw [psiHiggs_toWQuotU, wQuotUEquivV_apply_toWQuotU, wQuotUEquivV_apply_toWQuotU]
  dsimp only
  rw [moduliMatrix_mulVec_eq]
  ext k
  match k with
  | 0 =>
    simp only [Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      higgsField_zero_zero, higgsField_zero_one, Matrix.cons_val_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, shiftedVec_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin N, x i * ((∑ j : Fin N, y j * u.1 j) * (x i / (z - μ i))) =
        (∑ i : Fin N, x i ^ 2 / (z - μ i)) * (∑ j : Fin N, y j * u.1 j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ i : Fin N, x i * ((∑ j : Fin N, x j * u.1 j) * (y i / (z - μ i))) =
        (∑ i : Fin N, x i * y i / (z - μ i)) * (∑ j : Fin N, x j * u.1 j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring
  | 1 =>
    simp only [Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      higgsField_one_zero, higgsField_one_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, shiftedVec_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin N, y i * ((∑ j : Fin N, y j * u.1 j) * (x i / (z - μ i))) =
        (∑ i : Fin N, x i * y i / (z - μ i)) * (∑ j : Fin N, y j * u.1 j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ i : Fin N, y i * ((∑ j : Fin N, x j * u.1 j) * (y i / (z - μ i))) =
        (∑ i : Fin N, y i ^ 2 / (z - μ i)) * (∑ j : Fin N, x j * u.1 j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring

/-- The canonical equivalence `W(z)/U \simeq K^2` maps the image of the trivial subbundle
`L \otimes T_x X` in `W(z)/U` onto the line `\mathrm{span}\{e_2\} = \mathcal{O} \subset E`. -/
theorem wQuotUEquivV_maps_trivialSubbundle {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) (z : K) :
    ((trivialSubbundleFiber μ x z).map (Submodule.mkQ (kernelSubbundleU μ x y z))).map
        (wQuotUEquivV hμ hx hy hy_ne z).toLinearMap =
      Submodule.span K {sympE2} := by
  ext v
  constructor
  · intro hv
    rw [Submodule.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩
    rw [Submodule.mem_map] at hw
    rcases hw with ⟨w₀, hw₀, rfl⟩
    rw [trivialSubbundleFiber_def, Submodule.mem_map] at hw₀
    rcases hw₀ with ⟨u, huT, rfl⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, mem_tangentSubspace_iff] at huT
    change wQuotUEquivV hμ hx hy hy_ne z (toWQuotU μ x y z u) ∈ Submodule.span K {sympE2}
    rw [wQuotUEquivV_apply_toWQuotU, Submodule.mem_span_singleton]
    refine ⟨∑ i : Fin N, y i * u.1 i, ?_⟩
    ext k
    match k with
    | 0 => simp [huT.1]
    | 1 => simp
  · intro hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    obtain ⟨u₀, hu₀T, hc₀⟩ :=
      (not_mem_conormalSubspace_iff_exists_tangent_pairing_ne_zero hμ hx).mp hy_ne
    let s : K := c * (∑ i : Fin N, y i * u₀ i)⁻¹
    let u : isotropicLinePerp μ x z :=
      ⟨s • u₀, tangentSubspace_le_isotropicLinePerp μ x z ((tangentSubspace μ x).smul_mem s hu₀T)⟩
    have huT : u ∈ (tangentSubspace μ x).comap (isotropicLinePerp μ x z).subtype :=
      (tangentSubspace μ x).smul_mem s hu₀T
    rw [Submodule.mem_map]
    refine ⟨toWQuotU μ x y z u, ?_, ?_⟩
    · rw [toWQuotU_def, LinearMap.comp_apply]
      exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem huT)
    · change wQuotUEquivV hμ hx hy hy_ne z (toWQuotU μ x y z u) = c • sympE2
      rw [wQuotUEquivV_apply_toWQuotU]
      ext k
      match k with
      | 0 =>
        simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, sympE2_zero, mul_zero, u]
        calc
          ∑ i : Fin N, x i * (s * u₀ i) = s * ∑ i : Fin N, x i * u₀ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [(mem_tangentSubspace_iff.mp hu₀T).1, mul_zero]
      | 1 =>
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
          sympE2_one, mul_one, u]
        calc
          ∑ i : Fin N, y i * (s * u₀ i) = s * ∑ i : Fin N, y i * u₀ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = c := by simp only [s, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]

/-- Hitchin's explicit frame map `K^2 \to W(z)/U` sending `e_1 \mapsto [y_z]` and
`e_2 \mapsto [-x_z]` (Section 7, proof of Proposition 2). -/
def hitchinFrameMap {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    (Fin 2 → K) →ₗ[K] wQuotU μ x y z where
  toFun v :=
    v 0 • toWQuotU μ x y z ⟨shiftedVec μ y z, shiftedVec_y_mem_isotropicLinePerp hy hz⟩ -
      v 1 • toWQuotU μ x y z ⟨shiftedVec μ x z, shiftedVec_x_mem_isotropicLinePerp hx hz⟩
  map_add' v w := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, mul_smul]

@[simp]
lemma hitchinFrameMap_sympE1 {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    hitchinFrameMap hx hy hz sympE1 =
      toWQuotU μ x y z ⟨shiftedVec μ y z, shiftedVec_y_mem_isotropicLinePerp hy hz⟩ := by
  simp [hitchinFrameMap]

@[simp]
lemma hitchinFrameMap_sympE2 {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    hitchinFrameMap hx hy hz sympE2 =
      -toWQuotU μ x y z ⟨shiftedVec μ x z, shiftedVec_x_mem_isotropicLinePerp hx hz⟩ := by
  simp [hitchinFrameMap]

/-- Proposition 2 (frame form): `hitchinFrameMap` intertwines `\Phi(z)` and `\Psi(z)`. -/
theorem psiHiggs_comp_hitchinFrameMap {N : ℕ} {μ x y : Fin N → K} (hx : OnQuadricIntersection μ x)
    (hy : y ∈ cotangentAmbient x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) (v : Fin 2 → K) :
    psiHiggs hx hy hz (hitchinFrameMap hx hy hz v) =
      hitchinFrameMap hx hy hz ((higgsField μ x y z).mulVec v) := by
  have he1 : psiHiggs hx hy hz (hitchinFrameMap hx hy hz sympE1) =
      hitchinFrameMap hx hy hz ((higgsField μ x y z).mulVec sympE1) := by
    rw [hitchinFrameMap_sympE1, psiHiggs_toWQuotU, higgsField_mulVec_sympE1, map_add, map_smul,
      map_smul, hitchinFrameMap_sympE1, hitchinFrameMap_sympE2]
    have hvec : (⟨(moduliMatrix μ x y z).mulVec (shiftedVec μ y z),
          moduliMatrix_mulVec_mem_isotropicLinePerp hx hy hz _⟩ : isotropicLinePerp μ x z) =
        (∑ i : Fin N, y i ^ 2 / (z - μ i)) •
            ⟨shiftedVec μ x z, shiftedVec_x_mem_isotropicLinePerp hx hz⟩ -
          (∑ i : Fin N, x i * y i / (z - μ i)) •
            ⟨shiftedVec μ y z, shiftedVec_y_mem_isotropicLinePerp hy hz⟩ := by
      ext i; exact congr_fun (moduliMatrix_mulVec_yz μ x y z) i
    rw [hvec, map_sub, map_smul, map_smul, smul_neg, neg_smul, neg_smul, neg_neg, sub_eq_add_neg,
      add_comm]
  have he2 : psiHiggs hx hy hz (hitchinFrameMap hx hy hz sympE2) =
      hitchinFrameMap hx hy hz ((higgsField μ x y z).mulVec sympE2) := by
    rw [hitchinFrameMap_sympE2, map_neg, psiHiggs_toWQuotU, higgsField_mulVec_sympE2, map_add,
      map_smul, map_smul, hitchinFrameMap_sympE1, hitchinFrameMap_sympE2]
    have hvec : (⟨(moduliMatrix μ x y z).mulVec (shiftedVec μ x z),
          moduliMatrix_mulVec_mem_isotropicLinePerp hx hy hz _⟩ : isotropicLinePerp μ x z) =
        (∑ i : Fin N, x i * y i / (z - μ i)) •
            ⟨shiftedVec μ x z, shiftedVec_x_mem_isotropicLinePerp hx hz⟩ -
          (∑ i : Fin N, x i ^ 2 / (z - μ i)) •
            ⟨shiftedVec μ y z, shiftedVec_y_mem_isotropicLinePerp hy hz⟩ := by
      ext i; exact congr_fun (moduliMatrix_mulVec_xz μ x y z) i
    rw [hvec, map_sub, map_smul, map_smul, neg_sub, smul_neg, sub_eq_add_neg]
  conv_lhs => rw [fin2_eq_smul_sympE1_add_smul_sympE2 v]
  conv_rhs => rw [fin2_eq_smul_sympE1_add_smul_sympE2 v]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, he1, he2,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, map_add, map_smul, map_smul]

/-- Composition of `wQuotUEquivV` with `hitchinFrameMap` equals `-\Phi(z)`. -/
theorem wQuotUEquivV_comp_hitchinFrameMap {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) (v : Fin 2 → K) :
    wQuotUEquivV hμ hx hy hy_ne z (hitchinFrameMap hx hy hz v) =
      -((higgsField μ x y z).mulVec v) := by
  have h0 : wQuotUEquivV hμ hx hy hy_ne z (hitchinFrameMap hx hy hz sympE1) =
      -((higgsField μ x y z).mulVec sympE1) := by
    rw [hitchinFrameMap_sympE1, wQuotUEquivV_apply_toWQuotU, higgsField_mulVec_sympE1]
    ext k
    match k with
    | 0 =>
      simp only [Matrix.cons_val_zero, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sympE1_zero, sympE2_zero, mul_one, mul_zero, add_zero, neg_neg, shiftedVec_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, sympE1_one, sympE2_one, mul_one, mul_zero, zero_add, neg_neg,
        shiftedVec_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : wQuotUEquivV hμ hx hy hy_ne z (hitchinFrameMap hx hy hz sympE2) =
      -((higgsField μ x y z).mulVec sympE2) := by
    rw [hitchinFrameMap_sympE2, map_neg, wQuotUEquivV_apply_toWQuotU, higgsField_mulVec_sympE2]
    ext k
    match k with
    | 0 =>
      simp only [Pi.neg_apply, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sympE1_zero, sympE2_zero, mul_one, mul_zero, add_zero, shiftedVec_apply]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    | 1 =>
      simp only [Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, sympE1_one, sympE2_one, mul_one, mul_zero, zero_add,
        shiftedVec_apply]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  conv_lhs => rw [fin2_eq_smul_sympE1_add_smul_sympE2 v]
  conv_rhs => rw [fin2_eq_smul_sympE1_add_smul_sympE2 v]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h0, h1,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, neg_add, smul_neg, smul_neg]

/-- The explicit frame `\{[y_z], [-x_z]\}` is a basis of `W(z)/U` if and only if
`\det \Phi(z) \ne 0`. -/
theorem hitchinFrameMap_bijective_iff {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hy_ne : y ∉ conormalSubspace μ x) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    Function.Bijective (hitchinFrameMap hx hy hz) ↔ (higgsField μ x y z).det ≠ 0 := by
  have hcomp : (wQuotUEquivV hμ hx hy hy_ne z : wQuotU μ x y z → Fin 2 → K) ∘
      (hitchinFrameMap hx hy hz) = (fun v ↦ -v) ∘ (higgsField μ x y z).mulVecLin := by
    ext v k
    exact congr_fun (wQuotUEquivV_comp_hitchinFrameMap hμ hx hy hy_ne hz v) k
  have hbij_equiv : Function.Bijective (hitchinFrameMap hx hy hz) ↔
      Function.Bijective (higgsField μ x y z).mulVecLin := by
    have h1 := (wQuotUEquivV hμ hx hy hy_ne z).bijective.of_comp_iff' (hitchinFrameMap hx hy hz)
    have h2 := neg_involutive.bijective.of_comp_iff' (higgsField μ x y z).mulVecLin
    rw [← h1, hcomp, h2]
  rw [hbij_equiv, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hbij
    let e := LinearEquiv.ofBijective (higgsField μ x y z).mulVecLin hbij
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
    have hM_mulVec : ∀ v : Fin 2 → K, M.mulVec v = e.symm v := fun v ↦ by
      have hv : v = ∑ j : Fin 2, v j • Pi.single (M := fun _ ↦ K) j (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      ext i
      conv_rhs => rw [hv, map_sum]
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, map_smul,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
    have hmul_eq : ∀ A B : Matrix (Fin 2) (Fin 2) K,
        (∀ v, A.mulVec v = B.mulVec v) → A = B := fun A B h ↦ by
      ext i j
      have := congr_fun (h (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hAM : higgsField μ x y z * M = 1 := hmul_eq _ _ fun v ↦ by
      rw [← Matrix.mulVec_mulVec, hM_mulVec, Matrix.one_mulVec]
      exact e.apply_symm_apply v
    have hMA : M * higgsField μ x y z = 1 := hmul_eq _ _ fun v ↦ by
      rw [← Matrix.mulVec_mulVec, hM_mulVec, Matrix.one_mulVec]
      exact e.symm_apply_apply v
    exact ⟨⟨higgsField μ x y z, M, hAM, hMA⟩, rfl⟩
  · intro hunit
    rcases hunit.exists_right_inv with ⟨M, hM⟩
    rcases hunit.exists_left_inv with ⟨M', hM'⟩
    refine ⟨fun u v huv ↦ ?_, fun v ↦ ⟨M.mulVecLin v, by simp [Matrix.mulVec_mulVec, hM]⟩⟩
    have := congr_arg M'.mulVecLin huv
    simpa [Matrix.mulVec_mulVec, hM'] using this

end ModuliSpace

end Papers.arxiv_2506_23671
