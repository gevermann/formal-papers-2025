module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2510_20398.Eigenproblem

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2510_20398.GrassmannVolume
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# `SO(p)` Gauge Freedom, Triangular Gauge Fixing, and Faddeev–Popov Determinant

This module formalizes the `SO(p)` flavour-space gauge symmetry of the permuted tensor
eigenproblem, triangular gauge fixing on `(ℝ^N)^p`, the general gauge-fixed residual system and
its Fréchet derivative, and the Faddeev–Popov determinant identity for general and linear gauges:

* left `SO(p)` flavour action `soAction`, inner-product and Stiefel preservation, and covariance
  of `eigenOp`, `eigenResidual`, and `IsUnitEigenpair` (`z ≠ 0`);
* triangular and strict triangular gauges (`IsTriangularGauge`, `IsStrictTriangularGauge`),
  universal attainability (`exists_soAction_triangularGauge`), strict attainability under linear
  independence of the first `p - 1` spatial columns (`exists_soAction_strictTriangularGauge`), and
  orbit uniqueness (`unique_soAction_strictTriangularGauge`);
* upper-triangular gauge wrapper `upperGauge`, modified residual `gaugeResidual`, contraction
  identities for `eigenResidual`, equivalence `gaugeResidual T G v = 0 ↔ eigenResidual T v = 0 ∧
  ∀ i < j, G v i j = 0` on nonzero tuples, and the simplified Fréchet derivative
  `hasFDerivAt_gaugeResidual_of_gauge_eq_zero` at `G = 0`;
* `so(p)` generators `soLieGen`, Jacobian matrix `fpMatrix` / `fpDet` (`Δ`), orbit Jacobian
  `orbitFpMatrix` / `orbitFpDet` (`Δ₀`), the identity `orbitFpMatrix_eq_fpMatrix` (`Δ₀ = Δ`),
  and the closed-form evaluation `fpDet_linearGauge_of_triangularGauge` for `linearGauge`.

## Main declarations

* `Papers.arxiv_2510_20398.soAction`, `Papers.arxiv_2510_20398.eigenOp_soAction`,
  `Papers.arxiv_2510_20398.eigenResidual_soAction`,
  `Papers.arxiv_2510_20398.isUnitEigenpair_soAction_iff`
* `Papers.arxiv_2510_20398.IsTriangularGauge`,
  `Papers.arxiv_2510_20398.IsStrictTriangularGauge`,
  `Papers.arxiv_2510_20398.exists_soAction_triangularGauge`,
  `Papers.arxiv_2510_20398.exists_soAction_strictTriangularGauge`,
  `Papers.arxiv_2510_20398.unique_soAction_strictTriangularGauge`
* `Papers.arxiv_2510_20398.upperGauge`, `Papers.arxiv_2510_20398.gaugeResidual`,
  `Papers.arxiv_2510_20398.gaugeResidual_eq_zero_orthog_and_norm`,
  `Papers.arxiv_2510_20398.gaugeResidual_eq_zero_iff`,
  `Papers.arxiv_2510_20398.hasFDerivAt_gaugeResidual_of_gauge_eq_zero`
* `Papers.arxiv_2510_20398.UpperPair`, `Papers.arxiv_2510_20398.soLieGen`,
  `Papers.arxiv_2510_20398.tildeG`, `Papers.arxiv_2510_20398.fpMatrix`,
  `Papers.arxiv_2510_20398.fpDet`, `Papers.arxiv_2510_20398.orbitFpMatrix`,
  `Papers.arxiv_2510_20398.orbitFpDet`,
  `Papers.arxiv_2510_20398.orbitFpMatrix_eq_fpMatrix`,
  `Papers.arxiv_2510_20398.orbitFpDet_eq_fpDet`,
  `Papers.arxiv_2510_20398.linearGauge`,
  `Papers.arxiv_2510_20398.fpDet_linearGauge_of_triangularGauge`

## Source correspondence

* `arXiv:2510.20398v1`, `sec:gaugefreedom` (`main.tex:316–382`): `eq:free-sop-transf`,
  `eq:gen-tight-gauge-conditions`, `eq:new-cont-gauge-fix`, `eq:new-disc-gauge-fix`,
  `eq:chosen-gauge-conditions`.
* `arXiv:2510.20398v1`, `sec:gauge-fixing-procedure` (`main.tex:384–490`):
  `eq:fv-off-diag-metric`, `eq:fv-contraction-symmetric`, `gauge-f-tildes`,
  `gauge-orthogonality`, `gauge-same-norm`, `eq:new-explicit-dftilde`.
* `arXiv:2510.20398v1`, `sec:psiintegrals` (`main.tex:801, 889, 897`) and `sec:gaugeinv`
  (`main.tex:1052–1097`): `eq:big-gtilde-def`, `eq:recognise-gtilde-v0`, `eq:pmdeltaamb`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Matrix
open scoped InnerProductSpace

/-! ### `SO(p)` Flavour Action and Eigenproblem Covariance -/

/-- Left `SO(p)` action on flavour-indexed tuples `v : Fin p → EuclideanSpace ℝ (Fin N)`,
sending `v` to `fun i ↦ ∑ j : Fin p, M.1 i j • v j`. -/
def soAction {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : Fin p → EuclideanSpace ℝ (Fin N) :=
  fun i ↦ ∑ j : Fin p, M.1 i j • v j

/-- Function-level unfolding of `soAction`. -/
theorem soAction_def {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soAction M v = fun i ↦ ∑ j : Fin p, M.1 i j • v j := by rfl

/-- Flavourwise evaluation of `soAction`. -/
@[simp]
theorem soAction_apply {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    soAction M v i = ∑ j : Fin p, M.1 i j • v j := by rfl

/-- The identity matrix in `SO(p)` acts trivially. -/
@[simp]
theorem soAction_one {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soAction (1 : Matrix.specialOrthogonalGroup (Fin p) ℝ) v = v := by
  ext i a; simp [Matrix.one_apply]

/-- Compatibility of `soAction` with group multiplication in `SO(p)`. -/
theorem soAction_mul {N p : ℕ} (M₁ M₂ : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soAction (M₁ * M₂) v = soAction M₁ (soAction M₂ v) := by
  ext i
  simp only [soAction_apply, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- `soAction` commutes with scalar multiplication on the tuple. -/
theorem soAction_smul {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ) (c : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soAction M (c • v) = c • soAction M v := by
  ext i a
  simp only [soAction_apply, Pi.smul_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Flavourwise expansion of the inner product `⟪soAction M v i, soAction M w j⟫_ℝ`. -/
theorem inner_soAction_apply {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v w : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) :
    ⟪soAction M v i, soAction M w j⟫_ℝ =
      ∑ k : Fin p, ∑ l : Fin p, M.1 i k * M.1 j l * ⟪v k, w l⟫_ℝ := by
  simp only [soAction_apply]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- Total inner product `∑ i, ⟪v i, w i⟫_ℝ` is invariant under `soAction`. -/
theorem inner_soAction {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v w : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin p, ⟪soAction M v i, soAction M w i⟫_ℝ = ∑ i : Fin p, ⟪v i, w i⟫_ℝ := by
  have hMM : M.1ᵀ * M.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp M.2.1
  have hrow (k : Fin p) :
      (∑ i : Fin p, ∑ l : Fin p, M.1 i k * M.1 i l * ⟪v k, w l⟫_ℝ) = ⟪v k, w k⟫_ℝ := by
    rw [Finset.sum_comm]
    have hterm (l : Fin p) :
        ∑ i : Fin p, M.1 i k * M.1 i l * ⟪v k, w l⟫_ℝ =
          (if k = l then (1 : ℝ) else 0) * ⟪v k, w l⟫_ℝ := by
      rw [← Finset.sum_mul]
      have hkl : ∑ i : Fin p, M.1 i k * M.1 i l = (M.1ᵀ * M.1) k l := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hkl, hMM, Matrix.one_apply]
    simp [hterm]
  simp_rw [inner_soAction_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ hrow k

/-- Total squared Euclidean norm `∑ i, ‖v i‖ ^ 2` is invariant under `soAction`. -/
theorem norm_soAction {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin p, ‖soAction M v i‖ ^ 2 = ∑ i : Fin p, ‖v i‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact inner_soAction M v v

/-- Orthonormality of a tuple is preserved by `soAction`. -/
theorem orthonormal_soAction_iff {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    Orthonormal ℝ (soAction M v) ↔ Orthonormal ℝ v := by
  have hfwd : ∀ (N₀ : Matrix.specialOrthogonalGroup (Fin p) ℝ)
      (u : Fin p → EuclideanSpace ℝ (Fin N)),
      Orthonormal ℝ u → Orthonormal ℝ (soAction N₀ u) := fun N₀ u hu ↦ by
    have hNN : N₀.1 * N₀.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp N₀.2.1
    rw [orthonormal_iff_ite] at hu ⊢
    intro i j
    rw [inner_soAction_apply]
    calc
      ∑ k : Fin p, ∑ l : Fin p, N₀.1 i k * N₀.1 j l * ⟪u k, u l⟫_ℝ
        = ∑ k : Fin p, ∑ l : Fin p,
            N₀.1 i k * N₀.1 j l * (if k = l then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hu k l]
      _ = (N₀.1 * N₀.1ᵀ) i j := by simp [Matrix.mul_apply]
      _ = if i = j then 1 else 0 := by rw [hNN, Matrix.one_apply]
  refine ⟨fun h ↦ ?_, hfwd M v⟩
  have hinv := hfwd M⁻¹ (soAction M v) h
  rwa [← soAction_mul, inv_mul_cancel, soAction_one] at hinv

/-- Membership in the Stiefel manifold `TauCeti.stiefel` is invariant under `soAction`. -/
theorem soAction_mem_stiefel_iff {N p : ℕ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soAction M v ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin N)) p ↔
      v ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin N)) p := by
  simp [TauCeti.mem_stiefel_iff, orthonormal_soAction_iff]

private lemma alternatingMap_matrix_action {N p : ℕ} (T : AntisymTensor N p)
    (A : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    T (fun i ↦ ∑ j : Fin p, A i j • v j) = A.det * T v := by
  change T.toMultilinearMap (fun i ↦ ∑ j : Fin p, A i j • v j) = A.det * T v
  rw [MultilinearMap.map_sum]
  have hsmul : ∀ f : Fin p → Fin p,
      T.toMultilinearMap (fun i ↦ A i (f i) • v (f i)) =
        (∏ i : Fin p, A i (f i)) * T (v ∘ f) := fun f ↦ by
    simpa [smul_eq_mul] using T.map_smul_univ (fun i ↦ A i (f i)) (v ∘ f)
  simp_rw [hsmul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin p → Fin p ↦
    Function.Injective f)]
  have hnoninj : ∑ f ∈ Finset.univ.filter (fun f : Fin p → Fin p ↦ ¬Function.Injective f),
      (∏ i : Fin p, A i (f i)) * T (v ∘ f) = 0 :=
    Finset.sum_eq_zero fun f hf ↦ by
      have hnot : ¬Function.Injective f := (Finset.mem_filter.mp hf).2
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨i₁, i₂, heq, hne⟩ := hnot
      rw [T.map_eq_zero_of_eq (v ∘ f) (by simp [heq]) hne, mul_zero]
  rw [hnoninj, add_zero, ← Matrix.det_transpose A, Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_bij (fun f _ ↦ Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp ‹_›).2))
    (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩,
      Equiv.ext fun _ ↦ rfl⟩) ?_
  · intro f₁ _ f₂ _ h; funext i; exact congrArg (fun σ : Equiv.Perm (Fin p) ↦ σ i) h
  · intro f hf
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hf).2)
    rw [show v ∘ f = v ∘ σ from rfl, T.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [σ, hs, Matrix.transpose_apply]

/-- Evaluating an alternating `p`-tensor `T` on `soAction M v` leaves `T v` invariant since
`det M = 1`. -/
theorem alternatingMap_soAction {N p : ℕ} (T : AntisymTensor N p)
    (M : Matrix.specialOrthogonalGroup (Fin p) ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    T (soAction M v) = T v := by
  have hdet : M.1.det = 1 := M.2.2
  rw [soAction_def, alternatingMap_matrix_action, hdet, one_mul]

private lemma alternatingMap_update_add_subset {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (c : Fin p → ℝ) (d : EuclideanSpace ℝ (Fin N))
    (a : Fin p) :
    ∀ s : Finset (Fin p), a ∉ s →
      T (Function.update (fun l ↦ v l + if l ∈ s then c l • d else 0) a d) =
        T (Function.update v a d) := by
  intro s
  induction s using Finset.induction with
  | empty => intro _; simp
  | @insert b s hbs ih =>
    intro ha
    have hab : b ≠ a := fun h ↦ ha (h ▸ Finset.mem_insert_self b s)
    let u : Fin p → EuclideanSpace ℝ (Fin N) := fun l ↦ v l + if l ∈ s then c l • d else 0
    have hfun : Function.update (fun l ↦ v l + if l ∈ insert b s then c l • d else 0) a d =
        Function.update (Function.update u a d) b ((Function.update u a d) b + c b • d) := by
      ext l coord
      by_cases hla : l = a
      · subst hla; simp [hab.symm]
      · by_cases hlb : l = b
        · subst hlb; simp [u, hbs, hla]
        · simp [u, hla, hlb, Finset.mem_insert]
    have hzero : T (Function.update (Function.update u a d) b d) = 0 :=
      T.map_eq_zero_of_eq _ (by simp [hab.symm]) hab.symm
    rw [hfun, T.map_update_add, T.map_update_smul, Function.update_eq_self, hzero, smul_zero,
      add_zero]
    exact ih fun h ↦ ha (Finset.mem_insert_of_mem h)

private lemma alternatingMap_add_smul {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (c : Fin p → ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    T (fun l ↦ v l + c l • d) = T v + ∑ j : Fin p, c j * T (Function.update v j d) := by
  suffices h : ∀ s : Finset (Fin p),
      T (fun l ↦ v l + if l ∈ s then c l • d else 0) =
        T v + ∑ j ∈ s, c j * T (Function.update v j d) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    let u : Fin p → EuclideanSpace ℝ (Fin N) := fun l ↦ v l + if l ∈ s then c l • d else 0
    have hfun : (fun l ↦ v l + if l ∈ insert a s then c l • d else 0) =
        Function.update u a (v a + c a • d) := by
      ext l coord
      by_cases hla : l = a
      · subst hla; simp [u, has]
      · simp [u, hla, Finset.mem_insert]
    have hua : Function.update u a (v a) = u := by
      ext l coord; by_cases hla : l = a <;> simp [u, has, hla]
    rw [hfun, T.map_update_add, T.map_update_smul, smul_eq_mul, hua, ih,
      alternatingMap_update_add_subset T v c d a s has, Finset.sum_insert has]
    ring

/-- `SO(p)` covariance of `eigenOp`: `eigenOp T (soAction M v) = soAction M (eigenOp T v)`. -/
theorem eigenOp_soAction {N p : ℕ} (T : AntisymTensor N p)
    (M : Matrix.specialOrthogonalGroup (Fin p) ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    eigenOp T (soAction M v) = soAction M (eigenOp T v) := by
  have hMM : M.1 * M.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp M.2.1
  funext i
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [inner_eigenOp, soAction_apply, inner_sum]
  simp_rw [real_inner_smul_right, inner_eigenOp]
  let d : EuclideanSpace ℝ (Fin N) := w - soAction M v i
  have hupd : Function.update (soAction M v) i w =
      soAction M (fun l ↦ v l + M.1 i l • d) := by
    ext k
    simp only [Function.update_apply, soAction_apply, smul_add, Finset.sum_add_distrib, smul_smul]
    have hdot : ∑ x : Fin p, (M.1 k x * M.1 i x) • d =
        (if k = i then (1 : ℝ) else 0) • d := by
      rw [← Finset.sum_smul]; congr 1
      have hmul : ∑ x : Fin p, M.1 k x * M.1 i x = (M.1 * M.1ᵀ) k i := by
        simp [Matrix.mul_apply]
      rw [hmul, hMM, Matrix.one_apply]
    rw [hdot]; by_cases hki : k = i <;> simp [d, hki]
  rw [hupd, alternatingMap_soAction, alternatingMap_add_smul]
  have hsub : ∀ j : Fin p, T (Function.update v j d) =
      T (Function.update v j w) - T (Function.update v j (soAction M v i)) := fun j ↦ by
    dsimp only [d]; rw [sub_eq_add_neg, T.map_update_add, T.map_update_neg]; ring
  simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
  have hdiag : ∑ j : Fin p, M.1 i j * T (Function.update v j (soAction M v i)) = T v := by
    have hterm : ∀ j : Fin p,
        T (Function.update v j (soAction M v i)) = M.1 i j * T v := fun j ↦ by
      rw [soAction_apply, T.map_update_sum, Finset.sum_eq_single j]
      · rw [T.map_update_smul, Function.update_eq_self, smul_eq_mul]
      · intro l _ hlj; rw [T.map_update_smul, T.map_update_self v (Ne.symm hlj), smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
    have hnorm : ∑ j : Fin p, M.1 i j * M.1 i j = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hMM i) i
    rw [hnorm, one_mul]
  rw [hdiag]; ring

/-- `SO(p)` covariance of `eigenResidual`. -/
theorem eigenResidual_soAction {N p : ℕ} (T : AntisymTensor N p)
    (M : Matrix.specialOrthogonalGroup (Fin p) ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    eigenResidual T (soAction M v) = soAction M (eigenResidual T v) := by
  ext i
  simp only [eigenResidual_apply, soAction_apply, eigenOp_soAction, ← Finset.sum_sub_distrib,
    smul_sub]

/-- `IsUnitEigenpair` is preserved by `soAction` whenever the tuple is orthonormal (for all
eigenvalues `z`, including `z = 0`). -/
theorem isUnitEigenpair_soAction_iff_of_orthonormal {N p : ℕ} {T : AntisymTensor N p}
    {z : ℝ} (M : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : Orthonormal ℝ w) :
    IsUnitEigenpair T z (soAction M w) ↔ IsUnitEigenpair T z w := by
  have hM : Orthonormal ℝ (soAction M w) := (orthonormal_soAction_iff M w).mpr hw
  rw [isUnitEigenpair_iff, isUnitEigenpair_iff]
  refine ⟨fun ⟨_, heig⟩ ↦ ⟨hw.1, fun i ↦ ?_⟩, fun ⟨_, heig⟩ ↦ ⟨hM.1, fun i ↦ ?_⟩⟩
  · have h1 : eigenOp T (soAction M w) = z • soAction M w := funext heig
    have h2 := congrFun (congrArg (soAction M⁻¹) h1) i
    rwa [← eigenOp_soAction, ← soAction_mul, inv_mul_cancel, soAction_one,
      soAction_smul, ← soAction_mul, inv_mul_cancel, soAction_one] at h2
  · have h1 : eigenOp T w = z • w := funext heig
    exact congrFun
      (show eigenOp T (soAction M w) = z • soAction M w by
        rw [eigenOp_soAction, h1, soAction_smul])
      i

/-- For nonzero eigenvalue `z ≠ 0`, `IsUnitEigenpair T z (soAction M w)` holds if and only if
`IsUnitEigenpair T z w`. -/
theorem isUnitEigenpair_soAction_iff {N p : ℕ} {T : AntisymTensor N p} {z : ℝ} (hz : z ≠ 0)
    (M : Matrix.specialOrthogonalGroup (Fin p) ℝ) (w : Fin p → EuclideanSpace ℝ (Fin N)) :
    IsUnitEigenpair T z (soAction M w) ↔ IsUnitEigenpair T z w :=
  ⟨fun hMw ↦ (isUnitEigenpair_soAction_iff_of_orthonormal M
      ((orthonormal_soAction_iff M w).mp (unitEigenpair_orthonormal hMw hz))).mp hMw,
   fun hw ↦ (isUnitEigenpair_soAction_iff_of_orthonormal M
      (unitEigenpair_orthonormal hw hz)).mpr hw⟩

/-! ### Triangular Gauge Attainability and Uniqueness -/

/-- The weak triangular gauge condition: `v j i = 0` for `i < j` and `0 ≤ v i i` for
`i + 1 < p`. -/
def IsTriangularGauge {N p : ℕ} (hpN : p ≤ N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ i j : Fin p, i < j → v j (Fin.castLE hpN i) = 0) ∧
    (∀ i : Fin p, i.val + 1 < p → 0 ≤ v i (Fin.castLE hpN i))

/-- Unfolding equality for `IsTriangularGauge`. -/
theorem isTriangularGauge_def {N p : ℕ} (hpN : p ≤ N) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    IsTriangularGauge hpN v =
      ((∀ i j : Fin p, i < j → v j (Fin.castLE hpN i) = 0) ∧
        (∀ i : Fin p, i.val + 1 < p → 0 ≤ v i (Fin.castLE hpN i))) := by rfl

/-- Logical characterization of `IsTriangularGauge`. -/
@[simp]
theorem isTriangularGauge_iff {N p : ℕ} (hpN : p ≤ N) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    IsTriangularGauge hpN v ↔
      (∀ i j : Fin p, i < j → v j (Fin.castLE hpN i) = 0) ∧
        (∀ i : Fin p, i.val + 1 < p → 0 ≤ v i (Fin.castLE hpN i)) := by exact Iff.rfl

/-- The strict triangular gauge condition: `v j i = 0` for `i < j` and `0 < v i i` for
`i + 1 < p`. -/
def IsStrictTriangularGauge {N p : ℕ} (hpN : p ≤ N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ i j : Fin p, i < j → v j (Fin.castLE hpN i) = 0) ∧
    (∀ i : Fin p, i.val + 1 < p → 0 < v i (Fin.castLE hpN i))

/-- Unfolding equality for `IsStrictTriangularGauge`. -/
theorem isStrictTriangularGauge_def {N p : ℕ} (hpN : p ≤ N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    IsStrictTriangularGauge hpN v =
      ((∀ i j : Fin p, i < j → v j (Fin.castLE hpN i) = 0) ∧
        (∀ i : Fin p, i.val + 1 < p → 0 < v i (Fin.castLE hpN i))) := by rfl

/-- Logical characterization of `IsStrictTriangularGauge`. -/
@[simp]
theorem isStrictTriangularGauge_iff {N p : ℕ} (hpN : p ≤ N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    IsStrictTriangularGauge hpN v ↔
      (∀ i j : Fin p, i < j → v j (Fin.castLE hpN i) = 0) ∧
        (∀ i : Fin p, i.val + 1 < p → 0 < v i (Fin.castLE hpN i)) := by exact Iff.rfl

/-- Every tuple in strict triangular gauge is in weak triangular gauge. -/
theorem IsStrictTriangularGauge.isTriangularGauge {N p : ℕ} {hpN : p ≤ N}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : IsStrictTriangularGauge hpN v) :
    IsTriangularGauge hpN v := ⟨hv.1, fun i hi ↦ (hv.2 i hi).le⟩

private lemma exists_soAction_triangularGauge_aux {N p : ℕ} (hpN : p ≤ N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∃ M : Matrix.specialOrthogonalGroup (Fin p) ℝ,
      (∀ i j : Fin p, i < j → (soAction M v) j (Fin.castLE hpN i) = 0) ∧
        (∀ i : Fin p, i.val + 1 < p →
          0 ≤ (soAction M v) i (Fin.castLE hpN i) ∧
            (InnerProductSpace.gramSchmidt ℝ
              (fun j : Fin p ↦
                WithLp.toLp 2 (fun k : Fin p ↦ v k (Fin.castLE hpN j))) i ≠ 0 →
              0 < (soAction M v) i (Fin.castLE hpN i))) := by
  let w : Fin p → EuclideanSpace ℝ (Fin p) :=
    fun j ↦ WithLp.toLp 2 (fun k : Fin p ↦ v k (Fin.castLE hpN j))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = Fintype.card (Fin p) := by simp
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis hdim w
  let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun j k ↦ e j k
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext j₁ j₂
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : ⟪e j₂, e j₁⟫_ℝ = ∑ k : Fin p, e j₁ k * e j₂ k := by simp [PiLp.inner_apply]
    rw [← hinner, orthonormal_iff_ite.mp e.orthonormal j₂ j₁]
    by_cases h : j₁ = j₂ <;> simp [h, eq_comm]
  have htri : ∀ i j : Fin p, i < j → ∑ k : Fin p, Q j k * v k (Fin.castLE hpN i) = 0 := by
    intro i j hij
    have hinner : ⟪e j, w i⟫_ℝ = ∑ k : Fin p, Q j k * v k (Fin.castLE hpN i) := by
      simp [Q, w, PiLp.inner_apply, mul_comm]
    rw [← hinner]; exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim w hij
  have hdiag : ∀ i : Fin p,
      0 ≤ ∑ k : Fin p, Q i k * v k (Fin.castLE hpN i) ∧
        (InnerProductSpace.gramSchmidt ℝ w i ≠ 0 →
          0 < ∑ k : Fin p, Q i k * v k (Fin.castLE hpN i)) := fun i ↦ by
    have hinner : ⟪e i, w i⟫_ℝ = ∑ k : Fin p, Q i k * v k (Fin.castLE hpN i) := by
      simp [Q, w, PiLp.inner_apply, mul_comm]
    rw [← hinner]
    by_cases hgs : InnerProductSpace.gramSchmidtNormed ℝ w i = 0
    · have hgs0 : InnerProductSpace.gramSchmidt ℝ w i = 0 := by
        by_contra hne
        have hnorm : ‖InnerProductSpace.gramSchmidtNormed ℝ w i‖ = 1 := by
          rw [InnerProductSpace.gramSchmidtNormed, norm_smul_inv_norm]; simpa using hne
        rw [hgs, norm_zero] at hnorm; norm_num at hnorm
      rw [InnerProductSpace.inner_gramSchmidtOrthonormalBasis_eq_zero hdim hgs i]
      exact ⟨le_rfl, fun h ↦ absurd hgs0 h⟩
    · have hgs_ne : InnerProductSpace.gramSchmidt ℝ w i ≠ 0 :=
        fun h0 ↦ hgs (by simp [InnerProductSpace.gramSchmidtNormed, h0])
      rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply hdim hgs]
      have hproj : ⟪InnerProductSpace.gramSchmidt ℝ w i, w i⟫_ℝ =
          ‖InnerProductSpace.gramSchmidt ℝ w i‖ ^ 2 := by
        conv_lhs => rw [InnerProductSpace.gramSchmidt_def' ℝ w i]
        rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
        have hsum0 : ∑ k ∈ Finset.Iio i,
            ⟪InnerProductSpace.gramSchmidt ℝ w i,
              (ℝ ∙ InnerProductSpace.gramSchmidt ℝ w k).starProjection (w i)⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Submodule.starProjection_singleton, real_inner_smul_right,
              InnerProductSpace.gramSchmidt_orthogonal ℝ w (Finset.mem_Iio.mp hk).ne', mul_zero]
        rw [hsum0, add_zero]
      have hval : ⟪InnerProductSpace.gramSchmidtNormed ℝ w i, w i⟫_ℝ =
          ‖InnerProductSpace.gramSchmidt ℝ w i‖ := by
        rw [InnerProductSpace.gramSchmidtNormed, real_inner_smul_left]
        simp [hproj, sq, ← mul_assoc]
      rw [hval]; exact ⟨norm_nonneg _, fun _ ↦ norm_pos_iff.mpr hgs_ne⟩
  have hsum_eq : ∀ (A : Matrix (Fin p) (Fin p) ℝ) (j i : Fin p),
      (∑ k : Fin p, A j k • v k) (Fin.castLE hpN i) =
        ∑ k : Fin p, A j k * v k (Fin.castLE hpN i) := fun A j i ↦ by simp [WithLp.ofLp_sum]
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hQ_orth with hdet1 | hdetm1
  · exact ⟨⟨Q, hQ_orth, hdet1⟩,
      fun i j hij ↦ by rw [soAction_apply, hsum_eq]; exact htri i j hij,
      fun i _ ↦ by rw [soAction_apply, hsum_eq]; exact hdiag i⟩
  · have hp_pos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have : Q.det = 1 := Matrix.det_isEmpty; linarith
      · exact hp
    let i₀ : Fin p := ⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩
    let D := TauCeti.orthogonalDiagonalReflection ℝ i₀
    let M₁ : Matrix (Fin p) (Fin p) ℝ := D.1 * Q
    have hM₁_orth : M₁ ∈ Matrix.orthogonalGroup (Fin p) ℝ := Submonoid.mul_mem _ D.2 hQ_orth
    have hM₁_det : M₁.det = 1 := by
      rw [Matrix.det_mul, TauCeti.det_orthogonalDiagonalReflection, hdetm1]; ring
    have hrow : ∀ j k : Fin p,
        M₁ j k = (if j = i₀ then (-1 : ℝ) else 1) * Q j k := fun j k ↦ by
      simp only [M₁, D, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul]
      by_cases hj : j = i₀ <;> simp [hj]
    refine ⟨⟨M₁, hM₁_orth, hM₁_det⟩, fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · rw [soAction_apply, hsum_eq]; simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
      rw [htri i j hij, mul_zero]
    · have hne : i ≠ i₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i₀] at this; omega
      have heq : ∑ k : Fin p, M₁ i k * v k (Fin.castLE hpN i) =
          ∑ k : Fin p, Q i k * v k (Fin.castLE hpN i) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [hrow i k, hne]
      rw [soAction_apply, hsum_eq, heq]; exact hdiag i

/-- For any `p ≤ N` and any tuple `v : Fin p → EuclideanSpace ℝ (Fin N)`, there exists
`M ∈ SO(p)` bringing `v` into weak triangular gauge. -/
theorem exists_soAction_triangularGauge {N p : ℕ} (hpN : p ≤ N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∃ M : Matrix.specialOrthogonalGroup (Fin p) ℝ, IsTriangularGauge hpN (soAction M v) := by
  obtain ⟨M, htri, hdiag⟩ := exists_soAction_triangularGauge_aux hpN v
  exact ⟨M, htri, fun i hi ↦ (hdiag i hi).1⟩

/-- If the first `p - 1` spatial columns of `v` are linearly independent in `ℝ^p`, there exists
`M ∈ SO(p)` bringing `v` into strict triangular gauge. -/
theorem exists_soAction_strictTriangularGauge {N p : ℕ} (hpN : p ≤ N)
    (v : Fin p → EuclideanSpace ℝ (Fin N))
    (hli : LinearIndependent ℝ
      (fun j : Fin (p - 1) ↦
        fun i : Fin p ↦ v i (Fin.castLE (Nat.le_trans (Nat.sub_le p 1) hpN) j))) :
    ∃ M : Matrix.specialOrthogonalGroup (Fin p) ℝ,
      IsStrictTriangularGauge hpN (soAction M v) := by
  let w : Fin p → EuclideanSpace ℝ (Fin p) :=
    fun j ↦ WithLp.toLp 2 (fun k : Fin p ↦ v k (Fin.castLE hpN j))
  have hli_w : LinearIndependent ℝ
      (fun j : Fin (p - 1) ↦ w (Fin.castLE (Nat.sub_le p 1) j)) := by
    have heq : (fun j : Fin (p - 1) ↦ w (Fin.castLE (Nat.sub_le p 1) j)) =
        (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm ∘
          (fun j : Fin (p - 1) ↦
            fun i : Fin p ↦ v i (Fin.castLE (Nat.le_trans (Nat.sub_le p 1) hpN) j)) := rfl
    rw [heq]
    exact hli.map' ((WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap) (LinearEquiv.ker _)
  obtain ⟨M, htri, hdiag⟩ := exists_soAction_triangularGauge_aux hpN v
  refine ⟨M, htri, fun i hi ↦ (hdiag i hi).2 ?_⟩
  let f : Set.Iic i → Fin (p - 1) :=
    fun k ↦ ⟨k.1.val, by have hk : k.1.val ≤ i.val := Fin.le_def.mp k.2; omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val h))
  have hcomp : w ∘ ((↑) : Set.Iic i → Fin p) =
      (fun j : Fin (p - 1) ↦ w (Fin.castLE (Nat.sub_le p 1) j)) ∘ f := rfl
  have hli_sub : LinearIndependent ℝ (w ∘ ((↑) : Set.Iic i → Fin p)) := by
    rw [hcomp]; exact hli_w.comp f hf_inj
  exact InnerProductSpace.gramSchmidt_ne_zero_coe i hli_sub

private lemma orthogonal_col_eq_basis_of_rows_lt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hAAt : A * Aᵀ = 1) {k : ℕ}
    (hrows : ∀ l : Fin p, l.val < k → ∀ j : Fin p, A l j = if j.val = l.val then 1 else 0)
    (i l : Fin p) (hl : l.val < k) :
    A i l = if i = l then 1 else 0 := by
  have hdot : (A * Aᵀ) i l = if i = l then 1 else 0 := by rw [hAAt, Matrix.one_apply]
  rw [Matrix.mul_apply] at hdot
  have hsum : ∑ x : Fin p, A i x * Aᵀ x l = A i l := by
    rw [Finset.sum_eq_single l]
    · simp [hrows l hl l]
    · intro x _ hxl; simp [hrows l hl x, Fin.val_injective.ne hxl]
    · intro hl0; exact absurd (Finset.mem_univ l) hl0
  linarith

/-- Uniqueness of the strict triangular gauge representative in an `SO(p)` orbit: if both `v` and
`soAction M v` satisfy `IsStrictTriangularGauge`, then `M = 1`. -/
theorem unique_soAction_strictTriangularGauge {N p : ℕ} {hpN : p ≤ N}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : IsStrictTriangularGauge hpN v)
    {M : Matrix.specialOrthogonalGroup (Fin p) ℝ}
    (hMv : IsStrictTriangularGauge hpN (soAction M v)) : M = 1 := by
  have hMMt : M.1 * M.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp M.2.1
  have hMtM : M.1ᵀ * M.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp M.2.1
  have hrows : ∀ k : ℕ, (hk : k + 1 < p) →
      ∀ j : Fin p, M.1 ⟨k, by omega⟩ j = if j.val = k then 1 else 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let kFin : Fin p := ⟨k, by omega⟩
      have hprev : ∀ l : Fin p, l.val < k →
          ∀ x : Fin p, M.1 l x = if x.val = l.val then 1 else 0 :=
        fun l hl x ↦ ih l.val hl (by omega) x
      have hcol_of_lt : ∀ i l : Fin p, l.val < k → M.1 i l = if i = l then 1 else 0 :=
        orthogonal_col_eq_basis_of_rows_lt hMMt hprev
      have hr_eval : ∀ r : Fin p, k ≤ r.val →
          (soAction M v) r (Fin.castLE hpN kFin) =
            M.1 r kFin * v kFin (Fin.castLE hpN kFin) := fun r hr ↦ by
        rw [soAction_apply, WithLp.ofLp_sum]
        simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single kFin]
        · intro l _ hlk
          rcases lt_or_gt_of_ne hlk with hlt | hgt
          · have hlt' : l.val < k := Fin.lt_def.mp hlt
            have hne : r ≠ l := Fin.ne_of_val_ne (by omega)
            rw [hcol_of_lt r l hlt', ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
          · rw [hv.1 kFin l hgt, mul_zero]
        · intro hk0; exact absurd (Finset.mem_univ _) hk0
      have hcol_gt : ∀ j : Fin p, k < j.val → M.1 j kFin = 0 := fun j hj ↦ by
        have hzero := hMv.1 kFin j (Fin.mk_lt_mk.mpr hj)
        rw [hr_eval j hj.le] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right (hv.2 kFin hk).ne'
      have hcol_sq : M.1 kFin kFin ^ 2 = 1 := by
        have hnorm : ∑ j : Fin p, M.1 j kFin ^ 2 = 1 := by
          simpa [Matrix.mul_apply, Matrix.one_apply, sq] using congrFun (congrFun hMtM kFin) kFin
        rw [← hnorm, Finset.sum_eq_single kFin]
        · intro j _ hjk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · rw [hprev j (Fin.lt_def.mp hlt) kFin,
              ite_eq_right_iff.mpr (fun (h : kFin.val = j.val) ↦ absurd (Fin.ext h.symm) hjk),
              zero_pow two_ne_zero]
          · rw [hcol_gt j (Fin.lt_def.mp hgt), zero_pow two_ne_zero]
        · intro hk0; exact absurd (Finset.mem_univ _) hk0
      have hdiag_pos : 0 < M.1 kFin kFin := by
        have hpos := hMv.2 kFin hk; rw [hr_eval kFin le_rfl] at hpos
        exact pos_of_mul_pos_left hpos (hv.2 kFin hk).le
      have hdiag_one : M.1 kFin kFin = 1 :=
        (sq_eq_one_iff.mp hcol_sq).resolve_right (by linarith)
      have hrow_norm : ∑ j : Fin p, M.1 kFin j ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, sq] using congrFun (congrFun hMMt kFin) kFin
      have hsum_rest :
          ∑ j ∈ (Finset.univ : Finset (Fin p)).erase kFin, M.1 kFin j ^ 2 = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : Fin p ↦ M.1 kFin j ^ 2) (Finset.mem_univ kFin)
        rw [hdiag_one, one_pow, hrow_norm] at hsplit; linarith
      intro j
      by_cases hj : j = kFin
      · subst hj; simpa [kFin] using hdiag_one
      · have hj_val : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        have hle := Finset.single_le_sum (f := fun x : Fin p ↦ M.1 kFin x ^ 2)
          (fun x _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        rw [hsum_rest] at hle
        change M.1 kFin j = if j.val = k then 1 else 0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_val)]
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  apply Subtype.ext; ext i j
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · exact Fin.elim0 i
  · by_cases hi : i.val + 1 < p
    · simpa [Matrix.one_apply, Fin.ext_iff, eq_comm] using hrows i.val hi j
    · have hcol_lt : ∀ r c : Fin p, c.val < p - 1 → M.1 r c = if r = c then 1 else 0 :=
        orthogonal_col_eq_basis_of_rows_lt hMMt fun l hl x ↦ hrows l.val (by omega) x
      by_cases hji : j = i
      · subst hji
        have hdiag_mat : M.1 = Matrix.diagonal (fun x : Fin p ↦ M.1 x x) := by
          ext r s
          by_cases hrs : r = s
          · subst hrs; simp
          · by_cases hr : r.val + 1 < p
            · rw [Matrix.diagonal_apply_ne _ hrs, hrows r.val hr s,
                ite_eq_right_iff.mpr (fun (h : s.val = r.val) ↦ absurd (Fin.ext h.symm) hrs)]
            · have hs_lt : s.val < p - 1 := by omega
              rw [Matrix.diagonal_apply_ne _ hrs, hcol_lt r s hs_lt,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hrs)]
        have hdet : M.1.det = M.1 j j := by
          conv_lhs => rw [hdiag_mat, Matrix.det_diagonal]
          rw [Finset.prod_eq_single j]
          · intro x _ hxj; simp [hrows x.val (by omega) x]
          · intro hj0; exact absurd (Finset.mem_univ j) hj0
        simpa [Matrix.one_apply] using hdet.symm.trans M.2.2
      · have hj_lt : j.val < p - 1 := by omega
        simpa [Matrix.one_apply, Ne.symm hji] using hcol_lt i j hj_lt

/-! ### General Gauge-Fixing Equivalence and Fréchet Derivative -/

/-- Upper-triangular padding of gauge-fixing constraints: `G i j` for `i < j`, `0` otherwise. -/
def upperGauge {p : ℕ} (G : Fin p → Fin p → ℝ) (i j : Fin p) : ℝ :=
  if i < j then G i j else 0

/-- Function-level unfolding of `upperGauge`. -/
theorem upperGauge_def {p : ℕ} (G : Fin p → Fin p → ℝ) :
    upperGauge G = fun i j ↦ if i < j then G i j else 0 := by rfl

/-- Coordinatewise evaluation of `upperGauge`. -/
@[simp]
theorem upperGauge_apply {p : ℕ} (G : Fin p → Fin p → ℝ) (i j : Fin p) :
    upperGauge G i j = if i < j then G i j else 0 := by rfl

/-- On strict upper-triangular pairs `i < j`, `upperGauge G i j = G i j`. -/
theorem upperGauge_of_lt {p : ℕ} (G : Fin p → Fin p → ℝ) {i j : Fin p} (hij : i < j) :
    upperGauge G i j = G i j := ite_eq_left_iff.mpr fun h ↦ absurd hij h

/-- On lower-triangular pairs `j ≤ i`, `upperGauge G i j = 0`. -/
theorem upperGauge_of_le {p : ℕ} (G : Fin p → Fin p → ℝ) {i j : Fin p} (hji : j ≤ i) :
    upperGauge G i j = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_lt_of_le h hji) (lt_irrefl _)

/-- Gauge-modified eigenproblem residual `f̃^i = f^i + ∑ j > i, G^{ij} v^j`. -/
def gaugeResidual {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) : EuclideanSpace ℝ (Fin N) :=
  eigenResidual T v i + ∑ j : Fin p, upperGauge (G v) i j • v j

/-- Function-level unfolding of `gaugeResidual`. -/
theorem gaugeResidual_def {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    gaugeResidual T G v =
      fun i ↦ eigenResidual T v i + ∑ j : Fin p, upperGauge (G v) i j • v j := by rfl

/-- Flavourwise evaluation of `gaugeResidual`. -/
theorem gaugeResidual_apply {N p : ℕ} (T : AntisymTensor N p)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    gaugeResidual T G v i =
      eigenResidual T v i + ∑ j : Fin p, upperGauge (G v) i j • v j := by rfl

/-- If all strict upper-triangular gauge constraints vanish at `v`, `gaugeResidual` reduces to
`eigenResidual`. -/
theorem gaugeResidual_eq_eigenResidual_of_gauge_eq_zero {N p : ℕ} (T : AntisymTensor N p)
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hG : ∀ i j : Fin p, i < j → G v i j = 0) :
    gaugeResidual T G v = eigenResidual T v := by
  ext i
  rw [gaugeResidual_apply]
  have hzero : ∑ j : Fin p, upperGauge (G v) i j • v j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hij : i < j
      · rw [upperGauge_of_lt (G v) hij, hG i j hij, zero_smul]
      · rw [upperGauge_of_le (G v) (not_lt.mp hij), zero_smul]
  rw [hzero, add_zero]

/-- Diagonal contraction of `eigenResidual T v i` against `v i` equals `‖v i‖ ^ 2 - T v`. -/
theorem inner_eigenResidual_self {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    ⟪eigenResidual T v i, v i⟫_ℝ = ‖v i‖ ^ 2 - T v := by
  rw [eigenResidual_apply, inner_sub_left, real_inner_self_eq_norm_sq, eigenOp_inner,
    Function.update_eq_self]

/-- Off-diagonal contraction of `eigenResidual T v i` against `v j` (`i ≠ j`) equals
`⟪v i, v j⟫_ℝ`. -/
theorem inner_eigenResidual_of_ne {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {i j : Fin p} (hij : i ≠ j) :
    ⟪eigenResidual T v i, v j⟫_ℝ = ⟪v i, v j⟫_ℝ := by
  rw [eigenResidual_apply, inner_sub_left, eigenOp_inner, T.map_update_self v hij, sub_zero]

/-- Symmetry of contractions `⟪eigenResidual T v i, v j⟫_ℝ` in `(i, j)`. -/
theorem inner_eigenResidual_symm {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) :
    ⟪eigenResidual T v i, v j⟫_ℝ = ⟪eigenResidual T v j, v i⟫_ℝ := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [inner_eigenResidual_of_ne T v hij, inner_eigenResidual_of_ne T v (Ne.symm hij),
      real_inner_comm]

/-- Any solution `v` of `gaugeResidual T G v = 0` consists of pairwise orthogonal vectors whose
squared Euclidean norms all equal `T v`. -/
theorem gaugeResidual_eq_zero_orthog_and_norm {N p : ℕ} {T : AntisymTensor N p}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : gaugeResidual T G v = 0) :
    (∀ i j : Fin p, i ≠ j → ⟪v i, v j⟫_ℝ = 0) ∧ (∀ i : Fin p, ‖v i‖ ^ 2 = T v) := by
  have hlt : ∀ d : ℕ, ∀ j : Fin p, p - 1 - j.val = d →
      ∀ i : Fin p, i < j → ⟪v j, v i⟫_ℝ = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hd i hij
      have hres := congrArg (fun x ↦ ⟪x j, v i⟫_ℝ) hv
      simp only [Pi.zero_apply, inner_zero_left, gaugeResidual_apply, inner_add_left,
        sum_inner, real_inner_smul_left] at hres
      rw [inner_eigenResidual_of_ne T v hij.ne'] at hres
      have hsum : ∑ j' : Fin p, upperGauge (G v) j j' * ⟪v j', v i⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by
          by_cases hj' : j < j'
          · have hj_lt : j.val < j'.val := hj'; have hj'_lt : j'.val < p := j'.isLt
            rw [ih (p - 1 - j'.val) (by omega) j' rfl i (hij.trans hj'), mul_zero]
          · rw [upperGauge_of_le (G v) (not_lt.mp hj'), zero_mul]
      linarith
  have horth : ∀ i j : Fin p, i ≠ j → ⟪v i, v j⟫_ℝ = 0 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [real_inner_comm]; exact hlt _ j rfl i h
    · exact hlt _ i rfl j h
  have hnorm : ∀ i : Fin p, ‖v i‖ ^ 2 = T v := fun i ↦ by
    have hres := congrArg (fun x ↦ ⟪x i, v i⟫_ℝ) hv
    simp only [Pi.zero_apply, inner_zero_left, gaugeResidual_apply, inner_add_left,
      sum_inner, real_inner_smul_left] at hres
    rw [inner_eigenResidual_self] at hres
    have hsum : ∑ j' : Fin p, upperGauge (G v) i j' * ⟪v j', v i⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by
        by_cases hij' : i < j'
        · rw [horth j' i hij'.ne', mul_zero]
        · rw [upperGauge_of_le (G v) (not_lt.mp hij'), zero_mul]
    linarith
  exact ⟨horth, hnorm⟩

/-- On tuples with `T v ≠ 0`, `gaugeResidual T G v = 0` holds if and only if both
`eigenResidual T v = 0` and all strict upper-triangular gauge constraints vanish. -/
theorem gaugeResidual_eq_zero_iff_of_apply_ne_zero {N p : ℕ} {T : AntisymTensor N p}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hTv : T v ≠ 0) :
    gaugeResidual T G v = 0 ↔ eigenResidual T v = 0 ∧ ∀ i j : Fin p, i < j → G v i j = 0 := by
  refine ⟨fun hv ↦ ?_, fun ⟨hres0, hG⟩ ↦ ?_⟩
  · obtain ⟨horth, hnorm⟩ := gaugeResidual_eq_zero_orthog_and_norm hv
    have hG : ∀ i j : Fin p, i < j → G v i j = 0 := fun i j hij ↦ by
      have hres := congrArg (fun x ↦ ⟪x i, v j⟫_ℝ) hv
      simp only [Pi.zero_apply, inner_zero_left, gaugeResidual_apply, inner_add_left,
        sum_inner, real_inner_smul_left] at hres
      rw [inner_eigenResidual_of_ne T v hij.ne, horth i j hij.ne] at hres
      have hsum : ∑ k : Fin p, upperGauge (G v) i k * ⟪v k, v j⟫_ℝ = G v i j * T v := by
        rw [Finset.sum_eq_single j]
        · rw [upperGauge_of_lt (G v) hij, real_inner_self_eq_norm_sq, hnorm j]
        · intro k _ hkj; rw [horth k j hkj, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [zero_add, hsum] at hres
      exact (mul_eq_zero.mp hres).resolve_right hTv
    exact ⟨by rwa [← gaugeResidual_eq_eigenResidual_of_gauge_eq_zero T hG], hG⟩
  · rw [gaugeResidual_eq_eigenResidual_of_gauge_eq_zero T hG, hres0]

/-- On nonzero tuples `v ≠ 0`, `gaugeResidual T G v = 0` holds if and only if both
`eigenResidual T v = 0` and all strict upper-triangular gauge constraints vanish. -/
theorem gaugeResidual_eq_zero_iff {N p : ℕ} {T : AntisymTensor N p}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : v ≠ 0) :
    gaugeResidual T G v = 0 ↔ eigenResidual T v = 0 ∧ ∀ i j : Fin p, i < j → G v i j = 0 := by
  refine ⟨fun hres ↦ ?_, fun ⟨hres0, hG⟩ ↦ ?_⟩
  · obtain ⟨_, hnorm⟩ := gaugeResidual_eq_zero_orthog_and_norm hres
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hTv : T v ≠ 0 := by
      rw [← hnorm i₀]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hi₀)
    exact (gaugeResidual_eq_zero_iff_of_apply_ne_zero hTv).mp hres
  · rw [gaugeResidual_eq_eigenResidual_of_gauge_eq_zero T hG, hres0]

/-- Fréchet derivative of `eigenOp T` at `v`. -/
def eigenOpFDeriv {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] (Fin p → EuclideanSpace ℝ (Fin N)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h i ↦ (EuclideanSpace.equiv (Fin N) ℝ).symm fun a ↦
        ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
          T (Function.update (Function.update v i (EuclideanSpace.single a 1)) j (h j))
      map_add' := fun h₁ h₂ ↦ by
        ext i a; simp only [Pi.add_apply, PiLp.add_apply]
        change (∑ j ∈ Finset.univ.erase i, _) =
          (∑ j ∈ Finset.univ.erase i, _) + ∑ j ∈ Finset.univ.erase i, _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← T.map_update_add]
      map_smul' := fun c h ↦ by
        ext i a; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        change (∑ j ∈ Finset.univ.erase i, _) = c * ∑ j ∈ Finset.univ.erase i, _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_eq_mul, ← T.map_update_smul] }

/-- Unfolding equality for `eigenOpFDeriv`. -/
theorem eigenOpFDeriv_def {N p : ℕ} (T : AntisymTensor N p)
    (v h : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    eigenOpFDeriv T v h i = (EuclideanSpace.equiv (Fin N) ℝ).symm fun a ↦
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
        T (Function.update (Function.update v i (EuclideanSpace.single a 1)) j (h j)) := by rfl

/-- Coordinatewise evaluation of `eigenOpFDeriv`. -/
@[simp]
theorem eigenOpFDeriv_apply_coord {N p : ℕ} (T : AntisymTensor N p)
    (v h : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) (a : Fin N) :
    eigenOpFDeriv T v h i a =
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
        T (Function.update (Function.update v i (EuclideanSpace.single a 1)) j (h j)) := by rfl

/-- Riesz characterization of `eigenOpFDeriv`. -/
theorem inner_eigenOpFDeriv {N p : ℕ} (T : AntisymTensor N p)
    (v h : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) (w : EuclideanSpace ℝ (Fin N)) :
    ⟪w, eigenOpFDeriv T v h i⟫_ℝ =
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
        T (Function.update (Function.update v i w) j (h j)) := by
  have hw : w = ∑ a : Fin N, w a • EuclideanSpace.single a (1 : ℝ) := by
    ext b; simp [Pi.single_apply]
  rw [PiLp.inner_apply]
  simp_rw [eigenOpFDeriv_apply_coord, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  conv_rhs => rw [hw]
  rw [Function.update_comm hji.symm, T.map_update_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [T.map_update_smul, Function.update_comm hji, smul_eq_mul, mul_comm]

/-- Fréchet derivative of `eigenResidual T` at `v`. -/
def eigenResidualFDeriv {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] (Fin p → EuclideanSpace ℝ (Fin N)) :=
  ContinuousLinearMap.id ℝ _ - eigenOpFDeriv T v

/-- Unfolding equality for `eigenResidualFDeriv`. -/
theorem eigenResidualFDeriv_def {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    eigenResidualFDeriv T v = ContinuousLinearMap.id ℝ _ - eigenOpFDeriv T v := by rfl

/-- Evaluation of `eigenResidualFDeriv`. -/
@[simp]
theorem eigenResidualFDeriv_apply {N p : ℕ} (T : AntisymTensor N p)
    (v h : Fin p → EuclideanSpace ℝ (Fin N)) :
    eigenResidualFDeriv T v h = h - eigenOpFDeriv T v h := by rfl

/-- Explicit Fréchet derivative of `gaugeResidual T G` at a point `v` satisfying `G v = 0`:
the `δ^{i'j} δ_{ab} G^{ii'}` term drops out, leaving
`eigenResidualFDeriv T v + ∑_{i < j} v_j DG_{ij}`. -/
def gaugeResidualFDeriv {N p : ℕ} (T : AntisymTensor N p)
    (DG : Fin p → Fin p → (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] (Fin p → EuclideanSpace ℝ (Fin N)) :=
  eigenResidualFDeriv T v +
    ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin p, if i < j then (DG i j).smulRight (v j) else 0

/-- Unfolding equality for `gaugeResidualFDeriv`. -/
theorem gaugeResidualFDeriv_def {N p : ℕ} (T : AntisymTensor N p)
    (DG : Fin p → Fin p → (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    gaugeResidualFDeriv T DG v =
      eigenResidualFDeriv T v +
        ContinuousLinearMap.pi fun i ↦
          ∑ j : Fin p, if i < j then (DG i j).smulRight (v j) else 0 := by rfl

/-- Flavourwise evaluation of `gaugeResidualFDeriv`. -/
theorem gaugeResidualFDeriv_apply {N p : ℕ} (T : AntisymTensor N p)
    (DG : Fin p → Fin p → (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)
    (v h : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    gaugeResidualFDeriv T DG v h i =
      eigenResidualFDeriv T v h i + ∑ j : Fin p, (if i < j then DG i j h else 0) • v j := by
  simp only [gaugeResidualFDeriv_def, add_apply, Pi.add_apply,
    ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

private lemma alternatingMap_bound {N p : ℕ} (T : AntisymTensor N p)
    (m : Fin p → EuclideanSpace ℝ (Fin N)) :
    ‖T m‖ ≤ (∑ f : Fin p → Fin N, ‖T (fun k ↦ EuclideanSpace.single (f k) 1)‖) *
      ∏ k : Fin p, ‖m k‖ := by
  have hsum : T m = ∑ f : Fin p → Fin N,
      (∏ k : Fin p, m k (f k)) * T (fun k ↦ EuclideanSpace.single (f k) 1) := by
    have hm : m = fun k ↦ ∑ a : Fin N, m k a • EuclideanSpace.single a (1 : ℝ) :=
      funext fun k ↦ by ext b; simp [Pi.single_apply]
    conv_lhs => rw [hm]
    change T.toMultilinearMap (fun k ↦ ∑ a : Fin N, m k a • EuclideanSpace.single a (1 : ℝ)) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simpa [smul_eq_mul] using
      T.map_smul_univ (fun k ↦ m k (f k)) (fun k ↦ EuclideanSpace.single (f k) (1 : ℝ))
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m k) (f k)

/-- `eigenOp T` is Fréchet differentiable everywhere with derivative `eigenOpFDeriv T v`. -/
theorem hasFDerivAt_eigenOp {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (eigenOp T) (eigenOpFDeriv T v) v := by
  let C : ℝ := ∑ f : Fin p → Fin N, ‖T (fun k ↦ EuclideanSpace.single (f k) 1)‖
  let Tc : (EuclideanSpace ℝ (Fin N)) [⋀^Fin p]→L[ℝ] ℝ :=
    T.mkContinuous C (alternatingMap_bound T)
  have heq : (eigenOp T : (Fin p → EuclideanSpace ℝ (Fin N)) → _) =
      fun u i ↦ WithLp.toLp 2
        (fun a ↦ Tc (fun k ↦ if k = i then EuclideanSpace.single a 1 else u k)) := by
    ext u i a; rw [eigenOp_apply_coord, AlternatingMap.coe_mkContinuous]
    congr 1; ext k b; by_cases hk : k = i <;> simp [hk]
  rw [heq, hasFDerivAt_pi']
  intro i
  have hcomp : ∀ a : Fin N,
      HasFDerivAt
        (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦
          Tc (fun k ↦ if k = i then EuclideanSpace.single a 1 else u k))
        (∑ k : Fin p, if k = i then 0 else
          (Tc.toContinuousLinearMap
            (fun l ↦ if l = i then EuclideanSpace.single a 1 else v l) k).comp
            (ContinuousLinearMap.proj k))
        v := fun a ↦ by
    have hslot : ∀ k : Fin p,
        HasFDerivAt
          (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦
            if k = i then EuclideanSpace.single a (1 : ℝ) else u k)
          (if k = i then (0 : (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] _)
            else ContinuousLinearMap.proj k) v := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte]; exact hasFDerivAt_const _ v
      · simp only [hk, ↓reduceIte]; exact hasFDerivAt_apply k v
    refine ((hasFDerivAt_const Tc v).continuousAlternatingMap_apply hslot).congr_fderiv ?_
    ext h
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, FunLike.coe_sum,
      Finset.sum_apply, map_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk]
  have hpi : HasFDerivAt
      (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ fun a : Fin N ↦
        Tc (fun k ↦ if k = i then EuclideanSpace.single a 1 else u k))
      (ContinuousLinearMap.pi fun a ↦
        ∑ k : Fin p, if k = i then 0 else
          (Tc.toContinuousLinearMap
            (fun l ↦ if l = i then EuclideanSpace.single a 1 else v l) k).comp
            (ContinuousLinearMap.proj k))
      v := hasFDerivAt_pi'.mpr fun a ↦ by rw [ContinuousLinearMap.proj_pi]; exact hcomp a
  have hlin := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (fun a ↦ Tc (fun k ↦ if k = i then EuclideanSpace.single a 1 else v k))).comp v hpi
  refine hlin.congr_fderiv ?_
  ext h a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, ContinuousLinearMap.pi_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    eigenOpFDeriv_apply_coord]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), zero_apply, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp only [hji, ↓reduceIte, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousAlternatingMap.toContinuousLinearMap_apply]
  dsimp only [Tc]; rw [AlternatingMap.coe_mkContinuous]; congr 1; ext k b
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hki : k = i
    · subst hki; simp [hji.symm]
    · simp [hkj, hki]

/-- `eigenResidual T` is Fréchet differentiable everywhere with derivative
`eigenResidualFDeriv T v`. -/
theorem hasFDerivAt_eigenResidual {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (eigenResidual T) (eigenResidualFDeriv T v) v := by
  have heq : (eigenResidual T : (Fin p → EuclideanSpace ℝ (Fin N)) → _) =
      fun u ↦ u - eigenOp T u := by ext u i; simp
  rw [heq, eigenResidualFDeriv_def]
  exact (hasFDerivAt_id v).sub (hasFDerivAt_eigenOp T v)

/-- If all strict upper-triangular gauge constraints vanish at `v` (`G v i j = 0` for `i < j`)
and each `u ↦ G u i j` has Fréchet derivative `DG i j` at `v`, then `gaugeResidual T G` has
Fréchet derivative `gaugeResidualFDeriv T DG v` at `v` (the `δ^{i'j} δ_{ab} G^{ii'}` term
vanishes). -/
theorem hasFDerivAt_gaugeResidual_of_gauge_eq_zero {N p : ℕ} (T : AntisymTensor N p)
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {DG : Fin p → Fin p → (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hG0 : ∀ i j : Fin p, i < j → G v i j = 0)
    (hDG : ∀ i j : Fin p, i < j → HasFDerivAt (fun u ↦ G u i j) (DG i j) v) :
    HasFDerivAt (gaugeResidual T G) (gaugeResidualFDeriv T DG v) v := by
  have heq : (gaugeResidual T G : (Fin p → EuclideanSpace ℝ (Fin N)) → _) =
      fun u ↦ eigenResidual T u + fun i ↦ ∑ j : Fin p, upperGauge (G u) i j • u j := by
    ext u i a; simp [gaugeResidual_apply]
  rw [heq, gaugeResidualFDeriv_def]
  refine (hasFDerivAt_eigenResidual T v).add (hasFDerivAt_pi'.mpr fun i ↦ ?_)
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  by_cases hij : i < j
  · have hterm : (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ upperGauge (G u) i j • u j) =
        fun u ↦ G u i j • u j := funext fun u ↦ by simp [hij]
    rw [hterm, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    simpa [hG0 i j hij] using (hDG i j hij).fun_smul (hasFDerivAt_apply j v)
  · have hterm : (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ upperGauge (G u) i j • u j) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)) := funext fun u ↦ by simp [hij]
    rw [hterm, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N)) v

/-! ### Faddeev–Popov Identity (`Δ₀ = Δ`) and Linear Gauge Determinant -/

/-- Strict upper-triangular index pairs `(i, j)` with `i < j` in `Fin p`. -/
abbrev UpperPair (p : ℕ) : Type := { q : Fin p × Fin p // q.1 < q.2 }

/-- Cardinality of `UpperPair p` equals `p * (p - 1) / 2`. -/
theorem card_upperPair (p : ℕ) : Fintype.card (UpperPair p) = p * (p - 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    let e : UpperPair (p + 1) ≃ UpperPair p ⊕ Fin p :=
      { toFun := fun q ↦
          if h : q.1.2.val < p then
            Sum.inl ⟨(⟨q.1.1.val, lt_trans q.2 h⟩, ⟨q.1.2.val, h⟩), q.2⟩
          else
            Sum.inr ⟨q.1.1.val, by have := q.1.2.isLt; have := q.2; omega⟩
        invFun := Sum.elim
          (fun q ↦ ⟨(Fin.castSucc q.1.1, Fin.castSucc q.1.2), q.2⟩)
          (fun i ↦ ⟨(Fin.castSucc i, Fin.last p), by simp [Fin.lt_def]⟩)
        left_inv := fun q ↦ by
          dsimp only
          split_ifs with h
          · rfl
          · apply Subtype.ext; apply Prod.ext <;> ext
            · rfl
            · have := q.1.2.isLt; simp; omega
        right_inv := fun x ↦ by
          rcases x with q | i <;> dsimp only [Sum.elim] <;> split_ifs with h
          · rfl
          · exact absurd (by simp [q.1.2.isLt]) h
          · simp at h
          · exact congrArg Sum.inr (Fin.ext rfl) }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih, Nat.add_sub_cancel]
    have hmul : (p + 1) * p = p * (p - 1) + 2 * p := by
      cases p with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.add_mul_div_left _ _ zero_lt_two]

/-- Standard skew-symmetric `so(p)` Lie algebra generator `T^{i'j'}_{kl} = δ_{i'k}δ_{j'l} -
δ_{i'l}δ_{j'k}`. -/
def soLieGen {p : ℕ} (i' j' : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun k l ↦
    (if i' = k ∧ j' = l then (1 : ℝ) else 0) - (if i' = l ∧ j' = k then (1 : ℝ) else 0)

/-- Function-level unfolding of `soLieGen`. -/
theorem soLieGen_def {p : ℕ} (i' j' : Fin p) :
    soLieGen i' j' = Matrix.of fun k l ↦
      (if i' = k ∧ j' = l then (1 : ℝ) else 0) - (if i' = l ∧ j' = k then (1 : ℝ) else 0) := by
  rfl

/-- Entrywise evaluation of `soLieGen`. -/
@[simp]
theorem soLieGen_apply {p : ℕ} (i' j' k l : Fin p) :
    soLieGen i' j' k l =
      (if i' = k ∧ j' = l then (1 : ℝ) else 0) - (if i' = l ∧ j' = k then (1 : ℝ) else 0) := by
  rfl

/-- Skew-symmetry of `soLieGen`: `(soLieGen i' j')ᵀ = -soLieGen i' j'`. -/
theorem soLieGen_transpose {p : ℕ} (i' j' : Fin p) : (soLieGen i' j')ᵀ = -soLieGen i' j' := by
  ext k l; simp [Matrix.transpose_apply]

/-- Antisymmetry of `soLieGen` in its generator indices. -/
theorem soLieGen_swap {p : ℕ} (i' j' : Fin p) : soLieGen j' i' = -soLieGen i' j' := by
  ext k l; simp [and_comm]

/-- Diagonal generators `soLieGen i' i'` vanish. -/
@[simp]
theorem soLieGen_self {p : ℕ} (i' : Fin p) : soLieGen i' i' = 0 := by
  ext k l; simp [and_comm]

/-- Infinitesimal flavour-matrix action on `Fin p → EuclideanSpace ℝ (Fin N)`. -/
def soLieAction {N p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : Fin p → EuclideanSpace ℝ (Fin N) :=
  fun k ↦ ∑ l : Fin p, A k l • v l

/-- Function-level unfolding of `soLieAction`. -/
theorem soLieAction_def {N p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soLieAction A v = fun k ↦ ∑ l : Fin p, A k l • v l := by rfl

/-- Flavourwise evaluation of `soLieAction`. -/
@[simp]
theorem soLieAction_apply {N p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (k : Fin p) :
    soLieAction A v k = ∑ l : Fin p, A k l • v l := by rfl

/-- Infinitesimal action of `soLieGen i' j'` equals
`Pi.single i' (v j') - Pi.single j' (v i')`. -/
theorem soLieAction_soLieGen {N p : ℕ} (i' j' : Fin p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soLieAction (soLieGen i' j') v = Pi.single i' (v j') - Pi.single j' (v i') := by
  ext k a
  simp only [soLieAction_apply, soLieGen_apply, sub_smul, Finset.sum_sub_distrib,
    WithLp.ofLp_sub, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Pi.sub_apply]
  have h₁ : ∑ x : Fin p, (if i' = k ∧ j' = x then (1 : ℝ) else 0) * v x a =
      if k = i' then v j' a else 0 := by
    by_cases hki : k = i'
    · subst hki; simp
    · simp [Ne.symm hki, hki]
  have h₂ : ∑ x : Fin p, (if i' = x ∧ j' = k then (1 : ℝ) else 0) * v x a =
      if k = j' then v i' a else 0 := by
    by_cases hkj : k = j'
    · subst hkj; simp
    · simp [Ne.symm hkj, hkj]
  have hite : ∀ (P : Prop) [Decidable P] (x : EuclideanSpace ℝ (Fin N)),
      (if P then x else 0).ofLp a = if P then x.ofLp a else 0 := fun P _ x ↦ by
    split_ifs <;> rfl
  rw [h₁, h₂, Pi.single_apply, Pi.single_apply, hite, hite]

/-- The Faddeev–Popov auxiliary tensor `G̃^{ij, i'j'} = (∂G^{ij} / ∂v^{i'}_b) v^{j'}_b`. -/
def tildeG {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j i' j' : Fin p) : ℝ :=
  fderiv ℝ (fun u ↦ upperGauge (G u) i j) v (Pi.single i' (v j'))

/-- Unfolding equality for `tildeG`. -/
theorem tildeG_def {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j i' j' : Fin p) :
    tildeG G v i j i' j' =
      fderiv ℝ (fun u ↦ upperGauge (G u) i j) v (Pi.single i' (v j')) := by rfl

/-- On lower-triangular pairs `j ≤ i`, `tildeG` vanishes identically. -/
theorem tildeG_of_le {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {i j : Fin p} (hji : j ≤ i) (i' j' : Fin p) :
    tildeG G v i j i' j' = 0 := by
  have hzero : (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ upperGauge (G u) i j) =
      fun _ ↦ (0 : ℝ) := funext fun u ↦ upperGauge_of_le (G u) hji
  rw [tildeG_def, hzero]; simp

/-- On strict upper-triangular pairs `i < j`, `tildeG` uses `G u i j` directly. -/
theorem tildeG_of_lt {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {i j : Fin p} (hij : i < j) (i' j' : Fin p) :
    tildeG G v i j i' j' = fderiv ℝ (fun u ↦ G u i j) v (Pi.single i' (v j')) := by
  have hfun : (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ upperGauge (G u) i j) =
      fun u ↦ G u i j := funext fun u ↦ upperGauge_of_lt (G u) hij
  rw [tildeG_def, hfun]

/-- Evaluation of `tildeG` given an explicit Fréchet derivative `DG` of `u ↦ G u i j` at `v`. -/
theorem tildeG_eq_of_hasFDerivAt {N p : ℕ}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} {i j : Fin p} (hij : i < j)
    {DG : (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ}
    (hDG : HasFDerivAt (fun u ↦ G u i j) DG v) (i' j' : Fin p) :
    tildeG G v i j i' j' = DG (Pi.single i' (v j')) := by
  rw [tildeG_of_lt G v hij, hDG.fderiv]

/-- The Faddeev–Popov matrix `(G̃^{ij, i'j'} - G̃^{ij, j'i'})` indexed by `UpperPair p`. -/
def fpMatrix {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : Matrix (UpperPair p) (UpperPair p) ℝ :=
  Matrix.of fun I J ↦
    tildeG G v I.1.1 I.1.2 J.1.1 J.1.2 - tildeG G v I.1.1 I.1.2 J.1.2 J.1.1

/-- Unfolding equality for `fpMatrix`. -/
theorem fpMatrix_def {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    fpMatrix G v = Matrix.of fun I J ↦
      tildeG G v I.1.1 I.1.2 J.1.1 J.1.2 - tildeG G v I.1.1 I.1.2 J.1.2 J.1.1 := by rfl

/-- Entrywise evaluation of `fpMatrix`. -/
@[simp]
theorem fpMatrix_apply {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (I J : UpperPair p) :
    fpMatrix G v I J =
      tildeG G v I.1.1 I.1.2 J.1.1 J.1.2 - tildeG G v I.1.1 I.1.2 J.1.2 J.1.1 := by rfl

/-- The Faddeev–Popov determinant `Δ = det fpMatrix`. -/
def fpDet {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (fpMatrix G v).det

/-- Unfolding equality for `fpDet`. -/
theorem fpDet_def {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : fpDet G v = (fpMatrix G v).det := by rfl

/-- The `SO(p)`-orbit Faddeev–Popov matrix `(∂G^I / ∂v) · T^J v` from `soLieGen`. -/
def orbitFpMatrix {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : Matrix (UpperPair p) (UpperPair p) ℝ :=
  Matrix.of fun I J ↦
    fderiv ℝ (fun u ↦ G u I.1.1 I.1.2) v (soLieAction (soLieGen J.1.1 J.1.2) v)

/-- Unfolding equality for `orbitFpMatrix`. -/
theorem orbitFpMatrix_def {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    orbitFpMatrix G v = Matrix.of fun I J ↦
      fderiv ℝ (fun u ↦ G u I.1.1 I.1.2) v (soLieAction (soLieGen J.1.1 J.1.2) v) := by rfl

/-- Entrywise evaluation of `orbitFpMatrix`. -/
@[simp]
theorem orbitFpMatrix_apply {N p : ℕ}
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (I J : UpperPair p) :
    orbitFpMatrix G v I J =
      fderiv ℝ (fun u ↦ G u I.1.1 I.1.2) v (soLieAction (soLieGen J.1.1 J.1.2) v) := by rfl

/-- The `SO(p)`-orbit Faddeev–Popov determinant `Δ₀ = det orbitFpMatrix`. -/
def orbitFpDet {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (orbitFpMatrix G v).det

/-- Unfolding equality for `orbitFpDet`. -/
theorem orbitFpDet_def {N p : ℕ} (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : orbitFpDet G v = (orbitFpMatrix G v).det := by rfl

/-- Exact identification `orbitFpMatrix G v = fpMatrix G v` matching
`(∂G^I / ∂v) · T^J v = G̃^{ij, i'j'} - G̃^{ij, j'i'}`. -/
theorem orbitFpMatrix_eq_fpMatrix {N p : ℕ}
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    orbitFpMatrix G v = fpMatrix G v := by
  ext I J
  rw [orbitFpMatrix_apply, fpMatrix_apply, tildeG_of_lt G v I.2, tildeG_of_lt G v I.2,
    soLieAction_soLieGen, map_sub]

/-- Faddeev–Popov determinant identity `Δ₀(v) = Δ(v)`. -/
theorem orbitFpDet_eq_fpDet {N p : ℕ}
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : orbitFpDet G v = fpDet G v := by
  rw [orbitFpDet_def, fpDet_def, orbitFpMatrix_eq_fpMatrix]

/-- The paper's linear triangular gauge `G^{i,j}(v) = β v^j_i`. -/
def linearGauge {N p : ℕ} (hpN : p ≤ N) (β : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) : ℝ :=
  β * v j (Fin.castLE hpN i)

/-- Unfolding equality for `linearGauge`. -/
theorem linearGauge_def {N p : ℕ} (hpN : p ≤ N) (β : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    linearGauge hpN β v = fun i j ↦ β * v j (Fin.castLE hpN i) := by rfl

/-- Coordinatewise evaluation of `linearGauge`. -/
@[simp]
theorem linearGauge_apply {N p : ℕ} (hpN : p ≤ N) (β : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) :
    linearGauge hpN β v i j = β * v j (Fin.castLE hpN i) := by rfl

/-- Constant Fréchet derivative `h ↦ β * h j (Fin.castLE hpN i)` of `linearGauge`. -/
def linearGaugeFDeriv {N p : ℕ} (hpN : p ≤ N) (β : ℝ) (i j : Fin p) :
    (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
  β • (EuclideanSpace.proj (Fin.castLE hpN i)).comp (ContinuousLinearMap.proj j)

/-- Unfolding equality for `linearGaugeFDeriv`. -/
theorem linearGaugeFDeriv_def {N p : ℕ} (hpN : p ≤ N) (β : ℝ) (i j : Fin p) :
    linearGaugeFDeriv hpN β i j =
      β • (EuclideanSpace.proj (Fin.castLE hpN i)).comp (ContinuousLinearMap.proj j) := by rfl

/-- Evaluation of `linearGaugeFDeriv`. -/
@[simp]
theorem linearGaugeFDeriv_apply {N p : ℕ} (hpN : p ≤ N) (β : ℝ) (i j : Fin p)
    (h : Fin p → EuclideanSpace ℝ (Fin N)) :
    linearGaugeFDeriv hpN β i j h = β * h j (Fin.castLE hpN i) := by
  simp [linearGaugeFDeriv_def]

/-- `u ↦ linearGauge hpN β u i j` has constant Fréchet derivative
`linearGaugeFDeriv hpN β i j`. -/
theorem hasFDerivAt_linearGauge {N p : ℕ} (hpN : p ≤ N) (β : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) :
    HasFDerivAt (fun u ↦ linearGauge hpN β u i j) (linearGaugeFDeriv hpN β i j) v := by
  have heq : (fun u : Fin p → EuclideanSpace ℝ (Fin N) ↦ linearGauge hpN β u i j) =
      ⇑(linearGaugeFDeriv hpN β i j) := funext fun u ↦ by simp
  rw [heq]; exact (linearGaugeFDeriv hpN β i j).hasFDerivAt

/-- Explicit formula for `tildeG` on `linearGauge` (`i < j`). -/
theorem tildeG_linearGauge {N p : ℕ} {hpN : p ≤ N} (β : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {i j : Fin p} (hij : i < j) (i' j' : Fin p) :
    tildeG (linearGauge hpN β) v i j i' j' =
      if i' = j then β * v j' (Fin.castLE hpN i) else 0 := by
  rw [tildeG_eq_of_hasFDerivAt hij (hasFDerivAt_linearGauge hpN β v i j)]
  simp only [linearGaugeFDeriv_apply, Pi.single_apply]
  by_cases h : j = i'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Explicit entry formula for `fpMatrix` of `linearGauge`. -/
theorem fpMatrix_linearGauge {N p : ℕ} {hpN : p ≤ N} (β : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (I J : UpperPair p) :
    fpMatrix (linearGauge hpN β) v I J =
      (if J.1.1 = I.1.2 then β * v J.1.2 (Fin.castLE hpN I.1.1) else 0) -
        (if J.1.2 = I.1.2 then β * v J.1.1 (Fin.castLE hpN I.1.1) else 0) := by
  rw [fpMatrix_apply, tildeG_linearGauge β v I.2, tildeG_linearGauge β v I.2]

/-- Closed-form Faddeev–Popov determinant of `linearGauge` at any tuple `v` in triangular gauge:
`Δ(v) = (-β) ^ (p * (p - 1) / 2) * ∏_{i + 1 < p} (v^i_i) ^ (p - 1 - i)`. -/
theorem fpDet_linearGauge_of_triangularGauge {N p : ℕ} {hpN : p ≤ N} (β : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : IsTriangularGauge hpN v) :
    fpDet (linearGauge hpN β) v =
      (-β) ^ (p * (p - 1) / 2) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val + 1 < p),
          (v i (Fin.castLE hpN i)) ^ (p - 1 - i.val) := by
  let b : UpperPair p → ℕ := fun q ↦ q.1.2.val * p + q.1.1.val
  have hb_inj : Function.Injective b := fun I J hIJ ↦ by
    have hI1 := I.1.1.isLt; have hJ1 := J.1.1.isLt
    have h2 : I.1.2.val = J.1.2.val := by
      dsimp only [b] at hIJ
      rcases lt_trichotomy I.1.2.val J.1.2.val with h | h | h
      · have : I.1.2.val + 1 ≤ J.1.2.val := h; nlinarith
      · exact h
      · have : J.1.2.val + 1 ≤ I.1.2.val := h; nlinarith
    have h1 : I.1.1.val = J.1.1.val := by dsimp only [b] at hIJ; rw [h2] at hIJ; omega
    exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
  have htri : (fpMatrix (linearGauge hpN β) v)ᵀ.BlockTriangular b := by
    intro I J hJI
    rw [Matrix.transpose_apply, fpMatrix_linearGauge]
    have h1 : (if I.1.1 = J.1.2 then β * v I.1.2 (Fin.castLE hpN J.1.1) else 0) = 0 := by
      split_ifs with h
      · rw [hv.1 J.1.1 I.1.2 (lt_trans J.2 (h ▸ I.2)), mul_zero]
      · rfl
    have h2 : (if I.1.2 = J.1.2 then β * v I.1.1 (Fin.castLE hpN J.1.1) else 0) = 0 := by
      split_ifs with h
      · have hlt : J.1.2.val * p + J.1.1.val < I.1.2.val * p + I.1.1.val := hJI
        rw [h] at hlt; rw [hv.1 J.1.1 I.1.1 (Fin.lt_def.mpr (by omega)), mul_zero]
      · rfl
    rw [h1, h2, sub_zero]
  have hdet : fpDet (linearGauge hpN β) v =
      ∏ I : UpperPair p, (-β * v I.1.1 (Fin.castLE hpN I.1.1)) := by
    rw [fpDet_def, ← Matrix.det_transpose, Matrix.BlockTriangular.det htri,
      Finset.prod_image (fun x _ y _ hxy ↦ hb_inj hxy)]
    refine Finset.prod_congr rfl fun I _ ↦ ?_
    let hU : Unique { x : UpperPair p // b x = b I } :=
      ⟨⟨⟨I, rfl⟩⟩, fun J ↦ Subtype.ext (hb_inj J.2)⟩
    rw [Matrix.det_unique]
    have hdef : (default : { x : UpperPair p // b x = b I }).1 = I :=
      hb_inj (default : { x : UpperPair p // b x = b I }).2
    change (fpMatrix (linearGauge hpN β) v)ᵀ (default : { x : UpperPair p // b x = b I }).1
      (default : { x : UpperPair p // b x = b I }).1 = _
    rw [hdef, Matrix.transpose_apply, fpMatrix_linearGauge,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt I.2)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
  rw [hdet, Finset.prod_congr rfl (fun I _ ↦ mul_comm (-β) (v I.1.1 (Fin.castLE hpN I.1.1))),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_upperPair, mul_comm]
  congr 1
  have hmap : ∀ q ∈ (Finset.univ : Finset (UpperPair p)),
      q.1.1 ∈ Finset.univ.filter (fun i : Fin p ↦ i.val + 1 < p) := fun q _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt := q.2; have hj := q.1.2.isLt; omega
  rw [← Finset.prod_fiberwise_of_maps_to hmap (fun q ↦ v q.1.1 (Fin.castLE hpN q.1.1))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconst : ∏ q ∈ Finset.univ.filter (fun q : UpperPair p ↦ q.1.1 = i),
      v q.1.1 (Fin.castLE hpN q.1.1) =
      ∏ _q ∈ Finset.univ.filter (fun q : UpperPair p ↦ q.1.1 = i),
        v i (Fin.castLE hpN i) :=
    Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  rw [hconst, Finset.prod_const]; congr 1
  have hbij :
      (Finset.univ.filter (fun q : UpperPair p ↦ q.1.1 = i)).card = (Finset.Ioi i).card := by
    refine Finset.card_bij (fun q _ ↦ q.1.2)
      (fun q hq ↦ Finset.mem_Ioi.mpr ((Finset.mem_filter.mp hq).2 ▸ q.2)) ?_
      (fun j hj ↦ ⟨⟨(i, j), Finset.mem_Ioi.mp hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    intro q₁ hq₁ q₂ hq₂ h2
    exact Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) h2)
  rw [hbij, Fin.card_Ioi]

/-- For `β ≠ 0` and `v` in strict triangular gauge, the Faddeev–Popov determinant of
`linearGauge` is nonzero. -/
theorem fpDet_linearGauge_ne_zero_of_strictTriangularGauge {N p : ℕ} {hpN : p ≤ N} {β : ℝ}
    (hβ : β ≠ 0) {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : IsStrictTriangularGauge hpN v) :
    fpDet (linearGauge hpN β) v ≠ 0 := by
  rw [fpDet_linearGauge_of_triangularGauge β hv.isTriangularGauge]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hβ))
    (Finset.prod_ne_zero_iff.mpr fun i hi ↦
      pow_ne_zero _ (hv.2 i (Finset.mem_filter.mp hi).2).ne')

/-! ### Intended-Domain Non-Vacuity: `stdFrame3` for `detTensor3` -/

/-- The standard orthonormal frame `stdFrame3` on `ℝ^3` lies in strict triangular gauge, solves
`gaugeResidual detTensor3 (linearGauge (le_refl 3) β) stdFrame3 = 0`, and has nonzero
Faddeev–Popov determinant `(-β) ^ 3` whenever `β ≠ 0`. -/
theorem stdFrame3_strictTriangularGauge_and_fpDet (β : ℝ) :
    IsStrictTriangularGauge (le_refl 3) stdFrame3 ∧
      (∀ i j : Fin 3, i < j → linearGauge (le_refl 3) β stdFrame3 i j = 0) ∧
      gaugeResidual detTensor3 (linearGauge (le_refl 3) β) stdFrame3 = 0 ∧
      fpDet (linearGauge (le_refl 3) β) stdFrame3 = (-β) ^ 3 := by
  have hstrict : IsStrictTriangularGauge (le_refl 3) stdFrame3 :=
    ⟨fun i j hij ↦ by simp [stdFrame3_apply, hij.ne], fun i _ ↦ by simp [stdFrame3_apply]⟩
  have hG0 : ∀ i j : Fin 3, i < j → linearGauge (le_refl 3) β stdFrame3 i j = 0 :=
    fun i j hij ↦ by rw [linearGauge_apply, hstrict.1 i j hij, mul_zero]
  have hgauge : gaugeResidual detTensor3 (linearGauge (le_refl 3) β) stdFrame3 = 0 := by
    rw [gaugeResidual_eq_eigenResidual_of_gauge_eq_zero detTensor3 hG0]
    exact detTensor3_unitEigenpair_and_injectiveNorm.2.2.1
  have hdet : fpDet (linearGauge (le_refl 3) β) stdFrame3 = (-β) ^ 3 := by
    rw [fpDet_linearGauge_of_triangularGauge β hstrict.isTriangularGauge]; simp
  exact ⟨hstrict, hG0, hgauge, hdet⟩

end Papers.arxiv_2510_20398
