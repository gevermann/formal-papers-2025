module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, Fei Lu, "Automatic reproducing
   kernel and regularization for learning convolution kernels", arXiv:2507.11944 (v1),
   https://arxiv.org/abs/2507.11944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11944.ConjugateGradientGKB

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Golub–Kahan Bidiagonalization, Theorem 3, and Krylov Hybrid Regularization

Formalization of the second half of Section 2.4 (eqs. (19)–(25), Theorem 3) and Appendix A of
Li and Lu (`arXiv:2507.11944`) under standard Lean axioms:
- the practical Golub–Kahan bidiagonalization (GKB) recursion on `(tildeT, P_{N(Σ)^⊥} f)` and its
  RKHS lift (eqs. (19)–(20));
- Theorem 3 (`thm:gkb`): `2`-orthonormality, `Σ`-orthonormality, RKHS orthonormality, Krylov
  basis equivalence, finite termination at `l_t ≤ rank Σ` attaining the minimal-norm least-squares
  estimator, and residual/norm monotonicity;
- the matrix bidiagonalization form (eqs. (21)–(23)), full column rank of `B_l`, `Q_lᵀ Σ Q_l = I_l`,
  least-squares equivalence, and exact equality with the Givens QR update `givensC` of Algorithm 2;
- Krylov hybrid regularization (`hyb_sol`): objective equivalence and unique minimizer.
-/

public section

namespace Papers.arxiv_2507_11944

open scoped BigOperators InnerProductSpace Matrix

variable {n₀ J : ℕ} [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
variable (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)

/-! ### Private linear algebra helpers -/

private lemma toEuclideanLin_apply_coord' {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) (p : ι) :
    (M.toEuclideanLin y) p = ∑ q : κ, M p q * y q := by
  change (Matrix.toLpLin 2 2 M y) p = ∑ q : κ, M p q * y q
  rw [Matrix.toLpLin_apply]; rfl

private lemma toEuclideanLin_mul_apply' {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A B) x

private lemma inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change y.ofLp ⬝ᵥ star (M *ᵥ x.ofLp) = (Mᵀ *ᵥ y.ofLp) ⬝ᵥ star x.ofLp
  rw [star_trivial, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma norm_smul_inv_eq_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

private lemma finrank_coeffKrylovSubspace_le (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    Module.finrank ℝ (coeffKrylovSubspace hg hZ f l) ≤ l := by
  classical
  rw [coeffKrylovSubspace_eq_krylovSubspace, Module.End.krylovSubspace_def]
  have hset : (fun j : ℕ ↦ ((autoGramMatrix hg hZ).toEuclideanLin ^ j)
      ((autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f))) '' Set.Iio l =
      Set.range (fun i : Fin l ↦ ((autoGramMatrix hg hZ).toEuclideanLin ^ i.1)
        ((autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f))) := by
    ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i.1, i.2, hx⟩⟩
  rw [hset]
  calc Module.finrank ℝ (Submodule.span ℝ _)
      ≤ (Set.range fun i : Fin l ↦ ((autoGramMatrix hg hZ).toEuclideanLin ^ i.1)
          ((autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f))).toFinset.card :=
        finrank_span_le_card _
    _ ≤ Fintype.card (Fin l) := by rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = l := Fintype.card_fin l

private lemma sigma_mem_coeffKrylovSubspace_succ (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    {x : EuclideanSpace ℝ (Fin n₀ × Fin J)} (hx : x ∈ coeffKrylovSubspace hg hZ f l) :
    (autoGramMatrix hg hZ).toEuclideanLin x ∈ coeffKrylovSubspace hg hZ f (l + 1) := by
  rw [coeffKrylovSubspace_eq_krylovSubspace, Module.End.krylovSubspace_def] at hx
  rw [coeffKrylovSubspace_eq_krylovSubspace]
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hx
  rcases hy with ⟨j, hj, rfl⟩
  change (((autoGramMatrix hg hZ).toEuclideanLin : Module.End ℝ _) *
      ((autoGramMatrix hg hZ).toEuclideanLin : Module.End ℝ _) ^ j) _ ∈ _
  rw [← pow_succ']
  exact Module.End.pow_apply_mem_krylovSubspace _ _ (Nat.succ_lt_succ hj)

private lemma coeffKrylovSubspace_mono (f : Fin n₀ → Fin J → ℝ) {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) :
    coeffKrylovSubspace hg hZ f l₁ ≤ coeffKrylovSubspace hg hZ f l₂ := by
  rw [coeffKrylovSubspace_eq_krylovSubspace, coeffKrylovSubspace_eq_krylovSubspace]
  exact Module.End.krylovSubspace_mono _ _ hle

private lemma sigma_injective_on_range {x y : EuclideanSpace ℝ (Fin n₀ × Fin J)}
    (hx : x ∈ sigmaRangeSubspace hg hZ) (hy : y ∈ sigmaRangeSubspace hg hZ)
    (heq : (autoGramMatrix hg hZ).toEuclideanLin x = (autoGramMatrix hg hZ).toEuclideanLin y) :
    x = y := by
  have hdiff : x - y ∈ sigmaRangeSubspace hg hZ := Submodule.sub_mem _ hx hy
  have hker : x - y ∈ LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, heq, sub_self]
  rw [sigmaRangeSubspace_def, Submodule.mem_orthogonal] at hdiff
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff _ hker))

private lemma evalForwardCLM_adjoint_eq_basisSynthesisMap_of_mem
    {y : EuclideanSpace ℝ (Fin n₀ × Fin J)} (hy : y ∈ sigmaRangeSubspace hg hZ) :
    (evalForwardCLM hg hZ).adjoint y = basisSynthesisMap hg hZ y := by
  rw [evalForwardCLM_adjoint_eq,
    (Matrix.commute_hermitianPseudoInverse (autoGramMatrix hg hZ)).eq.symm,
    ← Matrix.hermitianRangeProj_def]
  rw [sigmaRangeSubspace_eq_range] at hy
  rw [(Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff
    (autoGramMatrix_isHermitian hg hZ) y).mpr hy]

/-! ### 1. Practical Golub–Kahan Bidiagonalization (GKB) Recursion (eqs. (19)–(20)) -/

/-- Internal 0-indexed GKB state `(β_k, p_k, α_k, q_k)` for `(tildeT, P_{N(Σ)^⊥} f)`. -/
private noncomputable def gkbState (f : Fin n₀ → Fin J → ℝ) :
    ℕ → ℝ × sigmaRangeSubspace hg hZ × ℝ × SigmaInnerSpace hg hZ
  | 0 =>
    let pf : sigmaRangeSubspace hg hZ :=
      ⟨(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
        projectedObs_mem_sigmaRange hg hZ f⟩
    let β0 := ‖pf‖
    let p0 := β0⁻¹ • pf
    let s0 := (tildeT hg hZ).adjoint p0
    let α0 := ‖s0‖
    let q0 := α0⁻¹ • s0
    (β0, p0, α0, q0)
  | k + 1 =>
    let st := gkbState f k
    let pk := st.2.1
    let αk := st.2.2.1
    let qk := st.2.2.2
    let r := tildeT hg hZ qk - αk • pk
    let β' := ‖r‖
    let p' := β'⁻¹ • r
    let s := (tildeT hg hZ).adjoint p' - β' • qk
    let α' := ‖s‖
    let q' := α'⁻¹ • s
    (β', p', α', q')

/-- The `k`-th subdiagonal GKB scalar `β_{k+1}` (0-indexed: `gkbBeta 0 = ‖P_{N(Σ)^⊥} f‖₂`). -/
noncomputable def gkbBeta (f : Fin n₀ → Fin J → ℝ) (k : ℕ) : ℝ :=
  (gkbState hg hZ f k).1

/-- The `k`-th left GKB vector `p_{k+1} ∈ N(Σ)^⊥` (0-indexed). -/
noncomputable def gkbP (f : Fin n₀ → Fin J → ℝ) (k : ℕ) : sigmaRangeSubspace hg hZ :=
  (gkbState hg hZ f k).2.1

/-- The `k`-th diagonal GKB scalar `α_{k+1}` (0-indexed). -/
noncomputable def gkbAlpha (f : Fin n₀ → Fin J → ℝ) (k : ℕ) : ℝ :=
  (gkbState hg hZ f k).2.2.1

/-- The `k`-th right GKB vector `q_{k+1} ∈ (N(Σ)^⊥, ⟨·,·⟩_Σ)` (0-indexed). -/
noncomputable def gkbQ (f : Fin n₀ → Fin J → ℝ) (k : ℕ) : SigmaInnerSpace hg hZ :=
  (gkbState hg hZ f k).2.2.2

/-- The `k`-th lifted RKHS GKB basis vector `ψ_{k+1} = π̃(q_{k+1}) ∈ AutoRKHS` (0-indexed). -/
noncomputable def gkbPsi (f : Fin n₀ → Fin J → ℝ) (k : ℕ) : AutoRKHS hg hZ :=
  tildePi hg hZ (gkbQ hg hZ f k)

/-- Definitional expansion of `gkbPsi`. -/
theorem gkbPsi_def (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    gkbPsi hg hZ f k = tildePi hg hZ (gkbQ hg hZ f k) := by rfl

private lemma gkbBeta_nonneg (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    0 ≤ gkbBeta hg hZ f k := by
  cases k <;> exact norm_nonneg _

private lemma gkbAlpha_nonneg (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    0 ≤ gkbAlpha hg hZ f k := by
  cases k <;> exact norm_nonneg _

private lemma gkbAlpha_eq_zero_of_beta_eq_zero (f : Fin n₀ → Fin J → ℝ) {k : ℕ}
    (hβ : gkbBeta hg hZ f k = 0) : gkbAlpha hg hZ f k = 0 := by
  cases k with
  | zero =>
    change ‖(tildeT hg hZ).adjoint ((gkbBeta hg hZ f 0)⁻¹ • _)‖ = 0
    simp [hβ]
  | succ k =>
    change ‖(tildeT hg hZ).adjoint ((gkbBeta hg hZ f (k + 1))⁻¹ • _) -
      gkbBeta hg hZ f (k + 1) • gkbQ hg hZ f k‖ = 0
    simp [hβ]

private lemma gkb_rec_p_succ_subspace (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    gkbBeta hg hZ f (k + 1) • gkbP hg hZ f (k + 1) =
      tildeT hg hZ (gkbQ hg hZ f k) - gkbAlpha hg hZ f k • gkbP hg hZ f k :=
  norm_smul_inv_eq_self _

private lemma gkb_rec_q_zero_space (f : Fin n₀ → Fin J → ℝ) :
    gkbAlpha hg hZ f 0 • gkbQ hg hZ f 0 = (tildeT hg hZ).adjoint (gkbP hg hZ f 0) :=
  norm_smul_inv_eq_self _

private lemma gkb_rec_q_succ_space (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    gkbAlpha hg hZ f (k + 1) • gkbQ hg hZ f (k + 1) =
      (tildeT hg hZ).adjoint (gkbP hg hZ f (k + 1)) -
        gkbBeta hg hZ f (k + 1) • gkbQ hg hZ f k :=
  norm_smul_inv_eq_self _

/-- GKB initialization identity (eq. (20), line 1): `β_1 p_1 = P_{N(Σ)^⊥} f`. -/
theorem gkb_init_eq (f : Fin n₀ → Fin J → ℝ) :
    gkbBeta hg hZ f 0 • (gkbP hg hZ f 0 : EuclideanSpace ℝ (Fin n₀ × Fin J)) =
      (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) := by
  have h : gkbBeta hg hZ f 0 • gkbP hg hZ f 0 =
      ⟨(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
        projectedObs_mem_sigmaRange hg hZ f⟩ := norm_smul_inv_eq_self _
  exact congrArg Subtype.val h

/-- GKB first `q`-recursion identity (eq. (20), line 2 for `i = 1`): `α_1 q_1 = p_1`. -/
theorem gkb_rec_q_zero (f : Fin n₀ → Fin J → ℝ) :
    gkbAlpha hg hZ f 0 • (gkbQ hg hZ f 0).val.1 =
      (gkbP hg hZ f 0 : EuclideanSpace ℝ (Fin n₀ × Fin J)) := by
  have h := congrArg (fun x : SigmaInnerSpace hg hZ ↦ x.val.1) (gkb_rec_q_zero_space hg hZ f)
  have h' : gkbAlpha hg hZ f 0 • (gkbQ hg hZ f 0).val.1 =
      ((tildeT hg hZ).adjoint (gkbP hg hZ f 0)).val.1 := h
  rw [h', congrArg Subtype.val (tildeT_adjoint_eq_id hg hZ (gkbP hg hZ f 0))]

/-- GKB `q`-recursion identity (eq. (20), line 2 for `i + 1`):
`α_{k+1} q_{k+1} = p_{k+1} - β_{k+1} q_k`. -/
theorem gkb_rec_q_succ (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    gkbAlpha hg hZ f (k + 1) • (gkbQ hg hZ f (k + 1)).val.1 =
      (gkbP hg hZ f (k + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)) -
        gkbBeta hg hZ f (k + 1) • (gkbQ hg hZ f k).val.1 := by
  have h := congrArg (fun x : SigmaInnerSpace hg hZ ↦ x.val.1) (gkb_rec_q_succ_space hg hZ f k)
  have h' : gkbAlpha hg hZ f (k + 1) • (gkbQ hg hZ f (k + 1)).val.1 =
      ((tildeT hg hZ).adjoint (gkbP hg hZ f (k + 1))).val.1 -
        gkbBeta hg hZ f (k + 1) • (gkbQ hg hZ f k).val.1 := h
  rw [h', congrArg Subtype.val (tildeT_adjoint_eq_id hg hZ (gkbP hg hZ f (k + 1)))]

/-- GKB `p`-recursion identity (eq. (20), line 3):
`β_{k+1} p_{k+1} = Σ q_k - α_k p_k`. -/
theorem gkb_rec_p_succ (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    gkbBeta hg hZ f (k + 1) • (gkbP hg hZ f (k + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)) =
      (autoGramMatrix hg hZ).toEuclideanLin (gkbQ hg hZ f k).val.1 -
        gkbAlpha hg hZ f k • (gkbP hg hZ f k : EuclideanSpace ℝ (Fin n₀ × Fin J)) := by
  have h := congrArg Subtype.val (gkb_rec_p_succ_subspace hg hZ f k)
  change gkbBeta hg hZ f (k + 1) • (gkbP hg hZ f (k + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)) =
    (tildeT hg hZ (gkbQ hg hZ f k) : EuclideanSpace ℝ (Fin n₀ × Fin J)) -
      gkbAlpha hg hZ f k • (gkbP hg hZ f k : EuclideanSpace ℝ (Fin n₀ × Fin J)) at h
  rwa [tildeT_apply] at h

/-- RKHS-lifted GKB initialization recursion (eq. (19), line 2 for `i = 1`):
`α_1 ψ_1 = T^* p_1`. -/
theorem gkb_rkhs_rec_psi_zero (f : Fin n₀ → Fin J → ℝ) :
    gkbAlpha hg hZ f 0 • gkbPsi hg hZ f 0 =
      (evalForwardCLM hg hZ).adjoint (gkbP hg hZ f 0 : EuclideanSpace ℝ (Fin n₀ × Fin J)) := by
  rw [gkbPsi_def, tildePi_apply, evalForwardCLM_adjoint_eq_basisSynthesisMap_of_mem hg hZ
    (gkbP hg hZ f 0).2, ← map_smul, gkb_rec_q_zero]

/-- RKHS-lifted GKB `ψ`-recursion (eq. (19), line 2 for `i + 1`):
`α_{k+1} ψ_{k+1} = T^* p_{k+1} - β_{k+1} ψ_k`. -/
theorem gkb_rkhs_rec_psi_succ (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    gkbAlpha hg hZ f (k + 1) • gkbPsi hg hZ f (k + 1) =
      (evalForwardCLM hg hZ).adjoint (gkbP hg hZ f (k + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)) -
        gkbBeta hg hZ f (k + 1) • gkbPsi hg hZ f k := by
  rw [gkbPsi_def, gkbPsi_def, tildePi_apply, tildePi_apply,
    evalForwardCLM_adjoint_eq_basisSynthesisMap_of_mem hg hZ (gkbP hg hZ f (k + 1)).2,
    ← map_smul, gkb_rec_q_succ, map_sub, map_smul]

/-- RKHS-lifted GKB `p`-recursion (eq. (19), line 3):
`β_{k+1} p_{k+1} = T ψ_k - α_k p_k`. -/
theorem gkb_rkhs_rec_p_succ (f : Fin n₀ → Fin J → ℝ) (k : ℕ) :
    gkbBeta hg hZ f (k + 1) • (gkbP hg hZ f (k + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)) =
      evalForwardCLM hg hZ (gkbPsi hg hZ f k) -
        gkbAlpha hg hZ f k • (gkbP hg hZ f k : EuclideanSpace ℝ (Fin n₀ × Fin J)) := by
  rw [gkbPsi_def, tildePi_apply, evalForwardCLM_comp_basisSynthesisMap, gkb_rec_p_succ]

/-! ### 2. Theorem 3 (`thm:gkb`): Orthonormality, Termination, and Monotonicity -/

private lemma gkb_prefix_invariants (f : Fin n₀ → Fin J → ℝ) :
    ∀ l : ℕ, (∀ i < l, 0 < gkbBeta hg hZ f i) →
      (∀ i < l, 0 < gkbAlpha hg hZ f i) ∧
      Orthonormal ℝ (fun i : Fin l ↦ gkbP hg hZ f i.1) ∧
      Orthonormal ℝ (fun i : Fin l ↦ gkbQ hg hZ f i.1) ∧
      Submodule.span ℝ (Set.range fun i : Fin l ↦
        (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))) =
        coeffKrylovSubspace hg hZ f l ∧
      Submodule.span ℝ (Set.range fun i : Fin l ↦ (gkbQ hg hZ f i.1).val.1) =
        coeffKrylovSubspace hg hZ f l := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
      orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i,
      orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · rw [coeffKrylovSubspace_eq_krylovSubspace, Module.End.krylovSubspace_zero]
      simp [Set.range_eq_empty]
    · rw [coeffKrylovSubspace_eq_krylovSubspace, Module.End.krylovSubspace_zero]
      simp [Set.range_eq_empty]
  | succ l ih =>
    intro hβ'
    have hβ : ∀ i < l, 0 < gkbBeta hg hZ f i := fun i hi ↦ hβ' i (Nat.lt_succ_of_lt hi)
    have hβl : 0 < gkbBeta hg hZ f l := hβ' l (Nat.lt_succ_self l)
    obtain ⟨hα, hP_on, hQ_on, hspanP, hspanQ⟩ := ih hβ
    have hP_norm_l : ‖gkbP hg hZ f l‖ = 1 := by
      cases l with
      | zero =>
        change ‖(gkbBeta hg hZ f 0)⁻¹ • _‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβl)]
        exact inv_mul_cancel₀ hβl.ne'
      | succ m =>
        change ‖(gkbBeta hg hZ f (m + 1))⁻¹ • _‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβl)]
        exact inv_mul_cancel₀ hβl.ne'
    have hP_orth_prev : ∀ j : Fin l, ⟪gkbP hg hZ f l, gkbP hg hZ f j.1⟫_ℝ = 0 := by
      intro j
      cases l with
      | zero => exact Fin.elim0 j
      | succ m =>
        have hmul : gkbBeta hg hZ f (m + 1) * ⟪gkbP hg hZ f (m + 1), gkbP hg hZ f j.1⟫_ℝ = 0 := by
          rw [← real_inner_smul_left, gkb_rec_p_succ_subspace, inner_sub_left,
            real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right]
          have hTadj_j : (tildeT hg hZ).adjoint (gkbP hg hZ f j.1) =
              gkbAlpha hg hZ f j.1 • gkbQ hg hZ f j.1 +
                (if j.1 = 0 then 0 else gkbBeta hg hZ f j.1 • gkbQ hg hZ f (j.1 - 1)) := by
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
            · simp [hj0, gkb_rec_q_zero_space]
            · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
              have hj_eq : j.1 = r + 1 := hr
              simp only [hj_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              rw [gkb_rec_q_succ_space]; abel
          rw [hTadj_j, inner_add_right, real_inner_smul_right]
          by_cases hjm : j.1 = m
          · have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
            have hqq : ⟪gkbQ hg hZ f m, gkbQ hg hZ f j.1⟫_ℝ = 1 := by
              have h := (orthonormal_iff_ite.mp hQ_on) ⟨m, Nat.lt_succ_self m⟩ j
              simpa [hj_eq] using h
            have hpp : ⟪gkbP hg hZ f m, gkbP hg hZ f j.1⟫_ℝ = 1 := by
              have h := (orthonormal_iff_ite.mp hP_on) ⟨m, Nat.lt_succ_self m⟩ j
              simpa [hj_eq] using h
            have hqprev : ⟪gkbQ hg hZ f m,
                if j.1 = 0 then 0 else gkbBeta hg hZ f j.1 • gkbQ hg hZ f (j.1 - 1)⟫_ℝ = 0 := by
              split_ifs with h0
              · exact inner_zero_right _
              · rw [real_inner_smul_right]
                have hlt : j.1 - 1 < m := by omega
                have h := (orthonormal_iff_ite.mp hQ_on) ⟨m, Nat.lt_succ_self m⟩
                  ⟨j.1 - 1, Nat.lt_succ_of_lt hlt⟩
                have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠
                    ⟨j.1 - 1, Nat.lt_succ_of_lt hlt⟩ := fun heq ↦ by
                  have hv : m = j.1 - 1 := congrArg Fin.val heq
                  omega
                rw [ite_eq_right hne] at h
                rw [h, mul_zero]
            rw [hqq, hpp, hqprev, hjm]; ring
          · have hlt : j.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjm
            have hne1 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := fun heq ↦
              hjm (congrArg Fin.val heq).symm
            have hqq : ⟪gkbQ hg hZ f m, gkbQ hg hZ f j.1⟫_ℝ = 0 := by
              have h := (orthonormal_iff_ite.mp hQ_on) ⟨m, Nat.lt_succ_self m⟩ j
              simpa [hne1] using h
            have hpp : ⟪gkbP hg hZ f m, gkbP hg hZ f j.1⟫_ℝ = 0 := by
              have h := (orthonormal_iff_ite.mp hP_on) ⟨m, Nat.lt_succ_self m⟩ j
              simpa [hne1] using h
            have hqprev : ⟪gkbQ hg hZ f m,
                if j.1 = 0 then 0 else gkbBeta hg hZ f j.1 • gkbQ hg hZ f (j.1 - 1)⟫_ℝ = 0 := by
              split_ifs with h0
              · exact inner_zero_right _
              · rw [real_inner_smul_right]
                have hlt' : j.1 - 1 < m := by omega
                have h := (orthonormal_iff_ite.mp hQ_on) ⟨m, Nat.lt_succ_self m⟩
                  ⟨j.1 - 1, Nat.lt_succ_of_lt hlt'⟩
                have hne2 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠
                    ⟨j.1 - 1, Nat.lt_succ_of_lt hlt'⟩ := fun heq ↦ by
                  have hv : m = j.1 - 1 := congrArg Fin.val heq
                  omega
                rw [ite_eq_right hne2] at h
                rw [h, mul_zero]
            rw [hqq, hpp, hqprev]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hβl.ne'
    have hP_on' : Orthonormal ℝ (fun i : Fin (l + 1) ↦ gkbP hg hZ f i.1) := by
      rw [orthonormal_iff_ite]; intro i j
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hi | hi <;>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj
      · have h := (orthonormal_iff_ite.mp hP_on) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        have hiff : ((⟨i.1, hi⟩ : Fin l) = ⟨j.1, hj⟩) ↔ i = j := by
          simp [Fin.ext_iff]
        simpa [hiff] using h
      · have hne : i ≠ j := fun heq ↦ by have := congrArg Fin.val heq; omega
        rw [ite_eq_right hne, hj, real_inner_comm]
        exact hP_orth_prev ⟨i.1, hi⟩
      · have hne : i ≠ j := fun heq ↦ by have := congrArg Fin.val heq; omega
        rw [ite_eq_right hne, hi]
        exact hP_orth_prev ⟨j.1, hj⟩
      · have heq : i = j := Fin.ext (hi.trans hj.symm)
        rw [ite_eq_left heq, hi, hj, real_inner_self_eq_norm_sq, hP_norm_l, one_pow]
    have hP_mem_l : (gkbP hg hZ f l : EuclideanSpace ℝ (Fin n₀ × Fin J)) ∈
        coeffKrylovSubspace hg hZ f (l + 1) := by
      cases l with
      | zero =>
        have hpf : (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) ∈
            coeffKrylovSubspace hg hZ f 1 := by
          rw [coeffKrylovSubspace_eq_krylovSubspace]
          exact Module.End.mem_krylovSubspace_self (Nat.succ_pos 0)
        have h := Submodule.smul_mem _ (gkbBeta hg hZ f 0)⁻¹ hpf
        rwa [← gkb_init_eq, smul_smul, inv_mul_cancel₀ hβl.ne', one_smul] at h
      | succ m =>
        have hqm : (gkbQ hg hZ f m).val.1 ∈ coeffKrylovSubspace hg hZ f (m + 1) := by
          rw [← hspanQ]; exact Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
        have hpm : (gkbP hg hZ f m : EuclideanSpace ℝ (Fin n₀ × Fin J)) ∈
            coeffKrylovSubspace hg hZ f (m + 1) := by
          rw [← hspanP]; exact Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
        have hr_mem : (autoGramMatrix hg hZ).toEuclideanLin (gkbQ hg hZ f m).val.1 -
            gkbAlpha hg hZ f m • (gkbP hg hZ f m : EuclideanSpace ℝ (Fin n₀ × Fin J)) ∈
              coeffKrylovSubspace hg hZ f (m + 2) :=
          Submodule.sub_mem _ (sigma_mem_coeffKrylovSubspace_succ hg hZ f hqm)
            (Submodule.smul_mem _ _ (coeffKrylovSubspace_mono hg hZ f (Nat.le_succ _) hpm))
        have h := Submodule.smul_mem _ (gkbBeta hg hZ f (m + 1))⁻¹ hr_mem
        rwa [← gkb_rec_p_succ, smul_smul, inv_mul_cancel₀ hβl.ne', one_smul] at h
    have hspanP' : Submodule.span ℝ (Set.range fun i : Fin (l + 1) ↦
        (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))) =
        coeffKrylovSubspace hg hZ f (l + 1) := by
      have hle : Submodule.span ℝ (Set.range fun i : Fin (l + 1) ↦
          (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))) ≤
          coeffKrylovSubspace hg hZ f (l + 1) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hieq
        · refine coeffKrylovSubspace_mono hg hZ f (Nat.le_succ l) ?_
          rw [← hspanP]; exact Submodule.subset_span ⟨⟨i.1, hilt⟩, rfl⟩
        · dsimp only; rw [hieq]; exact hP_mem_l
      have hlin : LinearIndependent ℝ (fun i : Fin (l + 1) ↦
          (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))) :=
        hP_on'.linearIndependent.map' (sigmaRangeSubspace hg hZ).subtype
          (Submodule.ker_subtype _)
      have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin (l + 1) ↦
          (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)))) = l + 1 := by
        simpa using finrank_span_eq_card hlin
      exact Submodule.eq_of_le_of_finrank_le hle
        ((finrank_coeffKrylovSubspace_le hg hZ f (l + 1)).trans_eq hdim.symm)
    have hαl : 0 < gkbAlpha hg hZ f l := by
      refine lt_of_le_of_ne (gkbAlpha_nonneg hg hZ f l) (Ne.symm fun hα0 ↦ ?_)
      cases l with
      | zero =>
        have h0 := gkb_rec_q_zero hg hZ f
        rw [hα0, zero_smul] at h0
        have hp0 : gkbP hg hZ f 0 = 0 := Subtype.ext h0.symm
        rw [hp0, norm_zero] at hP_norm_l
        norm_num at hP_norm_l
      | succ m =>
        have h0 := gkb_rec_q_succ hg hZ f m
        rw [hα0, zero_smul] at h0
        have hpeq : (gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)) =
            gkbBeta hg hZ f (m + 1) • (gkbQ hg hZ f m).val.1 := (sub_eq_zero.mp h0.symm)
        have hqm : (gkbQ hg hZ f m).val.1 ∈
            Submodule.span ℝ (Set.range fun i : Fin (m + 1) ↦
              (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))) := by
          rw [hspanP, ← hspanQ]; exact Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
        have horth_qm : ⟪(gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)),
            (gkbQ hg hZ f m).val.1⟫_ℝ = 0 := by
          refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_right _)
            (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
            (fun r u _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hqm
          rcases hy with ⟨j, rfl⟩
          exact hP_orth_prev j
        have h1 : ⟪(gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)),
            (gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J))⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq]
          change ‖gkbP hg hZ f (m + 1)‖ ^ 2 = 1
          rw [hP_norm_l, one_pow]
        have h1' : gkbBeta hg hZ f (m + 1) *
            ⟪(gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)),
              (gkbQ hg hZ f m).val.1⟫_ℝ = 1 := by
          calc gkbBeta hg hZ f (m + 1) *
              ⟪(gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)),
                (gkbQ hg hZ f m).val.1⟫_ℝ
            _ = ⟪(gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)),
                gkbBeta hg hZ f (m + 1) • (gkbQ hg hZ f m).val.1⟫_ℝ := by
              rw [real_inner_smul_right, mul_comm]
            _ = ⟪(gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)),
                (gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J))⟫_ℝ := by
              rw [← hpeq]
            _ = 1 := h1
        rw [horth_qm, mul_zero] at h1'
        norm_num at h1'
    have hα' : ∀ i < l + 1, 0 < gkbAlpha hg hZ f i := fun i hi ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · exact hα i hilt
      · exact hαl
    have hQ_norm_l : ‖gkbQ hg hZ f l‖ = 1 := by
      cases l with
      | zero =>
        change ‖(gkbAlpha hg hZ f 0)⁻¹ • _‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hαl)]
        exact inv_mul_cancel₀ hαl.ne'
      | succ m =>
        change ‖(gkbAlpha hg hZ f (m + 1))⁻¹ • _‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hαl)]
        exact inv_mul_cancel₀ hαl.ne'
    have hQ_orth_prev : ∀ j : Fin l, ⟪gkbQ hg hZ f l, gkbQ hg hZ f j.1⟫_ℝ = 0 := by
      intro j
      cases l with
      | zero => exact Fin.elim0 j
      | succ m =>
        have hmul : gkbAlpha hg hZ f (m + 1) * ⟪gkbQ hg hZ f (m + 1), gkbQ hg hZ f j.1⟫_ℝ = 0 := by
          rw [← real_inner_smul_left, gkb_rec_q_succ_space, inner_sub_left,
            real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
          have hTqj : tildeT hg hZ (gkbQ hg hZ f j.1) =
              gkbBeta hg hZ f (j.1 + 1) • gkbP hg hZ f (j.1 + 1) +
                gkbAlpha hg hZ f j.1 • gkbP hg hZ f j.1 := by
            rw [gkb_rec_p_succ_subspace]; abel
          rw [hTqj, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hpm1_j : ⟪gkbP hg hZ f (m + 1), gkbP hg hZ f j.1⟫_ℝ = 0 := hP_orth_prev j
          by_cases hjm : j.1 = m
          · have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
            have hqq : ⟪gkbQ hg hZ f m, gkbQ hg hZ f j.1⟫_ℝ = 1 := by
              have h := (orthonormal_iff_ite.mp hQ_on) ⟨m, Nat.lt_succ_self m⟩ j
              simpa [hj_eq] using h
            have hpp : ⟪gkbP hg hZ f (m + 1), gkbP hg hZ f (j.1 + 1)⟫_ℝ = 1 := by
              rw [hjm, real_inner_self_eq_norm_sq, hP_norm_l, one_pow]
            rw [hpm1_j, hqq, hpp, hjm]; ring
          · have hlt : j.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjm
            have hne1 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := fun heq ↦
              hjm (congrArg Fin.val heq).symm
            have hqq : ⟪gkbQ hg hZ f m, gkbQ hg hZ f j.1⟫_ℝ = 0 := by
              have h := (orthonormal_iff_ite.mp hQ_on) ⟨m, Nat.lt_succ_self m⟩ j
              simpa [hne1] using h
            have hpp : ⟪gkbP hg hZ f (m + 1), gkbP hg hZ f (j.1 + 1)⟫_ℝ = 0 :=
              hP_orth_prev ⟨j.1 + 1, Nat.succ_lt_succ hlt⟩
            rw [hpm1_j, hqq, hpp]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hαl.ne'
    have hQ_on' : Orthonormal ℝ (fun i : Fin (l + 1) ↦ gkbQ hg hZ f i.1) := by
      rw [orthonormal_iff_ite]; intro i j
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hi | hi <;>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj
      · have h := (orthonormal_iff_ite.mp hQ_on) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        have hiff : ((⟨i.1, hi⟩ : Fin l) = ⟨j.1, hj⟩) ↔ i = j := by
          simp [Fin.ext_iff]
        simpa [hiff] using h
      · have hne : i ≠ j := fun heq ↦ by have := congrArg Fin.val heq; omega
        rw [ite_eq_right hne, hj, real_inner_comm]
        exact hQ_orth_prev ⟨i.1, hi⟩
      · have hne : i ≠ j := fun heq ↦ by have := congrArg Fin.val heq; omega
        rw [ite_eq_right hne, hi]
        exact hQ_orth_prev ⟨j.1, hj⟩
      · have heq : i = j := Fin.ext (hi.trans hj.symm)
        rw [ite_eq_left heq, hi, hj, real_inner_self_eq_norm_sq, hQ_norm_l, one_pow]
    have hQ_mem_l : (gkbQ hg hZ f l).val.1 ∈ coeffKrylovSubspace hg hZ f (l + 1) := by
      cases l with
      | zero =>
        have h := Submodule.smul_mem _ (gkbAlpha hg hZ f 0)⁻¹ hP_mem_l
        rwa [← gkb_rec_q_zero, smul_smul, inv_mul_cancel₀ hαl.ne', one_smul] at h
      | succ m =>
        have hqm : (gkbQ hg hZ f m).val.1 ∈ coeffKrylovSubspace hg hZ f (m + 1) := by
          rw [← hspanQ]; exact Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
        have hs_mem : (gkbP hg hZ f (m + 1) : EuclideanSpace ℝ (Fin n₀ × Fin J)) -
            gkbBeta hg hZ f (m + 1) • (gkbQ hg hZ f m).val.1 ∈
              coeffKrylovSubspace hg hZ f (m + 2) :=
          Submodule.sub_mem _ hP_mem_l
            (Submodule.smul_mem _ _ (coeffKrylovSubspace_mono hg hZ f (Nat.le_succ _) hqm))
        have h := Submodule.smul_mem _ (gkbAlpha hg hZ f (m + 1))⁻¹ hs_mem
        rwa [← gkb_rec_q_succ, smul_smul, inv_mul_cancel₀ hαl.ne', one_smul] at h
    have hspanQ' : Submodule.span ℝ (Set.range fun i : Fin (l + 1) ↦ (gkbQ hg hZ f i.1).val.1) =
        coeffKrylovSubspace hg hZ f (l + 1) := by
      have hle : Submodule.span ℝ (Set.range fun i : Fin (l + 1) ↦ (gkbQ hg hZ f i.1).val.1) ≤
          coeffKrylovSubspace hg hZ f (l + 1) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hieq
        · refine coeffKrylovSubspace_mono hg hZ f (Nat.le_succ l) ?_
          rw [← hspanQ]; exact Submodule.subset_span ⟨⟨i.1, hilt⟩, rfl⟩
        · dsimp only; rw [hieq]; exact hQ_mem_l
      have hker_toEuc : LinearMap.ker (SigmaInnerSpace.toEuclideanLin hg hZ) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro x y hxy
        rw [SigmaInnerSpace.toEuclideanLin_apply, SigmaInnerSpace.toEuclideanLin_apply] at hxy
        exact SigmaInnerSpace.ext hg hZ (Subtype.ext hxy)
      have hlin : LinearIndependent ℝ (fun i : Fin (l + 1) ↦ (gkbQ hg hZ f i.1).val.1) := by
        simpa [Function.comp_def, SigmaInnerSpace.toEuclideanLin_apply] using
          hQ_on'.linearIndependent.map' (SigmaInnerSpace.toEuclideanLin hg hZ) hker_toEuc
      have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin (l + 1) ↦
          (gkbQ hg hZ f i.1).val.1)) = l + 1 := by
        simpa using finrank_span_eq_card hlin
      exact Submodule.eq_of_le_of_finrank_le hle
        ((finrank_coeffKrylovSubspace_le hg hZ f (l + 1)).trans_eq hdim.symm)
    exact ⟨hα', hP_on', hQ_on', hspanP', hspanQ'⟩

private lemma exists_gkbBeta_eq_zero (f : Fin n₀ → Fin J → ℝ) :
    ∃ k : ℕ, gkbBeta hg hZ f k = 0 := by
  by_contra h
  push Not at h
  have hpos : ∀ i < (autoGramMatrix hg hZ).rank + 1, 0 < gkbBeta hg hZ f i :=
    fun i _ ↦ lt_of_le_of_ne (gkbBeta_nonneg hg hZ f i) (Ne.symm (h i))
  have hP_on := (gkb_prefix_invariants hg hZ f ((autoGramMatrix hg hZ).rank + 1) hpos).2.1
  have hcard := hP_on.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_sigmaRangeSubspace] at hcard
  omega

/-- The GKB termination step `l_t`: the smallest `k : ℕ` with `gkbBeta hg hZ f k = 0`. -/
noncomputable def gkbTermStep (f : Fin n₀ → Fin J → ℝ) : ℕ :=
  by classical exact Nat.find (exists_gkbBeta_eq_zero hg hZ f)

private lemma gkbBeta_pos_of_lt_termStep (f : Fin n₀ → Fin J → ℝ) {i : ℕ}
    (hi : i < gkbTermStep hg hZ f) : 0 < gkbBeta hg hZ f i := by
  classical
  have hne : gkbBeta hg hZ f i ≠ 0 := Nat.find_min (exists_gkbBeta_eq_zero hg hZ f) hi
  exact lt_of_le_of_ne (gkbBeta_nonneg hg hZ f i) (Ne.symm hne)

/-- Theorem 3(a) (`thm:gkb`): for every `l ≤ l_t`, `{p_i}_{i<l}`, `{q_i}_{i<l}`, and
`{ψ_i}_{i<l}` are orthonormal bases of `K_l` (in `ℝ^{n₀ J}`, `SigmaInnerSpace`, and `AutoRKHS`
respectively). -/
theorem gkb_orthonormal_and_krylov (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) :
    Orthonormal ℝ (fun i : Fin l ↦ gkbP hg hZ f i.1) ∧
    Orthonormal ℝ (fun i : Fin l ↦ gkbQ hg hZ f i.1) ∧
    Orthonormal ℝ (fun i : Fin l ↦ gkbPsi hg hZ f i.1) ∧
    Submodule.span ℝ (Set.range fun i : Fin l ↦
      (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))) =
      coeffKrylovSubspace hg hZ f l ∧
    Submodule.span ℝ (Set.range fun i : Fin l ↦ (gkbQ hg hZ f i.1).val.1) =
      coeffKrylovSubspace hg hZ f l ∧
    Submodule.span ℝ (Set.range fun i : Fin l ↦ gkbPsi hg hZ f i.1) =
      rkhsKrylovSubspace hg hZ f l := by
  have hpos : ∀ i < l, 0 < gkbBeta hg hZ f i :=
    fun i hi ↦ gkbBeta_pos_of_lt_termStep hg hZ f (Nat.lt_of_lt_of_le hi hl)
  obtain ⟨_, hP_on, hQ_on, hspanP, hspanQ⟩ := gkb_prefix_invariants hg hZ f l hpos
  have hPsi_on : Orthonormal ℝ (fun i : Fin l ↦ gkbPsi hg hZ f i.1) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [gkbPsi_def, gkbPsi_def, (tildePi hg hZ).inner_map_map]
    exact (orthonormal_iff_ite.mp hQ_on) i j
  have hspanPsi : Submodule.span ℝ (Set.range fun i : Fin l ↦ gkbPsi hg hZ f i.1) =
      rkhsKrylovSubspace hg hZ f l := by
    rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace, ← hspanQ, Submodule.map_span]
    congr 1; ext φ; simp only [Set.mem_range, Set.mem_image, gkbPsi_def, tildePi_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(gkbQ hg hZ f i.1).val.1, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  exact ⟨hP_on, hQ_on, hPsi_on, hspanP, hspanQ, hspanPsi⟩

/-- Theorem 3(b) (`thm:gkb`): GKB terminates in `l_t ≤ rank Σ` steps with `β_{l_t} = α_{l_t} = 0`,
all earlier `α_i, β_i > 0`, and the `l_t`-th CG iterate equals the minimal-norm LSE `(c̃, φ̃)`. -/
theorem gkb_termination (f : Fin n₀ → Fin J → ℝ) :
    gkbTermStep hg hZ f ≤ (autoGramMatrix hg hZ).rank ∧
    (gkbBeta hg hZ f (gkbTermStep hg hZ f) = 0 ∧
      gkbAlpha hg hZ f (gkbTermStep hg hZ f) = 0) ∧
    (∀ i < gkbTermStep hg hZ f, 0 < gkbAlpha hg hZ f i ∧ 0 < gkbBeta hg hZ f i) ∧
    cgCoeffIterate hg hZ f (gkbTermStep hg hZ f) = minNormLSECoeff hg hZ f ∧
    cgIterate hg hZ f (gkbTermStep hg hZ f) = minNormLSE hg hZ f := by
  classical
  set lt := gkbTermStep hg hZ f
  have hβ_lt : gkbBeta hg hZ f lt = 0 := Nat.find_spec (exists_gkbBeta_eq_zero hg hZ f)
  have hα_lt : gkbAlpha hg hZ f lt = 0 := gkbAlpha_eq_zero_of_beta_eq_zero hg hZ f hβ_lt
  have hpos_β : ∀ i < lt, 0 < gkbBeta hg hZ f i :=
    fun i hi ↦ gkbBeta_pos_of_lt_termStep hg hZ f hi
  obtain ⟨hpos_α, hP_on, _, hspanP, hspanQ⟩ := gkb_prefix_invariants hg hZ f lt hpos_β
  have hle_rank : lt ≤ (autoGramMatrix hg hZ).rank := by
    have hcard := hP_on.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_sigmaRangeSubspace] at hcard
  have hmem_lse : minNormLSECoeff hg hZ f ∈ coeffKrylovSubspace hg hZ f lt := by
    have hSigma_c_tilde : (autoGramMatrix hg hZ).toEuclideanLin (minNormLSECoeff hg hZ f) =
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) := by
      rw [minNormLSECoeff_def, ← toEuclideanLin_mul_apply', Matrix.hermitianRangeProj_def]
    have hc_tilde_range : minNormLSECoeff hg hZ f ∈ sigmaRangeSubspace hg hZ := by
      rw [sigmaRangeSubspace_eq_range, minNormLSECoeff_def]
      have hH := autoGramMatrix_isHermitian hg hZ
      rw [← Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hH,
        ← toEuclideanLin_mul_apply', Matrix.hermitianRangeProj_def,
        (Matrix.commute_hermitianPseudoInverse (autoGramMatrix hg hZ)).eq,
        Matrix.hermitianPseudoInverse_mul_self_mul]
    rcases Nat.eq_zero_or_pos lt with hlt0 | hlt_pos
    · have hpf0 : (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) = 0 := by
        have h := gkb_init_eq hg hZ f
        rw [← hlt0, hβ_lt, zero_smul] at h
        exact h.symm
      have hc0 : minNormLSECoeff hg hZ f = 0 :=
        sigma_injective_on_range hg hZ hc_tilde_range (Submodule.zero_mem _)
          (by rw [hSigma_c_tilde, hpf0, map_zero])
      rw [hc0]; exact Submodule.zero_mem _
    · have hinv : ∀ w ∈ coeffKrylovSubspace hg hZ f lt,
          (autoGramMatrix hg hZ).toEuclideanLin w ∈ coeffKrylovSubspace hg hZ f lt := by
        intro w hw
        rw [← hspanQ] at hw
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
          (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hw
        rcases hy with ⟨i, rfl⟩
        have hrec := gkb_rec_p_succ hg hZ f i.1
        have hSigq : (autoGramMatrix hg hZ).toEuclideanLin (gkbQ hg hZ f i.1).val.1 =
            gkbBeta hg hZ f (i.1 + 1) • (gkbP hg hZ f (i.1 + 1) : EuclideanSpace ℝ _) +
              gkbAlpha hg hZ f i.1 • (gkbP hg hZ f i.1 : EuclideanSpace ℝ _) := by
          rw [hrec]; abel
        rw [hSigq]
        have hp_i : (gkbP hg hZ f i.1 : EuclideanSpace ℝ _) ∈ coeffKrylovSubspace hg hZ f lt := by
          rw [← hspanP]; exact Submodule.subset_span ⟨i, rfl⟩
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hp_i)
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt' | heq'
        · refine Submodule.smul_mem _ _ ?_
          rw [← hspanP]; exact Submodule.subset_span ⟨⟨i.1 + 1, hlt'⟩, rfl⟩
        · have heq'' : (i : ℕ) + 1 = lt := heq'
          rw [heq'', hβ_lt, zero_smul]; exact Submodule.zero_mem _
      let T_K : Module.End ℝ (coeffKrylovSubspace hg hZ f lt) :=
        { toFun := fun w ↦ ⟨(autoGramMatrix hg hZ).toEuclideanLin w.1, hinv w.1 w.2⟩
          map_add' := fun u v ↦ Subtype.ext (map_add _ u.1 v.1)
          map_smul' := fun r u ↦ Subtype.ext (map_smul _ r u.1) }
      have hK_le : coeffKrylovSubspace hg hZ f lt ≤ sigmaRangeSubspace hg hZ := by
        rw [← hspanP, Submodule.span_le]
        rintro _ ⟨i, rfl⟩; exact (gkbP hg hZ f i.1).2
      have hT_inj : Function.Injective T_K := fun u v huv ↦ Subtype.ext <|
        sigma_injective_on_range hg hZ (hK_le u.2) (hK_le v.2) (congrArg Subtype.val huv)
      have hT_surj : Function.Surjective T_K :=
        LinearMap.surjective_of_injective hT_inj
      have hpf_mem : (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) ∈
          coeffKrylovSubspace hg hZ f lt := by
        rw [coeffKrylovSubspace_eq_krylovSubspace]
        exact Module.End.mem_krylovSubspace_self hlt_pos
      obtain ⟨w, hw⟩ := hT_surj ⟨_, hpf_mem⟩
      have hweq : w.1 = minNormLSECoeff hg hZ f :=
        sigma_injective_on_range hg hZ (hK_le w.2) hc_tilde_range
          ((congrArg Subtype.val hw).trans hSigma_c_tilde.symm)
      exact hweq ▸ w.2
  obtain ⟨hc_eq, hφ_eq⟩ := cgCoeffIterate_eq_minNormLSECoeff_of_mem hg hZ f hmem_lse
  exact ⟨hle_rank, ⟨hβ_lt, hα_lt⟩, fun i hi ↦ ⟨hpos_α i hi, hpos_β i hi⟩, hc_eq, hφ_eq⟩

/-- Theorem 3(c) (`thm:gkb`): residual norm identity, RKHS-to-`Σ` norm identity, residual norm
antitonicity, and RKHS norm monotonicity. -/
theorem gkb_residual_and_norm_monotonicity (f : Fin n₀ → Fin J → ℝ) :
    (∀ l, ‖evalForwardCLM hg hZ (cgIterate hg hZ f l) - obsVec f‖ =
      ‖(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) - obsVec f‖) ∧
    (∀ l, ‖cgIterate hg hZ f l‖ ^ 2 =
      ⟪cgCoeffIterate hg hZ f l,
        (autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l)⟫_ℝ) ∧
    Antitone (fun l ↦ ‖evalForwardCLM hg hZ (cgIterate hg hZ f l) - obsVec f‖) ∧
    Monotone (fun l ↦ ‖cgIterate hg hZ f l‖) :=
  ⟨fun l ↦ congrArg norm (cgIterate_residual_eq hg hZ f l),
   fun l ↦ cgIterate_norm_sq_eq_sigmaNorm hg hZ f l,
   cgIterate_residual_antitone hg hZ f,
   cgIterate_norm_mono hg hZ f⟩

/-! ### 3. Matrix Bidiagonalization Form and Givens QR Equivalence (eqs. (21)–(23)) -/

/-- Left GKB basis matrix `P_{l+1} = (p_1, ..., p_{l+1}) ∈ ℝ^{(n₀ J) × (l+1)}`. -/
noncomputable def gkbMatrixP (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    Matrix (Fin n₀ × Fin J) (Fin (l + 1)) ℝ :=
  Matrix.of fun p i ↦ (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)) p

/-- Entrywise evaluation of `gkbMatrixP`. -/
@[simp] theorem gkbMatrixP_apply (f : Fin n₀ → Fin J → ℝ) (l : ℕ)
    (p : Fin n₀ × Fin J) (i : Fin (l + 1)) :
    gkbMatrixP hg hZ f l p i = (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)) p := by rfl

/-- Right GKB basis matrix `Q_l = (q_1, ..., q_l) ∈ ℝ^{(n₀ J) × l}`. -/
noncomputable def gkbMatrixQ (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    Matrix (Fin n₀ × Fin J) (Fin l) ℝ :=
  Matrix.of fun p i ↦ (gkbQ hg hZ f i.1).val.1 p

/-- Entrywise evaluation of `gkbMatrixQ`. -/
@[simp] theorem gkbMatrixQ_apply (f : Fin n₀ → Fin J → ℝ) (l : ℕ)
    (p : Fin n₀ × Fin J) (i : Fin l) :
    gkbMatrixQ hg hZ f l p i = (gkbQ hg hZ f i.1).val.1 p := by rfl

/-- Lower bidiagonal GKB matrix `B_l ∈ ℝ^{(l+1) × l}` (eq. `eq:B_l`). -/
noncomputable def gkbMatrixB (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    Matrix (Fin (l + 1)) (Fin l) ℝ :=
  lowerBidiagMatrix (fun i : Fin l ↦ gkbAlpha hg hZ f i.1)
    (fun i : Fin l ↦ gkbBeta hg hZ f (i.1 + 1))

/-- Definitional expansion of `gkbMatrixB`. -/
theorem gkbMatrixB_def (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    gkbMatrixB hg hZ f l =
      lowerBidiagMatrix (fun i : Fin l ↦ gkbAlpha hg hZ f i.1)
        (fun i : Fin l ↦ gkbBeta hg hZ f (i.1 + 1)) := by rfl

/-- `gkbMatrixB` is lower bidiagonal (`Matrix.IsLowerBidiagonal`). -/
theorem gkbMatrixB_isLowerBidiagonal (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    (gkbMatrixB hg hZ f l).IsLowerBidiagonal := by
  rw [gkbMatrixB_def]; exact lowerBidiagMatrix_isLowerBidiagonal _ _

/-- `gkbMatrixB` has trivial kernel whenever `l ≤ gkbTermStep`. -/
theorem gkbMatrixB_ker_eq_bot (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) :
    LinearMap.ker (gkbMatrixB hg hZ f l).toEuclideanLin = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  have hα_pos : ∀ i : Fin l, 0 < gkbAlpha hg hZ f i.1 := fun i ↦
    ((gkb_termination hg hZ f).2.2.1 i.1 (Nat.lt_of_lt_of_le i.2 hl)).1
  have hzero : ∀ y : EuclideanSpace ℝ (Fin l),
      (gkbMatrixB hg hZ f l).toEuclideanLin y = 0 → y = 0 := by
    intro y hy
    have hcoord : ∀ k : ℕ, (hk : k < l) → y ⟨k, hk⟩ = 0 := by
      intro k; induction k with
      | zero =>
        intro hk
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (l + 1)) ↦ v 0) hy
        rw [toEuclideanLin_apply_coord', PiLp.zero_apply] at h0
        rw [Finset.sum_eq_single ⟨0, hk⟩] at h0
        · simp only [gkbMatrixB_def, lowerBidiagMatrix_apply, Fin.val_zero, ↓reduceIte] at h0
          exact (mul_eq_zero.mp h0).resolve_left (hα_pos ⟨0, hk⟩).ne'
        · intro j _ hne
          have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [gkbMatrixB_def, lowerBidiagMatrix_apply, Ne.symm hj0]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k ih =>
        intro hk
        have hk' : k < l := Nat.lt_of_succ_lt hk
        have hprev : y ⟨k, hk'⟩ = 0 := ih hk'
        have hrow := congrArg (fun v : EuclideanSpace ℝ (Fin (l + 1)) ↦
          v ⟨k + 1, Nat.succ_lt_succ hk'⟩) hy
        rw [toEuclideanLin_apply_coord', PiLp.zero_apply] at hrow
        have hne_pair : (⟨k, hk'⟩ : Fin l) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
          have hv : k = k + 1 := congrArg Fin.val h
          omega
        rw [Finset.sum_eq_add ⟨k, hk'⟩ ⟨k + 1, hk⟩ hne_pair
          (fun j _ ⟨h1, h2⟩ ↦ by
            have hj1 : k + 1 ≠ (j : ℕ) := fun h ↦ h2 (Fin.ext h.symm)
            have hj2 : k + 1 ≠ (j : ℕ) + 1 := fun h ↦ h1 (Fin.ext (by
              have : (j : ℕ) = k := by omega
              exact this))
            rw [gkbMatrixB_def, lowerBidiagMatrix_apply, ite_eq_right hj1, ite_eq_right hj2,
              zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)
          (fun h ↦ absurd (Finset.mem_univ _) h)] at hrow
        rw [hprev, mul_zero, zero_add] at hrow
        simp only [gkbMatrixB_def, lowerBidiagMatrix_apply, ↓reduceIte] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hα_pos ⟨k + 1, hk⟩).ne'
    ext i; exact hcoord i.1 i.2
  intro y₁ y₂ heq
  exact sub_eq_zero.mp (hzero (y₁ - y₂) (by rw [map_sub, heq, sub_self]))

/-- `gkbMatrixB` has full column rank `l` whenever `l ≤ gkbTermStep` (eq. `eq:B_l`). -/
theorem gkbMatrixB_full_column_rank (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) :
    (gkbMatrixB hg hZ f l).rank = l := by
  have hker : LinearMap.ker (gkbMatrixB hg hZ f l).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x₁ x₂ hx
    have hkerE := LinearMap.ker_eq_bot.mp (gkbMatrixB_ker_eq_bot hg hZ f hl)
    have h := hkerE (a₁ := WithLp.toLp 2 x₁) (a₂ := WithLp.toLp 2 x₂) (by
      ext i; exact congrFun hx i)
    ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin l) ↦ v i) h
  have hrn := LinearMap.finrank_range_add_finrank_ker (gkbMatrixB hg hZ f l).mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
  exact hrn

/-- Matrix GKB initialization (eq. `eq:GKB_matForm`, line 1):
`β_1 P_{l+1} e_1 = P_{N(Σ)^⊥} f`. -/
theorem gkb_matrix_init (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    gkbBeta hg hZ f 0 • (gkbMatrixP hg hZ f l).toEuclideanLin (EuclideanSpace.single 0 1) =
      (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) := by
  rw [← gkb_init_eq hg hZ f]
  ext p
  rw [PiLp.smul_apply, PiLp.smul_apply, toEuclideanLin_apply_coord']
  congr 1
  rw [Finset.sum_eq_single (0 : Fin (l + 1))]
  · simp [EuclideanSpace.single]
  · intro i _ hi
    have h0 : (EuclideanSpace.single (0 : Fin (l + 1)) (1 : ℝ)) i = 0 := by
      simp [EuclideanSpace.single, hi]
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix GKB forward relation (eq. `eq:GKB_matForm`, line 2):
`Σ Q_l = P_{l+1} B_l`. -/
theorem gkb_matrix_sigma_mul_Q (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    autoGramMatrix hg hZ * gkbMatrixQ hg hZ f l =
      gkbMatrixP hg hZ f l * gkbMatrixB hg hZ f l := by
  ext p j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hrec := congrArg (fun v : EuclideanSpace ℝ (Fin n₀ × Fin J) ↦ v p)
    (gkb_rec_p_succ hg hZ f j.1)
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, toEuclideanLin_apply_coord'] at hrec
  have hlhs : ∑ x : Fin n₀ × Fin J, autoGramMatrix hg hZ p x * gkbMatrixQ hg hZ f l x j =
      gkbAlpha hg hZ f j.1 * (gkbP hg hZ f j.1 : EuclideanSpace ℝ _) p +
        gkbBeta hg hZ f (j.1 + 1) * (gkbP hg hZ f (j.1 + 1) : EuclideanSpace ℝ _) p := by
    simp only [gkbMatrixQ_apply]; linarith
  rw [hlhs, Finset.sum_eq_add j.castSucc j.succ
    (fun h ↦ by have := congrArg Fin.val h; simp at this)]
  · simp only [gkbMatrixP_apply, gkbMatrixB_def, lowerBidiagMatrix_apply,
      Fin.val_castSucc, Fin.val_succ, ↓reduceIte, Nat.succ_ne_self]
    ring
  · intro i _ ⟨h1, h2⟩
    have hi1 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ h1 (Fin.ext h)
    have hi2 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ h2 (Fin.ext h)
    simp [gkbMatrixB_def, lowerBidiagMatrix_apply, hi1, hi2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix GKB adjoint relation (eq. `eq:GKB_matForm`, line 3):
`P_{l+1} = Q_l B_lᵀ + α_{l+1} q_{l+1} e_{l+1}ᵀ`. -/
theorem gkb_matrix_P_eq (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    gkbMatrixP hg hZ f l =
      gkbMatrixQ hg hZ f l * (gkbMatrixB hg hZ f l)ᵀ +
        gkbAlpha hg hZ f l • Matrix.of fun p (j : Fin (l + 1)) ↦
          if j = Fin.last l then (gkbQ hg hZ f l).val.1 p else 0 := by
  ext p j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, gkbMatrixP_apply, gkbMatrixQ_apply]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · have hrec := congrArg (fun v : EuclideanSpace ℝ _ ↦ v p) (gkb_rec_q_zero hg hZ f)
      simp only [PiLp.smul_apply, smul_eq_mul] at hrec
      simp [← hrec]
    · have hne : (0 : Fin (l + 1)) ≠ Fin.last l := fun h ↦ by
        have hv : (0 : ℕ) = l := congrArg Fin.val h
        omega
      rw [ite_eq_right hne, mul_zero, add_zero, Finset.sum_eq_single ⟨0, hlpos⟩]
      · have hrec := congrArg (fun v : EuclideanSpace ℝ _ ↦ v p) (gkb_rec_q_zero hg hZ f)
        simp only [PiLp.smul_apply, smul_eq_mul] at hrec
        simp only [gkbMatrixB_def, lowerBidiagMatrix_apply, Fin.val_zero, ↓reduceIte]
        linarith
      · intro i _ hi
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [gkbMatrixB_def, lowerBidiagMatrix_apply, Ne.symm hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    have hjm : (j : ℕ) = m + 1 := hm
    have hrec := congrArg (fun v : EuclideanSpace ℝ _ ↦ v p) (gkb_rec_q_succ hg hZ f m)
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hrec
    have hp_eq : (gkbP hg hZ f j.1 : EuclideanSpace ℝ _) p =
        gkbAlpha hg hZ f (m + 1) * (gkbQ hg hZ f (m + 1)).val.1 p +
          gkbBeta hg hZ f (m + 1) * (gkbQ hg hZ f m).val.1 p := by
      rw [hjm]; linarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hjeq
    · have hmlt : m + 1 < l := hjm ▸ hjlt
      have hmlt' : m < l := Nat.lt_of_succ_lt hmlt
      have hne : j ≠ Fin.last l := fun h ↦ by
        have hv : (j : ℕ) = l := congrArg Fin.val h
        omega
      have hne_pair : (⟨m, hmlt'⟩ : Fin l) ≠ ⟨m + 1, hmlt⟩ := fun h ↦ by
        have hv : m = m + 1 := congrArg Fin.val h
        omega
      rw [ite_eq_right hne, mul_zero, add_zero,
        Finset.sum_eq_add ⟨m, hmlt'⟩ ⟨m + 1, hmlt⟩ hne_pair
          (fun i _ ⟨h1, h2⟩ ↦ by
            have hi1 : m + 1 ≠ (i : ℕ) := fun h ↦ h2 (Fin.ext h.symm)
            have hi2 : m + 1 ≠ (i : ℕ) + 1 := fun h ↦ h1 (Fin.ext (by
              have : (i : ℕ) = m := by omega
              exact this))
            rw [gkbMatrixB_def, lowerBidiagMatrix_apply]
            simp only [hjm]
            rw [ite_eq_right hi1, ite_eq_right hi2, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [gkbMatrixB_def, lowerBidiagMatrix_apply, hjm, Nat.succ_ne_self, ↓reduceIte]
      rw [hjm] at hp_eq
      rw [hp_eq]; ring
    · have hjlast : j = Fin.last l := Fin.ext hjeq
      have hml : m + 1 = l := hjm.symm.trans hjeq
      have hmlt' : m < l := by omega
      rw [ite_eq_left hjlast, Finset.sum_eq_single ⟨m, hmlt'⟩]
      · simp only [gkbMatrixB_def, lowerBidiagMatrix_apply, hjm, Nat.succ_ne_self, ↓reduceIte]
        rw [hjm] at hp_eq
        rw [hp_eq, hml]; ring
      · intro i _ hi
        have hi1 : m + 1 ≠ (i : ℕ) := by omega
        have hi2 : m + 1 ≠ (i : ℕ) + 1 := fun h ↦ hi (Fin.ext (by
          have : (i : ℕ) = m := by omega
          exact this))
        rw [gkbMatrixB_def, lowerBidiagMatrix_apply]
        simp only [hjm]
        rw [ite_eq_right hi1, ite_eq_right hi2, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- `Σ`-orthonormality in matrix form: `Q_lᵀ Σ Q_l = I_l` for `l ≤ l_t`. -/
theorem gkb_matrixQ_gram (f : Fin n₀ → Fin J → ℝ) {l : ℕ} (hl : l ≤ gkbTermStep hg hZ f) :
    (gkbMatrixQ hg hZ f l)ᵀ * autoGramMatrix hg hZ * gkbMatrixQ hg hZ f l = 1 := by
  have hQ_on := (gkb_orthonormal_and_krylov hg hZ f hl).2.1
  ext i j
  have hinner : ∑ p : Fin n₀ × Fin J,
      ⟪(gkbQ hg hZ f i.1).val.1 p,
        ((autoGramMatrix hg hZ).toEuclideanLin (gkbQ hg hZ f j.1).val.1) p⟫_ℝ =
      if i = j then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp hQ_on) i j
    rw [SigmaInnerSpace.inner_eq, PiLp.inner_apply] at h
    exact h
  rw [Matrix.mul_apply, Matrix.one_apply, ← hinner]
  conv_lhs =>
    arg 2; ext p
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord', Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.transpose_apply, gkbMatrixQ_apply]
  ring

private lemma gkbMatrixQ_toEuclideanLin_eq_sum (f : Fin n₀ → Fin J → ℝ) (l : ℕ)
    (y : EuclideanSpace ℝ (Fin l)) :
    (gkbMatrixQ hg hZ f l).toEuclideanLin y =
      ∑ j : Fin l, y j • (gkbQ hg hZ f j.1).val.1 := by
  ext p
  rw [toEuclideanLin_apply_coord']
  change ∑ q : Fin l, gkbMatrixQ hg hZ f l p q * y q =
    (∑ j : Fin l, y j • (gkbQ hg hZ f j.1).val.1).ofLp p
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [gkbMatrixQ_apply, mul_comm]

private lemma gkbMatrixP_toEuclideanLin_eq_sum (f : Fin n₀ → Fin J → ℝ) (l : ℕ)
    (v : EuclideanSpace ℝ (Fin (l + 1))) :
    (gkbMatrixP hg hZ f l).toEuclideanLin v =
      ∑ i : Fin (l + 1), v i • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)) := by
  ext p
  rw [toEuclideanLin_apply_coord']
  change ∑ q : Fin (l + 1), gkbMatrixP hg hZ f l p q * v q =
    (∑ i : Fin (l + 1), v i • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))).ofLp p
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [gkbMatrixP_apply, mul_comm]

/-- Least-squares norm equivalence (L658–663): for every `l ≤ l_t` and `y ∈ ℝ^l`,
`‖Σ (Q_l y) - P_{N(Σ)^⊥} f‖₂ = ‖B_l y - β_1 e_1‖₂`. -/
theorem gkb_ls_norm_eq (f : Fin n₀ → Fin J → ℝ) {l : ℕ} (hl : l ≤ gkbTermStep hg hZ f)
    (y : EuclideanSpace ℝ (Fin l)) :
    ‖(autoGramMatrix hg hZ).toEuclideanLin ((gkbMatrixQ hg hZ f l).toEuclideanLin y) -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ =
      ‖(gkbMatrixB hg hZ f l).toEuclideanLin y -
        gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ := by
  set v : EuclideanSpace ℝ (Fin (l + 1)) :=
    (gkbMatrixB hg hZ f l).toEuclideanLin y - gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1
  have hPv : (autoGramMatrix hg hZ).toEuclideanLin ((gkbMatrixQ hg hZ f l).toEuclideanLin y) -
      (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) =
      (gkbMatrixP hg hZ f l).toEuclideanLin v := by
    rw [← toEuclideanLin_mul_apply', gkb_matrix_sigma_mul_Q, toEuclideanLin_mul_apply',
      ← gkb_matrix_init hg hZ f l, ← map_smul, ← map_sub]
  rw [hPv]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, gkbMatrixP_toEuclideanLin_eq_sum, sum_inner,
    EuclideanSpace.norm_sq_eq]
  rcases Nat.lt_or_eq_of_le hl with hlt | heq
  · have hP_on := (gkb_orthonormal_and_krylov hg hZ f (Nat.succ_le_of_lt hlt)).1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · have hii : ⟪gkbP hg hZ f i.1, gkbP hg hZ f i.1⟫_ℝ = 1 := by
        have h := (orthonormal_iff_ite.mp hP_on) i i
        simpa using h
      have hij_eq : ⟪v i • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)),
          v i • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))⟫_ℝ =
          v i * (v i * ⟪gkbP hg hZ f i.1, gkbP hg hZ f i.1⟫_ℝ) := by
        rw [real_inner_smul_left, real_inner_smul_right]; rfl
      rw [hij_eq, hii, mul_one, Real.norm_eq_abs, sq_abs, sq]
    · intro j _ hji
      have hij : ⟪gkbP hg hZ f i.1, gkbP hg hZ f j.1⟫_ℝ = 0 := by
        have h := (orthonormal_iff_ite.mp hP_on) i j
        simpa [hji.symm] using h
      have hij_eq : ⟪v i • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)),
          v j • (gkbP hg hZ f j.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))⟫_ℝ =
          v i * (v j * ⟪gkbP hg hZ f i.1, gkbP hg hZ f j.1⟫_ℝ) := by
        rw [real_inner_smul_left, real_inner_smul_right]; rfl
      rw [hij_eq, hij, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hβ_l : gkbBeta hg hZ f l = 0 := heq ▸ (gkb_termination hg hZ f).2.1.1
    have hv_last : v (Fin.last l) = 0 := by
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord']
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · simp [hβ_l]
      · have hne0 : (Fin.last l : Fin (l + 1)) ≠ 0 := fun h ↦ by
          have hv : l = 0 := congrArg Fin.val h
          omega
        have h0 : (EuclideanSpace.single (0 : Fin (l + 1)) (1 : ℝ)) (Fin.last l) = 0 := by
          simp [EuclideanSpace.single, hne0]
        rw [h0, mul_zero, sub_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [gkbMatrixB_def, lowerBidiagMatrix_apply, Fin.val_last]
        have hne1 : l ≠ (j : ℕ) := (Nat.ne_of_lt j.2).symm
        rw [ite_eq_right hne1]
        split_ifs with h2
        · rw [← h2, hβ_l, zero_mul]
        · rw [zero_mul]
    have hP_on := (gkb_orthonormal_and_krylov hg hZ f hl).1
    conv_lhs =>
      rw [Fin.sum_univ_castSucc, hv_last, zero_smul, inner_zero_left, add_zero]
    conv_rhs =>
      rw [Fin.sum_univ_castSucc]
      arg 2
      rw [hv_last, norm_zero, zero_pow two_ne_zero]
    rw [add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc, hv_last, zero_smul, inner_add_right, inner_zero_right, add_zero,
      inner_sum, Finset.sum_eq_single i]
    · have hii : ⟪gkbP hg hZ f i.1, gkbP hg hZ f i.1⟫_ℝ = 1 := by
        have h := (orthonormal_iff_ite.mp hP_on) i i
        simpa using h
      simp only [Fin.val_castSucc]
      have hij_eq : ⟪v i.castSucc • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)),
          v i.castSucc • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))⟫_ℝ =
          v i.castSucc * (v i.castSucc * ⟪gkbP hg hZ f i.1, gkbP hg hZ f i.1⟫_ℝ) := by
        rw [real_inner_smul_left, real_inner_smul_right]; rfl
      rw [hij_eq, hii, mul_one, Real.norm_eq_abs, sq_abs, sq]
    · intro j _ hji
      have hij : ⟪gkbP hg hZ f i.1, gkbP hg hZ f j.1⟫_ℝ = 0 := by
        have h := (orthonormal_iff_ite.mp hP_on) i j
        simpa [hji.symm] using h
      simp only [Fin.val_castSucc]
      have hij_eq : ⟪v i.castSucc • (gkbP hg hZ f i.1 : EuclideanSpace ℝ (Fin n₀ × Fin J)),
          v j.castSucc • (gkbP hg hZ f j.1 : EuclideanSpace ℝ (Fin n₀ × Fin J))⟫_ℝ =
          v i.castSucc * (v j.castSucc * ⟪gkbP hg hZ f i.1, gkbP hg hZ f j.1⟫_ℝ) := by
        rw [real_inner_smul_left, real_inner_smul_right]; rfl
      rw [hij_eq, hij, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_gkbMatrixQ_of_mem_coeffKrylov (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) {c : EuclideanSpace ℝ (Fin n₀ × Fin J)}
    (hc : c ∈ coeffKrylovSubspace hg hZ f l) :
    ∃ y : EuclideanSpace ℝ (Fin l), (gkbMatrixQ hg hZ f l).toEuclideanLin y = c := by
  have hspanQ := (gkb_orthonormal_and_krylov hg hZ f hl).2.2.2.2.1
  rw [← hspanQ, Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨y, rfl⟩ := hc
  refine ⟨WithLp.toLp 2 y, ?_⟩
  rw [gkbMatrixQ_toEuclideanLin_eq_sum]

private lemma gkbMatrixQ_mem_coeffKrylov (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) (y : EuclideanSpace ℝ (Fin l)) :
    (gkbMatrixQ hg hZ f l).toEuclideanLin y ∈ coeffKrylovSubspace hg hZ f l := by
  have hspanQ := (gkb_orthonormal_and_krylov hg hZ f hl).2.2.2.2.1
  rw [← hspanQ, gkbMatrixQ_toEuclideanLin_eq_sum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma gkbMatrixQ_injective (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) :
    Function.Injective (gkbMatrixQ hg hZ f l).toEuclideanLin := by
  intro y₁ y₂ h
  have hgram := gkb_matrixQ_gram hg hZ f hl
  have h1 : ((gkbMatrixQ hg hZ f l)ᵀ * autoGramMatrix hg hZ *
      gkbMatrixQ hg hZ f l).toEuclideanLin y₁ =
      ((gkbMatrixQ hg hZ f l)ᵀ * autoGramMatrix hg hZ *
        gkbMatrixQ hg hZ f l).toEuclideanLin y₂ := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply', toEuclideanLin_mul_apply',
      toEuclideanLin_mul_apply', toEuclideanLin_mul_apply', h]
  rw [hgram] at h1
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using h1

/-- Equation (`CG_sol`) and direct link to Algorithm 2 (`givensQR_solves_leastSquares`):
for every `l ≤ l_t`, there exists a unique `y_l ∈ ℝ^l` minimizing `‖B_l y - β_1 e_1‖₂`, and
it recovers `c_l = Q_l y_l`, `φ_l = π(Q_l y_l)`, and the Givens QR iterate `givensC`. -/
theorem gkb_cg_solution_eq (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) :
    ∃! y_l : EuclideanSpace ℝ (Fin l),
      (∀ y : EuclideanSpace ℝ (Fin l),
        ‖(gkbMatrixB hg hZ f l).toEuclideanLin y_l -
            gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ ≤
          ‖(gkbMatrixB hg hZ f l).toEuclideanLin y -
            gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖) ∧
      cgCoeffIterate hg hZ f l = (gkbMatrixQ hg hZ f l).toEuclideanLin y_l ∧
      cgIterate hg hZ f l =
        basisSynthesisMap hg hZ ((gkbMatrixQ hg hZ f l).toEuclideanLin y_l) ∧
      cgCoeffIterate hg hZ f l =
        givensC (fun i : Fin l ↦ gkbAlpha hg hZ f i.1)
          (fun i : Fin l ↦ gkbBeta hg hZ f (i.1 + 1)) (gkbBeta hg hZ f 0)
          (fun i : Fin l ↦ (gkbQ hg hZ f i.1).val.1) l := by
  have hα_pos : ∀ i : Fin l, 0 < gkbAlpha hg hZ f i.1 := fun i ↦
    ((gkb_termination hg hZ f).2.2.1 i.1 (Nat.lt_of_lt_of_le i.2 hl)).1
  obtain ⟨y_star, ⟨hy_min, _, _, hy_givens⟩, _⟩ :=
    givensQR_solves_leastSquares hα_pos (gkbBeta hg hZ f 0)
      (fun i : Fin l ↦ (gkbQ hg hZ f i.1).val.1)
  have hQy_mem : (gkbMatrixQ hg hZ f l).toEuclideanLin y_star ∈ coeffKrylovSubspace hg hZ f l :=
    gkbMatrixQ_mem_coeffKrylov hg hZ f hl y_star
  have hQy_min_proj : ∀ c ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin ((gkbMatrixQ hg hZ f l).toEuclideanLin y_star) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ := by
    intro c hc
    obtain ⟨y, rfl⟩ := exists_gkbMatrixQ_of_mem_coeffKrylov hg hZ f hl hc
    rw [gkb_ls_norm_eq hg hZ f hl y_star, gkb_ls_norm_eq hg hZ f hl y]
    exact hy_min y
  have hQy_min : ∀ c ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin ((gkbMatrixQ hg hZ f l).toEuclideanLin y_star) -
          obsVec f‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ := by
    intro c hc
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 := projected_ls_pythagoras hg hZ f
      (basisSynthesisMap hg hZ ((gkbMatrixQ hg hZ f l).toEuclideanLin y_star))
    have h2 := projected_ls_pythagoras hg hZ f (basisSynthesisMap hg hZ c)
    rw [evalForwardCLM_comp_basisSynthesisMap] at h1 h2
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hQy_min_proj c hc)
    linarith
  obtain ⟨_, ⟨c_star, _, hc_uniq⟩, _, hc_mem, _, _, hc_min⟩ :=
    conjugate_gradient_solutions hg hZ f l
  have hc_min_proj : ∀ c ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ := by
    intro c hc
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 := projected_ls_pythagoras hg hZ f (basisSynthesisMap hg hZ (cgCoeffIterate hg hZ f l))
    have h2 := projected_ls_pythagoras hg hZ f (basisSynthesisMap hg hZ c)
    rw [evalForwardCLM_comp_basisSynthesisMap] at h1 h2
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hc_min c hc)
    linarith
  have hc_eq : cgCoeffIterate hg hZ f l = (gkbMatrixQ hg hZ f l).toEuclideanLin y_star :=
    (hc_uniq _ ⟨hc_mem, hc_min, hc_min_proj⟩).trans
      (hc_uniq _ ⟨hQy_mem, hQy_min, hQy_min_proj⟩).symm
  have hφ_eq : cgIterate hg hZ f l =
      basisSynthesisMap hg hZ ((gkbMatrixQ hg hZ f l).toEuclideanLin y_star) := by
    rw [cgIterate_def, hc_eq]
  have hgivens_eq : cgCoeffIterate hg hZ f l =
      givensC (fun i : Fin l ↦ gkbAlpha hg hZ f i.1)
        (fun i : Fin l ↦ gkbBeta hg hZ f (i.1 + 1)) (gkbBeta hg hZ f 0)
        (fun i : Fin l ↦ (gkbQ hg hZ f i.1).val.1) l := by
    rw [hc_eq, gkbMatrixQ_toEuclideanLin_eq_sum, hy_givens]
  refine ⟨y_star, ⟨hy_min, hc_eq, hφ_eq, hgivens_eq⟩, ?_⟩
  rintro y ⟨_, hy_c, _, _⟩
  exact gkbMatrixQ_injective hg hZ f hl (hy_c.symm.trans hc_eq)

/-! ### 4. Hybrid Regularization in Krylov Subspace (eq. `hyb_sol`, L684–700) -/

/-- Normal-equation matrix `Bᵀ B + λ I_l` for the projected Tikhonov subproblem. -/
def hybridMatrix {l : ℕ} (B : Matrix (Fin (l + 1)) (Fin l) ℝ) (lam : ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  Bᵀ * B + lam • (1 : Matrix (Fin l) (Fin l) ℝ)

/-- Definitional expansion of `hybridMatrix`. -/
theorem hybridMatrix_def {l : ℕ} (B : Matrix (Fin (l + 1)) (Fin l) ℝ) (lam : ℝ) :
    hybridMatrix B lam = Bᵀ * B + lam • (1 : Matrix (Fin l) (Fin l) ℝ) := by rfl

/-- Small-dimensional hybrid regularization coefficient
`y_{λ_l} = (B_lᵀ B_l + λ I_l)⁻¹ B_lᵀ (β_1 e_1)`. -/
noncomputable def hybridSmallCoeff (f : Fin n₀ → Fin J → ℝ) (l : ℕ) (lam : ℝ) :
    EuclideanSpace ℝ (Fin l) :=
  (hybridMatrix (gkbMatrixB hg hZ f l) lam)⁻¹.toEuclideanLin
    ((gkbMatrixB hg hZ f l)ᵀ.toEuclideanLin
      (gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1))

/-- Definitional expansion of `hybridSmallCoeff`. -/
theorem hybridSmallCoeff_def (f : Fin n₀ → Fin J → ℝ) (l : ℕ) (lam : ℝ) :
    hybridSmallCoeff hg hZ f l lam =
      (hybridMatrix (gkbMatrixB hg hZ f l) lam)⁻¹.toEuclideanLin
        ((gkbMatrixB hg hZ f l)ᵀ.toEuclideanLin
          (gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1)) := by rfl

/-- The `l`-th Krylov hybrid regularized estimator `φ_{λ_l} = π(Q_l y_{λ_l}) ∈ H_l`. -/
noncomputable def hybridEstimator (f : Fin n₀ → Fin J → ℝ) (l : ℕ) (lam : ℝ) :
    AutoRKHS hg hZ :=
  basisSynthesisMap hg hZ
    ((gkbMatrixQ hg hZ f l).toEuclideanLin (hybridSmallCoeff hg hZ f l lam))

/-- Definitional expansion of `hybridEstimator`. -/
theorem hybridEstimator_def (f : Fin n₀ → Fin J → ℝ) (l : ℕ) (lam : ℝ) :
    hybridEstimator hg hZ f l lam =
      basisSynthesisMap hg hZ
        ((gkbMatrixQ hg hZ f l).toEuclideanLin (hybridSmallCoeff hg hZ f l lam)) := by rfl

private lemma hybridMatrix_apply_eq {l : ℕ} (B : Matrix (Fin (l + 1)) (Fin l) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin l)) :
    (hybridMatrix B lam).toEuclideanLin v =
      Bᵀ.toEuclideanLin (B.toEuclideanLin v) + lam • v := by
  rw [hybridMatrix_def, map_add, LinearMap.add_apply, toEuclideanLin_mul_apply',
    map_smul, LinearMap.smul_apply]
  congr 1
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma hybridMatrix_isUnit_det {l : ℕ} (B : Matrix (Fin (l + 1)) (Fin l) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : IsUnit (hybridMatrix B lam).det := by
  have hBtB_psd : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hPD : (hybridMatrix B lam).PosDef := by
    rw [hybridMatrix_def, add_comm]
    exact (Matrix.PosDef.one.smul hlam).add_posSemidef hBtB_psd
  exact (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit

private lemma hybrid_quad_expand {l : ℕ} (B : Matrix (Fin (l + 1)) (Fin l) ℝ) (lam : ℝ)
    (b : EuclideanSpace ℝ (Fin (l + 1))) {y_star : EuclideanSpace ℝ (Fin l)}
    (hnorm : (hybridMatrix B lam).toEuclideanLin y_star = Bᵀ.toEuclideanLin b)
    (y : EuclideanSpace ℝ (Fin l)) :
    ‖B.toEuclideanLin y - b‖ ^ 2 + lam * ‖y‖ ^ 2 =
      (‖B.toEuclideanLin y_star - b‖ ^ 2 + lam * ‖y_star‖ ^ 2) +
        (‖B.toEuclideanLin (y - y_star)‖ ^ 2 + lam * ‖y - y_star‖ ^ 2) := by
  set d := y - y_star
  have hy : y = y_star + d := by simp [d]
  have hBy : B.toEuclideanLin y - b = (B.toEuclideanLin y_star - b) + B.toEuclideanLin d := by
    rw [hy, map_add]; abel
  have hcross : ⟪B.toEuclideanLin y_star - b, B.toEuclideanLin d⟫_ℝ +
      lam * ⟪y_star, d⟫_ℝ = 0 := by
    have h1 : ⟪B.toEuclideanLin y_star - b, B.toEuclideanLin d⟫_ℝ =
        ⟪d, Bᵀ.toEuclideanLin (B.toEuclideanLin y_star - b)⟫_ℝ :=
      (real_inner_comm _ _).trans (inner_toEuclideanLin_transpose B d _)
    rw [h1, map_sub, inner_sub_right]
    have h2 : ⟪d, Bᵀ.toEuclideanLin (B.toEuclideanLin y_star)⟫_ℝ + lam * ⟪y_star, d⟫_ℝ =
        ⟪d, Bᵀ.toEuclideanLin b⟫_ℝ := by
      calc ⟪d, Bᵀ.toEuclideanLin (B.toEuclideanLin y_star)⟫_ℝ + lam * ⟪y_star, d⟫_ℝ
          = ⟪d, Bᵀ.toEuclideanLin (B.toEuclideanLin y_star)⟫_ℝ + ⟪d, lam • y_star⟫_ℝ := by
            rw [real_inner_smul_right, real_inner_comm d y_star]
        _ = ⟪d, Bᵀ.toEuclideanLin (B.toEuclideanLin y_star) + lam • y_star⟫_ℝ :=
            (inner_add_right _ _ _).symm
        _ = ⟪d, Bᵀ.toEuclideanLin b⟫_ℝ := by rw [← hybridMatrix_apply_eq, hnorm]
    linarith
  rw [hBy, norm_add_sq_real, hy, norm_add_sq_real]
  linarith

/-- Hybrid objective equivalence (L691–694): for every `l ≤ l_t`, `y ∈ ℝ^l`, and `lam : ℝ`,
letting `c = Q_l y` and `φ = π(c)`, the RKHS, `Σ`-norm, and bidiagonal hybrid objectives
coincide. -/
theorem hybrid_objective_eq (f : Fin n₀ → Fin J → ℝ) {l : ℕ} (hl : l ≤ gkbTermStep hg hZ f)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin l)) :
    let c := (gkbMatrixQ hg hZ f l).toEuclideanLin y
    let φ := basisSynthesisMap hg hZ c
    (‖evalForwardCLM hg hZ φ -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
      lam * ‖φ‖ ^ 2 =
      ‖(autoGramMatrix hg hZ).toEuclideanLin c -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ) ∧
    (‖(autoGramMatrix hg hZ).toEuclideanLin c -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
      lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ =
      ‖(gkbMatrixB hg hZ f l).toEuclideanLin y -
          gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ ^ 2 +
        lam * ‖y‖ ^ 2) := by
  intro c φ
  have h1 : ‖evalForwardCLM hg hZ φ -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
      lam * ‖φ‖ ^ 2 =
      ‖(autoGramMatrix hg hZ).toEuclideanLin c -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ := by
    simp only [φ, evalForwardCLM_comp_basisSynthesisMap, norm_sq_basisSynthesisMap]
  have hnorm_y : ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ = ‖y‖ ^ 2 := by
    simp only [c]
    rw [inner_toEuclideanLin_transpose, ← toEuclideanLin_mul_apply',
      ← toEuclideanLin_mul_apply', gkb_matrixQ_gram hg hZ f hl]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have h2 : ‖(autoGramMatrix hg hZ).toEuclideanLin c -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
      lam * ⟪c, (autoGramMatrix hg hZ).toEuclideanLin c⟫_ℝ =
      ‖(gkbMatrixB hg hZ f l).toEuclideanLin y -
          gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ ^ 2 +
        lam * ‖y‖ ^ 2 := by
    rw [gkb_ls_norm_eq hg hZ f hl y, hnorm_y]
  exact ⟨h1, h2⟩

/-- Hybrid regularization unique minimizer (eq. `hyb_sol`): for every `l ≤ l_t` and `0 < lam`,
`hybridSmallCoeff` uniquely minimizes the projected Tikhonov objective over `ℝ^l`, and
`hybridEstimator` uniquely minimizes both the projected and unprojected Tikhonov objectives
over the `l`-th RKHS-Krylov subspace `H_l`. -/
theorem hybrid_regularization_unique_minimizer (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hl : l ≤ gkbTermStep hg hZ f) {lam : ℝ} (hlam : 0 < lam) :
    (∃! y_lam : EuclideanSpace ℝ (Fin l),
      ∀ y : EuclideanSpace ℝ (Fin l),
        ‖(gkbMatrixB hg hZ f l).toEuclideanLin y_lam -
            gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ ^ 2 + lam * ‖y_lam‖ ^ 2 ≤
          ‖(gkbMatrixB hg hZ f l).toEuclideanLin y -
            gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ ^ 2 + lam * ‖y‖ ^ 2) ∧
    (∀ y : EuclideanSpace ℝ (Fin l),
      ‖(gkbMatrixB hg hZ f l).toEuclideanLin (hybridSmallCoeff hg hZ f l lam) -
          gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ ^ 2 +
        lam * ‖hybridSmallCoeff hg hZ f l lam‖ ^ 2 ≤
        ‖(gkbMatrixB hg hZ f l).toEuclideanLin y -
          gkbBeta hg hZ f 0 • EuclideanSpace.single 0 1‖ ^ 2 + lam * ‖y‖ ^ 2) ∧
    (∃! φ_lam : AutoRKHS hg hZ, φ_lam ∈ rkhsKrylovSubspace hg hZ f l ∧
      ∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
        ‖evalForwardCLM hg hZ φ_lam -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
          lam * ‖φ_lam‖ ^ 2 ≤
          ‖evalForwardCLM hg hZ φ -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
          lam * ‖φ‖ ^ 2) ∧
    (∃! φ_lam : AutoRKHS hg hZ, φ_lam ∈ rkhsKrylovSubspace hg hZ f l ∧
      ∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
        ‖evalForwardCLM hg hZ φ_lam - obsVec f‖ ^ 2 + lam * ‖φ_lam‖ ^ 2 ≤
          ‖evalForwardCLM hg hZ φ - obsVec f‖ ^ 2 + lam * ‖φ‖ ^ 2) ∧
    hybridEstimator hg hZ f l lam ∈ rkhsKrylovSubspace hg hZ f l ∧
    (∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
      ‖evalForwardCLM hg hZ (hybridEstimator hg hZ f l lam) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        lam * ‖hybridEstimator hg hZ f l lam‖ ^ 2 ≤
        ‖evalForwardCLM hg hZ φ -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        lam * ‖φ‖ ^ 2) ∧
    (∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
      ‖evalForwardCLM hg hZ (hybridEstimator hg hZ f l lam) - obsVec f‖ ^ 2 +
        lam * ‖hybridEstimator hg hZ f l lam‖ ^ 2 ≤
        ‖evalForwardCLM hg hZ φ - obsVec f‖ ^ 2 + lam * ‖φ‖ ^ 2) := by
  set B := gkbMatrixB hg hZ f l
  set b := gkbBeta hg hZ f 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (l + 1)))
  set y_star := hybridSmallCoeff hg hZ f l lam
  set φ_star := hybridEstimator hg hZ f l lam
  have hnorm_eq : (hybridMatrix B lam).toEuclideanLin y_star = Bᵀ.toEuclideanLin b := by
    simp only [y_star, hybridSmallCoeff_def]
    dsimp only [B, b]
    rw [← toEuclideanLin_mul_apply', ← toEuclideanLin_mul_apply',
      Matrix.mul_nonsing_inv _ (hybridMatrix_isUnit_det _ hlam), Matrix.one_mul]
  have hy_min : ∀ y : EuclideanSpace ℝ (Fin l),
      ‖B.toEuclideanLin y_star - b‖ ^ 2 + lam * ‖y_star‖ ^ 2 ≤
        ‖B.toEuclideanLin y - b‖ ^ 2 + lam * ‖y‖ ^ 2 := fun y ↦ by
    have hexp := hybrid_quad_expand B lam b hnorm_eq y
    nlinarith [sq_nonneg ‖B.toEuclideanLin (y - y_star)‖, sq_nonneg ‖y - y_star‖]
  have hy_uniq : ∀ y : EuclideanSpace ℝ (Fin l),
      (∀ y' : EuclideanSpace ℝ (Fin l),
        ‖B.toEuclideanLin y - b‖ ^ 2 + lam * ‖y‖ ^ 2 ≤
          ‖B.toEuclideanLin y' - b‖ ^ 2 + lam * ‖y'‖ ^ 2) → y = y_star := by
    intro y hmin
    have hle := hmin y_star
    have hexp := hybrid_quad_expand B lam b hnorm_eq y
    have hzero : ‖y - y_star‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖B.toEuclideanLin (y - y_star)‖, sq_nonneg ‖y - y_star‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hφ_mem : φ_star ∈ rkhsKrylovSubspace hg hZ f l := by
    rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace]
    exact ⟨(gkbMatrixQ hg hZ f l).toEuclideanLin y_star,
      gkbMatrixQ_mem_coeffKrylov hg hZ f hl y_star, rfl⟩
  have hφ_eq_of_mem : ∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
      ∃ y : EuclideanSpace ℝ (Fin l),
        φ = basisSynthesisMap hg hZ ((gkbMatrixQ hg hZ f l).toEuclideanLin y) := by
    intro φ hφ
    rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace] at hφ
    rcases hφ with ⟨c, hc, rfl⟩
    obtain ⟨y, rfl⟩ := exists_gkbMatrixQ_of_mem_coeffKrylov hg hZ f hl hc
    exact ⟨y, rfl⟩
  have hφ_min_proj : ∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
      ‖evalForwardCLM hg hZ φ_star -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        lam * ‖φ_star‖ ^ 2 ≤
        ‖evalForwardCLM hg hZ φ -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        lam * ‖φ‖ ^ 2 := by
    intro φ hφ
    obtain ⟨y, rfl⟩ := hφ_eq_of_mem φ hφ
    have h1 := hybrid_objective_eq hg hZ f hl lam y_star
    have h2 := hybrid_objective_eq hg hZ f hl lam y
    dsimp only at h1 h2
    change ‖evalForwardCLM hg hZ (basisSynthesisMap hg hZ
        ((gkbMatrixQ hg hZ f l).toEuclideanLin y_star)) -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
      lam * ‖basisSynthesisMap hg hZ ((gkbMatrixQ hg hZ f l).toEuclideanLin y_star)‖ ^ 2 ≤ _
    rw [h1.1.trans h1.2, h2.1.trans h2.2]
    exact hy_min y
  have hφ_min_obs : ∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
      ‖evalForwardCLM hg hZ φ_star - obsVec f‖ ^ 2 + lam * ‖φ_star‖ ^ 2 ≤
        ‖evalForwardCLM hg hZ φ - obsVec f‖ ^ 2 + lam * ‖φ‖ ^ 2 := by
    intro φ hφ
    have h1 := projected_ls_pythagoras hg hZ f φ_star
    have h2 := projected_ls_pythagoras hg hZ f φ
    linarith [hφ_min_proj φ hφ]
  have hφ_uniq_proj : ∀ φ : AutoRKHS hg hZ, φ ∈ rkhsKrylovSubspace hg hZ f l →
      (∀ φ' ∈ rkhsKrylovSubspace hg hZ f l,
        ‖evalForwardCLM hg hZ φ -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
          lam * ‖φ‖ ^ 2 ≤
          ‖evalForwardCLM hg hZ φ' -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
          lam * ‖φ'‖ ^ 2) → φ = φ_star := by
    intro φ hφ hmin
    obtain ⟨y, rfl⟩ := hφ_eq_of_mem φ hφ
    have hy_eq : y = y_star := hy_uniq y fun y' ↦ by
      have hφ' : basisSynthesisMap hg hZ ((gkbMatrixQ hg hZ f l).toEuclideanLin y') ∈
          rkhsKrylovSubspace hg hZ f l := by
        rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace]
        exact ⟨_, gkbMatrixQ_mem_coeffKrylov hg hZ f hl y', rfl⟩
      have h1 := hybrid_objective_eq hg hZ f hl lam y
      have h2 := hybrid_objective_eq hg hZ f hl lam y'
      dsimp only at h1 h2
      have hle := hmin _ hφ'
      rw [h1.1.trans h1.2, h2.1.trans h2.2] at hle
      exact hle
    rw [hy_eq]; rfl
  have hφ_uniq_obs : ∀ φ : AutoRKHS hg hZ, φ ∈ rkhsKrylovSubspace hg hZ f l →
      (∀ φ' ∈ rkhsKrylovSubspace hg hZ f l,
        ‖evalForwardCLM hg hZ φ - obsVec f‖ ^ 2 + lam * ‖φ‖ ^ 2 ≤
          ‖evalForwardCLM hg hZ φ' - obsVec f‖ ^ 2 + lam * ‖φ'‖ ^ 2) → φ = φ_star := by
    intro φ hφ hmin
    refine hφ_uniq_proj φ hφ fun φ' hφ' ↦ ?_
    have h1 := projected_ls_pythagoras hg hZ f φ
    have h2 := projected_ls_pythagoras hg hZ f φ'
    linarith [hmin φ' hφ']
  exact ⟨⟨y_star, hy_min, hy_uniq⟩, hy_min,
    ⟨φ_star, ⟨hφ_mem, hφ_min_proj⟩, fun φ ⟨hφ, hmin⟩ ↦ hφ_uniq_proj φ hφ hmin⟩,
    ⟨φ_star, ⟨hφ_mem, hφ_min_obs⟩, fun φ ⟨hφ, hmin⟩ ↦ hφ_uniq_obs φ hφ hmin⟩,
    hφ_mem, hφ_min_proj, hφ_min_obs⟩

end Papers.arxiv_2507_11944
