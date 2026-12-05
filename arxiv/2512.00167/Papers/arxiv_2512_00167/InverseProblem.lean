module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Residual-Weighted
   Decomposition of Positive Operators", arXiv:2512.00167, https://arxiv.org/abs/2512.00167v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2512_00167.ResidualUpdate

/-!
# Inverse Problem and Moore–Penrose Normalization for Residual-Weighted Dynamics

Formalizes the inverse problem for residual-weighted positive-operator iterations in standard
Lean axioms over arbitrary `RCLike` Hilbert spaces, instantiating `moorePenrosePMap` from
`LinearPMap.moorePenrose` (`residual-1.tex`,
`\eqref{eq:c-2}`). See `Papers.arxiv_2512_00167.InverseProblemCounterexample` for the
non-closed-range counterexample.
-/

public section

namespace Papers.arxiv_2512_00167

open scoped InnerProductSpace lp

section UnboundedMoorePenrose

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma isClosed_toPMap_top (A : H₁ →L[𝕜] H₂) : (A.toLinearMap.toPMap ⊤).IsClosed := by
  change IsClosed ((A.toLinearMap.toPMap ⊤).graph : Set (H₁ × H₂))
  rw [show ((A.toLinearMap.toPMap ⊤).graph : Set (H₁ × H₂)) = {p : H₁ × H₂ | p.2 = A p.1} from by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearMap.toPMap_domain,
      LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨x', _⟩, hx, hy⟩ ↦ hx ▸ hy.symm, fun h ↦ ⟨⟨x, trivial⟩, rfl, h.symm⟩⟩]
  exact isClosed_eq continuous_snd (A.continuous.comp continuous_fst)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma dense_toPMap_top_domain (A : H₁ →L[𝕜] H₂) :
    Dense ((A.toLinearMap.toPMap ⊤).domain : Set H₁) := by
  rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ

omit [CompleteSpace H₂] in
private lemma toPMap_top_range (A : H₁ →L[𝕜] H₂) :
    PaperLib.LinearPMap.range (A.toLinearMap.toPMap ⊤) = A.range := by
  refine le_antisymm ?_ ?_
  · intro y hy
    set x := ((A.toLinearMap.toPMap ⊤).carrierEquivRange (isClosed_toPMap_top A)).symm ⟨y, hy⟩
    refine ⟨(x : H₁), ?_⟩
    simpa [LinearMap.toPMap_apply] using
      LinearPMap.apply_carrierEquivRange_symm (isClosed_toPMap_top A) ⟨y, hy⟩
  · rintro _ ⟨x, rfl⟩
    simp

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma toPMap_top_ker (A : H₁ →L[𝕜] H₂) :
    (A.toLinearMap.toPMap ⊤).ker = A.ker := by
  rw [LinearMap.toPMap_ker, top_inf_eq]

/-- The maximally defined unbounded Moore–Penrose pseudoinverse `A† : H₂ →ₗ.[𝕜] H₁` of a
bounded linear operator `A : H₁ →L[𝕜] H₂`, instantiated from canonical
`LinearPMap.moorePenrose` on `A.toLinearMap.toPMap ⊤`. -/
noncomputable abbrev moorePenrosePMap (A : H₁ →L[𝕜] H₂) : H₂ →ₗ.[𝕜] H₁ :=
  (A.toLinearMap.toPMap ⊤).moorePenrose

/-- The domain of `moorePenrosePMap A` is `A.range ⊔ A.rangeᗮ`. -/
@[simp, grind =]
theorem moorePenrosePMap_domain (A : H₁ →L[𝕜] H₂) :
    (moorePenrosePMap A).domain = A.range ⊔ A.rangeᗮ := by
  rw [moorePenrosePMap,
    LinearPMap.moorePenrose_domain_eq (isClosed_toPMap_top A) (dense_toPMap_top_domain A),
    toPMap_top_range]

/-- Every vector in `A.range` lies in `(moorePenrosePMap A).domain`. -/
theorem mem_moorePenrosePMap_domain_of_mem_range (A : H₁ →L[𝕜] H₂) {y : H₂}
    (hy : y ∈ A.range) : y ∈ (moorePenrosePMap A).domain :=
  (moorePenrosePMap_domain A).symm ▸ Submodule.mem_sup_left hy

/-- `moorePenrosePMap A` maps every element of its domain into `A.kerᗮ`. -/
@[simp]
theorem moorePenrosePMap_apply_mem_ker_orthogonal (A : H₁ →L[𝕜] H₂)
    (y : (moorePenrosePMap A).domain) : moorePenrosePMap A y ∈ A.kerᗮ := by
  have h := (LinearPMap.mem_carrier.mp
    (LinearPMap.moorePenrose_apply_mem_carrier (A.toLinearMap.toPMap ⊤) y)).2
  rwa [toPMap_top_ker] at h

/-- On `A.range`, `moorePenrosePMap A` maps `A x` to `A.kerᗮ.starProjection x`. -/
@[simp]
theorem moorePenrosePMap_apply_range (A : H₁ →L[𝕜] H₂) (x : H₁) :
    moorePenrosePMap A
        ⟨A x, mem_moorePenrosePMap_domain_of_mem_range A (LinearMap.mem_range_self _ x)⟩ =
      A.kerᗮ.starProjection x := by
  simpa [toPMap_top_ker] using LinearPMap.moorePenrose_apply_apply (isClosed_toPMap_top A)
    (dense_toPMap_top_domain A) ⟨x, by simp⟩
    (mem_moorePenrosePMap_domain_of_mem_range A (LinearMap.mem_range_self _ x))

/-- On `A.rangeᗮ`, `moorePenrosePMap A` vanishes identically. -/
theorem moorePenrosePMap_apply_of_mem_range_orthogonal (A : H₁ →L[𝕜] H₂) {z : H₂}
    (hz : z ∈ A.rangeᗮ) :
    moorePenrosePMap A ⟨z, (moorePenrosePMap_domain A).symm ▸ Submodule.mem_sup_right hz⟩ = 0 :=
  LinearPMap.moorePenrose_apply_of_mem_orthogonal_range (isClosed_toPMap_top A)
    (dense_toPMap_top_domain A) _ (toPMap_top_range A ▸ hz)

/-- On `A.range`, `moorePenrosePMap A` is a right inverse of `A`. -/
theorem apply_moorePenrosePMap_of_mem_range (A : H₁ →L[𝕜] H₂) {y : H₂} (hy : y ∈ A.range) :
    A (moorePenrosePMap A ⟨y, mem_moorePenrosePMap_domain_of_mem_range A hy⟩) = y := by
  rcases hy with ⟨x, rfl⟩
  exact LinearPMap.apply_moorePenrose_of_mem_range (isClosed_toPMap_top A)
    (dense_toPMap_top_domain A) ⟨x, by simp⟩
    (mem_moorePenrosePMap_domain_of_mem_range A (LinearMap.mem_range_self _ x))

/-- The domain `A.range ⊔ A.rangeᗮ` of `moorePenrosePMap A` is dense in `H₂`. -/
theorem dense_moorePenrosePMap_domain (A : H₁ →L[𝕜] H₂) :
    (moorePenrosePMap A).domain.topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp
    (LinearPMap.dense_moorePenrose_domain (isClosed_toPMap_top A) (dense_toPMap_top_domain A))

/-- `moorePenrosePMap A` is a closed unbounded linear operator on `H₂ × H₁`. -/
theorem isClosed_moorePenrosePMap (A : H₁ →L[𝕜] H₂) : (moorePenrosePMap A).IsClosed :=
  LinearPMap.isClosed_moorePenrose (isClosed_toPMap_top A) (dense_toPMap_top_domain A)

/-- `moorePenrosePMap A` is everywhere defined iff `A` has closed range. -/
theorem moorePenrosePMap_domain_eq_top_iff (A : H₁ →L[𝕜] H₂) :
    (moorePenrosePMap A).domain = ⊤ ↔ IsClosed (A.range : Set H₂) := by
  refine ⟨fun htop ↦ ?_, fun hA ↦ ?_⟩
  · rw [moorePenrosePMap_domain] at htop
    have heq : A.range = A.rangeᗮᗮ := le_antisymm A.range.le_orthogonal_orthogonal fun y hy ↦ by
      rcases Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : y ∈ A.range ⊔ A.rangeᗮ) with
        ⟨u, hu, z, hz, rfl⟩
      have hz0 : z = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
        (by simpa only [add_sub_cancel_left] using
          Submodule.sub_mem _ hy (A.range.le_orthogonal_orthogonal hu)) z hz)
      simpa [hz0] using hu
    exact heq ▸ A.rangeᗮ.isClosed_orthogonal
  · rw [moorePenrosePMap]
    exact LinearPMap.moorePenrose_domain_eq_top_of_isClosed_range (isClosed_toPMap_top A)
      (dense_toPMap_top_domain A) (by simpa only [toPMap_top_range] using hA)

/-- When `A` has closed range, every `y : H₂` belongs to `(moorePenrosePMap A).domain`. -/
theorem mem_moorePenrosePMap_domain_of_isClosed_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (y : H₂) : y ∈ (moorePenrosePMap A).domain := by
  rw [(moorePenrosePMap_domain_eq_top_iff A).mpr hA]; exact Submodule.mem_top

/-- When `A` has closed range, `moorePenrosePMap A` agrees pointwise with `A.moorePenrose hA`. -/
theorem moorePenrosePMap_apply_eq_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (y : H₂)
    (hy : y ∈ (moorePenrosePMap A).domain :=
      mem_moorePenrosePMap_domain_of_isClosed_range A hA y) :
    moorePenrosePMap A ⟨y, hy⟩ = A.moorePenrose hA y := by
  have hcongr : ∀ (S : H₂ →ₗ.[𝕜] H₁) (_hS : S = (A.moorePenrose hA).toLinearMap.toPMap ⊤)
      (hyS : y ∈ S.domain), S ⟨y, hyS⟩ = A.moorePenrose hA y := by rintro S rfl _; rfl
  exact hcongr (moorePenrosePMap A) (LinearPMap.toPMap_top_moorePenrose_eq A hA) hy

end UnboundedMoorePenrose

section SupportAndPosSqrt

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The support subspace `(\ker R)ᗮ` of a bounded operator `R : H →L[𝕜] H`. -/
@[expose]
def supportSubspace (R : H →L[𝕜] H) : Submodule 𝕜 H := R.kerᗮ

omit [CompleteSpace H] in
/-- Definitional expansion of `supportSubspace`. -/
theorem supportSubspace_def (R : H →L[𝕜] H) : supportSubspace R = R.kerᗮ := rfl

omit [CompleteSpace H] in
/-- Membership in `supportSubspace R` is membership in `R.kerᗮ`. -/
@[simp, grind =]
theorem mem_supportSubspace_iff (R : H →L[𝕜] H) (x : H) :
    x ∈ supportSubspace R ↔ x ∈ R.kerᗮ := Iff.rfl

/-- For `0 ≤ R`, `supportSubspace R` equals the topological closure of `R.range`. -/
theorem supportSubspace_eq_topologicalClosure_range {R : H →L[𝕜] H} (hR : 0 ≤ R) :
    supportSubspace R = R.range.topologicalClosure := by
  rw [supportSubspace_def, ← R.range.orthogonal_orthogonal_eq_closure, R.orthogonal_range,
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hR).isSelfAdjoint.adjoint_eq]

/-- For `0 ≤ R`, `supportSubspace R` equals the topological closure of `R.posSqrt.range`. -/
theorem supportSubspace_eq_topologicalClosure_range_posSqrt {R : H →L[𝕜] H} (hR : 0 ≤ R) :
    supportSubspace R = R.posSqrt.range.topologicalClosure :=
  (R.topologicalClosure_range_posSqrt hR).symm

/-- If `0 ≤ R` and `E ∈ R.posSqrt.range`, then `E ∈ (moorePenrosePMap R.posSqrt).domain`,
`R.posSqrt (moorePenrosePMap R.posSqrt ⟨E, _⟩) = E`, and the preimage lies in `supportSubspace R`.
-/
theorem mem_moorePenrosePMap_posSqrt_domain_of_mem_range {R : H →L[𝕜] H} {E : H}
    (hR : 0 ≤ R) (hE : E ∈ R.posSqrt.range) :
    E ∈ (moorePenrosePMap R.posSqrt).domain ∧
      R.posSqrt (moorePenrosePMap R.posSqrt
        ⟨E, mem_moorePenrosePMap_domain_of_mem_range R.posSqrt hE⟩) = E ∧
      moorePenrosePMap R.posSqrt
        ⟨E, mem_moorePenrosePMap_domain_of_mem_range R.posSqrt hE⟩ ∈ supportSubspace R :=
  ⟨mem_moorePenrosePMap_domain_of_mem_range R.posSqrt hE,
    apply_moorePenrosePMap_of_mem_range R.posSqrt hE,
    by rw [supportSubspace_def, ← R.ker_posSqrt hR]
       exact moorePenrosePMap_apply_mem_ker_orthogonal R.posSqrt _⟩

/-- For `0 ≤ R` and `E ∈ R.posSqrt.range`, `E ∈ (moorePenrosePMap R).domain ↔ E ∈ R.range`. -/
theorem mem_moorePenrosePMap_domain_iff_of_mem_range_posSqrt {R : H →L[𝕜] H} {E : H}
    (hR : 0 ≤ R) (hE : E ∈ R.posSqrt.range) :
    E ∈ (moorePenrosePMap R).domain ↔ E ∈ R.range := by
  rw [moorePenrosePMap_domain]
  refine ⟨fun hdom ↦ ?_, Submodule.mem_sup_left⟩
  rcases Submodule.mem_sup.mp hdom with ⟨u, ⟨w, hw⟩, z, hz, rfl⟩
  have horth : R.rangeᗮ = R.posSqrt.rangeᗮ := by
    rw [R.orthogonal_range,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hR).isSelfAdjoint.adjoint_eq,
      R.posSqrt.orthogonal_range, R.isSelfAdjoint_posSqrt.adjoint_eq, R.ker_posSqrt hR]
  have hz0 : z = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp (horth ▸ hz) z
    (by rw [show z = (u + z) - u from (add_sub_cancel_left u z).symm]
        exact Submodule.sub_mem _ hE ⟨R.posSqrt w, hw ▸ R.posSqrt_posSqrt_apply hR w⟩))
  simp [hz0, ← hw]

private lemma posSqrt_apply_mem_ker_orthogonal {R : H →L[𝕜] H} (hR : 0 ≤ R) (x : H) :
    R.posSqrt x ∈ R.kerᗮ := by
  have hker : R.posSqrt.ker = R.posSqrt.adjoint.ker := by rw [R.isSelfAdjoint_posSqrt.adjoint_eq]
  rw [← R.ker_posSqrt hR, hker, ← R.posSqrt.orthogonal_range]
  exact R.posSqrt.range.le_orthogonal_orthogonal (LinearMap.mem_range_self _ x)

/-- Compatibility between `moorePenrosePMap R.posSqrt` and `moorePenrosePMap R` on
`E ∈ R.posSqrt.range ∩ (moorePenrosePMap R).domain`: `(R^{1/2})† E = R^{1/2} (R† E)`. -/
theorem moorePenrosePMap_posSqrt_eq_posSqrt_moorePenrosePMap {R : H →L[𝕜] H} {E : H}
    (hR : 0 ≤ R) (hE_sqrt : E ∈ R.posSqrt.range) (hE : E ∈ (moorePenrosePMap R).domain) :
    moorePenrosePMap R.posSqrt
        ⟨E, mem_moorePenrosePMap_domain_of_mem_range R.posSqrt hE_sqrt⟩ =
      R.posSqrt (moorePenrosePMap R ⟨E, hE⟩) := by
  have hE_ran : E ∈ R.range :=
    (mem_moorePenrosePMap_domain_iff_of_mem_range_posSqrt hR hE_sqrt).mp hE
  set x : H := moorePenrosePMap R ⟨E, hE⟩
  have hRx : R.posSqrt (R.posSqrt x) = E := by
    rw [R.posSqrt_posSqrt_apply hR x]; exact apply_moorePenrosePMap_of_mem_range R hE_ran
  rw [show (⟨E, mem_moorePenrosePMap_domain_of_mem_range R.posSqrt hE_sqrt⟩ :
      (moorePenrosePMap R.posSqrt).domain) = ⟨R.posSqrt (R.posSqrt x),
      mem_moorePenrosePMap_domain_of_mem_range R.posSqrt
        (LinearMap.mem_range_self _ (R.posSqrt x))⟩ from Subtype.ext hRx.symm,
    moorePenrosePMap_apply_range]
  exact Submodule.starProjection_eq_self_iff.mpr
    (R.ker_posSqrt hR ▸ posSqrt_apply_mem_ker_orthogonal hR x)

/-- Quadratic-form identity: if `0 ≤ R`, `E ∈ R.posSqrt.range`, and
`E ∈ (moorePenrosePMap R).domain`, then `⟪E, R† E⟫_𝕜 = ((‖(R^{1/2})† E‖² : ℝ) : 𝕜)`. -/
theorem inner_moorePenrosePMap_eq_norm_posSqrt_sq {R : H →L[𝕜] H} {E : H}
    (hR : 0 ≤ R) (hE_sqrt : E ∈ R.posSqrt.range) (hE : E ∈ (moorePenrosePMap R).domain) :
    ⟪E, moorePenrosePMap R ⟨E, hE⟩⟫_𝕜 =
      ((‖moorePenrosePMap R.posSqrt
        ⟨E, mem_moorePenrosePMap_domain_of_mem_range R.posSqrt hE_sqrt⟩‖ ^ 2 : ℝ) : 𝕜) := by
  set u := moorePenrosePMap R.posSqrt
    ⟨E, mem_moorePenrosePMap_domain_of_mem_range R.posSqrt hE_sqrt⟩
  calc ⟪E, moorePenrosePMap R ⟨E, hE⟩⟫_𝕜
      = ⟪R.posSqrt u, moorePenrosePMap R ⟨E, hE⟩⟫_𝕜 := by
          rw [apply_moorePenrosePMap_of_mem_range R.posSqrt hE_sqrt]
    _ = ⟪u, u⟫_𝕜 := by
          rw [R.isPositive_posSqrt.inner_left_eq_inner_right,
            ← moorePenrosePMap_posSqrt_eq_posSqrt_moorePenrosePMap hR hE_sqrt hE]
    _ = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

end SupportAndPosSqrt

section InverseProblem

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma eq_residualSeq_and_vec_of_step {R : ℕ → H →L[𝕜] H} {E u : ℕ → H}
    (hR_upd : ∀ n, R (n + 1) = residualUpdate (u n) (R n))
    (hE_eq : ∀ n, E n = (R n).posSqrt (u n)) :
    R = residualSeq (R 0) u ∧ E = residualVec (R 0) u := by
  have hR : R = residualSeq (R 0) u := by
    funext n; induction n with
    | zero => exact (residualSeq_zero (R 0) u).symm
    | succ n ih => rw [hR_upd n, ih, ← residualSeq_succ]
  exact ⟨hR, funext fun n ↦ by rw [hE_eq n, congrFun hR n, ← residualVec_def]⟩

/-- Unconditional infinite-dimensional forward solution to the inverse problem via
`moorePenrosePMap (R n).posSqrt`. -/
theorem inverse_problem_posSqrt_forward {R : ℕ → H →L[𝕜] H} {E : ℕ → H}
    (hR_pos : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, R (n + 1) = R n - InnerProductSpace.rankOne 𝕜 (E n) (E n))
    (hran : ∀ n, E n ∈ (R n).posSqrt.range)
    (hnorm : ∀ n, ‖moorePenrosePMap (R n).posSqrt
      ⟨E n, mem_moorePenrosePMap_domain_of_mem_range (R n).posSqrt (hran n)⟩‖ = 1) :
    ∃ u : ℕ → H,
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, R (n + 1) = residualUpdate (u n) (R n)) ∧
      (∀ n, E n = (R n).posSqrt (u n)) ∧ R = residualSeq (R 0) u ∧
      E = residualVec (R 0) u := by
  let u : ℕ → H := fun n ↦ moorePenrosePMap (R n).posSqrt
    ⟨E n, mem_moorePenrosePMap_domain_of_mem_range (R n).posSqrt (hran n)⟩
  have hE_eq : ∀ n, E n = (R n).posSqrt (u n) := fun n ↦
    (apply_moorePenrosePMap_of_mem_range (R n).posSqrt (hran n)).symm
  have hR_upd : ∀ n, R (n + 1) = residualUpdate (u n) (R n) := fun n ↦ by
    rw [residualUpdate_eq_sub_rankOne (hR_pos n) (u n), ← hE_eq n, hstep n]
  exact ⟨u, hnorm, hR_upd, hE_eq, eq_residualSeq_and_vec_of_step hR_upd hE_eq⟩

private lemma moorePenrosePMap_step_of_mem_supportSubspace {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ k, ‖u k‖ = 1) {n : ℕ}
    (hsupp_n : u n ∈ supportSubspace (residualSeq R₀ u n)) :
    moorePenrosePMap (residualSeq R₀ u n).posSqrt
        ⟨residualVec R₀ u n, mem_moorePenrosePMap_domain_of_mem_range
          (residualSeq R₀ u n).posSqrt (residualVec_mem_range_posSqrt R₀ u n)⟩ = u n ∧
      residualVec R₀ u n ≠ 0 ∧ residualSeq R₀ u n ≠ 0 ∧
      (residualVec R₀ u n ∈ (moorePenrosePMap (residualSeq R₀ u n)).domain ↔
        u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
      ∀ hdom : residualVec R₀ u n ∈ (moorePenrosePMap (residualSeq R₀ u n)).domain,
        ⟪residualVec R₀ u n, moorePenrosePMap (residualSeq R₀ u n)
          ⟨residualVec R₀ u n, hdom⟩⟫_𝕜 = 1 := by
  set Rn := residualSeq R₀ u n
  have hRn_pos := residualSeq_nonneg hR₀ hu n
  have hpre : moorePenrosePMap Rn.posSqrt ⟨residualVec R₀ u n,
      mem_moorePenrosePMap_domain_of_mem_range Rn.posSqrt
        (residualVec_mem_range_posSqrt R₀ u n)⟩ = u n := by
    rw [show (⟨residualVec R₀ u n, mem_moorePenrosePMap_domain_of_mem_range Rn.posSqrt
        (residualVec_mem_range_posSqrt R₀ u n)⟩ : (moorePenrosePMap Rn.posSqrt).domain) =
        ⟨Rn.posSqrt (u n), mem_moorePenrosePMap_domain_of_mem_range Rn.posSqrt
          (LinearMap.mem_range_self _ (u n))⟩ from Subtype.ext (residualVec_def R₀ u n),
      moorePenrosePMap_apply_range]
    exact Submodule.starProjection_eq_self_iff.mpr (Rn.ker_posSqrt hRn_pos ▸ hsupp_n)
  have hE_ne : residualVec R₀ u n ≠ 0 := by
    rw [residualVec_def]
    exact (posSqrt_apply_ne_zero_iff_notMem_ker hRn_pos).mpr fun hker ↦ by
      have h0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hsupp_n (u n) hker)
      simpa [h0] using hu n
  have hR_ne : Rn ≠ 0 := fun h0 ↦ by
    have h0' : residualSeq R₀ u n = 0 := h0
    exact hE_ne (by rw [residualVec_def, h0', ContinuousLinearMap.posSqrt_zero, zero_apply])
  have hdom_iff : residualVec R₀ u n ∈ (moorePenrosePMap Rn).domain ↔ u n ∈ Rn.posSqrt.range := by
    rw [mem_moorePenrosePMap_domain_iff_of_mem_range_posSqrt hRn_pos
      (residualVec_mem_range_posSqrt R₀ u n)]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
    · simp only [ContinuousLinearMap.coe_coe] at hw ⊢
      exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_mem _ (posSqrt_apply_mem_ker_orthogonal hRn_pos w) hsupp_n) _ (by
          rw [← Rn.ker_posSqrt hRn_pos, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
            Rn.posSqrt_posSqrt_apply hRn_pos w, hw, residualVec_def, sub_self])))
    · simp only [ContinuousLinearMap.coe_coe] at hw ⊢
      rw [residualVec_def, ← hw, Rn.posSqrt_posSqrt_apply hRn_pos w]
  exact ⟨hpre, hE_ne, hR_ne, hdom_iff, fun hdom ↦ by
    rw [inner_moorePenrosePMap_eq_norm_posSqrt_sq hRn_pos
      (residualVec_mem_range_posSqrt R₀ u n) hdom, hpre, hu n, one_pow, RCLike.ofReal_one]⟩

/-- Unconditional infinite-dimensional converse for the inverse problem via
`moorePenrosePMap (R n).posSqrt`. -/
theorem inverse_problem_posSqrt_converse {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (hsupp : ∀ n, u n ∈ supportSubspace (residualSeq R₀ u n)) :
    (∀ n, residualVec R₀ u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
      (∀ n, moorePenrosePMap (residualSeq R₀ u n).posSqrt
        ⟨residualVec R₀ u n, mem_moorePenrosePMap_domain_of_mem_range
          (residualSeq R₀ u n).posSqrt (residualVec_mem_range_posSqrt R₀ u n)⟩ = u n) ∧
      (∀ n, ‖moorePenrosePMap (residualSeq R₀ u n).posSqrt
        ⟨residualVec R₀ u n, mem_moorePenrosePMap_domain_of_mem_range
          (residualSeq R₀ u n).posSqrt (residualVec_mem_range_posSqrt R₀ u n)⟩‖ = 1) :=
  ⟨residualVec_mem_range_posSqrt R₀ u,
    fun n ↦ (moorePenrosePMap_step_of_mem_supportSubspace hR₀ hu (hsupp n)).1,
    fun n ↦ by rw [(moorePenrosePMap_step_of_mem_supportSubspace hR₀ hu (hsupp n)).1, hu n]⟩

/-- Forward direction of the inverse problem with the unbounded Moore–Penrose pseudoinverse
`moorePenrosePMap`. -/
theorem inverse_problem_forward_moorePenrosePMap {R : ℕ → H →L[𝕜] H} {E : ℕ → H}
    (hR_pos : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, R (n + 1) = R n - InnerProductSpace.rankOne 𝕜 (E n) (E n))
    (hran : ∀ n, E n ≠ 0 → E n ∈ (R n).posSqrt.range)
    (hdom : ∀ n, E n ∈ (moorePenrosePMap (R n)).domain)
    (hnorm : ∀ n, ⟪E n, moorePenrosePMap (R n) ⟨E n, hdom n⟩⟫_𝕜 = 1) :
    ∃ u : ℕ → H,
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, R (n + 1) = residualUpdate (u n) (R n)) ∧
      (∀ n, E n = (R n).posSqrt (u n)) ∧ R = residualSeq (R 0) u ∧
      E = residualVec (R 0) u := by
  have hE_ne : ∀ n, E n ≠ 0 := fun n h0 ↦ by
    have h1 := hnorm n
    rw [show (⟨E n, hdom n⟩ : (moorePenrosePMap (R n)).domain) = 0 from Subtype.ext h0,
      LinearPMap.map_zero, inner_zero_right] at h1
    exact zero_ne_one h1
  have hE_sqrt : ∀ n, E n ∈ (R n).posSqrt.range := fun n ↦ hran n (hE_ne n)
  refine inverse_problem_posSqrt_forward hR_pos hstep hE_sqrt fun n ↦ ?_
  set v := moorePenrosePMap (R n).posSqrt
    ⟨E n, mem_moorePenrosePMap_domain_of_mem_range (R n).posSqrt (hE_sqrt n)⟩
  have hsq : ‖v‖ ^ 2 = 1 := by exact_mod_cast (by
    rw [← inner_moorePenrosePMap_eq_norm_posSqrt_sq (hR_pos n) (hE_sqrt n) (hdom n), hnorm n] :
    ((‖v‖ ^ 2 : ℝ) : 𝕜) = 1)
  nlinarith [norm_nonneg v]

/-- Converse direction of the inverse problem with `moorePenrosePMap`. -/
theorem inverse_problem_converse_moorePenrosePMap {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (hsupp : ∀ n, u n ∈ supportSubspace (residualSeq R₀ u n)) :
    (∀ n, residualVec R₀ u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
      (∀ n, residualVec R₀ u n ≠ 0) ∧ (∀ n, residualSeq R₀ u n ≠ 0) ∧
      (∀ n, residualVec R₀ u n ∈ (moorePenrosePMap (residualSeq R₀ u n)).domain ↔
        u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
      (∀ (n : ℕ) (hdom : residualVec R₀ u n ∈ (moorePenrosePMap (residualSeq R₀ u n)).domain),
        ⟪residualVec R₀ u n, moorePenrosePMap (residualSeq R₀ u n)
          ⟨residualVec R₀ u n, hdom⟩⟫_𝕜 = 1) :=
  ⟨residualVec_mem_range_posSqrt R₀ u,
    fun n ↦ (moorePenrosePMap_step_of_mem_supportSubspace hR₀ hu (hsupp n)).2.1,
    fun n ↦ (moorePenrosePMap_step_of_mem_supportSubspace hR₀ hu (hsupp n)).2.2.1,
    fun n ↦ (moorePenrosePMap_step_of_mem_supportSubspace hR₀ hu (hsupp n)).2.2.2.1,
    fun n hdom ↦ (moorePenrosePMap_step_of_mem_supportSubspace hR₀ hu (hsupp n)).2.2.2.2 hdom⟩

/-- Closed-range forward direction of the inverse problem via `ContinuousLinearMap.moorePenrose`.
-/
theorem inverse_problem_closedRange_forward {R : ℕ → H →L[𝕜] H} {E : ℕ → H}
    (hR_pos : ∀ n, 0 ≤ R n) (hClosed : ∀ n, IsClosed ((R n).range : Set H))
    (hstep : ∀ n, R (n + 1) = R n - InnerProductSpace.rankOne 𝕜 (E n) (E n))
    (hran : ∀ n, E n ≠ 0 → E n ∈ (R n).posSqrt.range)
    (hnorm : ∀ n, ⟪E n, (R n).moorePenrose (hClosed n) (E n)⟫_𝕜 = 1) :
    ∃ u : ℕ → H,
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, R (n + 1) = residualUpdate (u n) (R n)) ∧
      (∀ n, E n = (R n).posSqrt (u n)) ∧ R = residualSeq (R 0) u ∧
      E = residualVec (R 0) u := by
  have hdom := fun n ↦ mem_moorePenrosePMap_domain_of_isClosed_range (R n) (hClosed n) (E n)
  exact inverse_problem_forward_moorePenrosePMap hR_pos hstep hran hdom fun n ↦ by
    rw [moorePenrosePMap_apply_eq_moorePenrose (R n) (hClosed n) (E n) (hdom n)]; exact hnorm n

/-- Closed-range converse direction of the inverse problem via `ContinuousLinearMap.moorePenrose`.
-/
theorem inverse_problem_closedRange_converse {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (hsupp : ∀ n, u n ∈ supportSubspace (residualSeq R₀ u n))
    (hClosed : ∀ n, IsClosed ((residualSeq R₀ u n).range : Set H)) :
    (∀ n, residualVec R₀ u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
      (∀ n, ⟪residualVec R₀ u n,
        (residualSeq R₀ u n).moorePenrose (hClosed n) (residualVec R₀ u n)⟫_𝕜 = 1) := by
  have hconv := inverse_problem_converse_moorePenrosePMap hR₀ hu hsupp
  refine ⟨hconv.1, fun n ↦ ?_⟩
  have hdom := mem_moorePenrosePMap_domain_of_isClosed_range
    (residualSeq R₀ u n) (hClosed n) (residualVec R₀ u n)
  simpa only [moorePenrosePMap_apply_eq_moorePenrose (residualSeq R₀ u n) (hClosed n)
    (residualVec R₀ u n) hdom] using hconv.2.2.2.2 n hdom

end InverseProblem

section ClosedRangeWitness

/-- Infinite-horizon closed-range witness on `ℓ²(ℕ, ℂ)` (`R₀ = 1`, `u n = lp.single 2 n 1`). -/
theorem exists_closedRange_inverse_problem_witness_l2 :
    ∃ (R₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (u : ℕ → ℓ^2(ℕ, ℂ))
      (hClosed : ∀ n, IsClosed ((residualSeq R₀ u n).range : Set ℓ^2(ℕ, ℂ))),
      0 ≤ R₀ ∧ (∀ n, ‖u n‖ = 1) ∧ (∀ n, residualSeq R₀ u n ≠ 0) ∧
      (∀ n, u n ∈ supportSubspace (residualSeq R₀ u n)) ∧
      (∀ n, residualVec R₀ u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
      (∀ n, ⟪residualVec R₀ u n,
        (residualSeq R₀ u n).moorePenrose (hClosed n) (residualVec R₀ u n)⟫_ℂ = 1) := by
  let R₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := 1
  let u : ℕ → ℓ^2(ℕ, ℂ) := fun n ↦ lp.single 2 n (1 : ℂ)
  have hR₀ : 0 ≤ R₀ :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hu : ∀ n, ‖u n‖ = 1 := fun n ↦ by simp [u]
  have hstep_proj : ∀ n, IsStarProjection (residualSeq R₀ u n) ∧
      ∀ m, n ≤ m → residualSeq R₀ u n (u m) = u m := fun n ↦ by
    induction n with
    | zero =>
      rw [residualSeq_zero]; exact ⟨⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩, fun _ _ ↦ rfl⟩
    | succ n ih =>
      obtain ⟨hproj, hfix⟩ := ih
      set Rn := residualSeq R₀ u n
      have hRn_u : Rn (u n) = u n := hfix n le_rfl
      have hEn : residualVec R₀ u n = u n := by
        rw [residualVec_def, ContinuousLinearMap.posSqrt_of_isStarProjection hproj, hRn_u]
      rw [residualSeq_succ_eq_sub_rankOne hR₀ hu n, hEn]
      let Pn := InnerProductSpace.rankOne ℂ (u n) (u n)
      have hPn : IsStarProjection Pn := InnerProductSpace.isStarProjection_rankOne_self (hu n)
      have hRR : Rn ∘L Rn = Rn := hproj.isIdempotentElem.eq
      have hPP : Pn ∘L Pn = Pn := hPn.isIdempotentElem.eq
      have hRP : Rn ∘L Pn = Pn := by ext x; simp [Pn, hRn_u]
      have hPR : Pn ∘L Rn = Pn := by
        ext x; simp only [Pn, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply]
        rw [← ContinuousLinearMap.adjoint_inner_left, hproj.isSelfAdjoint.adjoint_eq, hRn_u]
      have hidem : IsIdempotentElem (Rn - Pn) := by
        change (Rn - Pn) ∘L (Rn - Pn) = Rn - Pn
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.comp_sub, hRR, hRP, hPR, hPP]
        abel
      refine ⟨⟨hidem, hproj.isSelfAdjoint.sub hPn.isSelfAdjoint⟩, fun m hm ↦ ?_⟩
      have hPn_m : Pn (u m) = 0 := by
        simp [Pn, InnerProductSpace.rankOne_apply, u, lp.inner_single_left, lp.single_apply,
          Pi.single_eq_of_ne (by omega : n ≠ m)]
      rw [sub_apply, hfix m (Nat.le_of_succ_le hm), hPn_m, sub_zero]
  have hClosed : ∀ n, IsClosed ((residualSeq R₀ u n).range : Set ℓ^2(ℕ, ℂ)) := fun n ↦ by
    have hRR : residualSeq R₀ u n ∘L residualSeq R₀ u n = residualSeq R₀ u n :=
      (hstep_proj n).1.isIdempotentElem.eq
    rw [show (residualSeq R₀ u n).range = (1 - residualSeq R₀ u n).ker from by
      ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        sub_apply, one_apply_eq_self, sub_eq_zero]
      exact ⟨fun ⟨x, hx⟩ ↦ (hx ▸ (congr($hRR x)).symm), fun hy ↦ ⟨y, hy.symm⟩⟩]
    exact isClosed_singleton.preimage (1 - residualSeq R₀ u n).continuous
  have hsupp : ∀ n, u n ∈ supportSubspace (residualSeq R₀ u n) := fun n ↦ by
    rw [supportSubspace_eq_topologicalClosure_range (residualSeq_nonneg hR₀ hu n)]
    exact Submodule.le_topologicalClosure _ ⟨u n, (hstep_proj n).2 n le_rfl⟩
  have hconv_mp := inverse_problem_converse_moorePenrosePMap hR₀ hu hsupp
  have hconv_cl := inverse_problem_closedRange_converse hR₀ hu hsupp hClosed
  exact ⟨R₀, u, hClosed, hR₀, hu, hconv_mp.2.2.1, hsupp, hconv_cl.1, hconv_cl.2⟩

end ClosedRangeWitness

section FiniteDimensionalInverseProblem

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H]

/-- Finite-dimensional forward direction of the inverse problem via `LinearMap.moorePenroseInverse`.
-/
theorem inverse_problem_finiteDimensional_forward [Nontrivial H]
    {R : ℕ → H →L[𝕜] H} {E : ℕ → H}
    (hR_pos : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, R (n + 1) = R n - InnerProductSpace.rankOne 𝕜 (E n) (E n))
    (hran : ∀ n, E n ≠ 0 → E n ∈ (R n).posSqrt.range)
    (hnorm : ∀ n, R n ≠ 0 → ⟪E n, (R n : H →ₗ[𝕜] H).moorePenroseInverse (E n)⟫_𝕜 = 1) :
    ∃ u : ℕ → H,
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, R (n + 1) = residualUpdate (u n) (R n)) ∧
      (∀ n, E n = (R n).posSqrt (u n)) ∧ R = residualSeq (R 0) u ∧
      E = residualVec (R 0) u := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let u₀ : H := ((‖v₀‖⁻¹ : ℝ) : 𝕜) • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_pos_iff.mpr hv₀).ne']
  have hE_zero : ∀ n, R n = 0 → E n = 0 := fun n hRn ↦ by
    have hpos1 :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (hR_pos (n + 1))).re_inner_nonneg_right (E n)
    rw [hstep n, hRn, zero_sub, neg_apply, InnerProductSpace.rankOne_apply,
      inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hpos1
    have hre : RCLike.re (-((((‖E n‖ : 𝕜) ^ 2) * ((‖E n‖ : 𝕜) ^ 2)))) =
        -(‖E n‖ ^ 2 * ‖E n‖ ^ 2) := by norm_cast
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖E n‖, hre ▸ hpos1]))
  have hE_sqrt : ∀ n, E n ∈ (R n).posSqrt.range := fun n ↦
    if h0 : E n = 0 then h0 ▸ Submodule.zero_mem _ else hran n h0
  have hClosed := fun n ↦ (R n).range.isClosed_of_finiteDimensional
  let u : ℕ → H := fun n ↦ if R n = 0 then u₀ else moorePenrosePMap (R n).posSqrt
    ⟨E n, mem_moorePenrosePMap_domain_of_mem_range (R n).posSqrt (hE_sqrt n)⟩
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    dsimp only [u]; split_ifs with hRn
    · exact hu₀_norm
    · have hdom := mem_moorePenrosePMap_domain_of_isClosed_range (R n) (hClosed n) (E n)
      set v := moorePenrosePMap (R n).posSqrt
        ⟨E n, mem_moorePenrosePMap_domain_of_mem_range (R n).posSqrt (hE_sqrt n)⟩
      have hsq : ‖v‖ ^ 2 = 1 := by exact_mod_cast (by
        rw [← inner_moorePenrosePMap_eq_norm_posSqrt_sq (hR_pos n) (hE_sqrt n) hdom,
          moorePenrosePMap_apply_eq_moorePenrose (R n) (hClosed n) (E n) hdom]
        simpa only [ContinuousLinearMap.coe_coe] using (LinearMap.congr_fun
          ((R n).moorePenrose_eq_linearMap_moorePenroseInverse (hClosed n)) (E n)).symm ▸
          hnorm n hRn : ((‖v‖ ^ 2 : ℝ) : 𝕜) = 1)
      nlinarith [norm_nonneg v]
  have hE_eq : ∀ n, E n = (R n).posSqrt (u n) := fun n ↦ by
    dsimp only [u]; split_ifs with hRn
    · rw [hE_zero n hRn, hRn, ContinuousLinearMap.posSqrt_zero, zero_apply]
    · exact (apply_moorePenrosePMap_of_mem_range (R n).posSqrt (hE_sqrt n)).symm
  have hR_upd : ∀ n, R (n + 1) = residualUpdate (u n) (R n) := fun n ↦ by
    rw [residualUpdate_eq_sub_rankOne (hR_pos n) (u n), ← hE_eq n, hstep n]
  exact ⟨u, hu_norm, hR_upd, hE_eq, eq_residualSeq_and_vec_of_step hR_upd hE_eq⟩

/-- Finite-dimensional converse direction of the inverse problem via
`LinearMap.moorePenroseInverse`. -/
theorem inverse_problem_finiteDimensional_converse {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (hsupp : ∀ n, residualSeq R₀ u n ≠ 0 → u n ∈ supportSubspace (residualSeq R₀ u n)) :
    (∀ n, residualVec R₀ u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
      (∀ n, residualSeq R₀ u n ≠ 0 →
        ⟪residualVec R₀ u n,
          (residualSeq R₀ u n : H →ₗ[𝕜] H).moorePenroseInverse (residualVec R₀ u n)⟫_𝕜 = 1) := by
  refine ⟨residualVec_mem_range_posSqrt R₀ u, fun n hRn ↦ ?_⟩
  have hClosed := (residualSeq R₀ u n).range.isClosed_of_finiteDimensional
  have hdom := mem_moorePenrosePMap_domain_of_isClosed_range
    (residualSeq R₀ u n) hClosed (residualVec R₀ u n)
  have hmp := (moorePenrosePMap_step_of_mem_supportSubspace hR₀ hu (hsupp n hRn)).2.2.2.2 hdom
  rw [moorePenrosePMap_apply_eq_moorePenrose (residualSeq R₀ u n) hClosed
    (residualVec R₀ u n) hdom] at hmp
  simpa only [ContinuousLinearMap.coe_coe] using LinearMap.congr_fun
    ((residualSeq R₀ u n).moorePenrose_eq_linearMap_moorePenroseInverse hClosed)
    (residualVec R₀ u n) ▸ hmp

/-- Combined finite-dimensional Moore–Penrose characterization of residual-weighted positive
operator chains via `LinearMap.moorePenroseInverse`. -/
theorem inverse_problem_finiteDimensional [Nontrivial H] :
    (∀ {R : ℕ → H →L[𝕜] H} {E : ℕ → H},
      (∀ n, 0 ≤ R n) →
      (∀ n, R (n + 1) = R n - InnerProductSpace.rankOne 𝕜 (E n) (E n)) →
      (∀ n, E n ≠ 0 → E n ∈ (R n).posSqrt.range) →
      (∀ n, R n ≠ 0 → ⟪E n, (R n : H →ₗ[𝕜] H).moorePenroseInverse (E n)⟫_𝕜 = 1) →
      ∃ u : ℕ → H,
        (∀ n, ‖u n‖ = 1) ∧ (∀ n, R (n + 1) = residualUpdate (u n) (R n)) ∧
        (∀ n, E n = (R n).posSqrt (u n)) ∧ R = residualSeq (R 0) u ∧
        E = residualVec (R 0) u) ∧
    (∀ {R₀ : H →L[𝕜] H} {u : ℕ → H},
      0 ≤ R₀ → (∀ n, ‖u n‖ = 1) →
      (∀ n, residualSeq R₀ u n ≠ 0 → u n ∈ supportSubspace (residualSeq R₀ u n)) →
      (∀ n, residualVec R₀ u n ∈ (residualSeq R₀ u n).posSqrt.range) ∧
        (∀ n, residualSeq R₀ u n ≠ 0 →
          ⟪residualVec R₀ u n,
            (residualSeq R₀ u n : H →ₗ[𝕜] H).moorePenroseInverse (residualVec R₀ u n)⟫_𝕜 = 1)) :=
  ⟨fun hR ↦ inverse_problem_finiteDimensional_forward hR,
    fun hR₀ ↦ inverse_problem_finiteDimensional_converse hR₀⟩

end FiniteDimensionalInverseProblem

section FiniteDimensionalWitness

/-- Non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` jointly inhabiting
`inverse_problem_finiteDimensional`. -/
theorem exists_finiteDimensional_inverse_problem_witness :
    ∃ (R₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (u : ℕ → EuclideanSpace ℂ (Fin 2)),
      0 ≤ R₀ ∧ R₀ ≠ 0 ∧ (∀ n, ‖u n‖ = 1) ∧
      (∀ n, residualSeq R₀ u n ≠ 0 → u n ∈ supportSubspace (residualSeq R₀ u n)) ∧
      ⟪residualVec R₀ u 0,
        (residualSeq R₀ u 0 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)
          ).moorePenroseInverse (residualVec R₀ u 0)⟫_ℂ = 1 ∧
      ∀ k, residualSeq R₀ u (k + 1) = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let R₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  let u : ℕ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ e₀
  have hproj : IsStarProjection R₀ := InnerProductSpace.isStarProjection_rankOne_self he₀
  have hR₀ : 0 ≤ R₀ := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection hproj)
  have hR₀_e₀ : R₀ e₀ = e₀ := by
    simp [R₀, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he₀]
  have hR₀_ne : R₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖R₀ e₀‖ = 1 := by rw [hR₀_e₀, he₀]
    simp [h0] at h1
  have hE₀ : residualVec R₀ u 0 = e₀ := by
    rw [residualVec_def, residualSeq_zero, ContinuousLinearMap.posSqrt_of_isStarProjection hproj,
      hR₀_e₀]
  have htail : ∀ k, residualSeq R₀ u (k + 1) = 0 := fun k ↦ by
    induction k with
    | zero => rw [residualSeq_succ_eq_sub_rankOne hR₀ (fun _ ↦ he₀) 0, residualSeq_zero, hE₀,
        sub_self]
    | succ k ih =>
      rw [residualSeq_succ, ih, residualUpdate_eq_sub_rankOne (le_refl 0)]
      simp
  have hsupp : ∀ n, residualSeq R₀ u n ≠ 0 → u n ∈ supportSubspace (residualSeq R₀ u n) := by
    rintro (_ | k) hRn
    · rw [residualSeq_zero, supportSubspace_eq_topologicalClosure_range hR₀]
      exact Submodule.le_topologicalClosure _ ⟨e₀, hR₀_e₀⟩
    · exact absurd (htail k) hRn
  exact ⟨R₀, u, hR₀, hR₀_ne, fun _ ↦ he₀, hsupp,
    (inverse_problem_finiteDimensional_converse hR₀ (fun _ ↦ he₀) hsupp).2 0
      (by rwa [residualSeq_zero]),
    htail⟩

end FiniteDimensionalWitness

end Papers.arxiv_2512_00167
