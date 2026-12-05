module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Geetika Verma, Ram
   Narayan Mohapatra, "Robustness of infinite frames and Besselian structures",
   arXiv:2502.09862, https://arxiv.org/abs/2502.09862. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09862.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card

/-!
# Robustness of Infinite Frames Under Finite Erasures

Formalization of Section 4 (Theorem 4.1 through Corollary 4.6) of Mondal–Verma–Mohapatra,
*Robustness of infinite frames and Besselian structures* (`arXiv:2502.09862`), together with
rigorous counterexamples under standard Lean axioms showing why the exact-tail hypothesis is
necessary in Theorem 4.1 and why the standard Balan–Casazza–Heil–Landau excess differs from
universal expansion excess and `m`-erasure robustness.

## Main declarations

- `tailRestrictCLM`, `gammaOp`, `existsUnique_tail_coeff_of_isExactFrame`,
  `range_analysisCLM_eq_ker_gammaOp`: repaired Theorem 4.1 characterizing the range of the analysis
  operator as the kernel of `Γ_F` when the tail `{f_j}_{j ≥ m}` is exact.
- `counterexample_thm4_1_excess_two`: explicit `1`-erasure robust frame on `ℓ²(ℕ, ℂ)` whose tail
  is not exact and for which `range Θ_f ≠ ker Γ` for every 1-row expansion operator `Γ`.
- `linearIndependent_cols_of_range_eq_ker`: Proposition 4.2 on linear independence of any `m`
  columns of a nullspace-characterizing operator `Γ`.
- `isHilbertFrame_orthogonalProjection`, `isErasureRobust_orthogonalProjection`: Proposition 4.3
  on preservation of `m`-erasure robustness under orthogonal projections.
- `isErasureRobust_unitary_iff`: Theorem 4.4 on invariance of `m`-erasure robustness under
  unitary equivalences.
- `hasUniversalExpansionExcess_iff_isErasureRobust`, `hasUniversalExpansionExcess_iff_ordered`,
  `satisfiesMRC_and_isErasureRobust_of_hasUniversalExpansionExcess`: Proposition 4.5 and
  Corollary 4.6 relating universal expansion excess, MRC, and `m`-erasure robustness.
- `counterexample_standardExcess_one_not_erasureRobust`,
  `counterexample_erasureRobust_one_standardExcess_ne_one`: counterexamples separating standard
  frame excess `frameExcess` from `HasUniversalExpansionExcess` and `IsErasureRobust`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2502_09862

/-! ### Tail restriction and the operator `Γ_F` -/

section GammaOperator

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem memℓp_tail {m : ℕ} (α : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Memℓp (fun j : {j : ℕ // m ≤ j} ↦ α j.1) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hα : Summable (fun n : ℕ ↦ ‖α n‖ ^ (2 : ℝ)) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp α.2
    rwa [h2] at h
  exact hα.subtype (fun n ↦ m ≤ n)

variable (𝕜) in
private def tailRestrictLM (m : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2 where
  toFun α := ⟨fun j ↦ α j.1, memℓp_tail α⟩
  map_add' α β := by ext j; rfl
  map_smul' c α := by ext j; rfl

variable (𝕜) in
/-- Continuous linear restriction of an `ℓ²(ℕ)` sequence to the tail `{j : ℕ // m ≤ j}`. -/
def tailRestrictCLM (m : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2 :=
  (tailRestrictLM 𝕜 m).mkContinuous 1 fun α ↦ by
    rw [one_mul]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg α) ?_
    rw [h2]
    have hα : Summable (fun n : ℕ ↦ ‖α n‖ ^ (2 : ℝ)) := by
      have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp α.2
      rwa [h2] at h
    have hsub : Summable (fun j : {j : ℕ // m ≤ j} ↦ ‖α j.1‖ ^ (2 : ℝ)) :=
      hα.subtype (fun n ↦ m ≤ n)
    have htsum_eq : ‖α‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖α n‖ ^ (2 : ℝ) := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) α
      rwa [h2] at h
    rw [htsum_eq]
    refine hsub.tsum_le_of_sum_le fun s ↦ ?_
    have hmap : ∑ j ∈ s, ‖α j.1‖ ^ (2 : ℝ) =
        ∑ n ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, ‖α n‖ ^ (2 : ℝ) := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact hα.sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- Coordinate evaluation of `tailRestrictCLM`. -/
@[simp] theorem tailRestrictCLM_apply (m : ℕ) (α : lp (fun _ : ℕ ↦ 𝕜) 2)
    (j : {j : ℕ // m ≤ j}) :
    (tailRestrictCLM 𝕜 m α : {j : ℕ // m ≤ j} → 𝕜) j = α j.1 := by rfl

variable (𝕜) in
private def coordEvalCLM (n : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun α ↦ by
      change ‖α n‖ ≤ 1 * ‖α‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) α n)

private theorem coordEvalCLM_apply (n : ℕ) (α : lp (fun _ : ℕ ↦ 𝕜) 2) :
    coordEvalCLM 𝕜 n α = α n := by rfl

/-- Bounded linear operator `Γ_F : ℓ²(ℕ, 𝕜) →L[𝕜] (Fin m → 𝕜)` corresponding to the block matrix
`(I_m | -D^*)` determined by tail expansion coefficients `d`. -/
def gammaOp {m : ℕ} (d : Fin m → lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] (Fin m → 𝕜) :=
  ContinuousLinearMap.pi fun i : Fin m ↦
    coordEvalCLM 𝕜 i.1 - (innerSL 𝕜 (d i)).comp (tailRestrictCLM 𝕜 m)

/-- Inner-product evaluation formula for `gammaOp`. -/
theorem gammaOp_apply_inner {m : ℕ} (d : Fin m → lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2)
    (α : lp (fun _ : ℕ ↦ 𝕜) 2) (i : Fin m) :
    gammaOp d α i = α i.1 - ⟪d i, tailRestrictCLM 𝕜 m α⟫_𝕜 := by rfl

/-- Series evaluation formula for `gammaOp`. -/
@[simp] theorem gammaOp_apply {m : ℕ} (d : Fin m → lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2)
    (α : lp (fun _ : ℕ ↦ 𝕜) 2) (i : Fin m) :
    gammaOp d α i = α i.1 - ∑' j : {j : ℕ // m ≤ j}, starRingEnd 𝕜 (d i j) * α j.1 := by
  rw [gammaOp_apply_inner, lp.inner_eq_tsum]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- If the tail `{f j | m ≤ j}` is an exact frame, then each prefix vector `f i` (`i < m`) admits
a unique `ℓ²` coefficient sequence expanding `f i` in the tail. -/
theorem existsUnique_tail_coeff_of_isExactFrame [CompleteSpace H] {f : ℕ → H} {m : ℕ}
    (hex : IsExactFrame 𝕜 (fun j : {j : ℕ // m ≤ j} ↦ f j.1)) (i : Fin m) :
    ∃! d : lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2,
      HasSum (fun j : {j : ℕ // m ≤ j} ↦ d j • f j.1) (f i.1) := by
  obtain ⟨At, Bt, htail⟩ := isFrame_iff.mp (isExactFrame_iff.mp hex).1
  have hbij := isExactFrame_bijective_synthesisCLM htail hex
  obtain ⟨d, hd⟩ := hbij.2 (f i.1)
  refine ⟨d, ?_, ?_⟩
  · simpa [hd] using htail.isBesselFamily.hasSum_synthesisCLM d
  · intro d' hd'
    have hsyn : htail.isBesselFamily.synthesisCLM d' = f i.1 :=
      (htail.isBesselFamily.hasSum_synthesisCLM d').unique hd'
    exact hbij.1 (hsyn.trans hd.symm)

/-- When a Hilbert frame has an exact tail `{f j | m ≤ j}`, the range of its analysis operator
equals the kernel of the associated block operator `gammaOp d`. -/
theorem range_analysisCLM_eq_ker_gammaOp [CompleteSpace H] {f : ℕ → H} {A B : ℝ} {m : ℕ}
    (hf : IsHilbertFrame 𝕜 f A B)
    (hex : IsExactFrame 𝕜 (fun j : {j : ℕ // m ≤ j} ↦ f j.1))
    (d : Fin m → lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2)
    (hd : ∀ i : Fin m, HasSum (fun j : {j : ℕ // m ≤ j} ↦ d i j • f j.1) (f i.1)) :
    LinearMap.range (hf.isBesselFamily.analysisCLM : H →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) =
      LinearMap.ker (gammaOp d : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] (Fin m → 𝕜)) := by
  obtain ⟨At, Bt, htail⟩ := isFrame_iff.mp (isExactFrame_iff.mp hex).1
  have hsyn : ∀ i : Fin m, htail.isBesselFamily.synthesisCLM (d i) = f i.1 := fun i ↦
    (htail.isBesselFamily.hasSum_synthesisCLM (d i)).unique (hd i)
  have htail_an : ∀ x : H,
      htail.isBesselFamily.analysisCLM x = tailRestrictCLM 𝕜 m (hf.isBesselFamily.analysisCLM x) :=
    fun x ↦ by
      ext j
      rw [IsBesselFamily.analysisCLM_apply, tailRestrictCLM_apply, IsBesselFamily.analysisCLM_apply]
  ext α
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨x, rfl⟩
    ext i
    rw [gammaOp_apply_inner, Pi.zero_apply, sub_eq_zero]
    rw [IsBesselFamily.analysisCLM_apply, ← hsyn i, htail.isBesselFamily.inner_synthesisCLM_left,
      htail_an x]
  · intro hα
    have hbij := isExactFrame_bijective_analysisCLM htail hex
    obtain ⟨x, hx⟩ := hbij.2 (tailRestrictCLM 𝕜 m α)
    refine ⟨x, ?_⟩
    ext n
    by_cases hn : m ≤ n
    · have h1 : (htail.isBesselFamily.analysisCLM x : {j : ℕ // m ≤ j} → 𝕜) ⟨n, hn⟩ = α n := by
        simpa [tailRestrictCLM_apply] using
          congrArg (fun v : lp (fun _ : {j : ℕ // m ≤ j} ↦ 𝕜) 2 ↦ v ⟨n, hn⟩) hx
      simpa [IsBesselFamily.analysisCLM_apply] using h1
    · push Not at hn
      let i : Fin m := ⟨n, hn⟩
      have hi0 : gammaOp d α i = 0 := congrArg (fun v : Fin m → 𝕜 ↦ v i) hα
      rw [gammaOp_apply_inner, sub_eq_zero] at hi0
      change (hf.isBesselFamily.analysisCLM x : ℕ → 𝕜) i.1 = α i.1
      rw [IsBesselFamily.analysisCLM_apply, ← hsyn i,
        htail.isBesselFamily.inner_synthesisCLM_left, hx, ← hi0]

end GammaOperator

/-! ### Linear independence of columns, projections, and unitary invariance -/

section StructuralProperties

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If `f` is `m`-erasure robust and `range Θ_f = ker Γ`, then every `m` columns of `Γ` are
linearly independent. -/
theorem linearIndependent_cols_of_range_eq_ker {f : ℕ → H} {A B : ℝ} {m : ℕ}
    {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (hf : IsHilbertFrame 𝕜 f A B) (hrob : IsErasureRobust 𝕜 f m)
    (Γ : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] W)
    (hker : LinearMap.range (hf.isBesselFamily.analysisCLM : H →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) =
      LinearMap.ker Γ)
    (Λ : Finset ℕ) (hΛ : Λ.card = m) :
    LinearIndependent 𝕜 (fun i : Λ ↦ Γ (lp.single 2 i.1 (1 : 𝕜))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v : lp (fun _ : ℕ ↦ 𝕜) 2 := ∑ i : Λ, c i • lp.single 2 i.1 (1 : 𝕜)
  have hv_ker : v ∈ LinearMap.ker Γ := by
    rw [LinearMap.mem_ker]
    simpa [v, map_sum, map_smul] using hc
  rw [← hker, LinearMap.mem_range] at hv_ker
  obtain ⟨x, hx⟩ := hv_ker
  have hv_apply : ∀ n : ℕ,
      v n = ∑ i : Λ, c i * ((lp.single 2 i.1 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2) n) := fun n ↦ by
    change (coordEvalCLM 𝕜 n) v = _
    simp [v, map_sum, map_smul, coordEvalCLM_apply, smul_eq_mul]
  have hcompl_zero : ∀ j : {j : ℕ // j ∉ Λ}, ⟪f j.1, x⟫_𝕜 = 0 := by
    intro j
    have hj : (hf.isBesselFamily.analysisCLM x : ℕ → 𝕜) j.1 = v j.1 :=
      congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ u j.1) hx
    rw [IsBesselFamily.analysisCLM_apply] at hj
    rw [hj, hv_apply j.1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j.1 ≠ i.1 := fun heq ↦ j.2 (heq ▸ i.2)
    simp [lp.single_apply, hne]
  obtain ⟨Ac, Bc, hfc⟩ := isFrame_iff.mp ((isErasureRobust_iff.mp hrob).2 Λ hΛ)
  have hx0 : x = 0 := hfc.eq_zero_of_forall_inner_eq_zero hcompl_zero
  have hv0 : v = 0 := by simpa [hx0, map_zero] using hx.symm
  intro i
  have hi : v i.1 = 0 := by rw [hv0]; rfl
  rw [hv_apply i.1] at hi
  have hsum :
      ∑ k : Λ, c k * ((lp.single 2 k.1 (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2) i.1) = c i := by
    rw [Finset.sum_eq_single i]
    · simp [lp.single_apply]
    · intro k _ hki
      have hne : i.1 ≠ k.1 := fun heq ↦ hki (Subtype.ext heq.symm)
      simp [lp.single_apply, hne]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  rwa [hsum] at hi

/-- Orthogonal projection onto a closed subspace preserves Hilbert frame bounds. -/
theorem isHilbertFrame_orthogonalProjection {ι : Type*} {v : ι → H} {A B : ℝ}
    (hv : IsHilbertFrame 𝕜 v A B) (K : Submodule 𝕜 H) [CompleteSpace K] :
    IsHilbertFrame 𝕜 (fun i ↦ K.orthogonalProjectionOnto (v i)) A B := by
  rw [isHilbertFrame_iff] at hv ⊢
  refine ⟨hv.1, hv.2.1, fun y ↦ ?_⟩
  have hinner : ∀ i : ι, ⟪K.orthogonalProjectionOnto (v i), y⟫_𝕜 = ⟪v i, (y : H)⟫_𝕜 := fun i ↦ by
    change ⟪((K.orthogonalProjectionOnto (v i) : K) : H), (y : H)⟫_𝕜 = ⟪v i, (y : H)⟫_𝕜
    have horth : ⟪v i - (K.orthogonalProjectionOnto (v i) : H), (y : H)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' K _).mp (K.sub_starProjection_mem_orthogonal (v i)) (y : H) y.2
    rw [inner_sub_left, sub_eq_zero] at horth
    exact horth.symm
  simpa [hinner] using hv.2.2 (y : H)

/-- Orthogonal projection onto a closed subspace preserves `m`-erasure robustness. -/
theorem isErasureRobust_orthogonalProjection {f : ℕ → H} {m : ℕ}
    (hrob : IsErasureRobust 𝕜 f m) (K : Submodule 𝕜 H) [CompleteSpace K] :
    IsErasureRobust 𝕜 (fun i ↦ K.orthogonalProjectionOnto (f i)) m := by
  rw [isErasureRobust_iff] at hrob ⊢
  refine ⟨?_, fun Λ hΛ ↦ ?_⟩
  · obtain ⟨A, B, hf⟩ := isFrame_iff.mp hrob.1
    exact isFrame_of_isHilbertFrame (isHilbertFrame_orthogonalProjection hf K)
  · obtain ⟨A, B, hfc⟩ := isFrame_iff.mp (hrob.2 Λ hΛ)
    exact isFrame_of_isHilbertFrame (isHilbertFrame_orthogonalProjection hfc K)

/-- Unitary equivalences preserve and reflect `m`-erasure robustness. -/
theorem isErasureRobust_unitary_iff {f : ℕ → H} {m : ℕ} (U : H ≃ₗᵢ[𝕜] H) :
    IsErasureRobust 𝕜 f m ↔ IsErasureRobust 𝕜 (fun i ↦ U (f i)) m := by
  simp only [isErasureRobust_iff, isFrame_iff, isHilbertFrame_map_linearIsometryEquiv_iff]

end StructuralProperties

/-! ### Universal expansion excess, MRC, and erasure robustness -/

section ExcessCharacterization

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private theorem satisfiesMRC_of_forall_mem_closure_span {f : ℕ → H} (hf : IsFrame 𝕜 f)
    (Λ : Finset ℕ)
    (hcl : ∀ i ∈ Λ, f i ∈ closure (Submodule.span 𝕜 (f '' ((Λ : Set ℕ)ᶜ)) : Set H)) :
    SatisfiesMRC 𝕜 f Λ := by
  obtain ⟨A, B, hfb⟩ := isFrame_iff.mp hf
  rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
  intro x hx
  have hspan : (Submodule.span 𝕜 (f '' ((Λ : Set ℕ)ᶜ)) : Set H) ⊆ {z : H | ⟪z, x⟫_𝕜 = 0} := by
    intro v hv
    exact Submodule.span_induction (p := fun z _ ↦ ⟪z, x⟫_𝕜 = 0)
      (fun u hu ↦ hx u hu) (inner_zero_left x)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
  have hclosed : IsClosed {z : H | ⟪z, x⟫_𝕜 = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hcl_zero : ∀ v ∈ closure (Submodule.span 𝕜 (f '' ((Λ : Set ℕ)ᶜ)) : Set H),
      ⟪v, x⟫_𝕜 = 0 :=
    fun v hv ↦ closure_minimal hspan hclosed hv
  refine hfb.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_
  by_cases hj : j ∈ Λ
  · exact hcl_zero (f j) (hcl j hj)
  · exact hx (f j) ⟨j, hj, rfl⟩

/-- A Hilbert frame has universal expansion excess `m` if and only if it is `m`-erasure robust. -/
theorem hasUniversalExpansionExcess_iff_isErasureRobust {f : ℕ → H} {m : ℕ} :
    HasUniversalExpansionExcess 𝕜 f m ↔ IsErasureRobust 𝕜 f m := by
  constructor
  · intro h
    obtain ⟨hf, hexp⟩ := hasUniversalExpansionExcess_iff.mp h
    rw [isErasureRobust_iff_forall_satisfiesMRC]
    refine ⟨hf, fun Λ hΛ ↦ satisfiesMRC_of_forall_mem_closure_span hf Λ fun i hi ↦ ?_⟩
    obtain ⟨a, ha⟩ := hexp Λ hΛ i hi
    refine mem_closure_of_tendsto ha (Eventually.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2, rfl⟩)
  · intro hrob
    obtain ⟨hf, hcompl⟩ := isErasureRobust_iff.mp hrob
    rw [hasUniversalExpansionExcess_iff]
    refine ⟨hf, fun Λ hΛ i _ ↦ ?_⟩
    obtain ⟨Ac, Bc, hfc⟩ := isFrame_iff.mp (hcompl Λ hΛ)
    exact ⟨fun j ↦ ⟪hfc.dualFamily j, f i⟫_𝕜, hfc.hasSum_inner_dualFamily_smul (f i)⟩

/-- Universal expansion excess is equivalent to ordered partial-sum expansion in `{f j | j ∉ Λ}`
for every `m`-element erasure set `Λ`. -/
theorem hasUniversalExpansionExcess_iff_ordered {f : ℕ → H} {m : ℕ} :
    HasUniversalExpansionExcess 𝕜 f m ↔
      IsFrame 𝕜 f ∧ ∀ Λ : Finset ℕ, Λ.card = m → ∀ i ∈ Λ,
        ∃ a : ℕ → 𝕜,
          Tendsto (fun N ↦ ∑ j ∈ (Finset.range N).filter (· ∉ Λ), a j • f j) atTop (𝓝 (f i)) := by
  constructor
  · intro h
    obtain ⟨hf, hexp⟩ := hasUniversalExpansionExcess_iff.mp h
    refine ⟨hf, fun Λ hΛ i hi ↦ ?_⟩
    obtain ⟨a, ha⟩ := hexp Λ hΛ i hi
    let a' : ℕ → 𝕜 := fun j ↦ if hj : j ∉ Λ then a ⟨j, hj⟩ else 0
    have hsub : HasSum (fun j : ℕ ↦ if j ∉ Λ then a' j • f j else 0) (f i) := by
      have hsupp : Function.support (fun j : ℕ ↦ if j ∉ Λ then a' j • f j else 0) ⊆
          (Λ : Set ℕ)ᶜ := by
        intro j hj
        simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe] at hj ⊢
        intro hmem
        exact hj (by simp [hmem])
      rw [← hasSum_subtype_iff_of_support_subset hsupp]
      refine ha.congr_fun fun j ↦ ?_
      simp [a', j.2]
    refine ⟨a', ?_⟩
    have ht := hsub.tendsto_sum_nat
    refine ht.congr fun N ↦ ?_
    simp [Finset.sum_filter]
  · rintro ⟨hf, hord⟩
    rw [hasUniversalExpansionExcess_iff_isErasureRobust, isErasureRobust_iff_forall_satisfiesMRC]
    refine ⟨hf, fun Λ hΛ ↦ satisfiesMRC_of_forall_mem_closure_span hf Λ fun i hi ↦ ?_⟩
    obtain ⟨a, ha⟩ := hord Λ hΛ i hi
    refine mem_closure_of_tendsto ha (Eventually.of_forall fun N ↦ ?_)
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)

/-- A frame with universal expansion excess `m` satisfies MRC for every `m`-element erasure set and
is `m`-erasure robust. -/
theorem satisfiesMRC_and_isErasureRobust_of_hasUniversalExpansionExcess {f : ℕ → H} {m : ℕ}
    (h : HasUniversalExpansionExcess 𝕜 f m) :
    (∀ Λ : Finset ℕ, Λ.card = m → SatisfiesMRC 𝕜 f Λ) ∧ IsErasureRobust 𝕜 f m := by
  have hrob : IsErasureRobust 𝕜 f m := hasUniversalExpansionExcess_iff_isErasureRobust.mp h
  exact ⟨(isErasureRobust_iff_forall_satisfiesMRC.mp hrob).2, hrob⟩

end ExcessCharacterization

/-! ### Explicit counterexamples on `ℓ²(ℕ, ℂ)` -/

section Counterexamples

private theorem lp_inner_single_one (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪lp.single 2 k (1 : ℂ), x⟫_ℂ = x k := by
  simpa using lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℕ ↦ ℂ) k (1 : ℂ) x

private theorem lp_norm_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at h
  simpa [Real.rpow_two] using h

private theorem lp_summable_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.2
  rw [h2] at h
  simpa [Real.rpow_two] using h

private theorem memℓp_geom (r : ℂ) (hr : ‖r‖ < 1) :
    Memℓp (fun k : ℕ ↦ r ^ (k + 1)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hlt : ‖r‖ ^ 2 < 1 := by nlinarith [norm_nonneg r]
  have hgeom : Summable (fun k : ℕ ↦ ‖r‖ ^ 2 * (‖r‖ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hlt).mul_left (‖r‖ ^ 2)
  refine hgeom.congr fun k ↦ ?_
  rw [Real.rpow_two, norm_pow]
  ring

private def geomVec (r : ℂ) (hr : ‖r‖ < 1) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ r ^ (k + 1), memℓp_geom r hr⟩

private theorem norm_inv_two_lt_one : ‖(2 : ℂ)⁻¹‖ < 1 := by norm_num
private theorem norm_inv_three_lt_one : ‖(3 : ℂ)⁻¹‖ < 1 := by norm_num

private def exFrameTwo : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => geomVec (2 : ℂ)⁻¹ norm_inv_two_lt_one
  | 1 => geomVec (3 : ℂ)⁻¹ norm_inv_three_lt_one
  | k + 2 => lp.single 2 k (1 : ℂ)

private theorem isHilbertFrame_exFrameTwo :
    IsHilbertFrame ℂ exFrameTwo 1
      (1 + ‖geomVec (2 : ℂ)⁻¹ norm_inv_two_lt_one‖ ^ 2 +
        ‖geomVec (3 : ℂ)⁻¹ norm_inv_three_lt_one‖ ^ 2) := by
  set v₂ := geomVec (2 : ℂ)⁻¹ norm_inv_two_lt_one
  set v₃ := geomVec (3 : ℂ)⁻¹ norm_inv_three_lt_one
  rw [isHilbertFrame_iff]
  refine ⟨zero_lt_one, by nlinarith [sq_nonneg ‖v₂‖, sq_nonneg ‖v₃‖], fun x ↦ ?_⟩
  have hshift : Summable (fun k : ℕ ↦ ‖⟪exFrameTwo (k + 2), x⟫_ℂ‖ ^ 2) := by
    refine (lp_summable_norm_sq x).congr fun k ↦ ?_
    simp [exFrameTwo, lp_inner_single_one]
  have hsum : Summable (fun n : ℕ ↦ ‖⟪exFrameTwo n, x⟫_ℂ‖ ^ 2) :=
    (summable_nat_add_iff 2).mp hshift
  have htsum : ∑' n : ℕ, ‖⟪exFrameTwo n, x⟫_ℂ‖ ^ 2 =
      ‖⟪v₂, x⟫_ℂ‖ ^ 2 + ‖⟪v₃, x⟫_ℂ‖ ^ 2 + ‖x‖ ^ 2 := by
    have hsplit := hsum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    have h0 : exFrameTwo 0 = v₂ := rfl
    have h1 : exFrameTwo 1 = v₃ := rfl
    rw [h0, h1] at hsplit
    have htail : ∑' k : ℕ, ‖⟪exFrameTwo (k + 2), x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      simp [exFrameTwo, lp_inner_single_one]
    linarith [hsplit, htail]
  refine ⟨hsum, ?_, ?_⟩
  · rw [htsum, one_mul]
    nlinarith [sq_nonneg ‖⟪v₂, x⟫_ℂ‖, sq_nonneg ‖⟪v₃, x⟫_ℂ‖]
  · rw [htsum]
    have h2 : ‖⟪v₂, x⟫_ℂ‖ ^ 2 ≤ ‖v₂‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖⟪v₂, x⟫_ℂ‖ ^ 2 ≤ (‖v₂‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v₂ x) 2
        _ = ‖v₂‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
    have h3 : ‖⟪v₃, x⟫_ℂ‖ ^ 2 ≤ ‖v₃‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖⟪v₃, x⟫_ℂ‖ ^ 2 ≤ (‖v₃‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v₃ x) 2
        _ = ‖v₃‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
    nlinarith

private theorem isErasureRobust_exFrameTwo_one : IsErasureRobust ℂ exFrameTwo 1 := by
  rw [isErasureRobust_iff_forall_satisfiesMRC]
  refine ⟨isFrame_of_isHilbertFrame isHilbertFrame_exFrameTwo, fun Λ hΛ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Finset.card_eq_one.mp hΛ
  rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
  intro x hx
  have hsingle : ∀ k : ℕ, k + 2 ≠ n → x k = 0 := fun k hk ↦ by
    have h0 : ⟪exFrameTwo (k + 2), x⟫_ℂ = 0 :=
      hx (exFrameTwo (k + 2)) ⟨k + 2, by simp [hk], rfl⟩
    simpa [exFrameTwo, lp_inner_single_one] using h0
  ext k
  match n with
  | 0 => exact hsingle k (by omega)
  | 1 => exact hsingle k (by omega)
  | m + 2 =>
    by_cases hkm : k = m
    · subst hkm
      have hv0 : ⟪exFrameTwo 0, x⟫_ℂ = 0 := hx (exFrameTwo 0) ⟨0, by simp, rfl⟩
      rw [exFrameTwo, lp.inner_eq_tsum] at hv0
      have hterm : ∑' j : ℕ, ⟪(geomVec (2 : ℂ)⁻¹ norm_inv_two_lt_one : ℕ → ℂ) j, x j⟫_ℂ =
          ⟪(geomVec (2 : ℂ)⁻¹ norm_inv_two_lt_one : ℕ → ℂ) k, x k⟫_ℂ := by
        refine tsum_eq_single k fun j hjk ↦ ?_
        have hxj : x j = 0 := hsingle j (by omega)
        simp [hxj]
      rw [hterm, RCLike.inner_apply] at hv0
      have hne : starRingEnd ℂ ((2 : ℂ)⁻¹ ^ (k + 1)) ≠ 0 := by simp
      exact (mul_eq_zero.mp hv0).resolve_right hne
    · exact hsingle k (by omega)

private theorem not_isExactFrame_exFrameTwo_tail :
    ¬ IsExactFrame ℂ (fun j : {j : ℕ // 1 ≤ j} ↦ exFrameTwo j.1) := by
  intro hex
  have hnot := (isExactFrame_iff.mp hex).2 ⟨1, le_refl 1⟩
  apply hnot
  rw [dense_span_iff_forall_inner_eq_zero]
  intro x hx
  ext k
  have hne : (⟨k + 2, by omega⟩ : {j : ℕ // 1 ≤ j}) ≠ ⟨1, le_refl 1⟩ := by
    intro h
    have hval : k + 2 = 1 := congrArg Subtype.val h
    omega
  have h0 : ⟪exFrameTwo (k + 2), x⟫_ℂ = 0 :=
    hx (exFrameTwo (k + 2)) ⟨⟨k + 2, by omega⟩, hne, rfl⟩
  simpa [exFrameTwo, lp_inner_single_one] using h0

private theorem exists_tail_expansion_exFrameTwo :
    ∃ d : lp (fun _ : {j : ℕ // 1 ≤ j} ↦ ℂ) 2,
      HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ d j • exFrameTwo j.1) (exFrameTwo 0) := by
  let v₂ := geomVec (2 : ℂ)⁻¹ norm_inv_two_lt_one
  let dFun : {j : ℕ // 1 ≤ j} → ℂ := fun j ↦
    match j.1 with
    | 0 => 0
    | 1 => 0
    | k + 2 => v₂ k
  have hd_mem : Memℓp dFun 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
    have hcomp : Summable (fun n : ℕ ↦ ‖(match n with | 0 => (0 : ℂ) | 1 => 0 | k + 2 => v₂ k)‖ ^
        (2 : ℝ)) := by
      rw [← summable_nat_add_iff 2]
      have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp v₂.2
      rwa [h2] at h
    exact hcomp.subtype (fun n ↦ 1 ≤ n)
  let d : lp (fun _ : {j : ℕ // 1 ≤ j} ↦ ℂ) 2 := ⟨dFun, hd_mem⟩
  refine ⟨d, ?_⟩
  have hsingle : HasSum (fun k : ℕ ↦ lp.single 2 k (v₂ k)) v₂ :=
    lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) v₂
  have hsmul : HasSum (fun k : ℕ ↦ v₂ k • lp.single 2 k (1 : ℂ)) v₂ := by
    refine hsingle.congr_fun fun k ↦ ?_
    ext j
    by_cases h : j = k <;> simp [lp.single_apply, h]
  let emb : ℕ ↪ {j : ℕ // 1 ≤ j} :=
    ⟨fun k ↦ ⟨k + 2, by omega⟩, fun _ _ h ↦ by cases h; rfl⟩
  have hrange : ∀ j : {j : ℕ // 1 ≤ j}, j ∉ Set.range emb → d j • exFrameTwo j.1 = 0 := by
    rintro ⟨n, hn⟩ hmem
    match n with
    | 0 => omega
    | 1 => simp [d, dFun]
    | k + 2 => exact absurd ⟨k, rfl⟩ hmem
  have hhas : HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ d j • exFrameTwo j.1) v₂ := by
    rw [← Function.Injective.hasSum_iff emb.injective hrange]
    exact hsmul
  exact hhas

/-- Counterexample showing that `1`-erasure robustness does not imply exactness of the tail
`{f j | 1 ≤ j}` and that the range of the analysis operator need not equal the kernel of any
1-row operator `gammaOp d` constructed from a tail expansion of `f 0`. -/
theorem counterexample_thm4_1_excess_two :
    ∃ (f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (A B : ℝ) (hf : IsHilbertFrame ℂ f A B),
      IsErasureRobust ℂ f 1 ∧
      ¬ IsExactFrame ℂ (fun j : {j : ℕ // 1 ≤ j} ↦ f j.1) ∧
      (∃ d : lp (fun _ : {j : ℕ // 1 ≤ j} ↦ ℂ) 2,
        HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ d j • f j.1) (f 0)) ∧
      (∀ d : lp (fun _ : {j : ℕ // 1 ≤ j} ↦ ℂ) 2,
        HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ d j • f j.1) (f 0) →
          LinearMap.range
            (hf.isBesselFamily.analysisCLM :
              lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠
          LinearMap.ker
            (gammaOp (fun _ : Fin 1 ↦ d) :
              lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] (Fin 1 → ℂ))) := by
  refine ⟨exFrameTwo, 1,
    1 + ‖geomVec (2 : ℂ)⁻¹ norm_inv_two_lt_one‖ ^ 2 +
      ‖geomVec (3 : ℂ)⁻¹ norm_inv_three_lt_one‖ ^ 2,
    isHilbertFrame_exFrameTwo, isErasureRobust_exFrameTwo_one,
    not_isExactFrame_exFrameTwo_tail, exists_tail_expansion_exFrameTwo, fun d _ heq ↦ ?_⟩
  let g : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] (Fin 1 → ℂ) := (gammaOp (fun _ : Fin 1 ↦ d) : _)
  let u₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let u₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  have hker_not_range : ∀ α : lp (fun _ : ℕ ↦ ℂ) 2,
      α ≠ 0 → (∀ k : ℕ, α (k + 2) = 0) → α ∈ LinearMap.ker g → False := by
    intro α hα0 htail hker
    rw [← heq, LinearMap.mem_range] at hker
    obtain ⟨x, hx⟩ := hker
    have hx0 : x = 0 := by
      ext k
      have hk : (isHilbertFrame_exFrameTwo.isBesselFamily.analysisCLM x : ℕ → ℂ) (k + 2) =
          α (k + 2) := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v (k + 2)) hx
      rw [IsBesselFamily.analysisCLM_apply, exFrameTwo, lp_inner_single_one, htail k] at hk
      exact hk
    apply hα0
    simpa [hx0, map_zero] using hx.symm
  by_cases h1 : g u₁ 0 = 0
  · refine hker_not_range u₁ ?_ (fun k ↦ ?_) ?_
    · intro h0
      have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 1) h0
      simp [u₁, lp.single_apply] at this
    · simp [u₁, lp.single_apply]
    · rw [LinearMap.mem_ker]
      ext i
      fin_cases i
      exact h1
  · let α : lp (fun _ : ℕ ↦ ℂ) 2 := (g u₁ 0) • u₀ - (g u₀ 0) • u₁
    refine hker_not_range α ?_ (fun k ↦ ?_) ?_
    · intro h0
      have h0' : coordEvalCLM ℂ 0 α = 0 := by rw [h0, map_zero]
      exact h1 (by simpa [α, map_sub, map_smul, coordEvalCLM_apply, u₀, u₁, lp.single_apply]
        using h0')
    · change coordEvalCLM ℂ (k + 2) α = 0
      simp [α, map_sub, map_smul, coordEvalCLM_apply, u₀, u₁, lp.single_apply]
    · rw [LinearMap.mem_ker]
      ext i
      fin_cases i
      simp [α, map_sub, map_smul, mul_comm]

private def dupFirstFrame : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => lp.single 2 0 (1 : ℂ)
  | n + 1 => lp.single 2 n (1 : ℂ)

private theorem isHilbertFrame_dupFirstFrame : IsHilbertFrame ℂ dupFirstFrame 1 2 := by
  rw [isHilbertFrame_iff]
  refine ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  have hshift : Summable (fun n : ℕ ↦ ‖⟪dupFirstFrame (n + 1), x⟫_ℂ‖ ^ 2) := by
    refine (lp_summable_norm_sq x).congr fun n ↦ ?_
    simp [dupFirstFrame, lp_inner_single_one]
  have hsum : Summable (fun n : ℕ ↦ ‖⟪dupFirstFrame n, x⟫_ℂ‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hshift
  have htsum : ∑' n : ℕ, ‖⟪dupFirstFrame n, x⟫_ℂ‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x‖ ^ 2 := by
    have hsplit := hsum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    have h0 : ‖⟪dupFirstFrame 0, x⟫_ℂ‖ ^ 2 = ‖x 0‖ ^ 2 := by
      simp [dupFirstFrame, lp_inner_single_one]
    have htail : ∑' n : ℕ, ‖⟪dupFirstFrame (n + 1), x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      simp [dupFirstFrame, lp_inner_single_one]
    linarith [hsplit, h0, htail]
  have h0le : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine ⟨hsum, ?_, ?_⟩
  · rw [htsum, one_mul]; linarith [sq_nonneg ‖x 0‖]
  · rw [htsum]; linarith

/-- An orthonormal basis with one duplicated vector has standard frame excess `1`, yet is neither
`1`-erasure robust nor of universal expansion excess `1`. -/
theorem counterexample_standardExcess_one_not_erasureRobust :
    ∃ f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsFrame ℂ f ∧ frameExcess ℂ f = 1 ∧
      ¬ IsErasureRobust ℂ f 1 ∧ ¬ HasUniversalExpansionExcess ℂ f 1 := by
  have hnot_mem : ∀ (α : Set ℕ),
      Dense (Submodule.span ℂ (dupFirstFrame '' αᶜ) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) →
      ∀ k : ℕ, 1 ≤ k → k + 1 ∉ α := by
    intro α hα k hk hmem
    rw [dense_span_iff_forall_inner_eq_zero] at hα
    let x : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k (1 : ℂ)
    have hx0 : x = 0 := hα x fun v hv ↦ by
      rcases hv with ⟨j, hj, rfl⟩
      have hne : j ≠ k + 1 := fun heq ↦ hj (heq ▸ hmem)
      match j with
      | 0 =>
        rw [dupFirstFrame, lp_inner_single_one]
        simp [x, lp.single_apply, show (0 : ℕ) ≠ k by omega]
      | n + 1 =>
        rw [dupFirstFrame, lp_inner_single_one]
        simp [x, lp.single_apply, show n ≠ k by omega]
    have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v k) hx0
    simp [x, lp.single_apply] at this
  have hnot_rob : ¬ IsErasureRobust ℂ dupFirstFrame 1 := fun hrob ↦ by
    have hmrc := (isErasureRobust_iff_forall_satisfiesMRC.mp hrob).2 {2} (by simp)
    exact hnot_mem ({2} : Set ℕ) (by simpa [satisfiesMRC_iff] using hmrc) 1 (le_refl 1) (by simp)
  refine ⟨dupFirstFrame, isFrame_of_isHilbertFrame isHilbertFrame_dupFirstFrame, ?_, hnot_rob,
    fun h ↦ hnot_rob (hasUniversalExpansionExcess_iff_isErasureRobust.mp h)⟩
  apply le_antisymm
  · rw [frameExcess_def]
    refine iSup₂_le fun α hα ↦ ?_
    rw [Set.encard_le_one_iff_subsingleton]
    have hnot01 : ¬ (0 ∈ α ∧ 1 ∈ α) := by
      rintro ⟨h0, h1⟩
      let x : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
      have hx0 : x = 0 := (dense_span_iff_forall_inner_eq_zero _).mp hα x fun v hv ↦ by
        rcases hv with ⟨j, hj, rfl⟩
        match j with
        | 0 => exact absurd h0 hj
        | 1 => exact absurd h1 hj
        | n + 2 => rw [dupFirstFrame, lp_inner_single_one]; simp [x, lp.single_apply]
      have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) hx0
      simp [x, lp.single_apply] at this
    intro a ha b hb
    have h01 : ∀ n ∈ α, n = 0 ∨ n = 1 := fun n hn ↦ by
      match n with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | k + 2 => exact absurd hn (hnot_mem α hα (k + 1) (by omega))
    rcases h01 a ha with rfl | rfl <;> rcases h01 b hb with rfl | rfl
    · rfl
    · exact absurd ⟨ha, hb⟩ hnot01
    · exact absurd ⟨hb, ha⟩ hnot01
    · rfl
  · rw [frameExcess_def]
    have hdense : Dense (Submodule.span ℂ (dupFirstFrame '' ({0} : Set ℕ)ᶜ) :
        Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
      rw [dense_span_iff_forall_inner_eq_zero]
      intro x hx
      ext k
      have h0 : ⟪dupFirstFrame (k + 1), x⟫_ℂ = 0 :=
        hx (dupFirstFrame (k + 1)) ⟨k + 1, by simp, rfl⟩
      simpa [dupFirstFrame, lp_inner_single_one] using h0
    calc (1 : ℕ∞) = ({0} : Set ℕ).encard := by simp
      _ ≤ ⨆ (α : Set ℕ) (_ : Dense (Submodule.span ℂ (dupFirstFrame '' αᶜ) :
            Set (lp (fun _ : ℕ ↦ ℂ) 2))), α.encard :=
          le_iSup₂ (f := fun (α : Set ℕ)
            (_ : Dense (Submodule.span ℂ (dupFirstFrame '' αᶜ) :
              Set (lp (fun _ : ℕ ↦ ℂ) 2))) ↦ α.encard) ({0} : Set ℕ) hdense

/-- A `1`-erasure robust frame can have standard frame excess strictly greater than `1`. -/
theorem counterexample_erasureRobust_one_standardExcess_ne_one :
    ∃ f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      IsErasureRobust ℂ f 1 ∧ HasUniversalExpansionExcess ℂ f 1 ∧
      2 ≤ frameExcess ℂ f ∧ frameExcess ℂ f ≠ 1 := by
  have hge2 : (2 : ℕ∞) ≤ frameExcess ℂ exFrameTwo := by
    rw [frameExcess_def]
    have hdense : Dense (Submodule.span ℂ (exFrameTwo '' ({0, 1} : Set ℕ)ᶜ) :
        Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
      rw [dense_span_iff_forall_inner_eq_zero]
      intro x hx
      ext k
      have h0 : ⟪exFrameTwo (k + 2), x⟫_ℂ = 0 :=
        hx (exFrameTwo (k + 2)) ⟨k + 2, by simp, rfl⟩
      simpa [exFrameTwo, lp_inner_single_one] using h0
    have hcard : ({0, 1} : Set ℕ).encard = 2 := by
      rw [Set.encard_pair (by decide : (0 : ℕ) ≠ 1)]
    calc (2 : ℕ∞) = ({0, 1} : Set ℕ).encard := hcard.symm
      _ ≤ ⨆ (α : Set ℕ) (_ : Dense (Submodule.span ℂ (exFrameTwo '' αᶜ) :
            Set (lp (fun _ : ℕ ↦ ℂ) 2))), α.encard :=
          le_iSup₂ (f := fun (α : Set ℕ)
            (_ : Dense (Submodule.span ℂ (exFrameTwo '' αᶜ) :
              Set (lp (fun _ : ℕ ↦ ℂ) 2))) ↦ α.encard) ({0, 1} : Set ℕ) hdense
  refine ⟨exFrameTwo, isErasureRobust_exFrameTwo_one,
    hasUniversalExpansionExcess_iff_isErasureRobust.mpr isErasureRobust_exFrameTwo_one,
    hge2, fun h1 ↦ ?_⟩
  rw [h1] at hge2
  exact absurd hge2 (by decide)

end Counterexamples

end Papers.arxiv_2502_09862
