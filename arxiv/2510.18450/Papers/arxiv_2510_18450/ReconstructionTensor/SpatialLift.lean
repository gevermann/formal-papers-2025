module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.ReconstructionTensor.MomentExtension
public import Papers.arxiv_2510_18450.ReconstructionTensor.SpatialMRTInversion

/-!
# Constructive Parity-Sum Lifting and Time-Moment Recursion for MLRT Inversion

This module implements constructive partial-sphere parity-sum hyperplane continuation, trace-free
parity-operator inversion, and strong-recursive time-moment recovery for `Theorem \ref{rec_mt}`
(`arXiv:2510.18450`, `3 ≤ n`, `2 ≤ m`, `c = 1`, `JOpSub n 1 hm (f tx) = 0`) under standard Lean
axioms:

- `paritySumCLM`, `traceFreeSymSubmodule`, `parityOp`, `parityOp_injective`, `reconBFromParity`:
  parity-sum spatial slice operator and constructive algebraic inversion from the even/odd spatial
  parity slices `paritySumCLM n m 0` and `paritySumCLM n m 1`.
- `reconParityHyperplaneFourier`, `reconParityHyperplaneFullFourier`,
  `reconParityHyperplaneData`, `reconParityTopMRT`, `reconParityTensor`: constructive hyperplane
  analytic continuation and spherical spatial MRT inversion recovering `paritySumCLM n m d (B x)`
  for `d ∈ {0, 1}` from partial-sphere moment integrals (`reconParityTensor_eq`).
- `reconTimeMomentTensor`: strong-recursive recovery of `timeMomentTensor r f` for all `r : ℕ`
  from partial-sphere `mlrt 1 m k f` data (`reconTimeMomentTensor_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section ParitySumInversion

private noncomputable def symProdDeltaPowCLM_s (n : ℕ) :
    ∀ (q m : ℕ), ((SpaceVec n) [×m]→L[ℝ] ℂ) →L[ℂ] ((SpaceVec n) [×(m + 2 * q)]→L[ℝ] ℂ)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | q + 1, m => (symProdCLM (m + 2 * q) (euclideanDelta n)).comp (symProdDeltaPowCLM_s n q m)

private lemma symProdDeltaPowCLM_s_apply (n : ℕ) :
    ∀ (q m : ℕ) (u : (SpaceVec n) [×m]→L[ℝ] ℂ),
      symProdDeltaPowCLM_s n q m u = symProdDeltaPow n q u
  | 0, _, _ => by simp [symProdDeltaPowCLM_s]
  | q + 1, m, u => by
    rw [symProdDeltaPowCLM_s, ContinuousLinearMap.comp_apply, symProdCLM_apply,
      symProdDeltaPowCLM_s_apply n q m u, symProdDeltaPow_succ, symProdDelta_def]

/-- Constructive parity-sum spatial slice operator at `c = 1` mapping a spacetime `m`-tensor
to the spatial `(m - d)`-tensor
`∑ j, C(m, (m - d) - 2j) • (i_δ^j (spacetimeToSpatialSlice ((m - d) - 2j) T))`. -/
def paritySumCLM (n m d : ℕ) (hd : d ≤ m) :
    ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℂ] ((SpaceVec n) [×(m - d)]→L[ℝ] ℂ) :=
  ∑ j : Fin ((m - d) / 2 + 1), (Nat.choose m ((m - d) - 2 * j.1) : ℂ) •
    ((domDomCongrCLM (finCongr (by omega : (m - d) - 2 * j.1 + 2 * j.1 = m - d))).comp
      ((symProdDeltaPowCLM_s n j.1 ((m - d) - 2 * j.1)).comp
        (spacetimeToSpatialSliceCLM n m ((m - d) - 2 * j.1) (by omega))))

@[simp]
theorem paritySumCLM_apply (n m d : ℕ) (hd : d ≤ m) (T : (Spacetime n) [×m]→L[ℝ] ℂ) :
    paritySumCLM n m d hd T =
      ∑ j : Fin ((m - d) / 2 + 1), (Nat.choose m ((m - d) - 2 * j.1) : ℂ) •
        (symProdDeltaPow n j.1
          (spacetimeToSpatialSlice ((m - d) - 2 * j.1) (by omega) T)).domDomCongr
            (finCongr (by omega : (m - d) - 2 * j.1 + 2 * j.1 = m - d)) := by
  simp only [paritySumCLM, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    domDomCongrCLM_apply, symProdDeltaPowCLM_s_apply, spacetimeToSpatialSliceCLM_apply]

private lemma paritySumCLM_apply_norm_one {n m d : ℕ} (hd : d ≤ m)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) {w : SpaceVec n} (hw : ‖w‖ = 1) :
    paritySumCLM n m d hd T (fun _ ↦ w) =
      ∑ j : Fin ((m - d) / 2 + 1), (Nat.choose m ((m - d) - 2 * j.1) : ℂ) *
        spacetimeToSpatialSlice ((m - d) - 2 * j.1) (by omega) T (fun _ ↦ w) := by
  rw [paritySumCLM_apply, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg ((Nat.choose m ((m - d) - 2 * j.1) : ℂ) * ·)
    (symProdDeltaPow_apply_of_norm_one j.1 _ hw)

/-- `paritySumCLM` maps symmetric spacetime `m`-tensors into symmetric spatial
`(m - d)`-tensors. -/
theorem paritySumCLM_mem_symmetricTensorSpace {n m d : ℕ} (hd : d ≤ m)
    {T : (Spacetime n) [×m]→L[ℝ] ℂ} (hT : T ∈ SymmetricTensorSpace (Spacetime n) m) :
    paritySumCLM n m d hd T ∈ SymmetricTensorSpace (SpaceVec n) (m - d) := by
  rw [paritySumCLM_apply]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact domDomCongr_mem_symmetricTensorSpace _
    (symProdDeltaPow_mem_symmetricTensorSpace n j.1
      (spacetimeToSpatialSlice_mem_symmetricTensorSpace (by omega) hT))

/-- Submodule of trace-free (`JOpSub n 1 hm T = 0`) symmetric spacetime `m`-tensors. -/
def traceFreeSymSubmodule (n m : ℕ) (hm : 2 ≤ m) :
    Submodule ℂ ((Spacetime n) [×m]→L[ℝ] ℂ) :=
  LinearMap.ker (JOpSubCLM n 1 hm).toLinearMap ⊓ SymmetricTensorSpace (Spacetime n) m

@[simp]
theorem mem_traceFreeSymSubmodule_iff (n m : ℕ) (hm : 2 ≤ m)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) :
    T ∈ traceFreeSymSubmodule n m hm ↔
      JOpSub n 1 hm T = 0 ∧ T ∈ SymmetricTensorSpace (Spacetime n) m := by
  simp [traceFreeSymSubmodule, LinearMap.mem_ker]

/-- Linear map sending a trace-free symmetric spacetime `m`-tensor `T` (`2 ≤ m`) to the pair of
its even and odd spatial parity sums `(paritySumCLM n m 0 T, paritySumCLM n m 1 T)`. -/
def parityOp (n m : ℕ) (hm : 2 ≤ m) :
    ↥(traceFreeSymSubmodule n m hm) →ₗ[ℂ]
      (((SpaceVec n) [×m]→L[ℝ] ℂ) × ((SpaceVec n) [×(m - 1)]→L[ℝ] ℂ)) :=
  ((paritySumCLM n m 0 (Nat.zero_le m)).toLinearMap.prod
    (paritySumCLM n m 1 (by omega)).toLinearMap).comp (traceFreeSymSubmodule n m hm).subtype

@[simp]
theorem parityOp_apply (n m : ℕ) (hm : 2 ≤ m) (T : ↥(traceFreeSymSubmodule n m hm)) :
    parityOp n m hm T =
      (paritySumCLM n m 0 (Nat.zero_le m) T.1, paritySumCLM n m 1 (by omega) T.1) := by
  rfl

/-- Injectivity of `parityOp` on trace-free symmetric spacetime `m`-tensors (`2 ≤ m`, `c = 1`). -/
theorem parityOp_injective (n m : ℕ) (hm : 2 ≤ m) : Function.Injective (parityOp n m hm) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨T, hT⟩ h0
  ext1
  obtain ⟨hJT, hTsym⟩ := (mem_traceFreeSymSubmodule_iff n m hm T).mp hT
  have h00 : paritySumCLM n m 0 (Nat.zero_le m) T = 0 := congrArg Prod.fst h0
  have h01 : paritySumCLM n m 1 (by omega) T = 0 := congrArg Prod.snd h0
  have hkill : ∀ (d : ℕ) (hd : d ≤ m), paritySumCLM n m d hd T = 0 →
      ∀ j : Fin ((m - d) / 2 + 1),
        spacetimeToSpatialSlice ((m - d) - 2 * j.1) (by omega) T = 0 := fun d hd hsum j ↦ by
    rw [paritySumCLM_apply] at hsum
    have ha_pos : ∀ j' : Fin ((m - d) / 2 + 1),
        (0 : ℝ) < (Nat.choose m ((m - d) - 2 * j'.1) : ℝ) := fun j' ↦ by
      exact_mod_cast Nat.choose_pos (by omega)
    have hsum' : (∑ j' : Fin ((m - d) / 2 + 1),
          ((Nat.choose m ((m - d) - 2 * j'.1) : ℝ) : ℂ) •
            (symProdDeltaPow n j'.1
              (spacetimeToSpatialSlice ((m - d) - 2 * j'.1) (by omega) T)).domDomCongr
                (finCongr (by omega : (m - d) - 2 * j'.1 + 2 * j'.1 = m - d))) = 0 := by
      simpa using hsum
    exact spacetimeToSpatialSlice_eq_zero_of_sum_symProdDeltaPow_eq_zero hm (by omega : m - d ≤ m)
      one_ne_zero hTsym hJT (fun j' ↦ (Nat.choose m ((m - d) - 2 * j'.1) : ℝ))
      (fun j' ↦ (ha_pos j').le) hsum' j (ha_pos j)
  refine eq_zero_of_forall_spacetimeToSpatialSlice_eq_zero hTsym fun l hl ↦ ?_
  by_cases hmod : (m - l) % 2 = 0
  · let j : Fin ((m - 0) / 2 + 1) := ⟨(m - l) / 2, by omega⟩
    have hle : l = (m - 0) - 2 * j.1 := by dsimp only [j]; omega
    rw [← spacetimeToSpatialSlice_domDomCongr (by omega) hl hle T,
      hkill 0 (Nat.zero_le m) h00 j, ← domDomCongrCLM_apply, map_zero]
  · let j : Fin ((m - 1) / 2 + 1) := ⟨((m - 1) - l) / 2, by omega⟩
    have hle : l = (m - 1) - 2 * j.1 := by dsimp only [j]; omega
    rw [← spacetimeToSpatialSlice_domDomCongr (by omega) hl hle T,
      hkill 1 (by omega) h01 j, ← domDomCongrCLM_apply, map_zero]

/-- Constructive left inverse of `parityOp`, recovering a trace-free symmetric `m`-tensor from
its even and odd spatial parity sums `(g0, g1)`. -/
def reconBFromParity (n m : ℕ) (hm : 2 ≤ m) (g0 : (SpaceVec n) [×m]→L[ℝ] ℂ)
    (g1 : (SpaceVec n) [×(m - 1)]→L[ℝ] ℂ) : (Spacetime n) [×m]→L[ℝ] ℂ := by
  classical
  exact if h : (g0, g1) ∈ LinearMap.range (parityOp n m hm) then
    ((LinearEquiv.ofInjective (parityOp n m hm) (parityOp_injective n m hm)).symm
      ⟨(g0, g1), h⟩).1
  else 0

/-- Exactness of `reconBFromParity` on every trace-free symmetric spacetime `m`-tensor (`2 ≤ m`). -/
theorem reconBFromParity_eq {n m : ℕ} (hm : 2 ≤ m) {T : (Spacetime n) [×m]→L[ℝ] ℂ}
    (hTsym : T ∈ SymmetricTensorSpace (Spacetime n) m) (hJT : JOpSub n 1 hm T = 0) :
    reconBFromParity n m hm (paritySumCLM n m 0 (Nat.zero_le m) T)
      (paritySumCLM n m 1 (by omega) T) = T := by
  classical
  let Tsub : ↥(traceFreeSymSubmodule n m hm) :=
    ⟨T, (mem_traceFreeSymSubmodule_iff n m hm T).mpr ⟨hJT, hTsym⟩⟩
  have hmem : (paritySumCLM n m 0 (Nat.zero_le m) T, paritySumCLM n m 1 (by omega) T) ∈
      LinearMap.range (parityOp n m hm) := ⟨Tsub, rfl⟩
  simp only [reconBFromParity, dite_eq_left hmem]
  exact congrArg (fun z : ↥(traceFreeSymSubmodule n m hm) ↦ z.1)
    ((LinearEquiv.ofInjective (parityOp n m hm) (parityOp_injective n m hm)).symm_apply_apply Tsub)

end ParitySumInversion

section ParityHyperplaneLift

private lemma spatialMRT_neg_dir_s {n l k : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ} (x w : SpaceVec n) :
    spatialMRT l k g x (-w) = (-1 : ℂ) ^ (k + l) * spatialMRT l k g x w := by
  rw [spatialMRT_apply, spatialMRT_apply]
  have hneg : (fun s : ℝ ↦ (s : ℂ) ^ k * g (x + s • (-w)) (fun _ ↦ -w)) = fun s : ℝ ↦
      (-1 : ℂ) ^ (k + l) * (((-s : ℝ) : ℂ) ^ k * g (x + (-s) • w) (fun _ ↦ w)) := by
    ext s
    have hsmul : g (x + s • (-w)) (fun _ ↦ -w) = (-1 : ℂ) ^ l * g (x + (-s) • w) (fun _ ↦ w) := by
      rw [smul_neg, ← neg_smul, show (fun _ : Fin l ↦ -w) = fun _ ↦ (-1 : ℝ) • w from by
          ext; simp, (g _).map_smul_univ, Finset.prod_const, Finset.card_fin, Complex.real_smul]
      norm_cast
    rw [hsmul, show (s : ℂ) ^ k = (-1 : ℂ) ^ k * ((-s : ℝ) : ℂ) ^ k from by
      rw [← mul_pow]; simp, pow_add]; ring
  rw [hneg, integral_const_mul,
    integral_neg_eq_self (fun a : ℝ ↦ (a : ℂ) ^ k * g (x + a • w) (fun _ ↦ w))]

private lemma one_add_neg_one_pow_s (e : ℕ) :
    (1 : ℂ) + (-1 : ℂ) ^ e = if e % 2 = 0 then 2 else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h; rw [pow_mul, neg_one_sq, one_pow]; norm_num
  · rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
      one_mul]; norm_num

private lemma hasCompactSupport_spatialMRT_subspace_s {n l k : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ} (hg : IsSmoothCompactSpatialTensor n l g)
    (S : Submodule ℝ (SpaceVec n)) (w : SpaceVec n) (horth : ∀ z : ↥S, ⟪z.1, w⟫_ℝ = 0) :
    HasCompactSupport (fun y : ↥S ↦ spatialMRT l k g y.1 w) := by
  obtain ⟨R, hR⟩ := hg.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : SpaceVec n)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ↥S) R) fun z hz ↦ ?_
  rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; rw [not_le] at hlt
  have hz_norm : R < ‖z.1‖ := hlt
  have hg0 : ∀ s : ℝ, g (z.1 + s • w) = 0 := fun s ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hb := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hsq : ‖z.1 + s • w‖ ^ 2 = ‖z.1‖ ^ 2 + ‖s • w‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, horth z, mul_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖s • w‖, norm_nonneg (z.1 + s • w), norm_nonneg z.1]
  exact hz (by simp [spatialMRT_apply, hg0])

/-- Parity-symmetrized hyperplane Fourier combination of `reconMomentFourier` at `ω` and `-ω` on
the cone `partialConeVecs ω₀ δ`. -/
def reconParityHyperplaneFourier (n m d k : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (Dk : SpaceVec n → SpaceVec n → ℂ) (ξ ω : SpaceVec n) : ℂ :=
  (1 / 2 : ℂ) * (reconMomentFourier n m ω₀ δ k Dk ξ ω +
    (-1 : ℂ) ^ (d + k + m) * reconMomentFourier n m ω₀ δ k Dk ξ (-ω))

@[simp]
theorem reconParityHyperplaneFourier_apply (n m d k : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (Dk : SpaceVec n → SpaceVec n → ℂ) (ξ ω : SpaceVec n) :
    reconParityHyperplaneFourier n m d k ω₀ δ Dk ξ ω =
      (1 / 2 : ℂ) * (reconMomentFourier n m ω₀ δ k Dk ξ ω +
        (-1 : ℂ) ^ (d + k + m) * reconMomentFourier n m ω₀ δ k Dk ξ (-ω)) := by rfl

/-- Analytic continuation of `reconParityHyperplaneFourier` from a basepoint
`ξ₀ ∈ orthogonalHyperplane ω ∩ partialConeVecs ω₀ δ` to all `η : ↥(orthogonalHyperplane ω)` via its
Taylor series. -/
def reconParityHyperplaneFullFourier (n m d k : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (Dk : SpaceVec n → SpaceVec n → ℂ) (ω : SpaceVec n)
    (η : ↥(orthogonalHyperplane ω)) : ℂ := by
  classical
  exact if hcond : 3 ≤ n ∧ 0 < δ ∧ ‖ω₀‖ = 1 then
    let ξ₀ := (nonempty_inter_orthogonalHyperplane_partialConeVecs
      hcond.1 hcond.2.1 hcond.2.2 ω).some
    ∑' q : ℕ, (q.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℝ q (fun ξ : ↥(orthogonalHyperplane ω) ↦
        reconParityHyperplaneFourier n m d k ω₀ δ Dk ξ.1 ω) ξ₀ (fun _ ↦ η - ξ₀)
  else 0

/-- `(n - 1)`-dimensional inverse Fourier transform on `orthogonalHyperplane ω`, recovering the
spatial `k`-th moment `spatialMRT (m - d) k (paritySumCLM n m d · (B ·)) y'.1 ω`. -/
def reconParityHyperplaneData (n m d k : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (Dk : SpaceVec n → SpaceVec n → ℂ) (ω : SpaceVec n)
    (y' : ↥(orthogonalHyperplane ω)) : ℂ :=
  ((2 * Real.pi) ^ (Module.finrank ℝ ↥(orthogonalHyperplane ω)) : ℝ)⁻¹ •
    ∫ η : ↥(orthogonalHyperplane ω), Complex.exp (Complex.I * (⟪y', η⟫_ℝ : ℂ)) •
      reconParityHyperplaneFullFourier n m d k ω₀ δ Dk ω η

/-- Constructive recovery of the top spatial moment `spatialMRT (m - d) (m - d) G x ω` at any
unit direction `ω` (`‖ω‖ = 1`) via the binomial shift along `x = y' + ⟪x, ω⟫ • ω`. -/
def reconParityTopMRT (n m d : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (D : ℕ → SpaceVec n → SpaceVec n → ℂ) (x ω : SpaceVec n) : ℂ := by
  classical
  exact if hω : ‖ω‖ = 1 then
    let s₀ := ⟪x, ω⟫_ℝ
    let y' : ↥(orthogonalHyperplane ω) :=
      ⟨x - s₀ • ω, sub_inner_smul_mem_orthogonalHyperplane ω hω x⟩
    ∑ j ∈ Finset.range (m - d + 1),
      ((-(s₀ : ℂ)) ^ (m - d - j) * (Nat.choose (m - d) j : ℂ)) *
        reconParityHyperplaneData n m d j ω₀ δ (D j) ω y'
  else 0

/-- Constructive partial-sphere recovery of `paritySumCLM n m d hd (B x)` from spatial ray-moment
integrals `D k · ω'` (`k ≤ m - d`, `ω' ∈ sphereBall ω₀ δ`). -/
def reconParityTensor (n m d : ℕ) (ω₀ : SpaceVec n) (δ : ℝ)
    (D : ℕ → SpaceVec n → SpaceVec n → ℂ) (x : SpaceVec n) : (SpaceVec n) [×(m - d)]→L[ℝ] ℂ :=
  reconstructSpatialMRT n (m - d) (reconParityTopMRT n m d ω₀ δ D) x

/-- Locality of `reconParityTensor` on `sphereBall ω₀ δ` for moments `k ≤ m - d`. -/
theorem reconParityTensor_eq_of_eqOn_sphereBall {n m d : ℕ} {ω₀ : SpaceVec n} {δ : ℝ}
    {D₁ D₂ : ℕ → SpaceVec n → SpaceVec n → ℂ}
    (heq : ∀ k ≤ m - d, ∀ (x : SpaceVec n), ∀ ω' ∈ sphereBall ω₀ δ, D₁ k x ω' = D₂ k x ω') :
    reconParityTensor n m d ω₀ δ D₁ = reconParityTensor n m d ω₀ δ D₂ := by
  funext x
  refine reconstructSpatialMRT_eq_of_eqOn_sphere n (m - d) (fun y ω hω ↦ ?_) x
  classical
  have hω_norm : ‖ω‖ = 1 := by simpa using hω
  simp only [reconParityTopMRT, dite_eq_left hω_norm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m - d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hrm := reconMomentFourier_eq_of_eqOn_sphereBall (n := n) (m := m) (ω₀ := ω₀) (δ := δ)
    (k := j) (heq j hj_le)
  have hfour : reconParityHyperplaneFourier n m d j ω₀ δ (D₁ j) =
      reconParityHyperplaneFourier n m d j ω₀ δ (D₂ j) := by
    ext ξ w; simp only [reconParityHyperplaneFourier_apply, hrm]
  have hfull : reconParityHyperplaneFullFourier n m d j ω₀ δ (D₁ j) ω =
      reconParityHyperplaneFullFourier n m d j ω₀ δ (D₂ j) ω := by
    ext η; simp only [reconParityHyperplaneFullFourier, hfour]
  simp only [reconParityHyperplaneData, hfull]

private noncomputable def orthogonalHyperplaneNegEquiv {n : ℕ} (ω : SpaceVec n) :
    ↥(orthogonalHyperplane (-ω)) ≃ₗᵢ[ℝ] ↥(orthogonalHyperplane ω) where
  toFun y := ⟨y.1, (mem_orthogonalHyperplane_iff ω y.1).mpr
    (by simpa [inner_neg_right] using (mem_orthogonalHyperplane_iff (-ω) y.1).mp y.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1, (mem_orthogonalHyperplane_iff (-ω) y.1).mpr
    (by simpa [inner_neg_right] using (mem_orthogonalHyperplane_iff ω y.1).mp y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

private lemma paritySum_hyperplaneFourier_eq_unnormFourier {n m d k : ℕ} (hn : 3 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) (hd1 : d ≤ 1) (hdm : d ≤ m)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    {D : ℕ → SpaceVec n → SpaceVec n → ℂ}
    (hD : ∀ k' ≤ m - d, ∀ (x : SpaceVec n), ∀ ω' ∈ sphereBall ω₀ δ,
      D k' x ω' = ∫ s : ℝ, (s : ℂ) ^ k' * B (x + s • ω') (fun _ ↦ lightDir 1 ω'))
    (hk : k ≤ m - d) {ω : SpaceVec n} (hω : ‖ω‖ = 1)
    {ξ : ↥(orthogonalHyperplane ω)} (hξ : ξ.1 ∈ partialConeVecs ω₀ δ) :
    reconParityHyperplaneFourier n m d k ω₀ δ (D k) ξ.1 ω =
      unnormFourier (fun z : ↥(orthogonalHyperplane ω) ↦
        spatialMRT (m - d) k (fun y ↦ paritySumCLM n m d hdm (B y)) z.1 ω) ξ := by
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  have hω_neg : ‖-ω‖ = 1 := by simpa using hω
  have hξω : ⟪ξ.1, ω⟫_ℝ = 0 := (mem_orthogonalHyperplane_iff ω ξ.1).mp ξ.2
  have hξω_neg : ⟪ξ.1, -ω⟫_ℝ = 0 := by simp [inner_neg_right, hξω]
  let G : SpaceVec n → (SpaceVec n) [×(m - d)]→L[ℝ] ℂ := fun y ↦ paritySumCLM n m d hdm (B y)
  have hG_sp : IsSmoothCompactSpatialTensor n (m - d) G :=
    ⟨((paritySumCLM n m d hdm).restrictScalars ℝ).contDiff.comp hB_cd,
      hB_cpt.comp_left (paritySumCLM n m d hdm).map_zero,
      fun y ↦ paritySumCLM_mem_symmetricTensorSpace hdm (hB_sym y)⟩
  let g : (l : ℕ) → l ≤ m → SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ :=
    fun l hl z ↦ spacetimeToSpatialSlice l hl (B z)
  have hg_sp : ∀ (l : ℕ) (hl : l ≤ m), IsSmoothCompactSpatialTensor n l (g l hl) := fun l hl ↦ by
    rw [show g l hl = fun z ↦ spacetimeToSpatialSliceCLM n m l hl (B z) from by ext z v; simp [g]]
    exact ⟨((spacetimeToSpatialSliceCLM n m l hl).restrictScalars ℝ).contDiff.comp hB_cd,
      hB_cpt.comp_left (spacetimeToSpatialSliceCLM n m l hl).map_zero, fun z ↦ by
        rw [spacetimeToSpatialSliceCLM_apply]
        exact spacetimeToSpatialSlice_mem_symmetricTensorSpace hl (hB_sym z)⟩
  let E := ↥(orthogonalHyperplane ω)
  let h : E → ℂ := fun z ↦ spatialMRT (m - d) k G z.1 ω
  rw [reconParityHyperplaneFourier_apply,
    reconMomentFourier_eq hn hδ hω₀ k hB_cd hB_cpt hB_sym hξ hω hξω (hD k hk),
    reconMomentFourier_eq hn hδ hω₀ k hB_cd hB_cpt hB_sym hξ hω_neg hξω_neg (hD k hk),
    spatialMomentFourier_eq_orthogonalHyperplane 1 k hB_cd hB_cpt hB_sym ξ.1 hω hξω,
    spatialMomentFourier_eq_orthogonalHyperplane 1 k hB_cd hB_cpt hB_sym ξ.1 hω_neg hξω_neg]
  let term : SpaceVec n → E → Fin (m + 1) → ℂ := fun w z l ↦
    ((Nat.choose m l.1 : ℝ) * (1 : ℝ) ^ (m - l.1) : ℂ) *
      (Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
        spatialMRT l.1 k (g l.1 (Nat.le_of_lt_succ l.isLt)) z.1 w)
  have hterm_int : ∀ (w : SpaceVec n), w ≠ 0 → (∀ z : E, ⟪z.1, w⟫_ℝ = 0) →
      ∀ l : Fin (m + 1), Integrable (fun z : E ↦ term w z l) volume := fun w hw horth l ↦ by
    have hcont : Continuous (fun z : E ↦ Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
        spatialMRT l.1 k (g l.1 (Nat.le_of_lt_succ l.isLt)) z.1 w) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_subtype_val.inner continuous_const)))).mul
          ((contDiff_spatialMRT_space k (hg_sp l.1 (Nat.le_of_lt_succ l.isLt))
            hw).continuous.comp continuous_subtype_val)
    have hcpt : HasCompactSupport (fun z : E ↦
        Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
          spatialMRT l.1 k (g l.1 (Nat.le_of_lt_succ l.isLt)) z.1 w) :=
      (hasCompactSupport_spatialMRT_subspace_s (k := k)
        (hg_sp l.1 (Nat.le_of_lt_succ l.isLt)) (orthogonalHyperplane ω) w horth).mul_left
    exact (hcont.integrable_of_hasCompactSupport hcpt).const_mul _
  let Ψ : SpaceVec n → E → ℂ := fun w z ↦ ∑ l : Fin (m + 1), term w z l
  have hΨ_int : ∀ (w : SpaceVec n), w ≠ 0 → (∀ z : E, ⟪z.1, w⟫_ℝ = 0) →
      Integrable (Ψ w) volume := fun w hw horth ↦
    integrable_finsetSum _ fun l _ ↦ hterm_int w hw horth l
  have hΨ_pos : (∫ z : E, Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
        ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * (1 : ℝ) ^ (m - l.1) : ℂ) *
          spatialMRT l.1 k (fun x ↦ g l.1 (Nat.le_of_lt_succ l.isLt) x) z.1 ω) =
      ∫ z : E, Ψ ω z := by
    congr 1 with z; dsimp only [Ψ, term]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  let eNeg := orthogonalHyperplaneNegEquiv ω
  have hmp : MeasurePreserving (eNeg.toHomeomorph.toMeasurableEquiv) volume volume :=
    eNeg.measurePreserving
  have hΨ_neg : (-1 : ℂ) ^ (d + k + m) *
        (∫ z : ↥(orthogonalHyperplane (-ω)), Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
          ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * (1 : ℝ) ^ (m - l.1) : ℂ) *
            spatialMRT l.1 k (fun x ↦ g l.1 (Nat.le_of_lt_succ l.isLt) x) z.1 (-ω)) =
      ∫ z : E, (-1 : ℂ) ^ (d + k + m) * Ψ (-ω) z := by
    rw [← integral_const_mul, ← hmp.integral_comp'
      (fun z : E ↦ (-1 : ℂ) ^ (d + k + m) * Ψ (-ω) z)]
    congr 1 with z
    have he : ((eNeg.toHomeomorph.toMeasurableEquiv z : E) : SpaceVec n) = z.1 := rfl
    dsimp only [Ψ, term]; rw [he]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hpt_add : ∀ z : E, Ψ ω z + (-1 : ℂ) ^ (d + k + m) * Ψ (-ω) z =
      2 * (Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) * h z) := fun z ↦ by
    have hterm_add : ∀ l : Fin (m + 1), term ω z l + (-1 : ℂ) ^ (d + k + m) * term (-ω) z l =
        if (m - l.1 + d) % 2 = 0 then 2 * term ω z l else 0 := fun l ↦ by
      have hneg : term (-ω) z l = (-1 : ℂ) ^ (k + l.1) * term ω z l := by
        dsimp only [term]; rw [spatialMRT_neg_dir_s]; ring
      have hpow : (-1 : ℂ) ^ (d + k + m) * (-1 : ℂ) ^ (k + l.1) = (-1 : ℂ) ^ (m - l.1 + d) := by
        rw [← pow_add, show d + k + m + (k + l.1) = 2 * (k + l.1) + (m - l.1 + d) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hneg, ← mul_assoc, hpow,
        show term ω z l + (-1 : ℂ) ^ (m - l.1 + d) * term ω z l =
          (1 + (-1 : ℂ) ^ (m - l.1 + d)) * term ω z l from by ring, one_add_neg_one_pow_s]
      split_ifs <;> ring
    have hh_eq : h z = ∑ j : Fin ((m - d) / 2 + 1), (Nat.choose m ((m - d) - 2 * j.1) : ℂ) *
        spatialMRT ((m - d) - 2 * j.1) k (fun x ↦ g ((m - d) - 2 * j.1) (by omega) x) z.1 ω := by
      have hptG : (fun s : ℝ ↦ (s : ℂ) ^ k * G (z.1 + s • ω) (fun _ ↦ ω)) = fun s : ℝ ↦
          ∑ j : Fin ((m - d) / 2 + 1), (Nat.choose m ((m - d) - 2 * j.1) : ℂ) *
            ((s : ℂ) ^ k * g ((m - d) - 2 * j.1) (by omega) (z.1 + s • ω) (fun _ ↦ ω)) := by
        ext s; dsimp only [G]
        rw [paritySumCLM_apply_norm_one hdm (B (z.1 + s • ω)) hω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [g]; ring
      dsimp only [h]; rw [spatialMRT_apply, hptG, integral_finsetSum _ fun j _ ↦
        (integrable_spatialMRT_integrand k (hg_sp _ _) z.1 hω_ne).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, spatialMRT_apply]
    dsimp only [Ψ]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hterm_add, ← Finset.sum_filter]
    rw [hh_eq, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_bij
      (fun j _ ↦ (⟨(m - d) - 2 * j.1, by omega⟩ : Fin (m + 1))) (fun j _ ↦ by simp; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun l hl ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact ⟨⟨((m - d) - l.1) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun j _ ↦ by dsimp only [term]; simp; ring)).symm
  have hω_orth : ∀ z : E, ⟪z.1, ω⟫_ℝ = 0 :=
    fun z ↦ (mem_orthogonalHyperplane_iff ω z.1).mp z.2
  have hneg_orth : ∀ z : E, ⟪z.1, -ω⟫_ℝ = 0 := fun z ↦ by simp [inner_neg_right, hω_orth z]
  rw [hΨ_pos, hΨ_neg, ← integral_add (hΨ_int ω hω_ne hω_orth)
    ((hΨ_int (-ω) (neg_ne_zero.mpr hω_ne) hneg_orth).const_mul _)]
  simp_rw [hpt_add, integral_const_mul]
  rw [unnormFourier_apply]
  have hsub : (∫ z : E, Complex.exp (-Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) • h z) =
      ∫ z : E, Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) * h z := by
    congr 1 with z
  rw [hsub]; ring

/-- Exactness of `reconParityTensor`: under `3 ≤ n`, `0 < δ`, `‖ω₀‖ = 1`, and `d ≤ 1` (`d ≤ m`),
`reconParityTensor n m d ω₀ δ D x` recovers `paritySumCLM n m d hdm (B x)` whenever
`D k x ω' = ∫ s, s^k * B (x + s • ω') (1, ω')` for all `k ≤ m - d` and `ω' ∈ sphereBall ω₀ δ`. -/
theorem reconParityTensor_eq {n m d : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) (hd1 : d ≤ 1) (hdm : d ≤ m)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    {D : ℕ → SpaceVec n → SpaceVec n → ℂ}
    (hD : ∀ k ≤ m - d, ∀ (x : SpaceVec n), ∀ ω' ∈ sphereBall ω₀ δ,
      D k x ω' = ∫ s : ℝ, (s : ℂ) ^ k * B (x + s • ω') (fun _ ↦ lightDir 1 ω'))
    (x : SpaceVec n) :
    reconParityTensor n m d ω₀ δ D x = paritySumCLM n m d hdm (B x) := by
  let G : SpaceVec n → (SpaceVec n) [×(m - d)]→L[ℝ] ℂ := fun z ↦ paritySumCLM n m d hdm (B z)
  have hG_sp : IsSmoothCompactSpatialTensor n (m - d) G :=
    ⟨((paritySumCLM n m d hdm).restrictScalars ℝ).contDiff.comp hB_cd,
      hB_cpt.comp_left (paritySumCLM n m d hdm).map_zero,
      fun z ↦ paritySumCLM_mem_symmetricTensorSpace hdm (hB_sym z)⟩
  have hhyp : ∀ k ≤ m - d, ∀ (ω : SpaceVec n) (hω : ‖ω‖ = 1)
      (y' : ↥(orthogonalHyperplane ω)),
      reconParityHyperplaneData n m d k ω₀ δ (D k) ω y' = spatialMRT (m - d) k G y'.1 ω := by
    intro k hk ω hω y'
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    let E := ↥(orthogonalHyperplane ω)
    let h : E → ℂ := fun z ↦ spatialMRT (m - d) k G z.1 ω
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
      (contDiff_spatialMRT_space k hG_sp hω_ne).comp (orthogonalHyperplane ω).subtypeL.contDiff
    have hh_cont : Continuous h := hh_cd.continuous
    have hh_cpt : HasCompactSupport h :=
      hasCompactSupport_spatialMRT_subspace_s hG_sp (orthogonalHyperplane ω) ω
        fun z ↦ (mem_orthogonalHyperplane_iff ω z.1).mp z.2
    have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
    have hF_int : Integrable (unnormFourier h) volume := integrable_unnormFourier hh_cd hh_cpt
    have hcond : 3 ≤ n ∧ 0 < δ ∧ ‖ω₀‖ = 1 := ⟨hn, hδ, hω₀⟩
    let U : Set E := { ξ : E | ξ.1 ∈ partialConeVecs ω₀ δ }
    have hU_open : IsOpen U := (isOpen_partialConeVecs ω₀ δ).preimage continuous_subtype_val
    let hne := nonempty_inter_orthogonalHyperplane_partialConeVecs hn hδ hω₀ ω
    let ξ₀ : E := hne.some
    have hξ₀ : ξ₀ ∈ U := hne.some_mem
    have hev : (fun ξ : E ↦ reconParityHyperplaneFourier n m d k ω₀ δ (D k) ξ.1 ω) =ᶠ[𝓝 ξ₀]
        unnormFourier h :=
      Filter.Eventually.mono (hU_open.mem_nhds hξ₀) fun ξ hξ ↦
        paritySum_hyperplaneFourier_eq_unnormFourier hn hδ hω₀ hd1 hdm hB_cd hB_cpt hB_sym hD
          hk hω hξ
    have hfull : reconParityHyperplaneFullFourier n m d k ω₀ δ (D k) ω = unnormFourier h := by
      ext η
      classical
      simp only [reconParityHyperplaneFullFourier, dite_eq_left hcond]
      have hts := fun q : ℕ ↦ congrArg (fun F : E [×q]→L[ℝ] ℂ ↦
        (q.factorial : ℂ)⁻¹ • F (fun _ ↦ η - ξ₀)) (hev.iteratedFDeriv ℝ q).eq_of_nhds
      rw [tsum_congr hts]
      exact (unnormFourier_eq_tsum_iteratedFDeriv hh_int hh_cpt ξ₀ η).symm
    rw [reconParityHyperplaneData, hfull, fourierInv_unnormFourier_eq hh_cont hh_int hF_int y']
  have htop : ∀ (z : SpaceVec n), ∀ ω ∈ Metric.sphere (0 : SpaceVec n) 1,
      reconParityTopMRT n m d ω₀ δ D z ω = spatialMRT (m - d) (m - d) G z ω := by
    intro z ω hw
    have hω : ‖ω‖ = 1 := by simpa using hw
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    let s₀ : ℝ := ⟪z, ω⟫_ℝ
    let y' : ↥(orthogonalHyperplane ω) :=
      ⟨z - s₀ • ω, sub_inner_smul_mem_orthogonalHyperplane ω hω z⟩
    have hz_eq : z = y'.1 + s₀ • ω := by dsimp only [y']; abel
    have hshift : spatialMRT (m - d) (m - d) G (y'.1 + s₀ • ω) ω =
        ∫ u : ℝ, ((u - s₀ : ℝ) : ℂ) ^ (m - d) * G (y'.1 + u • ω) (fun _ ↦ ω) := by
      rw [spatialMRT_apply]
      have hadd := integral_add_right_eq_self (μ := volume)
        (fun s : ℝ ↦ ((s - s₀ : ℝ) : ℂ) ^ (m - d) * G (y'.1 + s • ω) (fun _ ↦ ω)) s₀
      simp only [add_sub_cancel_right] at hadd; rw [← hadd]
      congr 1 with s; rw [add_assoc, ← add_smul, add_comm s₀ s]
    have hbin : (fun u : ℝ ↦ ((u - s₀ : ℝ) : ℂ) ^ (m - d) * G (y'.1 + u • ω) (fun _ ↦ ω)) =
        fun u : ℝ ↦ ∑ j ∈ Finset.range (m - d + 1),
          (((-(s₀ : ℂ)) ^ (m - d - j) * (Nat.choose (m - d) j : ℂ)) *
            ((u : ℂ) ^ j * G (y'.1 + u • ω) (fun _ ↦ ω))) := by
      ext u; rw [Complex.ofReal_sub, sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    classical
    simp only [reconParityTopMRT, dite_eq_left hω]
    conv_rhs =>
      rw [hz_eq, hshift, hbin, integral_finsetSum _ fun j _ ↦
        (integrable_spatialMRT_integrand j hG_sp y'.1 hω_ne).const_mul _]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul, ← spatialMRT_apply,
      hhyp j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ω hω y']
  rw [reconParityTensor, reconstructSpatialMRT_eq_of_eqOn_sphere n (m - d) htop x,
    reconstructSpatialMRT_eq (by omega : 2 ≤ n) (m - d) hG_sp x]

end ParityHyperplaneLift

section TimeMomentRecursion

/-- Constructive strong-recursive recovery of the `r`-th time-moment tensor `timeMomentTensor r f`
from partial-sphere MLRT data `M k tx ω'` (`k ≤ m`, `ω' ∈ sphereBall ω₀ δ`), for `3 ≤ n`, `2 ≤ m`,
and trace-free `f` (`JOpSub n 1 hm (f tx) = 0`). -/
def reconTimeMomentTensor (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (r : ℕ) (M : ℕ → Spacetime n → SpaceVec n → ℂ) (x : SpaceVec n) :
    (Spacetime n) [×m]→L[ℝ] ℂ :=
  Nat.strongRecOn (motive := fun _ ↦ SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ) r
    (fun r ih x' ↦
      let D : ℕ → SpaceVec n → SpaceVec n → ℂ := mlrtMomentData r M ih
      reconBFromParity n m hm
        (reconParityTensor n m 0 ω₀ δ D x')
        (reconParityTensor n m 1 ω₀ δ D x')) x

/-- One-step strong-recursive unfolding of `reconTimeMomentTensor`. -/
theorem reconTimeMomentTensor_eq_step (n m : ℕ) (hm : 2 ≤ m) (ω₀ : SpaceVec n) (δ : ℝ)
    (r : ℕ) (M : ℕ → Spacetime n → SpaceVec n → ℂ) (x : SpaceVec n) :
    reconTimeMomentTensor n m hm ω₀ δ r M x =
      let D := mlrtMomentData r M (fun j _ ↦ reconTimeMomentTensor n m hm ω₀ δ j M)
      reconBFromParity n m hm
        (reconParityTensor n m 0 ω₀ δ D x)
        (reconParityTensor n m 1 ω₀ δ D x) := by
  dsimp only [reconTimeMomentTensor]
  rw [Nat.strongRecOn_eq]
  rfl

/-- Locality of `reconTimeMomentTensor` on `sphereBall ω₀ δ` for moments `k ≤ m`. -/
theorem reconTimeMomentTensor_eq_of_eqOn_sphereBall {n m : ℕ} (hm : 2 ≤ m)
    {ω₀ : SpaceVec n} {δ : ℝ} {M₁ M₂ : ℕ → Spacetime n → SpaceVec n → ℂ}
    (hM : ∀ k ≤ m, ∀ tx : Spacetime n, ∀ ω' ∈ sphereBall ω₀ δ, M₁ k tx ω' = M₂ k tx ω')
    (r : ℕ) :
    reconTimeMomentTensor n m hm ω₀ δ r M₁ = reconTimeMomentTensor n m hm ω₀ δ r M₂ := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    funext x
    rw [reconTimeMomentTensor_eq_step, reconTimeMomentTensor_eq_step]
    let prevB₁ : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ :=
      fun j _ ↦ reconTimeMomentTensor n m hm ω₀ δ j M₁
    let prevB₂ : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ :=
      fun j _ ↦ reconTimeMomentTensor n m hm ω₀ δ j M₂
    have hprev : ∀ (j : ℕ) (hj : j < r), prevB₁ j hj = prevB₂ j hj := ih
    have hD0 : reconParityTensor n m 0 ω₀ δ (mlrtMomentData r M₁ prevB₁) x =
        reconParityTensor n m 0 ω₀ δ (mlrtMomentData r M₂ prevB₂) x :=
      congrFun (reconParityTensor_eq_of_eqOn_sphereBall fun k hk y ω' hω' ↦
        mlrtMomentData_eq_of_eqOn_sphereBall (by omega : k ≤ m) hM hprev y hω') x
    have hD1 : reconParityTensor n m 1 ω₀ δ (mlrtMomentData r M₁ prevB₁) x =
        reconParityTensor n m 1 ω₀ δ (mlrtMomentData r M₂ prevB₂) x :=
      congrFun (reconParityTensor_eq_of_eqOn_sphereBall fun k hk y ω' hω' ↦
        mlrtMomentData_eq_of_eqOn_sphereBall (by omega : k ≤ m) hM hprev y hω') x
    exact congrArg₂ (reconBFromParity n m hm) hD0 hD1

/-- Exactness of `reconTimeMomentTensor`: for `3 ≤ n`, `2 ≤ m`, `0 < δ`, `‖ω₀‖ = 1`, smooth
compactly supported symmetric `f`, and `JOpSub n 1 hm (f tx) = 0`, `reconTimeMomentTensor`
recovers `timeMomentTensor r f x` for all `r : ℕ` and `x : SpaceVec n`. -/
theorem reconTimeMomentTensor_eq {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f)
    (hJ : ∀ tx : Spacetime n, JOpSub n 1 hm (f tx) = 0)
    (r : ℕ) (x : SpaceVec n) :
    reconTimeMomentTensor n m hm ω₀ δ r (fun k ↦ mlrt 1 m k f) x = timeMomentTensor r f x := by
  induction r using Nat.strong_induction_on generalizing x with
  | ind r ih =>
    rw [reconTimeMomentTensor_eq_step]
    let M : ℕ → Spacetime n → SpaceVec n → ℂ := fun k ↦ mlrt 1 m k f
    let prevB : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ :=
      fun j _ ↦ reconTimeMomentTensor n m hm ω₀ δ j M
    have hprev : ∀ (j : ℕ) (hj : j < r), prevB j hj = timeMomentTensor j f :=
      fun j hj ↦ funext (ih j hj)
    have hD : ∀ (d : ℕ) (_ : d ≤ m) (k : ℕ) (_ : k ≤ m - d) (y : SpaceVec n),
        ∀ ω' ∈ sphereBall ω₀ δ, mlrtMomentData r M prevB k y ω' =
          ∫ s : ℝ, (s : ℂ) ^ k *
            timeMomentTensor r f (y + s • ω') (fun _ ↦ lightDir 1 ω') := fun d hd k hk y ω' hω' ↦
      mlrtMomentData_eq hf (by omega : k ≤ m) hprev y ((mem_sphereBall_iff ω₀ δ ω').mp hω').1
    have h0 : reconParityTensor n m 0 ω₀ δ (mlrtMomentData r M prevB) x =
        paritySumCLM n m 0 (Nat.zero_le m) (timeMomentTensor r f x) :=
      reconParityTensor_eq hn hδ hω₀ (Nat.zero_le 1) (Nat.zero_le m)
        (contDiff_timeMomentTensor r hf) (hasCompactSupport_timeMomentTensor r hf)
        (timeMomentTensor_mem_symmetricTensorSpace r hf) (hD 0 (Nat.zero_le m)) x
    have h1 : reconParityTensor n m 1 ω₀ δ (mlrtMomentData r M prevB) x =
        paritySumCLM n m 1 (by omega) (timeMomentTensor r f x) :=
      reconParityTensor_eq hn hδ hω₀ le_rfl (by omega : 1 ≤ m)
        (contDiff_timeMomentTensor r hf) (hasCompactSupport_timeMomentTensor r hf)
        (timeMomentTensor_mem_symmetricTensorSpace r hf) (hD 1 (by omega)) x
    dsimp only
    rw [show (fun j (_ : j < r) ↦ reconTimeMomentTensor n m hm ω₀ δ j M) = prevB from rfl,
      h0, h1]
    exact reconBFromParity_eq hm (timeMomentTensor_mem_symmetricTensorSpace r hf x)
      (JOpSub_timeMomentTensor 1 hm r hf hJ x)

end TimeMomentRecursion

end Papers.arxiv_2510_18450
