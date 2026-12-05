module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Rob H. Bisseling, Sven-Bodo
   Scholz, "Category Theory for Supercomputing: The Tensor Product of Linear BSP Algorithms",
   arXiv:2510.00979, https://arxiv.org/abs/2510.00979. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00979.LinearBSP
public import Papers.arxiv_2510_00979.Transforms
public import Papers.arxiv_2510_00979.TensorProduct
public import Papers.arxiv_2510_00979.RankOneAlgorithms

/-!
# Section 5 Applications: Rank-$d$ Parallel Four-Step FFT, Parallel DCT-II, and Literal Notes

This module formalizes Section 5 of the paper in Lean with standard axioms, constructing the
rank-$d$ parallel four-step Fast Fourier Transform and the rank-$d$ parallel Discrete Cosine
Transform (DCT-II) directly as tensor products of their rank-1 BSP counterparts via
`rankDTensorBSP` (plus the general heterogeneous-schedule padding existence corollaries from
Section 4):

1. **Rank-$d$ Parallel Four-Step FFT**: Constructs `rankDFourStepBSP`, characterizes Supersteps
   0–2 explicitly (`rankDTwiddleMulMap`, `rankDFourStepLocalStep0Map`,
   `piTensor_fourStepComp0_eq`, `piTensor_fourStepComm1_evalLocalArray_contig`,
   `rankDFourStepLocalStep2Map`, `piTensor_fourStepComp2_eq`), derives its SPMD equivalence
   (`parallelRankDFourStepSPMD`, `rankDFourStepBSP_viewEquiv_eq_spmd`), and proves
   `rankDFourStepBSP_computesOnArrays` and `rankDFourStepBSP_computes`.
2. **Rank-$d$ Parallel DCT-II**: Constructs `rankDDCTIIBSP`, characterizes all four stages
   (`rankDDCTLocalDupMap`, `piTensor_dctDupComp_eq`, `val_piTensor_dctReversalComm_targetProc`,
   `val_piTensor_dctReversalComm_targetIdx`, `rankDDCTIIBSP_eq_seqComp`,
   `rankDDCTLocalExtractMap`, `piTensor_dctExtractComp_eq`), derives its SPMD equivalence
   (`parallelRankDDCTIISPMD`, `rankDDCTIIBSP_viewEquiv_eq_spmd`), and proves
   `rankDDCTIIBSP_computesOnArrays` and `rankDDCTIIBSP_computes`.
3. **Formal Counterexamples to Section 5.2.2 Literal Discrepancies**: Defines the unrepaired literal
   algorithms `literalAlg52DCTIISPMD` and `literalSec522DCTIISPMD` and exhibits genuine-carrier
   counterexamples under standard Lean axioms showing both fail to compute `dctIIRankD`.
4. **Two-Dimensional Non-Vacuity Witnesses**: Exhibits concrete non-degenerate $2$-dimensional
   instantiations for heterogeneous-schedule padding (`exists_piTensorPadded_witness_2d`) and
   a $2 \times 3$ processor grid (`n = ![4, 9]` for the DFT and `n = ![2, 9]` for the DCT-II).

## Main declarations

- `Papers.arxiv_2510_00979.exists_piTensorPadded_computesOnArrays`,
  `Papers.arxiv_2510_00979.exists_piTensorPadded_computes`.
- `Papers.arxiv_2510_00979.rankDTwiddleMulMap`,
  `Papers.arxiv_2510_00979.rankDFourStepLocalStep0Map`,
  `Papers.arxiv_2510_00979.rankDFourStepLocalStep2Map`,
  `Papers.arxiv_2510_00979.parallelRankDFourStepSPMD`,
  `Papers.arxiv_2510_00979.rankDFourStepBSP`,
  `Papers.arxiv_2510_00979.rankDFourStepBSP_computesOnArrays`,
  `Papers.arxiv_2510_00979.rankDFourStepBSP_computes`.
- `Papers.arxiv_2510_00979.rankDDCTLocalDupMap`,
  `Papers.arxiv_2510_00979.rankDDCTLocalExtractMap`,
  `Papers.arxiv_2510_00979.parallelRankDDCTIISPMD`,
  `Papers.arxiv_2510_00979.rankDDCTIIBSP`,
  `Papers.arxiv_2510_00979.rankDDCTIIBSP_computesOnArrays`,
  `Papers.arxiv_2510_00979.rankDDCTIIBSP_computes`.
- `Papers.arxiv_2510_00979.literalAlg52ExtractMap`,
  `Papers.arxiv_2510_00979.literalAlg52DCTIISPMD`,
  `Papers.arxiv_2510_00979.literalAlg52DCTIISPMD_ne_dctIIRankD_one_one`,
  `Papers.arxiv_2510_00979.literalAlg52DCTIISPMD_ne_dctIIRankD_two_two`.
- `Papers.arxiv_2510_00979.literalSec522ExtractMap`,
  `Papers.arxiv_2510_00979.literalSec522DCTIISPMD`,
  `Papers.arxiv_2510_00979.literalSec522DCTIISPMD_ne_dctIIRankD_two_two`.
- `Papers.arxiv_2510_00979.exists_piTensorPadded_witness_2d`,
  `Papers.arxiv_2510_00979.rankDFourStepBSP_witness_2d`,
  `Papers.arxiv_2510_00979.rankDDCTIIBSP_witness_2d`.

## Source correspondence

- Section 4, schedule-padding note (line 584): `exists_piTensorPadded_computesOnArrays`,
  `exists_piTensorPadded_computes`, `exists_piTensorPadded_witness_2d`.
- Section 5.1, Algorithm 5.1 (`\label{chp1:four step parallel:tensor}`, `paper.tex` lines 685–712):
  `rankDTwiddleMulMap`, `rankDFourStepLocalStep0Map`, `piTensor_fourStepComp0_eq`,
  `val_piTensor_fourStepComm1_targetProc`, `val_piTensor_fourStepComm1_targetIdx`,
  `piTensor_fourStepComm1_evalLocalArray_contig`, `rankDFourStepLocalStep2Map`,
  `rankDFourStepLocalStep2Map_strided`, `piTensor_fourStepComp2_eq`,
  `parallelRankDFourStepSPMD`, `rankDFourStepBSP`, `rankDFourStepBSP_viewEquiv_eq_spmd`,
  `rankDFourStepBSP_computesOnArrays`, `rankDFourStepBSP_computes`.
- Section 5.2.2, Algorithm 5.2 (`\label{alg:dct:tensor}`, `paper.tex` lines 803–853):
  `rankDDCTLocalDupMap`, `rankDDCTLocalDupMap_apply_mul_add`, `piTensor_dctDupComp_eq`,
  `val_piTensor_dctReversalComm_targetProc`, `val_piTensor_dctReversalComm_targetIdx`,
  `piTensor_dctReversalComm_evalLocalArray_target`, `rankDDCTIIBSP_eq_seqComp`,
  `rankDDCTLocalExtractMap`, `piTensor_dctExtractComp_eq`, `parallelRankDDCTIISPMD`,
  `rankDDCTIIBSP`, `rankDDCTIIBSP_viewEquiv_eq_spmd`, `rankDDCTIIBSP_computesOnArrays`,
  `rankDDCTIIBSP_computes`.

## Formalization notes

- Section 5.2.2, Algorithm 5.2 (`paper.tex:850`): literal extraction omits the scalar factor
  $\frac{1}{2}$ per dimension and writes local index $k_l$ rather than global frequency index
  $s_l + k_l p_l$, failing at $(d=1, n=1, p=1)$ and $(d=1, n=2, p=2)$
  (`literalAlg52DCTIISPMD_ne_dctIIRankD_one_one`, `literalAlg52DCTIISPMD_ne_dctIIRankD_two_two`).
- Section 5.2.2 (`paper.tex:815`): literal tensor-product factor includes $\frac{1}{2}$ but
  still writes local index $k_l$ rather than $s_l + k_l p_l$, failing at $(d=1, n=2, p=2)$
  (`literalSec522DCTIISPMD_ne_dctIIRankD_two_two`).
-/

@[expose] public section

namespace Papers.arxiv_2510_00979

open scoped TensorProduct

/-! ### Private arithmetic, padding, and tensor-function transport helpers -/

private theorem div_sq_pos_of_div_pos {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (h : 0 < n / p) : 0 < n / p ^ 2 := by
  have hmul : p * (n / p ^ 2) = n / p := by
    rw [sq, ← Nat.div_div_eq_div_mul, mul_comm, Nat.div_mul_cancel (dvd_div_of_sq_dvd hp hdvd)]
  rw [← hmul] at h
  exact Nat.pos_of_mul_pos_left h

private theorem mul_div_sq_eq_div {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    p * (n / p ^ 2) = n / p := by
  rw [sq, ← Nat.div_div_eq_div_mul, mul_comm, Nat.div_mul_cancel (dvd_div_of_sq_dvd hp hdvd)]

private def commonSchedule : {d : ℕ} → (Fin d → List SuperstepKind) → List SuperstepKind
  | 0, _ => []
  | _ + 1, ks => ks 0 ++ commonSchedule (fun l ↦ ks l.succ)

private theorem sublist_commonSchedule :
    ∀ {d : ℕ} (ks : Fin d → List SuperstepKind) (l : Fin d),
      List.Sublist (ks l) (commonSchedule ks)
  | 0, _, l => l.elim0
  | _ + 1, ks, l =>
    Fin.cases (List.sublist_append_left _ _)
      (fun i ↦ (sublist_commonSchedule (fun j ↦ ks j.succ) i).trans
        (List.sublist_append_right _ _)) l

/-- Heterogeneous-schedule existence form: any `Fin d`-indexed family of linear BSP algorithms
with possibly distinct schedules `ks l` admits a common schedule `ksCommon` and embeddings
`emb l : ScheduleEmbedding (ks l) ksCommon` such that `LinearBSPAlgorithm.piTensorPadded emb A`
computes the indexed tensor product of `F` on finite arrays. -/
theorem exists_piTensorPadded_computesOnArrays {R : Type} [CommRing R] {d : ℕ}
    {P : Fin d → Type} {ks : Fin d → List SuperstepKind} {Ix Iy : Fin d → Type}
    [∀ l, Finite (Ix l)] [∀ l, Finite (Iy l)]
    (A : (l : Fin d) → LinearBSPAlgorithm R (P l) (ks l) (Ix l) (Iy l))
    {F : (l : Fin d) → (Ix l → R) →ₗ[R] (Iy l → R)} (hF : ∀ l, (A l).ComputesOnArrays (F l)) :
    ∃ (ksCommon : List SuperstepKind)
      (emb : (l : Fin d) → ScheduleEmbedding (ks l) ksCommon),
      (LinearBSPAlgorithm.piTensorPadded emb A).ComputesOnArrays
        ((PiTensorProduct.piFunEquiv Iy).toLinearMap ∘ₗ
          PiTensorProduct.map F ∘ₗ
          (PiTensorProduct.piFunEquiv Ix).symm.toLinearMap) := by
  have hemb : ∀ l, Nonempty (ScheduleEmbedding (ks l) (commonSchedule ks)) :=
    fun l ↦ ScheduleEmbedding.nonempty_of_sublist (sublist_commonSchedule ks l)
  exact ⟨commonSchedule ks, fun l ↦ Classical.choice (hemb l),
    LinearBSPAlgorithm.piTensorPadded_computesOnArrays (fun l ↦ Classical.choice (hemb l)) hF⟩

/-- Free-module heterogeneous-schedule existence form: any `Fin d`-indexed family of linear BSP
algorithms with possibly distinct schedules `ks l` admits a common schedule `ksCommon` and
embeddings `emb l : ScheduleEmbedding (ks l) ksCommon` such that
`LinearBSPAlgorithm.piTensorPadded emb A` computes the indexed tensor product of `f`. -/
theorem exists_piTensorPadded_computes {R : Type} [CommRing R] {d : ℕ}
    {P : Fin d → Type} {ks : Fin d → List SuperstepKind} {Ix Iy : Fin d → Type}
    (A : (l : Fin d) → LinearBSPAlgorithm R (P l) (ks l) (Ix l) (Iy l))
    {f : (l : Fin d) → (Ix l →₀ R) →ₗ[R] (Iy l →₀ R)} (hf : ∀ l, (A l).Computes (f l)) :
    ∃ (ksCommon : List SuperstepKind)
      (emb : (l : Fin d) → ScheduleEmbedding (ks l) ksCommon),
      (LinearBSPAlgorithm.piTensorPadded emb A).Computes
        ((freePiTensorEquiv R Iy).toLinearMap ∘ₗ
          PiTensorProduct.map f ∘ₗ
          (freePiTensorEquiv R Ix).symm.toLinearMap) := by
  have hemb : ∀ l, Nonempty (ScheduleEmbedding (ks l) (commonSchedule ks)) :=
    fun l ↦ ScheduleEmbedding.nonempty_of_sublist (sublist_commonSchedule ks l)
  exact ⟨commonSchedule ks, fun l ↦ Classical.choice (hemb l),
    LinearBSPAlgorithm.piTensorPadded_computes (fun l ↦ Classical.choice (hemb l)) hf⟩

private theorem piTensor_piFunEquiv_eq {d : ℕ} {A B : Fin d → Type}
    [∀ l, Finite (A l)] [∀ l, Finite (B l)]
    (T : (l : Fin d) → (A l → ℂ) →ₗ[ℂ] (B l → ℂ))
    (M : (((l : Fin d) → A l) → ℂ) →ₗ[ℂ] (((l : Fin d) → B l) → ℂ))
    (h : ∀ (f : (l : Fin d) → A l → ℂ) (k : (l : Fin d) → B l),
      M (fun j ↦ ∏ l, f l (j l)) k = ∏ l, T l (f l) (k l)) :
    (PiTensorProduct.piFunEquiv (R := ℂ) B).toLinearMap ∘ₗ
        PiTensorProduct.map T ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ) A).symm.toLinearMap = M := by
  have hMap :
      (PiTensorProduct.piFunEquiv (R := ℂ) B).toLinearMap ∘ₗ PiTensorProduct.map T =
        M ∘ₗ (PiTensorProduct.piFunEquiv (R := ℂ) A).toLinearMap := by
    ext f k
    have hEq : PiTensorProduct.piFunEquiv (R := ℂ) A (⨂ₜ[ℂ] l, f l) = fun j ↦ ∏ l, f l (j l) := by
      ext j; simp
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, PiTensorProduct.map_tprod, PiTensorProduct.piFunEquiv_tprod_apply, hEq]
    exact (h f k).symm
  refine LinearMap.ext fun X ↦ ?_
  obtain ⟨z, rfl⟩ := (PiTensorProduct.piFunEquiv (R := ℂ) A).surjective X
  simpa using LinearMap.congr_fun hMap z

/-! ### Part 1: Section 5.1 — Rank-$d$ parallel four-step FFT -/

/-- Diagonal rank-$d$ twiddle-factor linear map for processor tuple $s$, multiplying entry $k$ by
$\prod_{l=0}^{d-1} \omega_{n_l}^{k_l s_l}$. -/
noncomputable def rankDTwiddleMulMap {d : ℕ} (n m : Fin d → ℕ) {p : Fin d → ℕ}
    (s : (l : Fin d) → Fin (p l)) :
    (((l : Fin d) → Fin (m l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (m l)) → ℂ) where
  toFun X k := (∏ l : Fin d, omega (n l) ^ ((k l).val * (s l).val)) * X k
  map_add' X Y := by ext k; dsimp only [Pi.add_apply]; ring
  map_smul' r X := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Unfolding identity for `rankDTwiddleMulMap`. -/
theorem rankDTwiddleMulMap_def {d : ℕ} (n m : Fin d → ℕ) {p : Fin d → ℕ}
    (s : (l : Fin d) → Fin (p l)) (X : ((l : Fin d) → Fin (m l)) → ℂ) :
    rankDTwiddleMulMap n m s X =
      fun k ↦ (∏ l : Fin d, omega (n l) ^ ((k l).val * (s l).val)) * X k := rfl

/-- Coordinate evaluation of `rankDTwiddleMulMap`. -/
@[simp, grind =]
theorem rankDTwiddleMulMap_apply {d : ℕ} (n m : Fin d → ℕ) {p : Fin d → ℕ}
    (s : (l : Fin d) → Fin (p l)) (X : ((l : Fin d) → Fin (m l)) → ℂ)
    (k : (l : Fin d) → Fin (m l)) :
    rankDTwiddleMulMap n m s X k =
      (∏ l : Fin d, omega (n l) ^ ((k l).val * (s l).val)) * X k := rfl

/-- Transporting the tensor product of `twiddleMulMap` across `PiTensorProduct.piFunEquiv`
yields `rankDTwiddleMulMap`. -/
theorem piTensor_twiddleMulMap_eq {d : ℕ} (n m : Fin d → ℕ) {p : Fin d → ℕ}
    (s : (l : Fin d) → Fin (p l)) :
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (m l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ twiddleMulMap (n l) (m l) (s l)) ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (m l))).symm.toLinearMap =
      rankDTwiddleMulMap n m s := by
  refine piTensor_piFunEquiv_eq _ _ fun f k ↦ ?_
  rw [rankDTwiddleMulMap_apply, ← Finset.prod_mul_distrib]
  rfl

/-- Processor-local linear map for the initial computation superstep of the rank-$d$ parallel
four-step FFT on processor tuple $s$, applying `dftRankD (fun l ↦ n l / p l)` followed by
`rankDTwiddleMulMap`. -/
noncomputable def rankDFourStepLocalStep0Map {d : ℕ} (n p : Fin d → ℕ)
    (s : (l : Fin d) → Fin (p l)) :
    (((l : Fin d) → Fin (n l / p l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (n l / p l)) → ℂ) :=
  rankDTwiddleMulMap n (fun l ↦ n l / p l) s ∘ₗ dftRankD (fun l ↦ n l / p l)

/-- Unfolding identity for `rankDFourStepLocalStep0Map`. -/
theorem rankDFourStepLocalStep0Map_def {d : ℕ} (n p : Fin d → ℕ)
    (s : (l : Fin d) → Fin (p l)) :
    rankDFourStepLocalStep0Map n p s =
      rankDTwiddleMulMap n (fun l ↦ n l / p l) s ∘ₗ dftRankD (fun l ↦ n l / p l) := rfl

/-- Factored coordinate formula for `rankDFourStepLocalStep0Map` in terms of `dftRankD`. -/
theorem rankDFourStepLocalStep0Map_eq_twiddle_dft {d : ℕ} (n p : Fin d → ℕ)
    (s : (l : Fin d) → Fin (p l)) (X : ((l : Fin d) → Fin (n l / p l)) → ℂ)
    (k : (l : Fin d) → Fin (n l / p l)) :
    rankDFourStepLocalStep0Map n p s X k =
      (∏ l : Fin d, omega (n l) ^ ((k l).val * (s l).val)) *
        dftRankD (fun l ↦ n l / p l) X k := rfl

/-- Expanded coordinate evaluation of `rankDFourStepLocalStep0Map`. -/
@[simp, grind =]
theorem rankDFourStepLocalStep0Map_apply {d : ℕ} (n p : Fin d → ℕ)
    (s : (l : Fin d) → Fin (p l)) (X : ((l : Fin d) → Fin (n l / p l)) → ℂ)
    (k : (l : Fin d) → Fin (n l / p l)) :
    rankDFourStepLocalStep0Map n p s X k =
      (∏ l : Fin d, omega (n l) ^ ((k l).val * (s l).val)) *
        ∑ j : (l : Fin d) → Fin (n l / p l),
          X j * ∏ l : Fin d, omega (n l / p l) ^ ((j l).val * (k l).val) := rfl

/-- Transporting the tensor product of `fourStepLocalStep0Map` across
`PiTensorProduct.piFunEquiv` yields `rankDFourStepLocalStep0Map`. -/
theorem piTensor_fourStepLocalStep0Map_eq {d : ℕ} (n p : Fin d → ℕ)
    (s : (l : Fin d) → Fin (p l)) :
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l / p l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ fourStepLocalStep0Map (n l) (p l) (s l)) ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l / p l))).symm.toLinearMap =
      rankDFourStepLocalStep0Map n p s := by
  have hMap :
      (fun l ↦ fourStepLocalStep0Map (n l) (p l) (s l)) =
        fun l ↦ twiddleMulMap (n l) (n l / p l) (s l) ∘ₗ dft1D (n l / p l) :=
    funext fun l ↦ fourStepLocalStep0Map_def (n l) (p l) (s l)
  rw [hMap, rankDFourStepLocalStep0Map_def, ← piTensor_twiddleMulMap_eq n (fun l ↦ n l / p l) s,
    ← piTensor_dft1D_eq_dftRankD (fun l ↦ n l / p l)]
  ext x k
  simp [PiTensorProduct.map_tprod]

/-- Superstep 0 of the rank-$d$ parallel four-step FFT equals `ComputationSuperstep.ofArrayMaps`
of `rankDFourStepLocalStep0Map`. -/
theorem piTensor_fourStepComp0_eq {d : ℕ} (n p : Fin d → ℕ) :
    ComputationSuperstep.piTensor (fun l ↦ fourStepComp0 (n l) (p l)) =
      ComputationSuperstep.ofArrayMaps (rankDFourStepLocalStep0Map n p) := by
  have hComp : (fun l ↦ fourStepComp0 (n l) (p l)) =
      fun l ↦ ComputationSuperstep.ofArrayMaps (fourStepLocalStep0Map (n l) (p l)) :=
    funext fun l ↦ fourStepComp0_def (n l) (p l)
  rw [hComp, ComputationSuperstep.piTensor_ofArrayMaps]
  refine congrArg ComputationSuperstep.ofArrayMaps (funext fun s ↦ ?_)
  exact piTensor_fourStepLocalStep0Map_eq n p s

/-- Target processor coordinate of the rank-$d$ four-step redistribution superstep equals
`k l % p l` in dimension `l`. -/
@[simp, grind =]
theorem val_piTensor_fourStepComm1_targetProc {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) (s : (l : Fin d) → Fin (p l))
    (k : (l : Fin d) → Fin (n l / p l)) (l : Fin d) :
    ((CommunicationSuperstep.piTensor
        (fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))).targetProc s k l).val =
      (k l).val % p l := by
  rw [CommunicationSuperstep.piTensor_targetProc, val_fourStepComm1_targetProc]

/-- Target local index coordinate of the rank-$d$ four-step redistribution superstep equals
`(s l).val * (n l / p l ^ 2) + (k l).val / p l` in dimension `l`. -/
@[simp, grind =]
theorem val_piTensor_fourStepComm1_targetIdx {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) (s : (l : Fin d) → Fin (p l))
    (k : (l : Fin d) → Fin (n l / p l)) (l : Fin d) :
    ((CommunicationSuperstep.piTensor
        (fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))).targetIdx s k l).val =
      (s l).val * (n l / p l ^ 2) + (k l).val / p l := by
  rw [CommunicationSuperstep.piTensor_targetIdx, val_fourStepComm1_targetIdx]

/-- Strided-to-contiguous block transfer law for the rank-$d$ four-step communication superstep:
processor `P(k')` receives the strided subarray `X^{(s)}(k' : p : n/p)` in the contiguous block
`s * (n / p^2) + c`. -/
theorem piTensor_fourStepComm1_evalLocalArray_contig {α : Type*} {d : ℕ} (n p : Fin d → ℕ)
    (hp : ∀ l, 0 < p l) (hdvd : ∀ l, p l ^ 2 ∣ n l)
    (X : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → α)
    (s k' : (l : Fin d) → Fin (p l)) (c : (l : Fin d) → Fin (n l / p l ^ 2)) :
    (CommunicationSuperstep.piTensor
        (fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))).evalLocalArray X k'
        (fun l ↦ ⟨(s l).val * (n l / p l ^ 2) + (c l).val,
          fourStep_contig_index_lt (hp l) (hdvd l) (s l) (c l).isLt⟩) =
      X s (fun l ↦ ⟨(k' l).val + (c l).val * p l,
        fourStep_strided_local_index_lt (hp l) (hdvd l) (k' l) (c l).isLt⟩) := by
  set step := CommunicationSuperstep.piTensor
    (fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))
  set k : (l : Fin d) → Fin (n l / p l) :=
    fun l ↦ ⟨(k' l).val + (c l).val * p l,
      fourStep_strided_local_index_lt (hp l) (hdvd l) (k' l) (c l).isLt⟩
  have hproc : step.targetProc s k = k' := by
    ext l
    rw [val_piTensor_fourStepComm1_targetProc]
    dsimp only [k]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (k' l).isLt]
  have hidx : step.targetIdx s k =
      (fun l ↦ ⟨(s l).val * (n l / p l ^ 2) + (c l).val,
        fourStep_contig_index_lt (hp l) (hdvd l) (s l) (c l).isLt⟩) := by
    ext l
    rw [val_piTensor_fourStepComm1_targetIdx]
    dsimp only [k]
    rw [Nat.add_mul_div_right _ _ (hp l), Nat.div_eq_of_lt (k' l).isLt, zero_add]
  rw [← hproc, ← hidx]
  exact step.evalLocalArray_target X s k

/-- Processor-local linear map for the final computation superstep of the rank-$d$ parallel
four-step FFT, applying `dftRankD p` independently to each dimension-wise stride-$(n_l / p_l^2)$
subarray. -/
noncomputable def rankDFourStepLocalStep2Map {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    (((l : Fin d) → Fin (n l / p l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (n l / p l)) → ℂ) where
  toFun Y m :=
    have hmul : ∀ l, p l * (n l / p l ^ 2) = n l / p l := fun l ↦ by
      rw [sq, ← Nat.div_div_eq_div_mul, mul_comm,
        Nat.div_mul_cancel (dvd_div_of_sq_dvd (hp l) (hdvd l))]
    have hq : ∀ l, 0 < n l / p l ^ 2 :=
      fun l ↦ Nat.pos_of_mul_pos_left (hmul l ▸ Nat.zero_lt_of_lt (m l).isLt)
    let t : (l : Fin d) → Fin (n l / p l ^ 2) :=
      fun l ↦ ⟨(m l).val % (n l / p l ^ 2), Nat.mod_lt (m l).val (hq l)⟩
    let c : (l : Fin d) → Fin (p l) := fun l ↦
      ⟨(m l).val / (n l / p l ^ 2),
        (Nat.div_lt_iff_lt_mul (hq l)).mpr (by rw [hmul l]; exact (m l).isLt)⟩
    dftRankD p
      (fun j : (l : Fin d) → Fin (p l) ↦
        Y (fun l ↦ ⟨(t l).val + (j l).val * (n l / p l ^ 2),
          fourStep_step4_index_lt (hp l) (hdvd l) (t l).isLt (j l)⟩)) c
  map_add' Y₁ Y₂ := by
    ext m
    dsimp only
    exact congrFun (map_add (dftRankD p) _ _) _
  map_smul' r Y := by
    ext m
    dsimp only
    exact congrFun (map_smul (dftRankD p) r _) _

/-- Strided subarray evaluation property of `rankDFourStepLocalStep2Map`: at local multi-index
`l ↦ t l + c l * (n l / p l ^ 2)`, `rankDFourStepLocalStep2Map` evaluates `dftRankD p` on the
stride-$(n / p^2)$ subarray starting at `t`. -/
theorem rankDFourStepLocalStep2Map_strided {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) (Y : ((l : Fin d) → Fin (n l / p l)) → ℂ)
    (t : (l : Fin d) → Fin (n l / p l ^ 2)) (c : (l : Fin d) → Fin (p l)) :
    rankDFourStepLocalStep2Map n p hp hdvd Y
        (fun l ↦ ⟨(t l).val + (c l).val * (n l / p l ^ 2),
          fourStep_step4_index_lt (hp l) (hdvd l) (t l).isLt (c l)⟩) =
      dftRankD p
        (fun j : (l : Fin d) → Fin (p l) ↦
          Y (fun l ↦ ⟨(t l).val + (j l).val * (n l / p l ^ 2),
            fourStep_step4_index_lt (hp l) (hdvd l) (t l).isLt (j l)⟩)) c := by
  have hq : ∀ l, 0 < n l / p l ^ 2 := fun l ↦ Nat.zero_lt_of_lt (t l).isLt
  dsimp only [rankDFourStepLocalStep2Map, LinearMap.coe_mk, AddHom.coe_mk]
  have hmod : ∀ l, ((t l).val + (c l).val * (n l / p l ^ 2)) % (n l / p l ^ 2) = (t l).val :=
    fun l ↦ by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (t l).isLt]
  have hdiv : ∀ l, ((t l).val + (c l).val * (n l / p l ^ 2)) / (n l / p l ^ 2) = (c l).val :=
    fun l ↦ by rw [Nat.add_mul_div_right _ _ (hq l), Nat.div_eq_of_lt (t l).isLt, zero_add]
  have hslice :
      (fun j : (l : Fin d) → Fin (p l) ↦
        Y (fun l ↦ ⟨((t l).val + (c l).val * (n l / p l ^ 2)) % (n l / p l ^ 2) +
            (j l).val * (n l / p l ^ 2),
          fourStep_step4_index_lt (hp l) (hdvd l) (Nat.mod_lt _ (hq l)) (j l)⟩)) =
      (fun j : (l : Fin d) → Fin (p l) ↦
        Y (fun l ↦ ⟨(t l).val + (j l).val * (n l / p l ^ 2),
          fourStep_step4_index_lt (hp l) (hdvd l) (t l).isLt (j l)⟩)) := by
    ext j
    exact congrArg Y (funext fun l ↦ Fin.ext (by dsimp only; rw [hmod l]))
  rw [hslice]
  exact congrArg (dftRankD p _) (funext fun l ↦ Fin.ext (hdiv l))

/-- Transporting the tensor product of `fourStepLocalStep2Map` across
`PiTensorProduct.piFunEquiv` yields `rankDFourStepLocalStep2Map`. -/
theorem piTensor_fourStepLocalStep2Map_eq {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l / p l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ fourStepLocalStep2Map (n l) (p l) (hp l) (hdvd l)) ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l / p l))).symm.toLinearMap =
      rankDFourStepLocalStep2Map n p hp hdvd := by
  refine piTensor_piFunEquiv_eq _ _ fun f m ↦ ?_
  have hq : ∀ l, 0 < n l / p l ^ 2 :=
    fun l ↦ div_sq_pos_of_div_pos (hp l) (hdvd l) (Nat.zero_lt_of_lt (m l).isLt)
  set t : (l : Fin d) → Fin (n l / p l ^ 2) :=
    fun l ↦ ⟨(m l).val % (n l / p l ^ 2), Nat.mod_lt (m l).val (hq l)⟩
  set c : (l : Fin d) → Fin (p l) := fun l ↦
    ⟨(m l).val / (n l / p l ^ 2),
      (Nat.div_lt_iff_lt_mul (hq l)).mpr
        (by rw [mul_div_sq_eq_div (hp l) (hdvd l)]; exact (m l).isLt)⟩
  have hm : m = fun l ↦ ⟨(t l).val + (c l).val * (n l / p l ^ 2),
      fourStep_step4_index_lt (hp l) (hdvd l) (t l).isLt (c l)⟩ := by
    ext l
    dsimp only [t, c]
    rw [mul_comm, Nat.mod_add_div]
  rw [hm, rankDFourStepLocalStep2Map_strided, dftRankD_apply]
  have hprod :
      (∏ l : Fin d, fourStepLocalStep2Map (n l) (p l) (hp l) (hdvd l) (f l)
          ⟨(t l).val + (c l).val * (n l / p l ^ 2),
            fourStep_step4_index_lt (hp l) (hdvd l) (t l).isLt (c l)⟩) =
        ∏ l : Fin d, ∑ j : Fin (p l),
          f l ⟨(t l).val + j.val * (n l / p l ^ 2),
            fourStep_step4_index_lt (hp l) (hdvd l) (t l).isLt j⟩ *
          omega (p l) ^ (j.val * (c l).val) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [fourStepLocalStep2Map_strided, dft1D_apply]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Superstep 2 of the rank-$d$ parallel four-step FFT equals `ComputationSuperstep.ofArrayMaps`
of `rankDFourStepLocalStep2Map`. -/
theorem piTensor_fourStepComp2_eq {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    ComputationSuperstep.piTensor (fun l ↦ fourStepComp2 (n l) (p l) (hp l) (hdvd l)) =
      ComputationSuperstep.ofArrayMaps (fun _ ↦ rankDFourStepLocalStep2Map n p hp hdvd) := by
  have hComp : (fun l ↦ fourStepComp2 (n l) (p l) (hp l) (hdvd l)) =
      fun l ↦ ComputationSuperstep.ofArrayMaps
        (fun _ ↦ fourStepLocalStep2Map (n l) (p l) (hp l) (hdvd l)) :=
    funext fun l ↦ fourStepComp2_def (n l) (p l) (hp l) (hdvd l)
  rw [hComp, ComputationSuperstep.piTensor_ofArrayMaps]
  refine congrArg ComputationSuperstep.ofArrayMaps (funext fun _ ↦ ?_)
  exact piTensor_fourStepLocalStep2Map_eq n p hp hdvd

/-- Direct SPMD local-array execution of the rank-$d$ parallel four-step FFT across the
$p_1 \times \cdots \times p_d$ processor grid. -/
noncomputable def parallelRankDFourStepSPMD {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ :=
  let X₁ := fun s ↦ rankDFourStepLocalStep0Map n p s (Xloc s)
  let Y₀ := (CommunicationSuperstep.piTensor
    (fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))).evalLocalArray X₁
  fun s ↦ rankDFourStepLocalStep2Map n p hp hdvd (Y₀ s)

/-- Unfolding identity for `parallelRankDFourStepSPMD`. -/
theorem parallelRankDFourStepSPMD_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    parallelRankDFourStepSPMD n p hp hdvd Xloc =
      fun s ↦ rankDFourStepLocalStep2Map n p hp hdvd
        ((CommunicationSuperstep.piTensor
          (fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))).evalLocalArray
          (fun s' ↦ rankDFourStepLocalStep0Map n p s' (Xloc s')) s) := rfl

/-- Processor-wise evaluation of `parallelRankDFourStepSPMD`. -/
theorem parallelRankDFourStepSPMD_apply {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ)
    (s : (l : Fin d) → Fin (p l)) :
    parallelRankDFourStepSPMD n p hp hdvd Xloc s =
      rankDFourStepLocalStep2Map n p hp hdvd
        ((CommunicationSuperstep.piTensor
          (fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))).evalLocalArray
          (fun s' ↦ rankDFourStepLocalStep0Map n p s' (Xloc s')) s) := rfl

/-- Rank-$d$ parallel four-step FFT `LinearBSPAlgorithm` constructed via `rankDTensorBSP` from
the factorwise rank-1 algorithms `rankOneFourStepBSP`. -/
noncomputable def rankDFourStepBSP {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    LinearBSPAlgorithm ℂ ((l : Fin d) → Fin (p l)) [.computation, .communication, .computation]
      ((l : Fin d) → Fin (n l)) ((l : Fin d) → Fin (n l)) :=
  rankDTensorBSP (fun l ↦ rankOneFourStepBSP (n l) (p l) (hp l) (hdvd l))

/-- Unfolding identity for `rankDFourStepBSP`. -/
theorem rankDFourStepBSP_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    rankDFourStepBSP n p hp hdvd =
      rankDTensorBSP (fun l ↦ rankOneFourStepBSP (n l) (p l) (hp l) (hdvd l)) := rfl

/-- Input distribution of `rankDFourStepBSP` is `rankDCyclicDistribution`. -/
@[simp]
theorem rankDFourStepBSP_inDistr {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    (rankDFourStepBSP n p hp hdvd).inDistr =
      rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd (hdvd l)) := rfl

/-- Output distribution of `rankDFourStepBSP` is `rankDCyclicDistribution`. -/
@[simp]
theorem rankDFourStepBSP_outDistr {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    (rankDFourStepBSP n p hp hdvd).outDistr =
      rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd (hdvd l)) := rfl

/-- Explicit three-superstep sequence of `rankDFourStepBSP`. -/
theorem rankDFourStepBSP_steps {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    (rankDFourStepBSP n p hp hdvd).steps =
      .comp (ComputationSuperstep.piTensor fun l ↦ fourStepComp0 (n l) (p l))
        (.comm (CommunicationSuperstep.piTensor
            fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))
          (.comp (ComputationSuperstep.piTensor
              fun l ↦ fourStepComp2 (n l) (p l) (hp l) (hdvd l)) .nil)) := rfl

/-- Global array map of `rankDFourStepBSP` reconstructs `parallelRankDFourStepSPMD` under
`rankDCyclicDistribution`. -/
theorem rankDFourStepBSP_globalArrayLinearMap_apply {d : ℕ} (n p : Fin d → ℕ)
    (hp : ∀ l, 0 < p l) (hdvd : ∀ l, p l ^ 2 ∣ n l)
    (X : ((l : Fin d) → Fin (n l)) → ℂ) :
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd (hdvd l))
    (rankDFourStepBSP n p hp hdvd).globalArrayLinearMap X =
      φ.globalView (parallelRankDFourStepSPMD n p hp hdvd (φ.localView X)) := by
  dsimp only
  set φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd (hdvd l))
  rw [globalArrayLinearMap_apply_eq_evalLocal]
  change freeToArrayEquiv ℂ ((l : Fin d) → Fin (n l))
      (φ.piFreeEquiv ℂ
        ((SuperstepSeq.comp (ComputationSuperstep.piTensor fun l ↦ fourStepComp0 (n l) (p l))
            (.comm (CommunicationSuperstep.piTensor
                fun l ↦ fourStepComm1 (n l) (p l) (hp l) (hdvd l))
              (.comp (ComputationSuperstep.piTensor
                  fun l ↦ fourStepComp2 (n l) (p l) (hp l) (hdvd l)) .nil))).evalLocal
          ((φ.piFreeEquiv ℂ).symm
            ((freeToArrayEquiv ℂ ((l : Fin d) → Fin (n l))).symm X)))) =
    φ.globalView (parallelRankDFourStepSPMD n p hp hdvd (φ.localView X))
  rw [piTensor_fourStepComp0_eq, piTensor_fourStepComp2_eq,
    piFreeEquiv_symm_freeToArrayEquiv_symm, SuperstepSeq.evalLocal_comp,
    evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_comm, evalLocal_comm_symm,
    SuperstepSeq.evalLocal_comp, evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_nil,
    freeToArrayEquiv_piFreeEquiv_symm]
  rfl

/-- Under `rankDCyclicDistribution.viewEquiv`, `(rankDFourStepBSP n p hp hdvd).globalArrayLinearMap`
matches `parallelRankDFourStepSPMD n p hp hdvd` on local processor arrays. -/
theorem rankDFourStepBSP_viewEquiv_eq_spmd {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd (hdvd l))
    φ.viewEquiv ((rankDFourStepBSP n p hp hdvd).globalArrayLinearMap (φ.viewEquiv.symm Xloc)) =
      parallelRankDFourStepSPMD n p hp hdvd Xloc := by
  dsimp only
  rw [Distribution.viewEquiv_apply, Distribution.viewEquiv_symm_apply,
    rankDFourStepBSP_globalArrayLinearMap_apply, Distribution.localView_globalView,
    Distribution.localView_globalView]

/-- Correctness of `rankDFourStepBSP` on complex arrays: for all `d`, `n`, and `p` with
`∀ l, 0 < p l` and `∀ l, p l ^ 2 ∣ n l`, `rankDFourStepBSP n p hp hdvd` computes `dftRankD n`. -/
theorem rankDFourStepBSP_computesOnArrays {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    (rankDFourStepBSP n p hp hdvd).ComputesOnArrays (dftRankD n) := by
  have hTensor := rankDTensorBSP_computesOnArrays
    (fun l : Fin d ↦ rankOneFourStepBSP_computesOnArrays (n l) (p l) (hp l) (hdvd l))
  rwa [← rankDFourStepBSP_def, piTensor_dft1D_eq_dftRankD n] at hTensor

/-- Free-module formulation of correctness for `rankDFourStepBSP`. -/
theorem rankDFourStepBSP_computes {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ^ 2 ∣ n l) :
    (rankDFourStepBSP n p hp hdvd).Computes
      ((freeToArrayEquiv ℂ ((l : Fin d) → Fin (n l))).symm.toLinearMap ∘ₗ dftRankD n ∘ₗ
        (freeToArrayEquiv ℂ ((l : Fin d) → Fin (n l))).toLinearMap) :=
  (LinearBSPAlgorithm.computesOnArrays_iff_computes _ _).mp
    (rankDFourStepBSP_computesOnArrays n p hp hdvd)

/-! ### Part 2: Section 5.2.2 — Rank-$d$ parallel DCT-II -/

/-- Processor-local rank-$d$ duplication linear map for the first stage of the parallel DCT-II,
mapping `X^{(s)}` of shape `∏ l, (n l / p l)` to `W^{(s)}` of shape `∏ l, (2 * n l / p l)` by
repeating along each axis. -/
def rankDDCTLocalDupMap {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    (((l : Fin d) → Fin (n l / p l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (2 * n l / p l)) → ℂ) where
  toFun X j := X fun l ↦
    if h : (j l).val < n l / p l then ⟨(j l).val, h⟩
    else ⟨(j l).val - n l / p l, by have := two_mul_div_eq (hp l) (hdvd l); omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `rankDDCTLocalDupMap`. -/
theorem rankDDCTLocalDupMap_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (X : ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    rankDDCTLocalDupMap n p hp hdvd X = fun j ↦ X fun l ↦
      if h : (j l).val < n l / p l then ⟨(j l).val, h⟩
      else ⟨(j l).val - n l / p l, by have := two_mul_div_eq (hp l) (hdvd l); omega⟩ := rfl

/-- Coordinate evaluation of `rankDDCTLocalDupMap` at `j`. -/
@[simp, grind =]
theorem rankDDCTLocalDupMap_apply {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (X : ((l : Fin d) → Fin (n l / p l)) → ℂ)
    (j : (l : Fin d) → Fin (2 * n l / p l)) :
    rankDDCTLocalDupMap n p hp hdvd X j = X fun l ↦
      if h : (j l).val < n l / p l then ⟨(j l).val, h⟩
      else ⟨(j l).val - n l / p l, by have := two_mul_div_eq (hp l) (hdvd l); omega⟩ := rfl

/-- Block evaluation of `rankDDCTLocalDupMap` at `c * (n / p) + k`: for every
`c : Fin d → Fin 2` and `k : (l : Fin d) → Fin (n l / p l)`, `W^{(s)}[c * (n/p) + k] = X^{(s)}[k]`.
-/
theorem rankDDCTLocalDupMap_apply_mul_add {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (X : ((l : Fin d) → Fin (n l / p l)) → ℂ) (c : Fin d → Fin 2)
    (k : (l : Fin d) → Fin (n l / p l)) :
    rankDDCTLocalDupMap n p hp hdvd X
        (fun l ↦ ⟨(c l).val * (n l / p l) + (k l).val,
          dct_dup_mul_add_lt (hp l) (hdvd l) (c l) (k l)⟩) = X k := by
  rw [rankDDCTLocalDupMap_apply]
  refine congrArg X (funext fun l ↦ ?_)
  rcases Nat.lt_or_ge ((c l).val) 1 with h0 | h1
  · have hc0 : (c l).val = 0 := by omega
    have hlt : (c l).val * (n l / p l) + (k l).val < n l / p l := by
      rw [hc0, zero_mul, zero_add]; exact (k l).isLt
    simp only [hlt, ↓reduceDIte]
    exact Fin.ext (by dsimp only; rw [hc0, zero_mul, zero_add])
  · have hc1 : (c l).val = 1 := by have := (c l).isLt; omega
    have hnot : ¬ (c l).val * (n l / p l) + (k l).val < n l / p l := by
      rw [hc1, one_mul]; omega
    simp only [hnot, ↓reduceDIte]
    exact Fin.ext (by dsimp only; rw [hc1, one_mul]; omega)

/-- Transporting the tensor product of `dctLocalDupMap` across `PiTensorProduct.piFunEquiv`
yields `rankDDCTLocalDupMap`. -/
theorem piTensor_dctLocalDupMap_eq {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (2 * n l / p l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ dctLocalDupMap (n l) (p l) (hp l) (hdvd l)) ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l / p l))).symm.toLinearMap =
      rankDDCTLocalDupMap n p hp hdvd := by
  refine piTensor_piFunEquiv_eq _ _ fun f j ↦ ?_
  rw [rankDDCTLocalDupMap_apply]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [dctLocalDupMap_apply]
  dsimp only
  split_ifs <;> rfl

/-- The duplication computation superstep of `rankDDCTIIBSP` equals
`ComputationSuperstep.ofArrayMaps (fun _ ↦ rankDDCTLocalDupMap n p hp hdvd)`. -/
theorem piTensor_dctDupComp_eq {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    ComputationSuperstep.piTensor (fun l ↦ dctDupComp (n l) (p l) (hp l) (hdvd l)) =
      ComputationSuperstep.ofArrayMaps (fun _ ↦ rankDDCTLocalDupMap n p hp hdvd) := by
  have hComp : (fun l ↦ dctDupComp (n l) (p l) (hp l) (hdvd l)) =
      fun l ↦ ComputationSuperstep.ofArrayMaps
        (fun _ ↦ dctLocalDupMap (n l) (p l) (hp l) (hdvd l)) :=
    funext fun l ↦ dctDupComp_def (n l) (p l) (hp l) (hdvd l)
  rw [hComp, ComputationSuperstep.piTensor_ofArrayMaps]
  refine congrArg ComputationSuperstep.ofArrayMaps (funext fun _ ↦ ?_)
  exact piTensor_dctLocalDupMap_eq n p hp hdvd

/-- Target processor coordinate of the rank-$d$ DCT-II reversal communication superstep equals
`dctReversalPsi (n l) (p l) (s l).val (k l).val` in dimension `l`. -/
@[simp, grind =]
theorem val_piTensor_dctReversalComm_targetProc {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l))
    (k : (l : Fin d) → Fin (2 * n l / p l)) (l : Fin d) :
    ((CommunicationSuperstep.piTensor
        (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).targetProc s k l).val =
      dctReversalPsi (n l) (p l) (s l).val (k l).val := by
  rw [CommunicationSuperstep.piTensor_targetProc, val_dctReversalComm_targetProc]

/-- Target local index coordinate of the rank-$d$ DCT-II reversal communication superstep equals
`dctReversalRho (n l) (p l) (k l).val` in dimension `l`. -/
@[simp, grind =]
theorem val_piTensor_dctReversalComm_targetIdx {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l))
    (k : (l : Fin d) → Fin (2 * n l / p l)) (l : Fin d) :
    ((CommunicationSuperstep.piTensor
        (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).targetIdx s k l).val =
      dctReversalRho (n l) (p l) (k l).val := by
  rw [CommunicationSuperstep.piTensor_targetIdx, val_dctReversalComm_targetIdx]

/-- Local array transfer law for the rank-$d$ DCT-II reversal communication superstep:
`W'^{((ψ₁ × ⋯ × ψ_d)(s, k))}[(ρ₁ × ⋯ × ρ_d)(k)] = W^{(s)}[k]`. -/
theorem piTensor_dctReversalComm_evalLocalArray_target {α : Type*} {d : ℕ} (n p : Fin d → ℕ)
    (hp : ∀ l, 0 < p l) (hdvd : ∀ l, p l ∣ n l)
    (W : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (2 * n l / p l)) → α)
    (s : (l : Fin d) → Fin (p l)) (k : (l : Fin d) → Fin (2 * n l / p l)) :
    (CommunicationSuperstep.piTensor
        (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray W
        (fun l ↦ ⟨dctReversalPsi (n l) (p l) (s l).val (k l).val,
          dctReversalPsi_lt (s l) (k l).val⟩)
        (fun l ↦ ⟨dctReversalRho (n l) (p l) (k l).val,
          dctReversalRho_lt (hp l) (hdvd l) (k l)⟩) =
      W s k := by
  set step := CommunicationSuperstep.piTensor
    (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))
  have hproc : step.targetProc s k =
      fun l ↦ ⟨dctReversalPsi (n l) (p l) (s l).val (k l).val,
        dctReversalPsi_lt (s l) (k l).val⟩ := by
    ext l; exact val_piTensor_dctReversalComm_targetProc n p hp hdvd s k l
  have hidx : step.targetIdx s k =
      fun l ↦ ⟨dctReversalRho (n l) (p l) (k l).val,
        dctReversalRho_lt (hp l) (hdvd l) (k l)⟩ := by
    ext l; exact val_piTensor_dctReversalComm_targetIdx n p hp hdvd s k l
  rw [← hproc, ← hidx]
  exact step.evalLocalArray_target W s k

/-- Repaired processor-local extraction linear map for the rank-$d$ parallel DCT-II on processor
tuple $s$, projecting to the lower local block $k \in \prod_l [n_l / p_l]$ and scaling by
$\prod_{l=0}^{d-1} \frac{1}{2}\omega_{2n_l}^{(s_l + k_l p_l)/2}$. -/
noncomputable def rankDDCTLocalExtractMap {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l)) :
    (((l : Fin d) → Fin (2 * n l / p l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (n l / p l)) → ℂ) where
  toFun Z k :=
    (∏ l : Fin d, (1 / 2 : ℂ) * halfOmega2n (n l) ((s l).val + (k l).val * p l)) *
      Z (fun l ↦ ⟨(k l).val, dct_local_cast_lt (hp l) (hdvd l) (k l)⟩)
  map_add' Z₁ Z₂ := by ext k; dsimp only [Pi.add_apply]; ring
  map_smul' r Z := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Unfolding identity for `rankDDCTLocalExtractMap`. -/
theorem rankDDCTLocalExtractMap_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l))
    (Z : ((l : Fin d) → Fin (2 * n l / p l)) → ℂ) :
    rankDDCTLocalExtractMap n p hp hdvd s Z = fun k ↦
      (∏ l : Fin d, (1 / 2 : ℂ) * halfOmega2n (n l) ((s l).val + (k l).val * p l)) *
        Z (fun l ↦ ⟨(k l).val, dct_local_cast_lt (hp l) (hdvd l) (k l)⟩) := rfl

/-- Coordinate evaluation of `rankDDCTLocalExtractMap`. -/
@[simp, grind =]
theorem rankDDCTLocalExtractMap_apply {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l))
    (Z : ((l : Fin d) → Fin (2 * n l / p l)) → ℂ) (k : (l : Fin d) → Fin (n l / p l)) :
    rankDDCTLocalExtractMap n p hp hdvd s Z k =
      (∏ l : Fin d, (1 / 2 : ℂ) * halfOmega2n (n l) ((s l).val + (k l).val * p l)) *
        Z (fun l ↦ ⟨(k l).val, dct_local_cast_lt (hp l) (hdvd l) (k l)⟩) := rfl

/-- Transporting the tensor product of `dctLocalExtractMap` across `PiTensorProduct.piFunEquiv`
yields `rankDDCTLocalExtractMap`. -/
theorem piTensor_dctLocalExtractMap_eq {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l)) :
    (PiTensorProduct.piFunEquiv (R := ℂ) (fun l : Fin d ↦ Fin (n l / p l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ dctLocalExtractMap (n l) (p l) (hp l) (hdvd l) (s l)) ∘ₗ
        (PiTensorProduct.piFunEquiv (R := ℂ)
          (fun l : Fin d ↦ Fin (2 * n l / p l))).symm.toLinearMap =
      rankDDCTLocalExtractMap n p hp hdvd s := by
  refine piTensor_piFunEquiv_eq _ _ fun f k ↦ ?_
  rw [rankDDCTLocalExtractMap_apply, ← Finset.prod_mul_distrib]
  rfl

/-- The extraction computation superstep of `rankDDCTIIBSP` equals
`ComputationSuperstep.ofArrayMaps (rankDDCTLocalExtractMap n p hp hdvd)`. -/
theorem piTensor_dctExtractComp_eq {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    ComputationSuperstep.piTensor (fun l ↦ dctExtractComp (n l) (p l) (hp l) (hdvd l)) =
      ComputationSuperstep.ofArrayMaps (rankDDCTLocalExtractMap n p hp hdvd) := by
  have hComp : (fun l ↦ dctExtractComp (n l) (p l) (hp l) (hdvd l)) =
      fun l ↦ ComputationSuperstep.ofArrayMaps (dctLocalExtractMap (n l) (p l) (hp l) (hdvd l)) :=
    funext fun l ↦ dctExtractComp_def (n l) (p l) (hp l) (hdvd l)
  rw [hComp, ComputationSuperstep.piTensor_ofArrayMaps]
  refine congrArg ComputationSuperstep.ofArrayMaps (funext fun s ↦ ?_)
  exact piTensor_dctLocalExtractMap_eq n p hp hdvd s

/-- Direct SPMD local-array execution of the repaired rank-$d$ parallel DCT-II across the
$p_1 \times \cdots \times p_d$ processor grid. -/
noncomputable def parallelRankDDCTIISPMD {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ :=
  let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  let W := fun s ↦ rankDDCTLocalDupMap n p hp hdvd (Xloc s)
  let W' := (CommunicationSuperstep.piTensor
    (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray W
  let Z := parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2 W'
  fun s ↦ rankDDCTLocalExtractMap n p hp hdvd s (Z s)

/-- Unfolding identity for `parallelRankDDCTIISPMD`. -/
theorem parallelRankDDCTIISPMD_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    parallelRankDDCTIISPMD n p hp hdvd2 Xloc =
      let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
      fun s ↦ rankDDCTLocalExtractMap n p hp hdvd s
        (parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2
          ((CommunicationSuperstep.piTensor
            (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray
            (fun s' ↦ rankDDCTLocalDupMap n p hp hdvd (Xloc s'))) s) := rfl

/-- Rank-$d$ parallel DCT-II `LinearBSPAlgorithm` constructed via `rankDTensorBSP` from the
factorwise rank-1 algorithms `rankOneDCTIIBSP`. -/
noncomputable def rankDDCTIIBSP {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    LinearBSPAlgorithm ℂ ((l : Fin d) → Fin (p l))
      [.computation, .communication, .computation, .communication, .computation, .computation]
      ((l : Fin d) → Fin (n l)) ((l : Fin d) → Fin (n l)) :=
  rankDTensorBSP (fun l ↦ rankOneDCTIIBSP (n l) (p l) (hp l) (hdvd2 l))

/-- Unfolding identity for `rankDDCTIIBSP`. -/
theorem rankDDCTIIBSP_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    rankDDCTIIBSP n p hp hdvd2 =
      rankDTensorBSP (fun l ↦ rankOneDCTIIBSP (n l) (p l) (hp l) (hdvd2 l)) := rfl

/-- Input distribution of `rankDDCTIIBSP` is `rankDCyclicDistribution`. -/
@[simp]
theorem rankDDCTIIBSP_inDistr {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    (rankDDCTIIBSP n p hp hdvd2).inDistr =
      rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)) := rfl

/-- Output distribution of `rankDDCTIIBSP` is `rankDCyclicDistribution`. -/
@[simp]
theorem rankDDCTIIBSP_outDistr {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    (rankDDCTIIBSP n p hp hdvd2).outDistr =
      rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)) := rfl

/-- Explicit six-superstep sequence of `rankDDCTIIBSP`. -/
theorem rankDDCTIIBSP_steps {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
    (rankDDCTIIBSP n p hp hdvd2).steps =
      .comp (ComputationSuperstep.piTensor fun l ↦ dctDupComp (n l) (p l) (hp l) (hdvd l))
        (.comm (CommunicationSuperstep.piTensor
            fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))
          (.comp (ComputationSuperstep.piTensor fun l ↦ fourStepComp0 (2 * n l) (p l))
            (.comm (CommunicationSuperstep.piTensor
                fun l ↦ fourStepComm1 (2 * n l) (p l) (hp l) (hdvd2 l))
              (.comp (ComputationSuperstep.piTensor
                  fun l ↦ fourStepComp2 (2 * n l) (p l) (hp l) (hdvd2 l))
                (.comp (ComputationSuperstep.piTensor
                    fun l ↦ dctExtractComp (n l) (p l) (hp l) (hdvd l)) .nil))))) := rfl

/-- Stage decomposition of `rankDDCTIIBSP` into rank-$d$ mirror extension, `rankDFourStepBSP` on
`2 * n`, and rank-$d$ local extraction. -/
theorem rankDDCTIIBSP_eq_seqComp {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
    rankDDCTIIBSP n p hp hdvd2 =
      (rankDTensorBSP fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).seqComp
        ((rankDFourStepBSP (fun l ↦ 2 * n l) p hp hdvd2).seqComp
          (rankDTensorBSP fun l ↦ dctExtractStageBSP (n l) (p l) (hp l) (hdvd l))) := by
  dsimp only
  set hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  rw [rankDDCTIIBSP_def, rankDTensorBSP_def]
  have hAlg :
      (fun l : Fin d ↦ rankOneDCTIIBSP (n l) (p l) (hp l) (hdvd2 l)) =
        fun l ↦ (dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).seqComp
          ((rankOneFourStepBSP (2 * n l) (p l) (hp l) (hdvd2 l)).seqComp
            (dctExtractStageBSP (n l) (p l) (hp l) (hdvd l))) :=
    funext fun l ↦ rankOneDCTIIBSP_def (n l) (p l) (hp l) (hdvd2 l)
  rw [hAlg]
  have h1 :
      LinearBSPAlgorithm.piTensor (fun l ↦ (dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).seqComp
        ((rankOneFourStepBSP (2 * n l) (p l) (hp l) (hdvd2 l)).seqComp
          (dctExtractStageBSP (n l) (p l) (hp l) (hdvd l)))) =
      (LinearBSPAlgorithm.piTensor
          fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).seqComp
        (LinearBSPAlgorithm.piTensor fun l ↦
          (rankOneFourStepBSP (2 * n l) (p l) (hp l) (hdvd2 l)).seqComp
            (dctExtractStageBSP (n l) (p l) (hp l) (hdvd l))) := by
    exact LinearBSPAlgorithm.piTensor_seqComp _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h1]
  have h2 :
      LinearBSPAlgorithm.piTensor (fun l ↦
        (rankOneFourStepBSP (2 * n l) (p l) (hp l) (hdvd2 l)).seqComp
          (dctExtractStageBSP (n l) (p l) (hp l) (hdvd l))) =
      (rankDFourStepBSP (fun l ↦ 2 * n l) p hp hdvd2).seqComp
        (rankDTensorBSP fun l ↦ dctExtractStageBSP (n l) (p l) (hp l) (hdvd l)) :=
    LinearBSPAlgorithm.piTensor_seqComp _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hCongr :
      ∀ (B₁ B₂ : LinearBSPAlgorithm ℂ ((l : Fin d) → Fin (p l))
          [.computation, .communication, .computation, .computation]
          ((l : Fin d) → Fin (2 * n l)) ((l : Fin d) → Fin (n l)))
        (hI₁ : (LinearBSPAlgorithm.piTensor
          fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).Iout = B₁.Iin)
        (hD₁ : hI₁ ▸ (LinearBSPAlgorithm.piTensor
          fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).outDistr = B₁.inDistr)
        (hI₂ : (rankDTensorBSP
          fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).Iout = B₂.Iin)
        (hD₂ : hI₂ ▸ (rankDTensorBSP
          fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).outDistr = B₂.inDistr),
        B₁ = B₂ →
        (LinearBSPAlgorithm.piTensor
            fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).seqComp B₁ hI₁ hD₁ =
          (rankDTensorBSP
            fun l ↦ dctExtendStageBSP (n l) (p l) (hp l) (hdvd l)).seqComp B₂ hI₂ hD₂ := by
    intro B₁ B₂ hI₁ hD₁ hI₂ hD₂ hB
    cases hB
    rfl
  exact hCongr _ _ _ _ _ _ h2

/-- Global array map of `rankDDCTIIBSP` reconstructs `parallelRankDDCTIISPMD` under
`rankDCyclicDistribution`. -/
theorem rankDDCTIIBSP_globalArrayLinearMap_apply {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) (X : ((l : Fin d) → Fin (n l)) → ℂ) :
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l))
    (rankDDCTIIBSP n p hp hdvd2).globalArrayLinearMap X =
      φ.globalView (parallelRankDDCTIISPMD n p hp hdvd2 (φ.localView X)) := by
  dsimp only
  set hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  set φ := rankDCyclicDistribution n p hp hdvd
  let A : LinearBSPAlgorithm ℂ ((l : Fin d) → Fin (p l))
      [.computation, .communication, .computation, .communication, .computation, .computation]
      ((l : Fin d) → Fin (n l)) ((l : Fin d) → Fin (n l)) :=
    ⟨fun _ ↦ (l : Fin d) → Fin (n l / p l), fun _ ↦ (l : Fin d) → Fin (n l / p l), φ, φ,
      .comp (ComputationSuperstep.piTensor fun l ↦ dctDupComp (n l) (p l) (hp l) (hdvd l))
        (.comm (CommunicationSuperstep.piTensor
            fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))
          (.comp (ComputationSuperstep.piTensor fun l ↦ fourStepComp0 (2 * n l) (p l))
            (.comm (CommunicationSuperstep.piTensor
                fun l ↦ fourStepComm1 (2 * n l) (p l) (hp l) (hdvd2 l))
              (.comp (ComputationSuperstep.piTensor
                  fun l ↦ fourStepComp2 (2 * n l) (p l) (hp l) (hdvd2 l))
                (.comp (ComputationSuperstep.piTensor
                    fun l ↦ dctExtractComp (n l) (p l) (hp l) (hdvd l)) .nil)))))⟩
  have hA : rankDDCTIIBSP n p hp hdvd2 = A := rfl
  rw [hA, globalArrayLinearMap_apply_eq_evalLocal]
  dsimp only [A]
  rw [piTensor_dctDupComp_eq, piTensor_fourStepComp0_eq, piTensor_fourStepComp2_eq,
    piTensor_dctExtractComp_eq, piFreeEquiv_symm_freeToArrayEquiv_symm,
    SuperstepSeq.evalLocal_comp, evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_comm,
    evalLocal_comm_symm, SuperstepSeq.evalLocal_comp, evalLocal_ofArrayMaps_symm,
    SuperstepSeq.evalLocal_comm, evalLocal_comm_symm, SuperstepSeq.evalLocal_comp,
    evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_comp, evalLocal_ofArrayMaps_symm,
    SuperstepSeq.evalLocal_nil, freeToArrayEquiv_piFreeEquiv_symm]
  rfl

/-- Under `rankDCyclicDistribution.viewEquiv`, `(rankDDCTIIBSP n p hp hdvd2).globalArrayLinearMap`
matches `parallelRankDDCTIISPMD n p hp hdvd2` on local processor arrays. -/
theorem rankDDCTIIBSP_viewEquiv_eq_spmd {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l))
    φ.viewEquiv ((rankDDCTIIBSP n p hp hdvd2).globalArrayLinearMap (φ.viewEquiv.symm Xloc)) =
      parallelRankDDCTIISPMD n p hp hdvd2 Xloc := by
  dsimp only
  rw [Distribution.viewEquiv_apply, Distribution.viewEquiv_symm_apply,
    rankDDCTIIBSP_globalArrayLinearMap_apply, Distribution.localView_globalView,
    Distribution.localView_globalView]

/-- Correctness of `rankDDCTIIBSP` on complex arrays: for all `d`, `n`, and `p` with
`∀ l, 0 < p l` and `∀ l, p l ^ 2 ∣ 2 * n l`, `rankDDCTIIBSP n p hp hdvd2` computes `dctIIRankD n`.
-/
theorem rankDDCTIIBSP_computesOnArrays {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    (rankDDCTIIBSP n p hp hdvd2).ComputesOnArrays (dctIIRankD n) := by
  have hTensor := rankDTensorBSP_computesOnArrays
    (fun l : Fin d ↦ rankOneDCTIIBSP_computesOnArrays (n l) (p l) (hp l) (hdvd2 l))
  rwa [← rankDDCTIIBSP_def, piTensor_dctII1D_eq_dctIIRankD n] at hTensor

/-- Free-module formulation of correctness for `rankDDCTIIBSP`. -/
theorem rankDDCTIIBSP_computes {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l) :
    (rankDDCTIIBSP n p hp hdvd2).Computes
      ((freeToArrayEquiv ℂ ((l : Fin d) → Fin (n l))).symm.toLinearMap ∘ₗ dctIIRankD n ∘ₗ
        (freeToArrayEquiv ℂ ((l : Fin d) → Fin (n l))).toLinearMap) :=
  (LinearBSPAlgorithm.computesOnArrays_iff_computes _ _).mp
    (rankDDCTIIBSP_computesOnArrays n p hp hdvd2)

/-! ### Part 3: Counterexamples to the literal extraction formulas -/

/-- Literal post-DFT extraction map from Algorithm 5.2 (`paper.tex:850`) omitting the factor
`1 / 2` and evaluating `halfOmega2n` at the local index `k l` rather than the global frequency
index `s l + k l * p l`. -/
noncomputable def literalAlg52ExtractMap {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    (((l : Fin d) → Fin (2 * n l / p l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (n l / p l)) → ℂ) where
  toFun Z k := (∏ l : Fin d, halfOmega2n (n l) (k l).val) *
    Z (fun l ↦ ⟨(k l).val, dct_local_cast_lt (hp l) (hdvd l) (k l)⟩)
  map_add' Z₁ Z₂ := by ext k; dsimp only [Pi.add_apply]; ring
  map_smul' r Z := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Coordinate evaluation of `literalAlg52ExtractMap`. -/
@[simp, grind =]
theorem literalAlg52ExtractMap_apply {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (Z : ((l : Fin d) → Fin (2 * n l / p l)) → ℂ)
    (k : (l : Fin d) → Fin (n l / p l)) :
    literalAlg52ExtractMap n p hp hdvd Z k =
      (∏ l : Fin d, halfOmega2n (n l) (k l).val) *
        Z (fun l ↦ ⟨(k l).val, dct_local_cast_lt (hp l) (hdvd l) (k l)⟩) := rfl

/-- Literal SPMD algorithm obtained by using `literalAlg52ExtractMap` in the final stage. -/
noncomputable def literalAlg52DCTIISPMD {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ :=
  let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  let W := fun s ↦ rankDDCTLocalDupMap n p hp hdvd (Xloc s)
  let W' := (CommunicationSuperstep.piTensor
    (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray W
  let Z := parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2 W'
  fun s ↦ literalAlg52ExtractMap n p hp hdvd (Z s)

/-- Unfolding identity for `literalAlg52DCTIISPMD`. -/
theorem literalAlg52DCTIISPMD_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    literalAlg52DCTIISPMD n p hp hdvd2 Xloc =
      let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
      fun s ↦ literalAlg52ExtractMap n p hp hdvd
        (parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2
          ((CommunicationSuperstep.piTensor
            (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray
            (fun s' ↦ rankDDCTLocalDupMap n p hp hdvd (Xloc s'))) s) := rfl

/-- Literal post-DFT extraction map from Section 5.2.2 (`paper.tex:815`) retaining the factor
`1 / 2` per dimension but still evaluating `halfOmega2n` at the local index `k l` rather than the
global frequency index `s l + k l * p l`. -/
noncomputable def literalSec522ExtractMap {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    (((l : Fin d) → Fin (2 * n l / p l)) → ℂ) →ₗ[ℂ] (((l : Fin d) → Fin (n l / p l)) → ℂ) where
  toFun Z k := (∏ l : Fin d, (1 / 2 : ℂ) * halfOmega2n (n l) (k l).val) *
    Z (fun l ↦ ⟨(k l).val, dct_local_cast_lt (hp l) (hdvd l) (k l)⟩)
  map_add' Z₁ Z₂ := by ext k; dsimp only [Pi.add_apply]; ring
  map_smul' r Z := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Coordinate evaluation of `literalSec522ExtractMap`. -/
@[simp, grind =]
theorem literalSec522ExtractMap_apply {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (Z : ((l : Fin d) → Fin (2 * n l / p l)) → ℂ)
    (k : (l : Fin d) → Fin (n l / p l)) :
    literalSec522ExtractMap n p hp hdvd Z k =
      (∏ l : Fin d, (1 / 2 : ℂ) * halfOmega2n (n l) (k l).val) *
        Z (fun l ↦ ⟨(k l).val, dct_local_cast_lt (hp l) (hdvd l) (k l)⟩) := rfl

/-- Literal SPMD algorithm obtained by using `literalSec522ExtractMap` in the final stage. -/
noncomputable def literalSec522DCTIISPMD {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ :=
  let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  let W := fun s ↦ rankDDCTLocalDupMap n p hp hdvd (Xloc s)
  let W' := (CommunicationSuperstep.piTensor
    (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray W
  let Z := parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2 W'
  fun s ↦ literalSec522ExtractMap n p hp hdvd (Z s)

/-- Unfolding identity for `literalSec522DCTIISPMD`. -/
theorem literalSec522DCTIISPMD_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (Xloc : ((l : Fin d) → Fin (p l)) → ((l : Fin d) → Fin (n l / p l)) → ℂ) :
    literalSec522DCTIISPMD n p hp hdvd2 Xloc =
      let hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
      fun s ↦ literalSec522ExtractMap n p hp hdvd
        (parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2
          ((CommunicationSuperstep.piTensor
            (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray
            (fun s' ↦ rankDDCTLocalDupMap n p hp hdvd (Xloc s'))) s) := rfl

private theorem parallelRankDDCTIISPMD_eq_dctIIRankD_local {d : ℕ} (n p : Fin d → ℕ)
    (hp : ∀ l, 0 < p l) (hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l)
    (X : ((l : Fin d) → Fin (n l)) → ℂ) (s : (l : Fin d) → Fin (p l))
    (k : (l : Fin d) → Fin (n l / p l)) :
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l))
    parallelRankDDCTIISPMD n p hp hdvd2 (φ.localView X) s k =
      dctIIRankD n X (φ.compMap s k) := by
  intro φ
  have hcomp := DFunLike.congr_fun
    ((LinearBSPAlgorithm.computesOnArrays_iff _ _).mp
      (rankDDCTIIBSP_computesOnArrays n p hp hdvd2)) X
  have hglob := rankDDCTIIBSP_globalArrayLinearMap_apply n p hp hdvd2 X
  have hpt := congrFun (hglob.symm.trans hcomp) (φ.compMap s k)
  rw [Distribution.globalView_compMap] at hpt
  exact hpt

/-- Genuine-carrier counterexample showing `literalAlg52DCTIISPMD` fails to compute `dctIIRankD` at
`d = 1`, `n = ![1]`, `p = ![1]` on the constant array `X = fun _ ↦ 1`: `literalAlg52DCTIISPMD`
returns `2` whereas `dctIIRankD ![1] X` returns `1`. -/
theorem literalAlg52DCTIISPMD_ne_dctIIRankD_one_one :
    let n : Fin 1 → ℕ := ![1]
    let p : Fin 1 → ℕ := ![1]
    have hp : ∀ l, 0 < p l := fun l ↦ by fin_cases l; simp [p]
    have hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l := fun l ↦ by fin_cases l; simp [n, p]
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l))
    let X : ((l : Fin 1) → Fin (n l)) → ℂ := fun _ ↦ 1
    let i0 : (l : Fin 1) → Fin (n l) := fun l ↦ ⟨0, by fin_cases l; simp [n]⟩
    φ.globalView (literalAlg52DCTIISPMD n p hp hdvd2 (φ.localView X)) i0 = 2 ∧
      dctIIRankD n X i0 = 1 ∧
      φ.globalView (literalAlg52DCTIISPMD n p hp hdvd2 (φ.localView X)) ≠ dctIIRankD n X := by
  intro n p hp hdvd2 φ X i0
  set hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  set s0 : (l : Fin 1) → Fin (p l) := fun l ↦ ⟨0, by fin_cases l; simp [p]⟩
  set k0 : (l : Fin 1) → Fin (n l / p l) := fun l ↦ ⟨0, by fin_cases l; simp [n, p]⟩
  have hi0 : φ.compMap s0 k0 = i0 := by
    ext l; fin_cases l; simp [φ, i0, s0, k0]
  have hdct : dctIIRankD n X i0 = 1 := by
    simp [dctIIRankD_apply, X, i0, n]
  have hrep := parallelRankDDCTIISPMD_eq_dctIIRankD_local n p hp hdvd2 X s0 k0
  dsimp only at hrep
  rw [hi0, hdct] at hrep
  set Z := parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2
    ((CommunicationSuperstep.piTensor
        (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray
      (fun s' ↦ rankDDCTLocalDupMap n p hp hdvd (φ.localView X s')))
  have hZ0 : Z s0 (fun l ↦ ⟨(k0 l).val, dct_local_cast_lt (hp l) (hdvd l) (k0 l)⟩) = 2 := by
    have hmul : (1 / 2 : ℂ) * Z s0
        (fun l ↦ ⟨(k0 l).val, dct_local_cast_lt (hp l) (hdvd l) (k0 l)⟩) = 1 := by
      simpa [parallelRankDDCTIISPMD_def, Z, rankDDCTLocalExtractMap_apply, s0, k0] using hrep
    linear_combination 2 * hmul
  have hlit : φ.globalView (literalAlg52DCTIISPMD n p hp hdvd2 (φ.localView X)) i0 = 2 := by
    rw [← hi0, φ.globalView_compMap, literalAlg52DCTIISPMD_def]
    simpa [Z, literalAlg52ExtractMap_apply, k0] using hZ0
  refine ⟨hlit, hdct, ?_⟩
  intro heq
  have h0 := congrFun heq i0
  rw [hlit, hdct] at h0
  norm_num at h0

/-- Genuine-carrier counterexample showing `literalAlg52DCTIISPMD` fails to compute `dctIIRankD` at
`d = 1`, `n = ![2]`, `p = ![2]` on the unit impulse `X` with `X(0) = 1, X(1) = 0`: at global index
`0`, `literalAlg52DCTIISPMD` returns `2` whereas `dctIIRankD ![2] X` returns `1`. -/
theorem literalAlg52DCTIISPMD_ne_dctIIRankD_two_two :
    let n : Fin 1 → ℕ := ![2]
    let p : Fin 1 → ℕ := ![2]
    have hp : ∀ l, 0 < p l := fun l ↦ by fin_cases l; simp [p]
    have hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l := fun l ↦ by fin_cases l; simp [n, p]
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l))
    let X : ((l : Fin 1) → Fin (n l)) → ℂ := fun j ↦ if (j 0).val = 0 then 1 else 0
    let i0 : (l : Fin 1) → Fin (n l) := fun l ↦ ⟨0, by fin_cases l; simp [n]⟩
    φ.globalView (literalAlg52DCTIISPMD n p hp hdvd2 (φ.localView X)) i0 = 2 ∧
      dctIIRankD n X i0 = 1 ∧
      φ.globalView (literalAlg52DCTIISPMD n p hp hdvd2 (φ.localView X)) ≠ dctIIRankD n X := by
  intro n p hp hdvd2 φ X i0
  set hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  set s0 : (l : Fin 1) → Fin (p l) := fun l ↦ ⟨0, by fin_cases l; simp [p]⟩
  set k0 : (l : Fin 1) → Fin (n l / p l) := fun l ↦ ⟨0, by fin_cases l; simp [n, p]⟩
  have hi0 : φ.compMap s0 k0 = i0 := by
    ext l; fin_cases l; simp [φ, i0, s0, k0]
  have hdct : dctIIRankD n X i0 = 1 := by
    let e : Fin 2 ≃ ((l : Fin 1) → Fin (n l)) :=
      { toFun := fun a l ↦ ⟨a.val, by fin_cases l; exact a.isLt⟩
        invFun := fun f ↦ ⟨(f 0).val, (f 0).isLt⟩
        left_inv := fun a ↦ Fin.ext rfl
        right_inv := fun f ↦ funext fun l ↦ by fin_cases l; exact Fin.ext rfl }
    rw [dctIIRankD_apply, ← Equiv.sum_comp e, Fin.sum_univ_two]
    simp [e, X, i0]
  have hrep := parallelRankDDCTIISPMD_eq_dctIIRankD_local n p hp hdvd2 X s0 k0
  dsimp only at hrep
  rw [hi0, hdct] at hrep
  set Z := parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2
    ((CommunicationSuperstep.piTensor
        (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray
      (fun s' ↦ rankDDCTLocalDupMap n p hp hdvd (φ.localView X s')))
  have hZ0 : Z s0 (fun l ↦ ⟨(k0 l).val, dct_local_cast_lt (hp l) (hdvd l) (k0 l)⟩) = 2 := by
    have hmul : (1 / 2 : ℂ) * Z s0
        (fun l ↦ ⟨(k0 l).val, dct_local_cast_lt (hp l) (hdvd l) (k0 l)⟩) = 1 := by
      simpa [parallelRankDDCTIISPMD_def, Z, rankDDCTLocalExtractMap_apply, s0, k0] using hrep
    linear_combination 2 * hmul
  have hlit : φ.globalView (literalAlg52DCTIISPMD n p hp hdvd2 (φ.localView X)) i0 = 2 := by
    rw [← hi0, φ.globalView_compMap, literalAlg52DCTIISPMD_def]
    simpa [Z, literalAlg52ExtractMap_apply, k0] using hZ0
  refine ⟨hlit, hdct, ?_⟩
  intro heq
  have h0 := congrFun heq i0
  rw [hlit, hdct] at h0
  norm_num at h0

/-- Genuine-carrier counterexample showing `literalSec522DCTIISPMD` fails to compute `dctIIRankD`
at `d = 1`, `n = ![2]`, `p = ![2]` (satisfying `∀ l, 0 < p l` and `∀ l, p l ^ 2 ∣ 2 * n l`) on
the unit impulse `X` with `X(0) = 1, X(1) = 0`: at global index `1` (`s = 1, k = 0`),
`literalSec522DCTIISPMD` returns `(1 + Complex.I) / 2` (with imaginary part `1 / 2 ≠ 0`), whereas
`dctIIRankD ![2] X` returns `Complex.cos (Real.pi / 4)` (real, with imaginary part `0`). -/
theorem literalSec522DCTIISPMD_ne_dctIIRankD_two_two :
    let n : Fin 1 → ℕ := ![2]
    let p : Fin 1 → ℕ := ![2]
    have hp : ∀ l, 0 < p l := fun l ↦ by fin_cases l; simp [p]
    have hdvd2 : ∀ l, p l ^ 2 ∣ 2 * n l := fun l ↦ by fin_cases l; simp [n, p]
    let φ := rankDCyclicDistribution n p hp (fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l))
    let X : ((l : Fin 1) → Fin (n l)) → ℂ := fun j ↦ if (j 0).val = 0 then 1 else 0
    let i1 : (l : Fin 1) → Fin (n l) := fun l ↦ ⟨1, by fin_cases l; simp [n]⟩
    φ.globalView (literalSec522DCTIISPMD n p hp hdvd2 (φ.localView X)) i1 =
        (1 + Complex.I) / 2 ∧
      dctIIRankD n X i1 = ↑(Real.cos (Real.pi / 4)) ∧
      φ.globalView (literalSec522DCTIISPMD n p hp hdvd2 (φ.localView X)) ≠ dctIIRankD n X := by
  intro n p hp hdvd2 φ X i1
  set hdvd : ∀ l, p l ∣ n l := fun l ↦ dvd_of_sq_dvd_two_mul (hdvd2 l)
  set s1 : (l : Fin 1) → Fin (p l) := fun l ↦ ⟨1, by fin_cases l; simp [p]⟩
  set k0 : (l : Fin 1) → Fin (n l / p l) := fun l ↦ ⟨0, by fin_cases l; simp [n, p]⟩
  have hi1 : φ.compMap s1 k0 = i1 := by
    ext l; fin_cases l; simp [φ, i1, s1, k0]
  have hdct : dctIIRankD n X i1 = ↑(Real.cos (Real.pi / 4)) := by
    let e : Fin 2 ≃ ((l : Fin 1) → Fin (n l)) :=
      { toFun := fun a l ↦ ⟨a.val, by fin_cases l; exact a.isLt⟩
        invFun := fun f ↦ ⟨(f 0).val, (f 0).isLt⟩
        left_inv := fun a ↦ Fin.ext rfl
        right_inv := fun f ↦ funext fun l ↦ by fin_cases l; exact Fin.ext rfl }
    rw [dctIIRankD_apply_real_cos, ← Equiv.sum_comp e, Fin.sum_univ_two]
    dsimp only [e, Equiv.coe_fn_mk, X, i1, n]
    simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, zero_mul,
      add_zero, Fin.prod_univ_one, Nat.cast_zero, mul_zero, Nat.cast_one, one_mul, mul_one,
      Matrix.cons_val_zero, Nat.cast_ofNat]
    congr 2
    ring
  have hrep := parallelRankDDCTIISPMD_eq_dctIIRankD_local n p hp hdvd2 X s1 k0
  dsimp only at hrep
  rw [hi1, hdct] at hrep
  set Z := parallelRankDFourStepSPMD (fun l ↦ 2 * n l) p hp hdvd2
    ((CommunicationSuperstep.piTensor
        (fun l ↦ dctReversalComm (n l) (p l) (hp l) (hdvd l))).evalLocalArray
      (fun s' ↦ rankDDCTLocalDupMap n p hp hdvd (φ.localView X s')))
  set z1 := Z s1 (fun l ↦ ⟨(k0 l).val, dct_local_cast_lt (hp l) (hdvd l) (k0 l)⟩)
  have hhalf : halfOmega2n 2 1 =
      ↑(Real.cos (Real.pi / 4)) - ↑(Real.sin (Real.pi / 4)) * Complex.I := by
    rw [halfOmega2n_def]
    have harg : -↑Real.pi * Complex.I * ↑(1 : ℕ) / (2 * ↑(2 : ℕ)) =
        (-(Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hcos_eq_sin : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hcos_ne : (Real.cos (Real.pi / 4) : ℂ) ≠ 0 := by
    exact_mod_cast (by rw [Real.cos_pi_div_four]; positivity : Real.cos (Real.pi / 4) ≠ 0)
  have hprod : (1 / 2 : ℂ) * halfOmega2n 2 1 * z1 = ↑(Real.cos (Real.pi / 4)) := by
    simpa [parallelRankDDCTIISPMD_def, Z, z1, rankDDCTLocalExtractMap_apply, s1, k0, n, p]
      using hrep
  have hz1 : z1 = 1 + Complex.I := by
    rw [hhalf, ← hcos_eq_sin] at hprod
    have hfac : ↑(Real.cos (Real.pi / 4)) * ((1 / 2 : ℂ) * (1 - Complex.I) * z1 - 1) = 0 := by
      linear_combination hprod
    rcases mul_eq_zero.mp hfac with hc0 | hz0
    · exact absurd hc0 hcos_ne
    · have h1mI : (1 - Complex.I : ℂ) ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        norm_num at him
      have hz2 : (1 - Complex.I) * (z1 - (1 + Complex.I)) = 0 := by
        calc (1 - Complex.I) * (z1 - (1 + Complex.I))
            = 2 * ((1 / 2 : ℂ) * (1 - Complex.I) * z1 - 1) + (1 + Complex.I ^ 2) := by ring
          _ = 0 := by rw [hz0, mul_zero, zero_add, Complex.I_sq]; norm_num
      rcases mul_eq_zero.mp hz2 with h0 | hz3
      · exact absurd h0 h1mI
      · exact sub_eq_zero.mp hz3
  have hlit : φ.globalView (literalSec522DCTIISPMD n p hp hdvd2 (φ.localView X)) i1 =
      (1 + Complex.I) / 2 := by
    rw [← hi1, φ.globalView_compMap, literalSec522DCTIISPMD_def]
    have hval : (1 / 2 : ℂ) * z1 = (1 + Complex.I) / 2 := by rw [hz1]; ring
    simpa [Z, z1, literalSec522ExtractMap_apply, k0] using hval
  refine ⟨hlit, hdct, ?_⟩
  intro heq
  have him := congrArg Complex.im (congrFun heq i1)
  rw [hlit, hdct] at him
  norm_num at him

/-! ### Part 4: Joint non-vacuity and intended-domain 2D witnesses -/

/-- Joint non-vacuity witness for `rankDFourStepBSP` on a non-degenerate $2$-dimensional array of
shape $4 \times 9$ distributed across a $2 \times 3$ processor grid ($2^2 \mid 4$ and $3^2 \mid 9$).
-/
theorem rankDFourStepBSP_witness_2d :
    ∃ (hp : ∀ l : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) l)
      (hdvd : ∀ l : Fin 2, (![2, 3] : Fin 2 → ℕ) l ^ 2 ∣ (![4, 9] : Fin 2 → ℕ) l),
      (rankDFourStepBSP (![4, 9] : Fin 2 → ℕ) (![2, 3] : Fin 2 → ℕ) hp hdvd).ComputesOnArrays
        (dftRankD ![4, 9]) :=
  ⟨fun l ↦ by fin_cases l <;> decide,
   fun l ↦ by fin_cases l <;> decide,
   rankDFourStepBSP_computesOnArrays _ _ _ _⟩

/-- Joint non-vacuity witness for `rankDDCTIIBSP` on a non-degenerate $2$-dimensional array of shape
$2 \times 9$ distributed across a $2 \times 3$ processor grid ($2^2 \mid 2 \cdot 2$ with
$2^2 \nmid 2$, and $3^2 \mid 2 \cdot 9$). -/
theorem rankDDCTIIBSP_witness_2d :
    ∃ (hp : ∀ l : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) l)
      (hdvd2 : ∀ l : Fin 2, (![2, 3] : Fin 2 → ℕ) l ^ 2 ∣ 2 * (![2, 9] : Fin 2 → ℕ) l),
      (rankDDCTIIBSP (![2, 9] : Fin 2 → ℕ) (![2, 3] : Fin 2 → ℕ) hp hdvd2).ComputesOnArrays
        (dctIIRankD ![2, 9]) :=
  ⟨fun l ↦ by fin_cases l <;> decide,
   fun l ↦ by fin_cases l <;> decide,
   rankDDCTIIBSP_computesOnArrays _ _ _ _⟩

/-- Joint non-vacuity witness for `exists_piTensorPadded_computesOnArrays` combining two rank-1
algorithms with distinct schedules (`[.computation]` over `Fin 2` and
`[.computation, .communication, .computation]` over `Fin 3`) into a padded $2$-dimensional tensor
product algorithm. -/
theorem exists_piTensorPadded_witness_2d :
    let p : Fin 2 → ℕ := ![2, 3]
    let ks : Fin 2 → List SuperstepKind :=
      ![[.computation], [.computation, .communication, .computation]]
    let nIn : Fin 2 → ℕ := ![4, 9]
    let nOut : Fin 2 → ℕ := ![8, 9]
    let A : (l : Fin 2) → LinearBSPAlgorithm ℂ (Fin (p l)) (ks l) (Fin (nIn l)) (Fin (nOut l))
      | ⟨0, _⟩ => dctDupStageBSP 4 2 (by omega) (by decide)
      | ⟨1, _⟩ => rankOneFourStepBSP 9 3 (by omega) (by decide)
    let F : (l : Fin 2) → (Fin (nIn l) → ℂ) →ₗ[ℂ] (Fin (nOut l) → ℂ)
      | ⟨0, _⟩ => (concatLinearEquiv 4).toLinearMap ∘ₗ LinearMap.prod LinearMap.id LinearMap.id
      | ⟨1, _⟩ => dft1D 9
    ∃ (ksCommon : List SuperstepKind)
      (emb : (l : Fin 2) → ScheduleEmbedding (ks l) ksCommon),
      (LinearBSPAlgorithm.piTensorPadded emb A).ComputesOnArrays
        ((PiTensorProduct.piFunEquiv (fun l ↦ Fin (nOut l))).toLinearMap ∘ₗ
          PiTensorProduct.map F ∘ₗ
          (PiTensorProduct.piFunEquiv (fun l ↦ Fin (nIn l))).symm.toLinearMap) := by
  intro p ks nIn nOut A F
  refine exists_piTensorPadded_computesOnArrays A (F := F) fun l ↦ ?_
  fin_cases l
  · dsimp only [A, F]; exact dctDupStageBSP_computesOnArrays 4 2 (by omega) (by decide)
  · dsimp only [A, F]; exact rankOneFourStepBSP_computesOnArrays 9 3 (by omega) (by decide)

end Papers.arxiv_2510_00979
