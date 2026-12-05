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

/-!
# Rank-1 Parallel Linear BSP Algorithms for the Four-Step FFT and Makhoul DCT-II

This module formalizes the rank-1 parallel Bulk Synchronous Parallel (BSP) algorithms for the
Discrete Fourier Transform (`dft1D`) and the Discrete Cosine Transform (`dctII1D`) in Lean with
standard axioms, together with their local subarray identities, communication index-chase
derivations, Single Program Multiple Data (SPMD) array semantics, and operator-level correctness
theorems:

1. **Array-Level Execution Bridges**: Connects `LinearBSPAlgorithm.globalArrayLinearMap` on finite
   index sets to `Distribution.localView`, `Distribution.globalView`,
   `ComputationSuperstep.ofArrayMaps`, and `CommunicationSuperstep.evalLocalArray`.
2. **Rank-1 Parallel Four-Step FFT**: Constructs the local length-$(n/p)$ DFT and twiddle-factor
   computation superstep (`fourStepLocalStep0Map`, `fourStepComp0`), the all-to-all redistribution
   communication superstep (`fourStepCommEquiv`, `fourStepComm1`) with its strided-to-contiguous
   subarray law, and the local strided length-$p$ DFT computation superstep
   (`fourStepLocalStep2Map`, `fourStepComp2`), assembling `rankOneFourStepBSP` and proving
   `rankOneFourStepBSP_computesOnArrays` for all $p > 0$ and $p^2 \mid n$.
3. **Rank-1 Parallel DCT-II via Makhoul's Decomposition**: Constructs the local duplication stage
   (`dctLocalDupMap`, `dctDupStageBSP`), the involutive reversal communication stage
   (`dctReversalRho`, `dctReversalPsi`, `dctReversalComm`, `dctReversalStageBSP`), the length-$2n$
   parallel four-step FFT stage, and the local half-phase extraction stage (`dctLocalExtractMap`,
   `dctExtractStageBSP`), composing them via `LinearBSPAlgorithm.seqComp` into `rankOneDCTIIBSP`
   and proving `rankOneDCTIIBSP_computesOnArrays` for all $p > 0$ and $p^2 \mid 2n$.

## Main declarations

- `Papers.arxiv_2510_00979.twiddleMulMap`, `Papers.arxiv_2510_00979.fourStepLocalStep0Map`,
  `Papers.arxiv_2510_00979.fourStepComp0`.
- `Papers.arxiv_2510_00979.fourStepCommEquiv`, `Papers.arxiv_2510_00979.fourStepComm1`,
  `Papers.arxiv_2510_00979.fourStepComm1_evalLocalArray_contig`,
  `Papers.arxiv_2510_00979.fourStepComm1_contiguousSubarray_eq_stridedSubarray`.
- `Papers.arxiv_2510_00979.fourStepLocalStep2Map`,
  `Papers.arxiv_2510_00979.fourStepLocalStep2Map_strided`,
  `Papers.arxiv_2510_00979.fourStepComp2`.
- `Papers.arxiv_2510_00979.parallelFourStepSPMD`, `Papers.arxiv_2510_00979.rankOneFourStepBSP`,
  `Papers.arxiv_2510_00979.rankOneFourStepBSP_viewEquiv_eq_spmd`,
  `Papers.arxiv_2510_00979.rankOneFourStepBSP_computesOnArrays`,
  `Papers.arxiv_2510_00979.rankOneFourStepBSP_computes`.
- `Papers.arxiv_2510_00979.dctLocalDupMap`, `Papers.arxiv_2510_00979.dctDupComp`,
  `Papers.arxiv_2510_00979.dctDupStageBSP`,
  `Papers.arxiv_2510_00979.dctDupStageBSP_computesOnArrays`.
- `Papers.arxiv_2510_00979.dctReversalRho`, `Papers.arxiv_2510_00979.dctReversalPsi`,
  `Papers.arxiv_2510_00979.dctReversalComm`, `Papers.arxiv_2510_00979.dctReversalStageBSP`,
  `Papers.arxiv_2510_00979.dctReversalStageBSP_computesOnArrays`,
  `Papers.arxiv_2510_00979.dctExtendStageBSP_computesOnArrays`.
- `Papers.arxiv_2510_00979.dctLocalExtractMap`, `Papers.arxiv_2510_00979.dctExtractComp`,
  `Papers.arxiv_2510_00979.dctExtractStageBSP`,
  `Papers.arxiv_2510_00979.dctExtractStageBSP_computesOnArrays`.
- `Papers.arxiv_2510_00979.parallelDCTIISPMD`, `Papers.arxiv_2510_00979.rankOneDCTIIBSP`,
  `Papers.arxiv_2510_00979.rankOneDCTIIBSP_computesOnArrays`,
  `Papers.arxiv_2510_00979.rankOneDCTIIBSP_computes`.

## Source correspondence

- Section 2, Algorithm 2.2 (`\label{chp1:four step parallel}`, `paper.tex` lines 337–391) &
  Section 3.4 (`paper.tex` lines 499–502): `twiddleMulMap`, `fourStepLocalStep0Map`,
  `fourStepComp0`, `fourStepCommEquiv`, `fourStepComm1`, `val_fourStepComm1_targetProc`,
  `val_fourStepComm1_targetIdx`, `fourStep_step3_index_chase`,
  `fourStepComm1_evalLocalArray_contig`, `fourStepComm1_contiguousSubarray_eq_stridedSubarray`,
  `fourStep_step4_index_chase`, `fourStepLocalStep2Map`, `fourStepLocalStep2Map_strided`,
  `fourStepLocalStep2Map_stridedSubarray`, `fourStepComp2`, `parallelFourStepSPMD`,
  `rankOneFourStepBSP`, `rankOneFourStepBSP_viewEquiv_eq_spmd`,
  `rankOneFourStepBSP_computesOnArrays`, `rankOneFourStepBSP_computes`,
  `rankOneFourStepBSP_eq_sequentialFourStepFFT`.
- Section 5.2.1 (`paper.tex` lines 748–802) & Section 5.2.2 local rank-1 factors (`paper.tex`
  lines 805–816): `two_mul_div_eq`, `dctLocalDupMap`, `dctLocalDupMap_apply_mul_add`, `dctDupComp`,
  `dctDupStageBSP`, `dctDupStageBSP_computesOnArrays`, `dctReversalRho`, `dctReversalPsi`,
  `dctReversalComm`, `val_dctReversalComm_targetProc`, `val_dctReversalComm_targetIdx`,
  `cyclic_reversal_index_eq`, `dctReversalStageBSP`, `dctReversalStageBSP_computesOnArrays`,
  `dctExtendStageBSP`, `dctExtendStageBSP_computesOnArrays`, `dctLocalExtractMap`,
  `dctLocalExtractMap_eq_phase_comp_fst`, `dctExtractComp`, `dctExtractStageBSP`,
  `dctExtractStageBSP_computesOnArrays`, `parallelDCTIISPMD`, `rankOneDCTIIBSP`,
  `rankOneDCTIIBSP_computesOnArrays`, `rankOneDCTIIBSP_computes`.

## Formalization notes

- Section 5.2.2 (`paper.tex:815`): literal rank-1 local extraction factor writes local index
  $k_l$ rather than global cyclic frequency index $s_l + k_l p_l$. `dctLocalPhaseScaleMap` and
  `dctLocalExtractMap` implement the repaired processor-$s$-dependent factor
  $\frac{1}{2}\omega_{2n}^{(s + kp)/2}$, matching Section 5.2.1 (`paper.tex:770`); see
  `Applications.lean` (`literalSec522DCTIISPMD_ne_dctIIRankD_two_two`) for the formal
  refutation of the literal formula.
-/

@[expose] public section

namespace Papers.arxiv_2510_00979

universe u

/-! ### Array-level execution bridges for linear BSP supersteps and algorithms -/

/-- Transporting a global array `X : I → R` into local free-module coordinates via `piFreeEquiv`
agrees processor-wise with `φ.localView X`. -/
theorem piFreeEquiv_symm_freeToArrayEquiv_symm (R : Type u) [CommRing R] {P : Type u} [Fintype P]
    {Iloc : P → Type u} {I : Type u} [∀ s, Finite (Iloc s)] [Finite I]
    (φ : Distribution P Iloc I) (X : I → R) :
    (φ.piFreeEquiv R).symm ((freeToArrayEquiv R I).symm X) =
      fun s ↦ (freeToArrayEquiv R (Iloc s)).symm (φ.localView X s) := by
  ext s k; rw [Distribution.piFreeEquiv_symm_apply, freeToArrayEquiv_symm_apply,
    freeToArrayEquiv_symm_apply, Distribution.localView_apply]

/-- Reconstructing a global array from local arrays `L` via `piFreeEquiv` and `freeToArrayEquiv`
coincides with `φ.globalView L`. -/
theorem freeToArrayEquiv_piFreeEquiv_symm (R : Type u) [CommRing R] {P : Type u} [Fintype P]
    {Iloc : P → Type u} {I : Type u} [∀ s, Finite (Iloc s)] [Finite I]
    (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → R) :
    freeToArrayEquiv R I
        (φ.piFreeEquiv R (fun s ↦ (freeToArrayEquiv R (Iloc s)).symm (L s))) =
      φ.globalView L := by
  rw [← φ.piArrayEquiv_eq_globalView R L, Distribution.piArrayEquiv_def]; rfl

/-- Executing `ComputationSuperstep.ofArrayMaps g` on local free-module vectors transported from
finite arrays `L` applies `g s` processor-wise. -/
theorem evalLocal_ofArrayMaps_symm {R : Type u} [CommRing R] {P : Type u}
    {I₁ I₂ : P → Type u} [∀ s, Finite (I₁ s)] [∀ s, Finite (I₂ s)]
    (g : (s : P) → (I₁ s → R) →ₗ[R] (I₂ s → R)) (L : (s : P) → I₁ s → R) :
    (ComputationSuperstep.ofArrayMaps g).evalLocal
        (fun s ↦ (freeToArrayEquiv R (I₁ s)).symm (L s)) =
      fun s ↦ (freeToArrayEquiv R (I₂ s)).symm (g s (L s)) := by
  ext s k; rw [ComputationSuperstep.evalLocal_apply, freeToArrayEquiv_symm_apply]
  have h := ComputationSuperstep.freeToArrayEquiv_ofArrayMaps_localMap g s
    ((freeToArrayEquiv R (I₁ s)).symm (L s))
  rw [LinearEquiv.apply_symm_apply] at h
  have hk := congrFun h k; rwa [freeToArrayEquiv_apply] at hk

/-- Executing a `CommunicationSuperstep` via `evalLocal` on local free-module vectors transported
from finite arrays `L` agrees with `step.evalLocalArray L`. -/
theorem evalLocal_comm_symm (R : Type u) [CommRing R] {P : Type u} [Fintype P]
    {I : P → Type u} [∀ s, Finite (I s)] (step : CommunicationSuperstep P I)
    (L : (s : P) → I s → R) :
    step.evalLocal R (fun s ↦ (freeToArrayEquiv R (I s)).symm (L s)) =
      fun s ↦ (freeToArrayEquiv R (I s)).symm (step.evalLocalArray L s) := by
  ext s' k'; rw [CommunicationSuperstep.evalLocal_apply_eq_evalLocalArray,
    freeToArrayEquiv_symm_apply]
  have hL : (fun s k ↦ (freeToArrayEquiv R (I s)).symm (L s) k) = L := by
    ext s k; exact freeToArrayEquiv_symm_apply (L s) k
  rw [hL]

/-- Pointwise expression of `A.globalArrayLinearMap X` via processor-local `SuperstepSeq.evalLocal`
over `[Fintype P]`. -/
theorem globalArrayLinearMap_apply_eq_evalLocal {R : Type u} [CommRing R] {P : Type u} [Fintype P]
    {ks : List SuperstepKind} {Ix Iy : Type u} [Finite Ix] [Finite Iy]
    (A : LinearBSPAlgorithm R P ks Ix Iy) (X : Ix → R) :
    A.globalArrayLinearMap X =
      freeToArrayEquiv R Iy (A.outDistr.piFreeEquiv R
        (A.steps.evalLocal ((A.inDistr.piFreeEquiv R).symm ((freeToArrayEquiv R Ix).symm X)))) := by
  rw [LinearBSPAlgorithm.globalArrayLinearMap_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← LinearBSPAlgorithm.runGlobal_eq_globalLinearMap,
    LinearBSPAlgorithm.runGlobal_def]

/-- Global array evaluation of a single-computation-superstep BSP algorithm built from
`ComputationSuperstep.ofArrayMaps g`. -/
theorem singleCompBSP_globalArrayLinearMap_apply {R : Type u} [CommRing R] {P : Type u}
    [Finite P] {I₁ I₂ : P → Type u} {Ix Iy : Type u}
    [∀ s, Finite (I₁ s)] [∀ s, Finite (I₂ s)] [Finite Ix] [Finite Iy]
    (φ₁ : Distribution P I₁ Ix) (φ₂ : Distribution P I₂ Iy)
    (g : (s : P) → (I₁ s → R) →ₗ[R] (I₂ s → R)) (X : Ix → R) :
    (LinearBSPAlgorithm.mk I₁ I₂ φ₁ φ₂
        (.comp (ComputationSuperstep.ofArrayMaps g) .nil)).globalArrayLinearMap X =
      φ₂.globalView (fun s ↦ g s (φ₁.localView X s)) := by
  let _ : Fintype P := Fintype.ofFinite P
  rw [globalArrayLinearMap_apply_eq_evalLocal]; dsimp only
  rw [piFreeEquiv_symm_freeToArrayEquiv_symm, SuperstepSeq.evalLocal_comp,
    SuperstepSeq.evalLocal_nil, evalLocal_ofArrayMaps_symm, freeToArrayEquiv_piFreeEquiv_symm]

/-- Global array evaluation of a single-communication-superstep BSP algorithm built from `step`. -/
theorem singleCommBSP_globalArrayLinearMap_apply {R : Type u} [CommRing R] {P : Type u}
    [Finite P] {I : P → Type u} {Ix Iy : Type u}
    [∀ s, Finite (I s)] [Finite Ix] [Finite Iy]
    (φ₁ : Distribution P I Ix) (φ₂ : Distribution P I Iy)
    (step : CommunicationSuperstep P I) (X : Ix → R) :
    (LinearBSPAlgorithm.mk I I φ₁ φ₂ (.comm step .nil)).globalArrayLinearMap X =
      φ₂.globalView (step.evalLocalArray (φ₁.localView X)) := by
  let _ : Fintype P := Fintype.ofFinite P
  rw [globalArrayLinearMap_apply_eq_evalLocal]; dsimp only
  rw [piFreeEquiv_symm_freeToArrayEquiv_symm, SuperstepSeq.evalLocal_comm,
    SuperstepSeq.evalLocal_nil, evalLocal_comm_symm, freeToArrayEquiv_piFreeEquiv_symm]

/-! ### Radix divisibility and index-bound arithmetic for $p^2 \mid n$ -/

/-- If $p > 0$ and $p^2 \mid n$, then $p \mid (n / p)$. -/
theorem dvd_div_of_sq_dvd {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n) : p ∣ n / p := by
  rcases hdvd with ⟨q, rfl⟩; rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp]
  exact dvd_mul_right p q

/-- Iterated quotient identity $(n / p) / p = n / p^2$. -/
private theorem div_div_eq_div_sq (n p : ℕ) : (n / p) / p = n / p ^ 2 := by
  rw [Nat.div_div_eq_div_mul, sq]

/-- Exact quotient-product identity $(n / p^2) \cdot p = n / p$ when $p > 0$ and $p^2 \mid n$. -/
private theorem div_sq_mul_eq_div {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (n / p ^ 2) * p = n / p := by
  rw [← div_div_eq_div_sq]; exact Nat.div_mul_cancel (dvd_div_of_sq_dvd hp hdvd)

/-- Commuted quotient-product identity $p \cdot (n / p^2) = n / p$ when $p > 0$ and
$p^2 \mid n$. -/
private theorem mul_div_sq_eq_div {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    p * (n / p ^ 2) = n / p := by rw [mul_comm, div_sq_mul_eq_div hp hdvd]

/-- If $p > 0$, $p^2 \mid n$, and $0 < n / p$, then $0 < n / p^2$. -/
private theorem div_sq_pos_of_div_pos {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n) (h : 0 < n / p) :
    0 < n / p ^ 2 := by rw [← mul_div_sq_eq_div hp hdvd] at h; exact Nat.pos_of_mul_pos_left h

/-- Contiguous block index bound $s (n / p^2) + c < n / p$ for $s \in \mathrm{Fin}\,p$ and
$c < n / p^2$ when $p > 0$ and $p^2 \mid n$. -/
theorem fourStep_contig_index_lt {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (s : Fin p) {c : ℕ} (hc : c < n / p ^ 2) : s.val * (n / p ^ 2) + c < n / p := by
  calc s.val * (n / p ^ 2) + c
      < s.val * (n / p ^ 2) + n / p ^ 2 := Nat.add_lt_add_left hc _
    _ = (s.val + 1) * (n / p ^ 2) := by ring
    _ ≤ p * (n / p ^ 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt s.isLt)
    _ = n / p := mul_div_sq_eq_div hp hdvd

/-- Strided local index bound $k' + c p < n / p$ for $k' \in \mathrm{Fin}\,p$ and $c < n / p^2$
when $p > 0$ and $p^2 \mid n$. -/
theorem fourStep_strided_local_index_lt {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (k' : Fin p) {c : ℕ} (hc : c < n / p ^ 2) : k'.val + c * p < n / p := by
  calc k'.val + c * p < p + c * p := Nat.add_lt_add_right k'.isLt _
    _ = (c + 1) * p := by ring
    _ ≤ (n / p ^ 2) * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hc)
    _ = n / p := div_sq_mul_eq_div hp hdvd

/-- Strided local DFT index bound $t + c (n / p^2) < n / p$ for $t < n / p^2$ and
$c \in \mathrm{Fin}\,p$ when $p > 0$ and $p^2 \mid n$. -/
theorem fourStep_step4_index_lt {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    {t : ℕ} (ht : t < n / p ^ 2) (c : Fin p) : t + c.val * (n / p ^ 2) < n / p := by
  calc t + c.val * (n / p ^ 2) < n / p ^ 2 + c.val * (n / p ^ 2) := Nat.add_lt_add_right ht _
    _ = (c.val + 1) * (n / p ^ 2) := by ring
    _ ≤ p * (n / p ^ 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c.isLt)
    _ = n / p := mul_div_sq_eq_div hp hdvd

/-! ### Rank-1 parallel four-step FFT: Superstep 0 (local DFT and twiddle scaling) -/

/-- Diagonal twiddle-factor linear map on `Fin m → ℂ` for processor $s \in \mathrm{Fin}\,p$,
multiplying coordinate $k$ by $\omega_n^{k s}$. -/
noncomputable def twiddleMulMap (n m : ℕ) {p : ℕ} (s : Fin p) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun x k := omega n ^ (k.val * s.val) * x k
  map_add' x y := by ext k; dsimp only [Pi.add_apply]; ring
  map_smul' r x := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Unfolding identity for `twiddleMulMap`. -/
theorem twiddleMulMap_def (n m : ℕ) {p : ℕ} (s : Fin p) (x : Fin m → ℂ) :
    twiddleMulMap n m s x = fun k ↦ omega n ^ (k.val * s.val) * x k := rfl

/-- Coordinate evaluation of `twiddleMulMap`. -/
@[simp, grind =] theorem twiddleMulMap_apply (n m : ℕ) {p : ℕ} (s : Fin p) (x : Fin m → ℂ)
    (k : Fin m) : twiddleMulMap n m s x k = omega n ^ (k.val * s.val) * x k := rfl

/-- Processor-local linear map for the initial computation superstep of the parallel four-step FFT,
applying `dft1D (n / p)` followed by `twiddleMulMap n (n / p) s`. -/
noncomputable def fourStepLocalStep0Map (n p : ℕ) (s : Fin p) :
    (Fin (n / p) → ℂ) →ₗ[ℂ] (Fin (n / p) → ℂ) := twiddleMulMap n (n / p) s ∘ₗ dft1D (n / p)

/-- Unfolding identity for `fourStepLocalStep0Map`. -/
theorem fourStepLocalStep0Map_def (n p : ℕ) (s : Fin p) :
    fourStepLocalStep0Map n p s = twiddleMulMap n (n / p) s ∘ₗ dft1D (n / p) := rfl

/-- Factored coordinate formula for `fourStepLocalStep0Map` in terms of `dft1D (n / p)`. -/
theorem fourStepLocalStep0Map_eq_twiddle_dft (n p : ℕ) (s : Fin p) (x : Fin (n / p) → ℂ)
    (k : Fin (n / p)) :
    fourStepLocalStep0Map n p s x k = omega n ^ (k.val * s.val) * dft1D (n / p) x k := rfl

/-- Expanded coordinate evaluation of `fourStepLocalStep0Map`. -/
@[simp, grind =] theorem fourStepLocalStep0Map_apply (n p : ℕ) (s : Fin p) (x : Fin (n / p) → ℂ)
    (k : Fin (n / p)) :
    fourStepLocalStep0Map n p s x k =
      omega n ^ (k.val * s.val) * ∑ j : Fin (n / p), x j * omega (n / p) ^ (j.val * k.val) := rfl

/-- Initial computation superstep of the rank-1 parallel four-step FFT, executing
`fourStepLocalStep0Map n p s` locally on each processor $s \in \mathrm{Fin}\,p$. -/
noncomputable def fourStepComp0 (n p : ℕ) :
    ComputationSuperstep ℂ (Fin p) (fun _ ↦ Fin (n / p)) (fun _ ↦ Fin (n / p)) :=
  ComputationSuperstep.ofArrayMaps (fourStepLocalStep0Map n p)

/-- Unfolding identity for `fourStepComp0`. -/
theorem fourStepComp0_def (n p : ℕ) :
    fourStepComp0 n p = ComputationSuperstep.ofArrayMaps (fourStepLocalStep0Map n p) := rfl

/-- Compatibility of `fourStepComp0` with `freeToArrayEquiv`. -/
@[simp] theorem freeToArrayEquiv_fourStepComp0_localMap (n p : ℕ) (s : Fin p)
    (x : Fin (n / p) →₀ ℂ) :
    freeToArrayEquiv ℂ (Fin (n / p)) ((fourStepComp0 n p).localMap s x) =
      fourStepLocalStep0Map n p s (freeToArrayEquiv ℂ (Fin (n / p)) x) :=
  ComputationSuperstep.freeToArrayEquiv_ofArrayMaps_localMap (fourStepLocalStep0Map n p) s x

/-! ### Rank-1 parallel four-step FFT: Superstep 1 (all-to-all redistribution) -/

/-- Redistribution bijection $r_s(k) = (k \bmod p,\, s(n / p^2) + k / p)$ on
$\Sigma_{s : \mathrm{Fin}\,p} \mathrm{Fin}\,(n / p)$ for $p > 0$ and $p^2 \mid n$, with explicit
inverse $(k', m) \mapsto (m / (n / p^2),\, k' + (m \bmod (n / p^2)) p)$. -/
def fourStepCommEquiv (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (Σ _ : Fin p, Fin (n / p)) ≃ (Σ _ : Fin p, Fin (n / p)) where
  toFun := fun ⟨s, k⟩ ↦
    have hk_div : k.val / p < n / p ^ 2 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rw [div_sq_mul_eq_div hp hdvd]; exact k.isLt)
    ⟨⟨k.val % p, Nat.mod_lt k.val hp⟩,
      ⟨s.val * (n / p ^ 2) + k.val / p, fourStep_contig_index_lt hp hdvd s hk_div⟩⟩
  invFun := fun ⟨k', m⟩ ↦
    have hq : 0 < n / p ^ 2 := by
      exact div_sq_pos_of_div_pos hp hdvd (Nat.zero_lt_of_lt m.isLt)
    ⟨⟨m.val / (n / p ^ 2),
        (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_div_sq_eq_div hp hdvd]; exact m.isLt)⟩,
      ⟨k'.val + (m.val % (n / p ^ 2)) * p,
        fourStep_strided_local_index_lt hp hdvd k' (Nat.mod_lt m.val hq)⟩⟩
  left_inv := fun ⟨s, k⟩ ↦ by
    have hq : 0 < n / p ^ 2 := div_sq_pos_of_div_pos hp hdvd (Nat.zero_lt_of_lt k.isLt)
    have hk_div : k.val / p < n / p ^ 2 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rw [div_sq_mul_eq_div hp hdvd]; exact k.isLt)
    refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_)) <;> dsimp only
    · rw [add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hk_div, zero_add]
    · rw [add_comm (s.val * (n / p ^ 2)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_div,
        mul_comm (k.val / p) p, Nat.mod_add_div]
  right_inv := fun ⟨k', m⟩ ↦ by
    have hq : 0 < n / p ^ 2 := div_sq_pos_of_div_pos hp hdvd (Nat.zero_lt_of_lt m.isLt)
    refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_)) <;> dsimp only
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k'.isLt]
    · rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt k'.isLt, zero_add,
        mul_comm (m.val / (n / p ^ 2)), Nat.div_add_mod]

/-- Action of `fourStepCommEquiv` on `⟨s, k⟩`. -/
@[simp] theorem fourStepCommEquiv_apply (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (s : Fin p) (k : Fin (n / p)) :
    fourStepCommEquiv n p hp hdvd ⟨s, k⟩ =
      ⟨⟨k.val % p, Nat.mod_lt k.val hp⟩,
        ⟨s.val * (n / p ^ 2) + k.val / p,
          fourStep_contig_index_lt hp hdvd s
            ((Nat.div_lt_iff_lt_mul hp).mpr (by rw [div_sq_mul_eq_div hp hdvd]; exact k.isLt))⟩⟩ :=
  rfl

/-- Action of `(fourStepCommEquiv n p hp hdvd).symm` on `⟨k', m⟩`. -/
@[simp] theorem fourStepCommEquiv_symm_apply (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (k' : Fin p) (m : Fin (n / p)) :
    (fourStepCommEquiv n p hp hdvd).symm ⟨k', m⟩ =
      have hq : 0 < n / p ^ 2 := by
        exact div_sq_pos_of_div_pos hp hdvd (Nat.zero_lt_of_lt m.isLt)
      ⟨⟨m.val / (n / p ^ 2),
          (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_div_sq_eq_div hp hdvd]; exact m.isLt)⟩,
        ⟨k'.val + (m.val % (n / p ^ 2)) * p,
          fourStep_strided_local_index_lt hp hdvd k' (Nat.mod_lt m.val hq)⟩⟩ := rfl

/-- Communication superstep of the rank-1 parallel four-step FFT routing $(s, k)$ to processor
$k \bmod p$ at local index $s(n / p^2) + k / p$. -/
def fourStepComm1 (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    CommunicationSuperstep (Fin p) (fun _ ↦ Fin (n / p)) := ⟨fourStepCommEquiv n p hp hdvd⟩

/-- Unfolding identity for `fourStepComm1`. -/
theorem fourStepComm1_def (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    fourStepComm1 n p hp hdvd = ⟨fourStepCommEquiv n p hp hdvd⟩ := rfl

/-- Target processor value of `fourStepComm1` at $(s, k)$ equals $k \bmod p$. -/
@[simp, grind =] theorem val_fourStepComm1_targetProc (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (s : Fin p) (k : Fin (n / p)) : ((fourStepComm1 n p hp hdvd).targetProc s k).val = k.val % p :=
  rfl

/-- Target local index value of `fourStepComm1` at $(s, k)$ equals $s(n / p^2) + k / p$. -/
@[simp, grind =] theorem val_fourStepComm1_targetIdx (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (s : Fin p) (k : Fin (n / p)) :
    ((fourStepComm1 n p hp hdvd).targetIdx s k).val = s.val * (n / p ^ 2) + k.val / p := rfl

/-- Redistribution index-chase identity $(k' + c p) + s (n / p) = k' + (s(n / p^2) + c) p$ under
$p > 0$ and $p^2 \mid n$. -/
theorem fourStep_step3_index_chase {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n) (k' c s : ℕ) :
    (k' + c * p) + s * (n / p) = k' + (s * (n / p ^ 2) + c) * p := by
  rw [← div_sq_mul_eq_div hp hdvd]; ring

/-- Strided-to-contiguous subarray identity for `fourStepComm1`: after redistribution, entry
$s(n / p^2) + c$ on processor $k'$ equals entry $k' + c p$ of processor $s$'s pre-communication
array. -/
@[simp, grind =] theorem fourStepComm1_evalLocalArray_contig {α : Type*} (n p : ℕ) (hp : 0 < p)
    (hdvd : p ^ 2 ∣ n) (X : Fin p → Fin (n / p) → α) (s k' : Fin p) (c : Fin (n / p ^ 2)) :
    (fourStepComm1 n p hp hdvd).evalLocalArray X k'
        ⟨s.val * (n / p ^ 2) + c.val, fourStep_contig_index_lt hp hdvd s c.isLt⟩ =
      X s ⟨k'.val + c.val * p, fourStep_strided_local_index_lt hp hdvd k' c.isLt⟩ := by
  set k : Fin (n / p) := ⟨k'.val + c.val * p, fourStep_strided_local_index_lt hp hdvd k' c.isLt⟩
  have hproc : (fourStepComm1 n p hp hdvd).targetProc s k = k' :=
    Fin.ext (by
      rw [val_fourStepComm1_targetProc]; dsimp only [k]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k'.isLt])
  have hidx : (fourStepComm1 n p hp hdvd).targetIdx s k =
      ⟨s.val * (n / p ^ 2) + c.val, fourStep_contig_index_lt hp hdvd s c.isLt⟩ :=
    Fin.ext (by
      rw [val_fourStepComm1_targetIdx]; dsimp only [k]
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt k'.isLt, zero_add])
  rw [← hproc, ← hidx]; exact (fourStepComm1 n p hp hdvd).evalLocalArray_target X s k

/-- Subarray-form strided-to-contiguous identity for `fourStepComm1`: the $s$-th contiguous block
$y^{(k')}(s(n / p^2) : (s + 1)(n / p^2))$ on processor $k'$ equals the strided subarray
$x^{(s)}(k' : p : n / p)$. -/
theorem fourStepComm1_contiguousSubarray_eq_stridedSubarray {α : Type*} (n p : ℕ) (hp : 0 < p)
    (hdvd : p ^ 2 ∣ n) (X : Fin p → Fin (n / p) → α) (s k' : Fin p)
    (hab : s.val * (n / p ^ 2) ≤ (s.val + 1) * (n / p ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ s.val))
    (hbc : (s.val + 1) * (n / p ^ 2) ≤ n / p := by
      rw [← mul_div_sq_eq_div hp hdvd]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt s.isLt)) :
    ∀ c : Fin (n / p ^ 2),
      contiguousSubarray ((fourStepComm1 n p hp hdvd).evalLocalArray X k')
          (s.val * (n / p ^ 2)) ((s.val + 1) * (n / p ^ 2)) hab hbc
          ⟨c.val, by have := c.isLt; ring_nf; omega⟩ =
        stridedSubarray (X s) k'.val p (n / p ^ 2)
          (fun _ hi ↦ fourStep_strided_local_index_lt hp hdvd k' hi) c := by
  intro c; rw [contiguousSubarray_apply, stridedSubarray_apply]
  exact fourStepComm1_evalLocalArray_contig n p hp hdvd X s k' c

/-! ### Rank-1 parallel four-step FFT: Superstep 2 (local strided length-$p$ DFTs) -/

/-- Final-stage index-chase identity $(t p + s) + c (n / p) = s + (t + c(n / p^2)) p$ under
$p > 0$ and $p^2 \mid n$. -/
theorem fourStep_step4_index_chase {n p : ℕ} (hp : 0 < p) (hdvd : p ^ 2 ∣ n) (t s c : ℕ) :
    (t * p + s) + c * (n / p) = s + (t + c * (n / p ^ 2)) * p := by
  rw [← div_sq_mul_eq_div hp hdvd]; ring

/-- Processor-local linear map for the final computation superstep of the parallel four-step FFT,
applying `dft1D p` independently to each stride-$(n / p^2)$ subarray of length $p$. -/
noncomputable def fourStepLocalStep2Map (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (Fin (n / p) → ℂ) →ₗ[ℂ] (Fin (n / p) → ℂ) where
  toFun y m :=
    have hq : 0 < n / p ^ 2 := by
      exact div_sq_pos_of_div_pos hp hdvd (Nat.zero_lt_of_lt m.isLt)
    let t : Fin (n / p ^ 2) := ⟨m.val % (n / p ^ 2), Nat.mod_lt m.val hq⟩
    let c : Fin p :=
      ⟨m.val / (n / p ^ 2),
        (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_div_sq_eq_div hp hdvd]; exact m.isLt)⟩
    dft1D p
      (fun j : Fin p ↦ y ⟨t.val + j.val * (n / p ^ 2), fourStep_step4_index_lt hp hdvd t.isLt j⟩) c
  map_add' y₁ y₂ := by ext m; dsimp only; exact congrFun (map_add (dft1D p) _ _) _
  map_smul' r y := by ext m; dsimp only; exact congrFun (map_smul (dft1D p) r _) _

/-- Strided subarray evaluation property of `fourStepLocalStep2Map`: at local index
$t + c (n / p^2)$, `fourStepLocalStep2Map` evaluates `dft1D p` on the stride-$(n / p^2)$ slice
starting at $t$. -/
theorem fourStepLocalStep2Map_strided (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (y : Fin (n / p) → ℂ) (t : Fin (n / p ^ 2)) (c : Fin p) :
    fourStepLocalStep2Map n p hp hdvd y
        ⟨t.val + c.val * (n / p ^ 2), fourStep_step4_index_lt hp hdvd t.isLt c⟩ =
      dft1D p
        (fun j : Fin p ↦
          y ⟨t.val + j.val * (n / p ^ 2), fourStep_step4_index_lt hp hdvd t.isLt j⟩) c := by
  have hq : 0 < n / p ^ 2 := Nat.zero_lt_of_lt t.isLt
  dsimp only [fourStepLocalStep2Map, LinearMap.coe_mk, AddHom.coe_mk]
  have hmod : (t.val + c.val * (n / p ^ 2)) % (n / p ^ 2) = t.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  have hdiv : (t.val + c.val * (n / p ^ 2)) / (n / p ^ 2) = c.val := by
    rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt t.isLt, zero_add]
  have hslice :
      (fun j : Fin p ↦
        y ⟨(t.val + c.val * (n / p ^ 2)) % (n / p ^ 2) + j.val * (n / p ^ 2),
          fourStep_step4_index_lt hp hdvd (Nat.mod_lt _ hq) j⟩) =
      (fun j : Fin p ↦
        y ⟨t.val + j.val * (n / p ^ 2), fourStep_step4_index_lt hp hdvd t.isLt j⟩) := by
    ext j; exact congrArg y (Fin.ext (by dsimp only; rw [hmod]))
  rw [hslice]; exact congrArg (dft1D p _) (Fin.ext hdiv)

/-- Subarray-level formulation of `fourStepLocalStep2Map`: for each $t \in \mathrm{Fin}\,(n / p^2)$,
the stride-$(n / p^2)$ subarray of the output equals `dft1D p` of the stride-$(n / p^2)$ subarray
of the input. -/
theorem fourStepLocalStep2Map_stridedSubarray (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (y : Fin (n / p) → ℂ) (t : Fin (n / p ^ 2)) :
    stridedSubarray (fourStepLocalStep2Map n p hp hdvd y) t.val (n / p ^ 2) p
        (fun i hi ↦ fourStep_step4_index_lt hp hdvd t.isLt ⟨i, hi⟩) =
      dft1D p (stridedSubarray y t.val (n / p ^ 2) p
        (fun i hi ↦ fourStep_step4_index_lt hp hdvd t.isLt ⟨i, hi⟩)) := by
  ext c; rw [stridedSubarray_apply]; exact fourStepLocalStep2Map_strided n p hp hdvd y t c

/-- Final computation superstep of the rank-1 parallel four-step FFT, executing
`fourStepLocalStep2Map n p hp hdvd` on every processor. -/
noncomputable def fourStepComp2 (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    ComputationSuperstep ℂ (Fin p) (fun _ ↦ Fin (n / p)) (fun _ ↦ Fin (n / p)) :=
  ComputationSuperstep.ofArrayMaps (fun _ ↦ fourStepLocalStep2Map n p hp hdvd)

/-- Unfolding identity for `fourStepComp2`. -/
theorem fourStepComp2_def (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    fourStepComp2 n p hp hdvd =
      ComputationSuperstep.ofArrayMaps (fun _ ↦ fourStepLocalStep2Map n p hp hdvd) := rfl

/-- Compatibility of `fourStepComp2` with `freeToArrayEquiv`. -/
@[simp] theorem freeToArrayEquiv_fourStepComp2_localMap (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (s : Fin p) (y : Fin (n / p) →₀ ℂ) :
    freeToArrayEquiv ℂ (Fin (n / p)) ((fourStepComp2 n p hp hdvd).localMap s y) =
      fourStepLocalStep2Map n p hp hdvd (freeToArrayEquiv ℂ (Fin (n / p)) y) :=
  ComputationSuperstep.freeToArrayEquiv_ofArrayMaps_localMap
    (fun _ ↦ fourStepLocalStep2Map n p hp hdvd) s y

/-! ### Complete rank-1 parallel four-step FFT Linear BSP Algorithm and correctness -/

/-- Direct SPMD local-array execution of the parallel four-step FFT across $p$ processors,
sequencing `fourStepLocalStep0Map`, `(fourStepComm1 ...).evalLocalArray`, and
`fourStepLocalStep2Map`. -/
noncomputable def parallelFourStepSPMD (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (Xloc : Fin p → Fin (n / p) → ℂ) : Fin p → Fin (n / p) → ℂ :=
  let X₁ : Fin p → Fin (n / p) → ℂ := fun s ↦ fourStepLocalStep0Map n p s (Xloc s)
  let Y₀ : Fin p → Fin (n / p) → ℂ := (fourStepComm1 n p hp hdvd).evalLocalArray X₁
  fun s ↦ fourStepLocalStep2Map n p hp hdvd (Y₀ s)

/-- Unfolding identity for `parallelFourStepSPMD`. -/
theorem parallelFourStepSPMD_def (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (Xloc : Fin p → Fin (n / p) → ℂ) :
    parallelFourStepSPMD n p hp hdvd Xloc =
      fun s ↦ fourStepLocalStep2Map n p hp hdvd
        ((fourStepComm1 n p hp hdvd).evalLocalArray
          (fun s' ↦ fourStepLocalStep0Map n p s' (Xloc s')) s) := rfl

/-- Processor-wise evaluation of `parallelFourStepSPMD`. -/
theorem parallelFourStepSPMD_apply (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (Xloc : Fin p → Fin (n / p) → ℂ) (s : Fin p) :
    parallelFourStepSPMD n p hp hdvd Xloc s =
      fourStepLocalStep2Map n p hp hdvd
        ((fourStepComm1 n p hp hdvd).evalLocalArray
          (fun s' ↦ fourStepLocalStep0Map n p s' (Xloc s')) s) := rfl

/-- Rank-1 parallel four-step FFT packaged as a `LinearBSPAlgorithm` with schedule
`[.computation, .communication, .computation]` and cyclic input/output distributions over
`Fin p` processors whenever $p > 0$ and $p^2 \mid n$. -/
noncomputable def rankOneFourStepBSP (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    LinearBSPAlgorithm ℂ (Fin p) [.computation, .communication, .computation] (Fin n) (Fin n) where
  Iin := fun _ ↦ Fin (n / p)
  Iout := fun _ ↦ Fin (n / p)
  inDistr := cyclicDistribution n p hp (dvd_of_sq_dvd hdvd)
  outDistr := cyclicDistribution n p hp (dvd_of_sq_dvd hdvd)
  steps :=
    .comp (fourStepComp0 n p)
      (.comm (fourStepComm1 n p hp hdvd) (.comp (fourStepComp2 n p hp hdvd) .nil))

/-- Input distribution of `rankOneFourStepBSP`. -/
@[simp] theorem rankOneFourStepBSP_inDistr (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (rankOneFourStepBSP n p hp hdvd).inDistr = cyclicDistribution n p hp (dvd_of_sq_dvd hdvd) := rfl

/-- Output distribution of `rankOneFourStepBSP`. -/
@[simp] theorem rankOneFourStepBSP_outDistr (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (rankOneFourStepBSP n p hp hdvd).outDistr =
      cyclicDistribution n p hp (dvd_of_sq_dvd hdvd) := rfl

/-- Superstep sequence of `rankOneFourStepBSP`. -/
theorem rankOneFourStepBSP_steps (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (rankOneFourStepBSP n p hp hdvd).steps =
      .comp (fourStepComp0 n p)
        (.comm (fourStepComm1 n p hp hdvd) (.comp (fourStepComp2 n p hp hdvd) .nil)) := rfl

/-- Global array map of `rankOneFourStepBSP` reconstructs the SPMD execution `parallelFourStepSPMD`
under `cyclicDistribution`. -/
theorem rankOneFourStepBSP_globalArrayLinearMap_apply (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (x : Fin n → ℂ) :
    let φ := cyclicDistribution n p hp (dvd_of_sq_dvd hdvd)
    (rankOneFourStepBSP n p hp hdvd).globalArrayLinearMap x =
      φ.globalView (parallelFourStepSPMD n p hp hdvd (φ.localView x)) := by
  dsimp only; set φ := cyclicDistribution n p hp (dvd_of_sq_dvd hdvd)
  rw [globalArrayLinearMap_apply_eq_evalLocal]
  change freeToArrayEquiv ℂ (Fin n)
      (φ.piFreeEquiv ℂ
        ((SuperstepSeq.comp (fourStepComp0 n p)
            (.comm (fourStepComm1 n p hp hdvd)
              (.comp (fourStepComp2 n p hp hdvd) .nil))).evalLocal
          ((φ.piFreeEquiv ℂ).symm ((freeToArrayEquiv ℂ (Fin n)).symm x)))) =
    φ.globalView (parallelFourStepSPMD n p hp hdvd (φ.localView x))
  rw [piFreeEquiv_symm_freeToArrayEquiv_symm, SuperstepSeq.evalLocal_comp, fourStepComp0_def,
    evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_comm, evalLocal_comm_symm,
    SuperstepSeq.evalLocal_comp, fourStepComp2_def, evalLocal_ofArrayMaps_symm,
    SuperstepSeq.evalLocal_nil, freeToArrayEquiv_piFreeEquiv_symm]
  rfl

/-- Under `cyclicDistribution.viewEquiv`, `(rankOneFourStepBSP n p hp hdvd).globalArrayLinearMap`
matches `parallelFourStepSPMD n p hp hdvd` on local processor arrays. -/
theorem rankOneFourStepBSP_viewEquiv_eq_spmd (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (Xloc : Fin p → Fin (n / p) → ℂ) :
    let φ := cyclicDistribution n p hp (dvd_of_sq_dvd hdvd)
    φ.viewEquiv ((rankOneFourStepBSP n p hp hdvd).globalArrayLinearMap (φ.viewEquiv.symm Xloc)) =
      parallelFourStepSPMD n p hp hdvd Xloc := by
  dsimp only; rw [Distribution.viewEquiv_apply, Distribution.viewEquiv_symm_apply,
    rankOneFourStepBSP_globalArrayLinearMap_apply, Distribution.localView_globalView,
    Distribution.localView_globalView]

/-- Correctness of `rankOneFourStepBSP` on complex arrays: for all $n, p \in \mathbb{N}$ with
$p > 0$ and $p^2 \mid n$, `rankOneFourStepBSP n p hp hdvd` computes `dft1D n`. -/
theorem rankOneFourStepBSP_computesOnArrays (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (rankOneFourStepBSP n p hp hdvd).ComputesOnArrays (dft1D n) := by
  rw [LinearBSPAlgorithm.computesOnArrays_iff]; apply LinearMap.ext; intro x; ext q
  have hn : 0 < n := Nat.zero_lt_of_lt q.isLt
  have hp_dvd : p ∣ n := dvd_of_sq_dvd hdvd
  set φ := cyclicDistribution n p hp hp_dvd
  rw [rankOneFourStepBSP_globalArrayLinearMap_apply]
  set s : Fin p := ⟨q.val % p, Nat.mod_lt q.val hp⟩
  set m : Fin (n / p) :=
    ⟨q.val / p, (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.div_mul_cancel hp_dvd]; exact q.isLt)⟩
  have hq : 0 < n / p ^ 2 := div_sq_pos_of_div_pos hp hdvd (Nat.zero_lt_of_lt m.isLt)
  set t : Fin (n / p ^ 2) := ⟨m.val % (n / p ^ 2), Nat.mod_lt m.val hq⟩
  set c : Fin p :=
    ⟨m.val / (n / p ^ 2),
      (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_div_sq_eq_div hp hdvd]; exact m.isLt)⟩
  have hm_eq :
      (⟨t.val + c.val * (n / p ^ 2), fourStep_step4_index_lt hp hdvd t.isLt c⟩ : Fin (n / p)) =
        m := by ext; dsimp only [t, c]; rw [mul_comm, Nat.mod_add_div]
  have hq_comp : φ.compMap s m = q := by
    ext; rw [val_cyclicDistribution_compMap]; dsimp only [s, m]; rw [mul_comm, Nat.mod_add_div]
  rw [← hq_comp, φ.globalView_compMap, ← hm_eq, parallelFourStepSPMD_apply,
    fourStepLocalStep2Map_strided]
  set k : Fin (n / p) := ⟨s.val + t.val * p, fourStep_strided_local_index_lt hp hdvd s t.isLt⟩
  have hcomm_slice :
      (fun j : Fin p ↦
        (fourStepComm1 n p hp hdvd).evalLocalArray
          (fun s' ↦ fourStepLocalStep0Map n p s' (φ.localView x s')) s
          ⟨t.val + j.val * (n / p ^ 2), fourStep_step4_index_lt hp hdvd t.isLt j⟩) =
      (fun j : Fin p ↦ fourStepLocalStep0Map n p j (φ.localView x j) k) := by
    ext j
    have hidx_swap :
        (⟨t.val + j.val * (n / p ^ 2), fourStep_step4_index_lt hp hdvd t.isLt j⟩ : Fin (n / p)) =
          ⟨j.val * (n / p ^ 2) + t.val, fourStep_contig_index_lt hp hdvd j t.isLt⟩ :=
      Fin.ext (add_comm t.val (j.val * (n / p ^ 2)))
    rw [hidx_swap, fourStepComm1_evalLocalArray_contig]
  rw [hcomm_slice, dft1D_apply]
  have hq_freq : (φ.compMap s m).val = k.val + c.val * (n / p) := by
    rw [val_cyclicDistribution_compMap, ← hm_eq]; dsimp only [k]
    have hchase := fourStep_step4_index_chase hp hdvd t.val s.val c.val; linarith
  have hsum :
      (∑ j : Fin p,
        fourStepLocalStep0Map n p j (φ.localView x j) k * omega p ^ (j.val * c.val)) =
      ∑ j : Fin p, ∑ l : Fin (n / p),
        x (φ.compMap j l) * omega n ^ ((φ.compMap j l).val * (φ.compMap s m).val) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourStepLocalStep0Map_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Distribution.localView_apply, val_cyclicDistribution_compMap, hq_freq]
    have h1 : omega (n / p) ^ (l.val * k.val) = omega n ^ (p * (l.val * k.val)) := by
      rw [omega_div_eq_pow hp hp_dvd, ← pow_mul]
    have h2 : omega p ^ (j.val * c.val) = omega n ^ ((n / p) * (j.val * c.val)) := by
      rw [omega_quot_eq_pow hn hp_dvd, ← pow_mul]
    have hexp :
        (j.val + l.val * p) * (k.val + c.val * (n / p)) =
          (k.val * j.val + p * (l.val * k.val) + (n / p) * (j.val * c.val)) +
            (l.val * c.val) * n := by
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
      calc (j.val + l.val * p) * (k.val + c.val * (n / p))
          = (k.val * j.val + p * (l.val * k.val) + (n / p) * (j.val * c.val)) +
              (l.val * c.val) * (p * (n / p)) := by ring
        _ = (k.val * j.val + p * (l.val * k.val) + (n / p) * (j.val * c.val)) +
              (l.val * c.val) * n := by rw [hmul]
    rw [h1, h2, hexp, omega_pow_add_mul_self hn, pow_add, pow_add]; ring
  rw [hsum, hm_eq, dft1D_apply]
  exact (Fintype.sum_sigma (fun u : Σ _ : Fin p, Fin (n / p) ↦
      x (φ.toEquiv u) * omega n ^ ((φ.toEquiv u).val * (φ.compMap s m).val))).symm.trans
    (Equiv.sum_comp φ.toEquiv
      (fun idx : Fin n ↦ x idx * omega n ^ (idx.val * (φ.compMap s m).val)))

/-- Free-module formulation of correctness for `rankOneFourStepBSP`. -/
theorem rankOneFourStepBSP_computes (n p : ℕ) (hp : 0 < p) (hdvd : p ^ 2 ∣ n) :
    (rankOneFourStepBSP n p hp hdvd).Computes
      ((freeToArrayEquiv ℂ (Fin n)).symm.toLinearMap ∘ₗ dft1D n ∘ₗ
        (freeToArrayEquiv ℂ (Fin n)).toLinearMap) :=
  (LinearBSPAlgorithm.computesOnArrays_iff_computes _ _).mp
    (rankOneFourStepBSP_computesOnArrays n p hp hdvd)

/-- Agreement of the parallel BSP execution `rankOneFourStepBSP` with the sequential four-step FFT
`sequentialFourStepFFT` for all $n > 0$, $p > 0$ with $p^2 \mid n$. -/
theorem rankOneFourStepBSP_eq_sequentialFourStepFFT (n p : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hdvd : p ^ 2 ∣ n) (x : Fin n → ℂ) :
    (rankOneFourStepBSP n p hp hdvd).globalArrayLinearMap x =
      sequentialFourStepFFT n p hp hn hdvd x := by
  rw [(rankOneFourStepBSP_computesOnArrays n p hp hdvd : _ = dft1D n),
    sequentialFourStepFFT_eq_dft1D n p hp hn hdvd x]

/-! ### Rank-1 parallel DCT-II Stage 1: local duplication under cyclic distribution -/

/-- When $p > 0$ and $p \mid n$, $(2n) / p = 2 (n / p)$. -/
theorem two_mul_div_eq {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n) : 2 * n / p = 2 * (n / p) := by
  rcases hdvd with ⟨q, rfl⟩
  rw [show 2 * (p * q) = p * (2 * q) by ring, Nat.mul_div_cancel_left _ hp,
    Nat.mul_div_cancel_left _ hp]

/-- Local duplication index bound $c (n / p) + k < 2n / p$ for $c \in \mathrm{Fin}\,2$ and
$k \in \mathrm{Fin}\,(n / p)$ when $p > 0$ and $p \mid n$. -/
theorem dct_dup_mul_add_lt {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n)
    (c : Fin 2) (k : Fin (n / p)) : c.val * (n / p) + k.val < 2 * n / p := by
  calc c.val * (n / p) + k.val < c.val * (n / p) + n / p := Nat.add_lt_add_left k.isLt _
    _ = (c.val + 1) * (n / p) := by ring
    _ ≤ 2 * (n / p) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c.isLt)
    _ = 2 * n / p := (two_mul_div_eq hp hdvd).symm

/-- Lower-half local index bound $k < 2n / p$ for $k \in \mathrm{Fin}\,(n / p)$ when $p > 0$ and
$p \mid n$. -/
theorem dct_local_cast_lt {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n) (k : Fin (n / p)) :
    k.val < 2 * n / p := by have := two_mul_div_eq hp hdvd; have := k.isLt; omega

/-- Upper-half local index bound $n / p + k < 2n / p$ for $k \in \mathrm{Fin}\,(n / p)$ when
$p > 0$ and $p \mid n$. -/
theorem dct_local_add_lt {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n) (k : Fin (n / p)) :
    n / p + k.val < 2 * n / p := by have := two_mul_div_eq hp hdvd; have := k.isLt; omega

/-- Processor-local duplication linear map
$\mathbb{C}^{n/p} \xrightarrow{\langle \mathrm{id}, \mathrm{id} \rangle}
\mathbb{C}^{n/p} \oplus \mathbb{C}^{n/p} \cong \mathbb{C}^{2n/p}$ for $p > 0$ and $p \mid n$. -/
def dctLocalDupMap (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (Fin (n / p) → ℂ) →ₗ[ℂ] (Fin (2 * n / p) → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul_div_eq hp hdvd))).toLinearMap ∘ₗ
    (concatLinearEquiv (n / p)).toLinearMap ∘ₗ LinearMap.prod LinearMap.id LinearMap.id

/-- Unfolding identity for `dctLocalDupMap`. -/
theorem dctLocalDupMap_def (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    dctLocalDupMap n p hp hdvd =
      (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul_div_eq hp hdvd))).toLinearMap ∘ₗ
        (concatLinearEquiv (n / p)).toLinearMap ∘ₗ
        LinearMap.prod LinearMap.id LinearMap.id := rfl

/-- Piecewise coordinate formula for `dctLocalDupMap`. -/
theorem dctLocalDupMap_apply (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (x : Fin (n / p) → ℂ) (j : Fin (2 * n / p)) :
    dctLocalDupMap n p hp hdvd x j =
      if h : j.val < n / p then x ⟨j.val, h⟩
      else x ⟨j.val - n / p, by have := two_mul_div_eq hp hdvd; omega⟩ := by
  rw [dctLocalDupMap_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    concatLinearEquiv_apply]
  rfl

/-- Evaluation of `dctLocalDupMap` on a local index $j < n / p$. -/
theorem dctLocalDupMap_apply_lt (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (x : Fin (n / p) → ℂ) (j : Fin (2 * n / p)) (hj : j.val < n / p) :
    dctLocalDupMap n p hp hdvd x j = x ⟨j.val, hj⟩ := by
  rw [dctLocalDupMap_apply]; split_ifs; rfl

/-- Evaluation of `dctLocalDupMap` on a local index $j \ge n / p$. -/
theorem dctLocalDupMap_apply_ge (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (x : Fin (n / p) → ℂ) (j : Fin (2 * n / p)) (hj : n / p ≤ j.val) :
    dctLocalDupMap n p hp hdvd x j =
      x ⟨j.val - n / p, by have := two_mul_div_eq hp hdvd; omega⟩ := by
  rw [dctLocalDupMap_apply]; split_ifs with h
  · omega
  · rfl

/-- Evaluation of `dctLocalDupMap` at $\langle k, \dots \rangle$ in the lower local block. -/
@[simp, grind =] theorem dctLocalDupMap_apply_cast (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (x : Fin (n / p) → ℂ) (k : Fin (n / p)) :
    dctLocalDupMap n p hp hdvd x ⟨k.val, dct_local_cast_lt hp hdvd k⟩ = x k :=
  dctLocalDupMap_apply_lt n p hp hdvd x _ k.isLt

/-- Evaluation of `dctLocalDupMap` at $\langle n / p + k, \dots \rangle$ in the upper local
block. -/
@[simp, grind =] theorem dctLocalDupMap_apply_add (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (x : Fin (n / p) → ℂ) (k : Fin (n / p)) :
    dctLocalDupMap n p hp hdvd x ⟨n / p + k.val, dct_local_add_lt hp hdvd k⟩ = x k := by
  rw [dctLocalDupMap_apply_ge n p hp hdvd x _ (Nat.le_add_right _ _)]
  exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Evaluation of `dctLocalDupMap` at $\langle c (n / p) + k, \dots \rangle$ for $c \in
\mathrm{Fin}\,2$ and $k \in \mathrm{Fin}\,(n / p)$. -/
@[simp, grind =] theorem dctLocalDupMap_apply_mul_add (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (x : Fin (n / p) → ℂ) (c : Fin 2) (k : Fin (n / p)) :
    dctLocalDupMap n p hp hdvd x ⟨c.val * (n / p) + k.val, dct_dup_mul_add_lt hp hdvd c k⟩ =
      x k := by
  rcases c with ⟨_ | _ | c', hc⟩
  · have hidx :
        (⟨0 * (n / p) + k.val, dct_dup_mul_add_lt hp hdvd ⟨0, hc⟩ k⟩ : Fin (2 * n / p)) =
          ⟨k.val, dct_local_cast_lt hp hdvd k⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx, dctLocalDupMap_apply_cast]
  · have hidx :
        (⟨1 * (n / p) + k.val, dct_dup_mul_add_lt hp hdvd ⟨1, hc⟩ k⟩ : Fin (2 * n / p)) =
          ⟨n / p + k.val, dct_local_add_lt hp hdvd k⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx, dctLocalDupMap_apply_add]
  · omega

/-- Computation superstep performing `dctLocalDupMap n p hp hdvd` on every processor. -/
noncomputable def dctDupComp (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    ComputationSuperstep ℂ (Fin p) (fun _ ↦ Fin (n / p)) (fun _ ↦ Fin (2 * n / p)) :=
  ComputationSuperstep.ofArrayMaps (fun _ ↦ dctLocalDupMap n p hp hdvd)

/-- Unfolding identity for `dctDupComp`. -/
theorem dctDupComp_def (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    dctDupComp n p hp hdvd =
      ComputationSuperstep.ofArrayMaps (fun _ ↦ dctLocalDupMap n p hp hdvd) := rfl

/-- Compatibility of `dctDupComp` with `freeToArrayEquiv`. -/
@[simp] theorem freeToArrayEquiv_dctDupComp_localMap (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (s : Fin p) (x : Fin (n / p) →₀ ℂ) :
    freeToArrayEquiv ℂ (Fin (2 * n / p)) ((dctDupComp n p hp hdvd).localMap s x) =
      dctLocalDupMap n p hp hdvd (freeToArrayEquiv ℂ (Fin (n / p)) x) :=
  ComputationSuperstep.freeToArrayEquiv_ofArrayMaps_localMap
    (fun _ ↦ dctLocalDupMap n p hp hdvd) s x

/-- Single-computation-superstep `LinearBSPAlgorithm` from `cyclicDistribution n p` to
`cyclicDistribution (2 * n) p` implementing global array duplication. -/
noncomputable def dctDupStageBSP (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    LinearBSPAlgorithm ℂ (Fin p) [.computation] (Fin n) (Fin (2 * n)) where
  Iin := fun _ ↦ Fin (n / p)
  Iout := fun _ ↦ Fin (2 * n / p)
  inDistr := cyclicDistribution n p hp hdvd
  outDistr := cyclicDistribution (2 * n) p hp (dvd_mul_of_dvd_right hdvd 2)
  steps := .comp (dctDupComp n p hp hdvd) .nil

/-- `dctDupStageBSP` computes `(concatLinearEquiv n).toLinearMap ∘ₗ ⟨id, id⟩` on arrays. -/
theorem dctDupStageBSP_computesOnArrays (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctDupStageBSP n p hp hdvd).ComputesOnArrays
      ((concatLinearEquiv n).toLinearMap ∘ₗ LinearMap.prod LinearMap.id LinearMap.id) := by
  rw [LinearBSPAlgorithm.computesOnArrays_iff]; apply LinearMap.ext; intro x; ext q
  set φ₁ := cyclicDistribution n p hp hdvd
  set φ₂ := cyclicDistribution (2 * n) p hp (dvd_mul_of_dvd_right hdvd 2)
  change (LinearBSPAlgorithm.mk _ _ φ₁ φ₂
      (.comp (ComputationSuperstep.ofArrayMaps (fun _ ↦ dctLocalDupMap n p hp hdvd)) .nil)
      ).globalArrayLinearMap x q = _
  rw [singleCompBSP_globalArrayLinearMap_apply]
  set s : Fin p := (φ₂.toEquiv.symm q).1
  set j : Fin (2 * n / p) := (φ₂.toEquiv.symm q).2
  have hq : φ₂.compMap s j = q := φ₂.toEquiv.apply_symm_apply q
  rw [← hq, φ₂.globalView_compMap]
  change dctLocalDupMap n p hp hdvd (φ₁.localView x s) j =
    concatLinearEquiv n (x, x) (φ₂.compMap s j)
  by_cases hj : j.val < n / p
  · have hq_lt : (φ₂.compMap s j).val < n := by
      rw [val_cyclicDistribution_compMap]; exact cyclic_index_lt s.isLt hj hdvd
    rw [dctLocalDupMap_apply_lt n p hp hdvd _ j hj, Distribution.localView_apply,
      concatLinearEquiv_apply_lt n (x, x) (φ₂.compMap s j) hq_lt]
    exact congrArg x (Fin.ext (by
      rw [val_cyclicDistribution_compMap]; dsimp only; rw [val_cyclicDistribution_compMap]))
  · have hj_ge : n / p ≤ j.val := Nat.le_of_not_lt hj
    have hnp : (n / p) * p = n := Nat.div_mul_cancel hdvd
    have hq_val : (φ₂.compMap s j).val = n + (s.val + (j.val - n / p) * p) := by
      rw [val_cyclicDistribution_compMap]
      have hsplit : j.val = n / p + (j.val - n / p) := by omega
      calc s.val + j.val * p = s.val + (n / p + (j.val - n / p)) * p := by rw [← hsplit]
        _ = (n / p) * p + (s.val + (j.val - n / p) * p) := by ring
        _ = n + (s.val + (j.val - n / p) * p) := by rw [hnp]
    have hq_ge : n ≤ (φ₂.compMap s j).val := by omega
    rw [dctLocalDupMap_apply_ge n p hp hdvd _ j hj_ge, Distribution.localView_apply,
      concatLinearEquiv_apply_ge n (x, x) (φ₂.compMap s j) hq_ge]
    exact congrArg x (Fin.ext (by rw [val_cyclicDistribution_compMap]; dsimp only; omega))

/-- Free-module formulation of correctness for `dctDupStageBSP`. -/
theorem dctDupStageBSP_computes (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctDupStageBSP n p hp hdvd).Computes
      ((freeToArrayEquiv ℂ (Fin (2 * n))).symm.toLinearMap ∘ₗ
        ((concatLinearEquiv n).toLinearMap ∘ₗ LinearMap.prod LinearMap.id LinearMap.id) ∘ₗ
        (freeToArrayEquiv ℂ (Fin n)).toLinearMap) :=
  (LinearBSPAlgorithm.computesOnArrays_iff_computes _ _).mp
    (dctDupStageBSP_computesOnArrays n p hp hdvd)

/-! ### Rank-1 parallel DCT-II Stage 2: involutive reversal communication superstep -/

/-- Local target-index map $\rho(s, k) = k$ for $k < n / p$ and $3(n / p) - 1 - k$ for
$k \ge n / p$ in the DCT-II reversal communication superstep. -/
def dctReversalRho (n p k : ℕ) : ℕ := if k < n / p then k else 3 * (n / p) - 1 - k

/-- Unfolding identity for `dctReversalRho`. -/
theorem dctReversalRho_def (n p k : ℕ) :
    dctReversalRho n p k = if k < n / p then k else 3 * (n / p) - 1 - k := rfl

/-- When $p > 0$ and $p \mid n$, $3(n / p) = (3n) / p$ so `dctReversalRho` matches
$(3n) / p - 1 - k$ on the upper local half. -/
theorem dctReversalRho_eq_three_mul_div {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n) (k : ℕ) :
    dctReversalRho n p k = if k < n / p then k else 3 * n / p - 1 - k := by
  rcases hdvd with ⟨q, rfl⟩
  have h3 : 3 * (p * q) / p = 3 * (p * q / p) := by
    rw [show 3 * (p * q) = p * (3 * q) by ring, Nat.mul_div_cancel_left _ hp,
      Nat.mul_div_cancel_left _ hp]
  rw [dctReversalRho_def, h3]

/-- Target-processor map $\psi(s, k) = s$ for $k < n / p$ and $p - 1 - s$ for $k \ge n / p$ in
the DCT-II reversal communication superstep. -/
def dctReversalPsi (n p s k : ℕ) : ℕ := if k < n / p then s else p - 1 - s

/-- Unfolding identity for `dctReversalPsi`. -/
theorem dctReversalPsi_def (n p s k : ℕ) :
    dctReversalPsi n p s k = if k < n / p then s else p - 1 - s := rfl

/-- Target processor bound `dctReversalPsi n p s.val k.val < p` for $s \in \mathrm{Fin}\,p$. -/
theorem dctReversalPsi_lt {n p : ℕ} (s : Fin p) (k : ℕ) :
    dctReversalPsi n p s.val k < p := by
  rw [dctReversalPsi_def]
  split_ifs
  · exact s.isLt
  · have := s.isLt; omega

/-- Target local index bound `dctReversalRho n p k.val < 2n / p` for
$k \in \mathrm{Fin}\,(2n / p)$ when $p > 0$ and $p \mid n$. -/
theorem dctReversalRho_lt {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n) (k : Fin (2 * n / p)) :
    dctReversalRho n p k.val < 2 * n / p := by
  have := two_mul_div_eq hp hdvd; have := k.isLt; rw [dctReversalRho_def]; split_ifs <;> omega

/-- `dctReversalRho` is involutive on all indices $k < 2n / p$ when $p > 0$ and $p \mid n$. -/
theorem dctReversalRho_involutive {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n)
    (k : Fin (2 * n / p)) : dctReversalRho n p (dctReversalRho n p k.val) = k.val := by
  have := two_mul_div_eq hp hdvd; have := k.isLt
  simp only [dctReversalRho_def]; split_ifs <;> omega

/-- Coupled with `dctReversalRho`, `dctReversalPsi` is involutive on $(s, k)$ for
$s \in \mathrm{Fin}\,p$ and $k \in \mathrm{Fin}\,(2n / p)$ when $p > 0$ and $p \mid n$. -/
theorem dctReversalPsi_involutive {n p : ℕ} (hp : 0 < p) (hdvd : p ∣ n)
    (s : Fin p) (k : Fin (2 * n / p)) :
    dctReversalPsi n p (dctReversalPsi n p s.val k.val) (dctReversalRho n p k.val) = s.val := by
  have := two_mul_div_eq hp hdvd; have := s.isLt; have := k.isLt
  simp only [dctReversalPsi_def, dctReversalRho_def]; split_ifs <;> omega

/-- Involutive permutation on $\Sigma_{s : \mathrm{Fin}\,p} \mathrm{Fin}\,(2n / p)$ sending
$(s, k)$ to $(\psi(s, k), \rho(s, k))$. -/
def dctReversalEquiv (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (Σ _ : Fin p, Fin (2 * n / p)) ≃ (Σ _ : Fin p, Fin (2 * n / p)) where
  toFun := fun ⟨s, k⟩ ↦
    ⟨⟨dctReversalPsi n p s.val k.val, dctReversalPsi_lt s k.val⟩,
      ⟨dctReversalRho n p k.val, dctReversalRho_lt hp hdvd k⟩⟩
  invFun := fun ⟨s, k⟩ ↦
    ⟨⟨dctReversalPsi n p s.val k.val, dctReversalPsi_lt s k.val⟩,
      ⟨dctReversalRho n p k.val, dctReversalRho_lt hp hdvd k⟩⟩
  left_inv := fun ⟨s, k⟩ ↦
    Sigma.ext (Fin.ext (dctReversalPsi_involutive hp hdvd s k))
      (heq_of_eq (Fin.ext (dctReversalRho_involutive hp hdvd k)))
  right_inv := fun ⟨s, k⟩ ↦
    Sigma.ext (Fin.ext (dctReversalPsi_involutive hp hdvd s k))
      (heq_of_eq (Fin.ext (dctReversalRho_involutive hp hdvd k)))

/-- Communication superstep implementing $\mathrm{id} \oplus r$ under the cyclic distribution of
length $2n$ across $p$ processors. -/
def dctReversalComm (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    CommunicationSuperstep (Fin p) (fun _ ↦ Fin (2 * n / p)) := ⟨dctReversalEquiv n p hp hdvd⟩

/-- Unfolding identity for `dctReversalComm`. -/
theorem dctReversalComm_def (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    dctReversalComm n p hp hdvd = ⟨dctReversalEquiv n p hp hdvd⟩ := rfl

/-- Target processor value of `dctReversalComm` equals `dctReversalPsi n p s.val k.val`. -/
@[simp, grind =] theorem val_dctReversalComm_targetProc (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (s : Fin p) (k : Fin (2 * n / p)) :
    ((dctReversalComm n p hp hdvd).targetProc s k).val = dctReversalPsi n p s.val k.val := rfl

/-- Target local index value of `dctReversalComm` equals `dctReversalRho n p k.val`. -/
@[simp, grind =] theorem val_dctReversalComm_targetIdx (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (s : Fin p) (k : Fin (2 * n / p)) :
    ((dctReversalComm n p hp hdvd).targetIdx s k).val = dctReversalRho n p k.val := rfl

/-- Symmetry of the involutive permutation underlying `dctReversalComm`. -/
@[simp] theorem dctReversalComm_perm_symm (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctReversalComm n p hp hdvd).perm.symm = (dctReversalComm n p hp hdvd).perm := rfl

/-- Cyclic global index reversal identity
$n - 1 - (s + k p) = (p - 1 - s) + (n / p - 1 - k) p$ for $s < p$, $k < n / p$, and $p \mid n$. -/
theorem cyclic_reversal_index_eq {n p s k : ℕ} (hs : s < p) (hk : k < n / p) (hdvd : p ∣ n) :
    n - 1 - (s + k * p) = (p - 1 - s) + (n / p - 1 - k) * p := by
  have hnp : (n / p) * p = n := Nat.div_mul_cancel hdvd
  have hsum : (n / p - 1 - k) * p + (k + 1) * p = n := by
    rw [← Nat.add_mul, show n / p - 1 - k + (k + 1) = n / p by omega, hnp]
  have hkp : (k + 1) * p = k * p + p := by ring
  omega

/-- Single-communication-superstep `LinearBSPAlgorithm` on `cyclicDistribution (2 * n) p`
executing `dctReversalComm`. -/
def dctReversalStageBSP (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    LinearBSPAlgorithm ℂ (Fin p) [.communication] (Fin (2 * n)) (Fin (2 * n)) where
  Iin := fun _ ↦ Fin (2 * n / p)
  Iout := fun _ ↦ Fin (2 * n / p)
  inDistr := cyclicDistribution (2 * n) p hp (dvd_mul_of_dvd_right hdvd 2)
  outDistr := cyclicDistribution (2 * n) p hp (dvd_mul_of_dvd_right hdvd 2)
  steps := .comm (dctReversalComm n p hp hdvd) .nil

/-- `dctReversalStageBSP` computes $\mathrm{concat} \circ (\mathrm{id} \oplus r) \circ
\mathrm{concat}^{-1}$ on arrays. -/
theorem dctReversalStageBSP_computesOnArrays (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctReversalStageBSP n p hp hdvd).ComputesOnArrays
      ((concatLinearEquiv n).toLinearMap ∘ₗ
        LinearMap.prodMap LinearMap.id (reversalMap n) ∘ₗ
        (concatLinearEquiv n).symm.toLinearMap) := by
  rw [LinearBSPAlgorithm.computesOnArrays_iff]; apply LinearMap.ext; intro w; ext q
  set φ₂ := cyclicDistribution (2 * n) p hp (dvd_mul_of_dvd_right hdvd 2)
  change (LinearBSPAlgorithm.mk _ _ φ₂ φ₂
      (.comm (dctReversalComm n p hp hdvd) .nil)).globalArrayLinearMap w q = _
  rw [singleCommBSP_globalArrayLinearMap_apply]
  set s : Fin p := (φ₂.toEquiv.symm q).1
  set j : Fin (2 * n / p) := (φ₂.toEquiv.symm q).2
  have hq : φ₂.compMap s j = q := φ₂.toEquiv.apply_symm_apply q
  rw [← hq, φ₂.globalView_compMap, CommunicationSuperstep.evalLocalArray_def,
    dctReversalComm_perm_symm]
  change w (φ₂.compMap ((dctReversalComm n p hp hdvd).targetProc s j)
      ((dctReversalComm n p hp hdvd).targetIdx s j)) =
    concatLinearEquiv n
      (LinearMap.prodMap LinearMap.id (reversalMap n) ((concatLinearEquiv n).symm w))
      (φ₂.compMap s j)
  have h2 := two_mul_div_eq hp hdvd
  by_cases hj : j.val < n / p
  · have hq_lt : (φ₂.compMap s j).val < n := by
      rw [val_cyclicDistribution_compMap]; exact cyclic_index_lt s.isLt hj hdvd
    rw [concatLinearEquiv_apply_lt n _ (φ₂.compMap s j) hq_lt]
    change _ = (((concatLinearEquiv n).symm w).1) ⟨(φ₂.compMap s j).val, hq_lt⟩
    rw [concatLinearEquiv_symm_fst_apply]
    exact congrArg w (Fin.ext (by
      rw [val_cyclicDistribution_compMap, val_cyclicDistribution_compMap,
        val_dctReversalComm_targetProc, val_dctReversalComm_targetIdx,
        dctReversalPsi_def, dctReversalRho_def]
      simp [hj]))
  · have hk'_lt : j.val - n / p < n / p := by have := j.isLt; omega
    have hnp : (n / p) * p = n := Nat.div_mul_cancel hdvd
    have hq_val : (φ₂.compMap s j).val = n + (s.val + (j.val - n / p) * p) := by
      rw [val_cyclicDistribution_compMap]
      have hsplit : j.val = n / p + (j.val - n / p) := by omega
      calc s.val + j.val * p = s.val + (n / p + (j.val - n / p)) * p := by rw [← hsplit]
        _ = (n / p) * p + (s.val + (j.val - n / p) * p) := by ring
        _ = n + (s.val + (j.val - n / p) * p) := by rw [hnp]
    have hq_ge : n ≤ (φ₂.compMap s j).val := by omega
    rw [concatLinearEquiv_apply_ge n _ (φ₂.compMap s j) hq_ge]
    change _ = reversalMap n ((concatLinearEquiv n).symm w).2 ⟨(φ₂.compMap s j).val - n, _⟩
    rw [reversalMap_apply, concatLinearEquiv_symm_snd_apply]
    apply congrArg w; ext
    rw [val_cyclicDistribution_compMap, val_dctReversalComm_targetProc,
      val_dctReversalComm_targetIdx, dctReversalPsi_def, dctReversalRho_def]
    simp only [hj, ↓reduceIte]
    have hrho_eq : 3 * (n / p) - 1 - j.val = n / p + (n / p - 1 - (j.val - n / p)) := by
      have := j.isLt; omega
    rw [hrho_eq]
    calc p - 1 - s.val + (n / p + (n / p - 1 - (j.val - n / p))) * p
        = (n / p) * p + ((p - 1 - s.val) + (n / p - 1 - (j.val - n / p)) * p) := by ring
      _ = n + (n - 1 - (s.val + (j.val - n / p) * p)) := by
          rw [hnp, ← cyclic_reversal_index_eq s.isLt hk'_lt hdvd]
      _ = n + (n - 1 - ((φ₂.compMap s j).val - n)) := by congr 2; omega

/-- Free-module formulation of correctness for `dctReversalStageBSP`. -/
theorem dctReversalStageBSP_computes (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctReversalStageBSP n p hp hdvd).Computes
      ((freeToArrayEquiv ℂ (Fin (2 * n))).symm.toLinearMap ∘ₗ
        ((concatLinearEquiv n).toLinearMap ∘ₗ
          LinearMap.prodMap LinearMap.id (reversalMap n) ∘ₗ
          (concatLinearEquiv n).symm.toLinearMap) ∘ₗ
        (freeToArrayEquiv ℂ (Fin (2 * n))).toLinearMap) :=
  (LinearBSPAlgorithm.computesOnArrays_iff_computes _ _).mp
    (dctReversalStageBSP_computesOnArrays n p hp hdvd)

/-- Two-superstep mirror-extension BSP algorithm obtained by composing `dctDupStageBSP` with
`dctReversalStageBSP`. -/
noncomputable def dctExtendStageBSP (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    LinearBSPAlgorithm ℂ (Fin p) [.computation, .communication] (Fin n) (Fin (2 * n)) :=
  (dctDupStageBSP n p hp hdvd).seqComp (dctReversalStageBSP n p hp hdvd)

/-- `dctExtendStageBSP` computes Makhoul's mirror-extension map `makhoulExtend n` on arrays. -/
theorem dctExtendStageBSP_computesOnArrays (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctExtendStageBSP n p hp hdvd).ComputesOnArrays (makhoulExtend n) := by
  have hcomp := LinearBSPAlgorithm.seqComp_computesOnArrays
    (dctDupStageBSP_computesOnArrays n p hp hdvd)
    (dctReversalStageBSP_computesOnArrays n p hp hdvd)
  have heq :
      ((concatLinearEquiv n).toLinearMap ∘ₗ
          LinearMap.prodMap LinearMap.id (reversalMap n) ∘ₗ
          (concatLinearEquiv n).symm.toLinearMap) ∘ₗ
        ((concatLinearEquiv n).toLinearMap ∘ₗ LinearMap.prod LinearMap.id LinearMap.id) =
      makhoulExtend n := by
    rw [makhoulExtend_def]; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rwa [heq] at hcomp

/-! ### Rank-1 parallel DCT-II Stage 4: local extraction and half-phase scaling -/

/-- Processor-local diagonal half-phase scaling map multiplying local slot $k \in
\mathrm{Fin}\,(n / p)$ on processor $s \in \mathrm{Fin}\,p$ by
$\frac{1}{2}\omega_{2n}^{(s + k p)/2}$. -/
noncomputable def dctLocalPhaseScaleMap (n p : ℕ) (s : Fin p) :
    (Fin (n / p) → ℂ) →ₗ[ℂ] (Fin (n / p) → ℂ) where
  toFun y k := (1 / 2 : ℂ) * halfOmega2n n (s.val + k.val * p) * y k
  map_add' y₁ y₂ := by ext k; dsimp only [Pi.add_apply]; ring
  map_smul' r y := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Coordinate evaluation of `dctLocalPhaseScaleMap`. -/
@[simp, grind =] theorem dctLocalPhaseScaleMap_apply (n p : ℕ) (s : Fin p) (y : Fin (n / p) → ℂ)
    (k : Fin (n / p)) :
    dctLocalPhaseScaleMap n p s y k = (1 / 2 : ℂ) * halfOmega2n n (s.val + k.val * p) * y k := rfl

/-- Processor-local post-DFT extraction map $\mathbb{C}^{2n/p} \to \mathbb{C}^{n/p}$ on processor
$s \in \mathrm{Fin}\,p$, extracting the lower local block $0 \le k < n / p$ and scaling by
$\frac{1}{2}\omega_{2n}^{(s + k p)/2}$. -/
noncomputable def dctLocalExtractMap (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) (s : Fin p) :
    (Fin (2 * n / p) → ℂ) →ₗ[ℂ] (Fin (n / p) → ℂ) where
  toFun z k :=
    (1 / 2 : ℂ) * halfOmega2n n (s.val + k.val * p) * z ⟨k.val, dct_local_cast_lt hp hdvd k⟩
  map_add' z₁ z₂ := by ext k; dsimp only [Pi.add_apply]; ring
  map_smul' r z := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Unfolding identity for `dctLocalExtractMap`. -/
theorem dctLocalExtractMap_def (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) (s : Fin p)
    (z : Fin (2 * n / p) → ℂ) :
    dctLocalExtractMap n p hp hdvd s z =
      fun k ↦ (1 / 2 : ℂ) * halfOmega2n n (s.val + k.val * p) *
        z ⟨k.val, dct_local_cast_lt hp hdvd k⟩ := rfl

/-- Coordinate evaluation of `dctLocalExtractMap`. -/
@[simp, grind =] theorem dctLocalExtractMap_apply (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) (s : Fin p)
    (z : Fin (2 * n / p) → ℂ) (k : Fin (n / p)) :
    dctLocalExtractMap n p hp hdvd s z k =
      (1 / 2 : ℂ) * halfOmega2n n (s.val + k.val * p) * z ⟨k.val, dct_local_cast_lt hp hdvd k⟩ :=
  rfl

/-- Categorical factorization of `dctLocalExtractMap` as
`dctLocalPhaseScaleMap n p s ∘ₗ π₁ ∘ₗ (concatLinearEquiv (n / p)).symm ∘ₗ finCongr`. -/
theorem dctLocalExtractMap_eq_phase_comp_fst (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) (s : Fin p) :
    dctLocalExtractMap n p hp hdvd s =
      dctLocalPhaseScaleMap n p s ∘ₗ
        LinearMap.fst ℂ (Fin (n / p) → ℂ) (Fin (n / p) → ℂ) ∘ₗ
        (concatLinearEquiv (n / p)).symm.toLinearMap ∘ₗ
        (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul_div_eq hp hdvd).symm)).toLinearMap := by
  apply LinearMap.ext; intro z; ext k
  simp [dctLocalExtractMap_apply, dctLocalPhaseScaleMap_apply]

/-- Computation superstep executing `dctLocalExtractMap n p hp hdvd s` on each processor $s$. -/
noncomputable def dctExtractComp (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    ComputationSuperstep ℂ (Fin p) (fun _ ↦ Fin (2 * n / p)) (fun _ ↦ Fin (n / p)) :=
  ComputationSuperstep.ofArrayMaps (dctLocalExtractMap n p hp hdvd)

/-- Unfolding identity for `dctExtractComp`. -/
theorem dctExtractComp_def (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    dctExtractComp n p hp hdvd =
      ComputationSuperstep.ofArrayMaps (dctLocalExtractMap n p hp hdvd) := rfl

/-- Compatibility of `dctExtractComp` with `freeToArrayEquiv`. -/
@[simp] theorem freeToArrayEquiv_dctExtractComp_localMap (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (s : Fin p) (z : Fin (2 * n / p) →₀ ℂ) :
    freeToArrayEquiv ℂ (Fin (n / p)) ((dctExtractComp n p hp hdvd).localMap s z) =
      dctLocalExtractMap n p hp hdvd s (freeToArrayEquiv ℂ (Fin (2 * n / p)) z) :=
  ComputationSuperstep.freeToArrayEquiv_ofArrayMaps_localMap
    (dctLocalExtractMap n p hp hdvd) s z

/-- Single-computation-superstep `LinearBSPAlgorithm` from `cyclicDistribution (2 * n) p` to
`cyclicDistribution n p` implementing Makhoul's post-DFT extraction. -/
noncomputable def dctExtractStageBSP (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    LinearBSPAlgorithm ℂ (Fin p) [.computation] (Fin (2 * n)) (Fin n) where
  Iin := fun _ ↦ Fin (2 * n / p)
  Iout := fun _ ↦ Fin (n / p)
  inDistr := cyclicDistribution (2 * n) p hp (dvd_mul_of_dvd_right hdvd 2)
  outDistr := cyclicDistribution n p hp hdvd
  steps := .comp (dctExtractComp n p hp hdvd) .nil

/-- `dctExtractStageBSP` computes `makhoulExtract n` on arrays. -/
theorem dctExtractStageBSP_computesOnArrays (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctExtractStageBSP n p hp hdvd).ComputesOnArrays (makhoulExtract n) := by
  rw [LinearBSPAlgorithm.computesOnArrays_iff]; apply LinearMap.ext; intro z; ext q
  set φ₁ := cyclicDistribution (2 * n) p hp (dvd_mul_of_dvd_right hdvd 2)
  set φ₂ := cyclicDistribution n p hp hdvd
  change (LinearBSPAlgorithm.mk _ _ φ₁ φ₂
      (.comp (ComputationSuperstep.ofArrayMaps (dctLocalExtractMap n p hp hdvd)) .nil)
      ).globalArrayLinearMap z q = _
  rw [singleCompBSP_globalArrayLinearMap_apply]
  set s : Fin p := (φ₂.toEquiv.symm q).1
  set k : Fin (n / p) := (φ₂.toEquiv.symm q).2
  have hq : φ₂.compMap s k = q := φ₂.toEquiv.apply_symm_apply q
  rw [← hq, φ₂.globalView_compMap, dctLocalExtractMap_apply, Distribution.localView_apply,
    makhoulExtract_apply, ← val_cyclicDistribution_compMap n p hp hdvd s k]
  congr 1

/-- Free-module formulation of correctness for `dctExtractStageBSP`. -/
theorem dctExtractStageBSP_computes (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    (dctExtractStageBSP n p hp hdvd).Computes
      ((freeToArrayEquiv ℂ (Fin n)).symm.toLinearMap ∘ₗ makhoulExtract n ∘ₗ
        (freeToArrayEquiv ℂ (Fin (2 * n))).toLinearMap) :=
  (LinearBSPAlgorithm.computesOnArrays_iff_computes _ _).mp
    (dctExtractStageBSP_computesOnArrays n p hp hdvd)

/-! ### Complete rank-1 parallel DCT-II Linear BSP Algorithm and correctness -/

/-- Direct SPMD local-array execution of the rank-1 parallel DCT-II across $p$ processors when
$p > 0$ and $p^2 \mid 2n$, sequencing local duplication, involutive reversal redistribution,
`parallelFourStepSPMD (2 * n)`, and local half-phase extraction. -/
noncomputable def parallelDCTIISPMD (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n)
    (Xloc : Fin p → Fin (n / p) → ℂ) : Fin p → Fin (n / p) → ℂ :=
  let hdvd : p ∣ n := dvd_of_sq_dvd_two_mul hdvd2
  let W : Fin p → Fin (2 * n / p) → ℂ := fun s ↦ dctLocalDupMap n p hp hdvd (Xloc s)
  let W' : Fin p → Fin (2 * n / p) → ℂ := (dctReversalComm n p hp hdvd).evalLocalArray W
  let Z : Fin p → Fin (2 * n / p) → ℂ := parallelFourStepSPMD (2 * n) p hp hdvd2 W'
  fun s ↦ dctLocalExtractMap n p hp hdvd s (Z s)

/-- Unfolding identity for `parallelDCTIISPMD`. -/
theorem parallelDCTIISPMD_def (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n)
    (Xloc : Fin p → Fin (n / p) → ℂ) :
    parallelDCTIISPMD n p hp hdvd2 Xloc =
      let hdvd : p ∣ n := dvd_of_sq_dvd_two_mul hdvd2
      fun s ↦ dctLocalExtractMap n p hp hdvd s
        (parallelFourStepSPMD (2 * n) p hp hdvd2
          ((dctReversalComm n p hp hdvd).evalLocalArray
            (fun s' ↦ dctLocalDupMap n p hp hdvd (Xloc s'))) s) := rfl

/-- Complete rank-1 parallel DCT-II packaged as a six-superstep `LinearBSPAlgorithm` with schedule
`[.computation, .communication, .computation, .communication, .computation, .computation]` and
cyclic input/output distributions over `Fin p` processors whenever $p > 0$ and $p^2 \mid 2n$. -/
noncomputable def rankOneDCTIIBSP (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n) :
    LinearBSPAlgorithm ℂ (Fin p)
      [.computation, .communication, .computation, .communication, .computation, .computation]
      (Fin n) (Fin n) :=
  let hdvd : p ∣ n := dvd_of_sq_dvd_two_mul hdvd2
  (dctExtendStageBSP n p hp hdvd).seqComp
    ((rankOneFourStepBSP (2 * n) p hp hdvd2).seqComp (dctExtractStageBSP n p hp hdvd))

/-- Unfolding identity for `rankOneDCTIIBSP`. -/
theorem rankOneDCTIIBSP_def (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n) :
    let hdvd : p ∣ n := dvd_of_sq_dvd_two_mul hdvd2
    rankOneDCTIIBSP n p hp hdvd2 =
      (dctExtendStageBSP n p hp hdvd).seqComp
        ((rankOneFourStepBSP (2 * n) p hp hdvd2).seqComp (dctExtractStageBSP n p hp hdvd)) := rfl

/-- Input distribution of `rankOneDCTIIBSP`. -/
@[simp] theorem rankOneDCTIIBSP_inDistr (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n) :
    (rankOneDCTIIBSP n p hp hdvd2).inDistr =
      cyclicDistribution n p hp (dvd_of_sq_dvd_two_mul hdvd2) := rfl

/-- Output distribution of `rankOneDCTIIBSP`. -/
@[simp] theorem rankOneDCTIIBSP_outDistr (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n) :
    (rankOneDCTIIBSP n p hp hdvd2).outDistr =
      cyclicDistribution n p hp (dvd_of_sq_dvd_two_mul hdvd2) := rfl

/-- Explicit six-superstep sequence of `rankOneDCTIIBSP`. -/
theorem rankOneDCTIIBSP_steps (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n) :
    let hdvd : p ∣ n := dvd_of_sq_dvd_two_mul hdvd2
    (rankOneDCTIIBSP n p hp hdvd2).steps =
      .comp (dctDupComp n p hp hdvd)
        (.comm (dctReversalComm n p hp hdvd)
          (.comp (fourStepComp0 (2 * n) p)
            (.comm (fourStepComm1 (2 * n) p hp hdvd2)
              (.comp (fourStepComp2 (2 * n) p hp hdvd2)
                (.comp (dctExtractComp n p hp hdvd) .nil))))) := rfl

/-- Global array map of `rankOneDCTIIBSP` reconstructs the SPMD execution `parallelDCTIISPMD`
under `cyclicDistribution`. -/
theorem rankOneDCTIIBSP_globalArrayLinearMap_apply (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n)
    (x : Fin n → ℂ) :
    let φ := cyclicDistribution n p hp (dvd_of_sq_dvd_two_mul hdvd2)
    (rankOneDCTIIBSP n p hp hdvd2).globalArrayLinearMap x =
      φ.globalView (parallelDCTIISPMD n p hp hdvd2 (φ.localView x)) := by
  dsimp only; set hdvd : p ∣ n := dvd_of_sq_dvd_two_mul hdvd2
  set φ := cyclicDistribution n p hp hdvd
  rw [globalArrayLinearMap_apply_eq_evalLocal]
  change freeToArrayEquiv ℂ (Fin n)
      (φ.piFreeEquiv ℂ
        ((SuperstepSeq.comp (dctDupComp n p hp hdvd)
            (.comm (dctReversalComm n p hp hdvd)
              (.comp (fourStepComp0 (2 * n) p)
                (.comm (fourStepComm1 (2 * n) p hp hdvd2)
                  (.comp (fourStepComp2 (2 * n) p hp hdvd2)
                    (.comp (dctExtractComp n p hp hdvd) .nil)))))).evalLocal
          ((φ.piFreeEquiv ℂ).symm ((freeToArrayEquiv ℂ (Fin n)).symm x)))) =
    φ.globalView (parallelDCTIISPMD n p hp hdvd2 (φ.localView x))
  rw [piFreeEquiv_symm_freeToArrayEquiv_symm, SuperstepSeq.evalLocal_comp, dctDupComp_def,
    evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_comm, evalLocal_comm_symm,
    SuperstepSeq.evalLocal_comp, fourStepComp0_def, evalLocal_ofArrayMaps_symm,
    SuperstepSeq.evalLocal_comm, evalLocal_comm_symm, SuperstepSeq.evalLocal_comp,
    fourStepComp2_def, evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_comp, dctExtractComp_def,
    evalLocal_ofArrayMaps_symm, SuperstepSeq.evalLocal_nil, freeToArrayEquiv_piFreeEquiv_symm]
  rfl

/-- Under `cyclicDistribution.viewEquiv`, `(rankOneDCTIIBSP n p hp hdvd2).globalArrayLinearMap`
matches `parallelDCTIISPMD n p hp hdvd2` on local processor arrays. -/
theorem rankOneDCTIIBSP_viewEquiv_eq_spmd (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n)
    (Xloc : Fin p → Fin (n / p) → ℂ) :
    let φ := cyclicDistribution n p hp (dvd_of_sq_dvd_two_mul hdvd2)
    φ.viewEquiv ((rankOneDCTIIBSP n p hp hdvd2).globalArrayLinearMap (φ.viewEquiv.symm Xloc)) =
      parallelDCTIISPMD n p hp hdvd2 Xloc := by
  dsimp only; rw [Distribution.viewEquiv_apply, Distribution.viewEquiv_symm_apply,
    rankOneDCTIIBSP_globalArrayLinearMap_apply, Distribution.localView_globalView,
    Distribution.localView_globalView]

/-- Correctness of `rankOneDCTIIBSP` on complex arrays: for all $n, p \in \mathbb{N}$ with
$p > 0$ and $p^2 \mid 2n$, `rankOneDCTIIBSP n p hp hdvd2` computes `dctII1D n`. -/
theorem rankOneDCTIIBSP_computesOnArrays (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n) :
    (rankOneDCTIIBSP n p hp hdvd2).ComputesOnArrays (dctII1D n) := by
  have hdvd : p ∣ n := dvd_of_sq_dvd_two_mul hdvd2
  have hTail := LinearBSPAlgorithm.seqComp_computesOnArrays
    (rankOneFourStepBSP_computesOnArrays (2 * n) p hp hdvd2)
    (dctExtractStageBSP_computesOnArrays n p hp hdvd)
  have hFull := LinearBSPAlgorithm.seqComp_computesOnArrays
    (dctExtendStageBSP_computesOnArrays n p hp hdvd) hTail
  have heq : (makhoulExtract n ∘ₗ dft1D (2 * n)) ∘ₗ makhoulExtend n = dctII1D n := by
    rw [LinearMap.comp_assoc]; exact makhoul_dctII_eq n
  rwa [heq] at hFull

/-- Free-module formulation of correctness for `rankOneDCTIIBSP`. -/
theorem rankOneDCTIIBSP_computes (n p : ℕ) (hp : 0 < p) (hdvd2 : p ^ 2 ∣ 2 * n) :
    (rankOneDCTIIBSP n p hp hdvd2).Computes
      ((freeToArrayEquiv ℂ (Fin n)).symm.toLinearMap ∘ₗ dctII1D n ∘ₗ
        (freeToArrayEquiv ℂ (Fin n)).toLinearMap) :=
  (LinearBSPAlgorithm.computesOnArrays_iff_computes _ _).mp
    (rankOneDCTIIBSP_computesOnArrays n p hp hdvd2)

/-! ### Non-degenerate benchmark instantiations -/

/-- Concrete redistribution table for `fourStepComm1 8 2` ($p = 2$, $n = 8$, $p^2 = 4 \mid 8$,
local length $8 / 2 = 4$, contiguous block size $8 / 4 = 2$): processor $0$ sends local indices
`[0, 1, 2, 3]` to `[(0, 0), (1, 0), (0, 1), (1, 1)]` and processor $1$ sends `[0, 1, 2, 3]` to
`[(0, 2), (1, 2), (0, 3), (1, 3)]`. -/
theorem fourStepComm1_eight_two_routing :
    let step := fourStepComm1 8 2 (by omega) (by decide)
    List.ofFn (fun k : Fin 4 ↦ ((step.targetProc 0 k).val, (step.targetIdx 0 k).val)) =
      [(0, 0), (1, 0), (0, 1), (1, 1)] ∧
    List.ofFn (fun k : Fin 4 ↦ ((step.targetProc 1 k).val, (step.targetIdx 1 k).val)) =
      [(0, 2), (1, 2), (0, 3), (1, 3)] := by decide

/-- Non-degenerate instantiation of `rankOneFourStepBSP` for $n = 8, p = 2$ ($2^2 \mid 8$) and
$n = 9, p = 3$ ($3^2 \mid 9$). -/
theorem rankOneFourStepBSP_eight_two_and_nine_three :
    (rankOneFourStepBSP 8 2 (by omega) (by decide)).ComputesOnArrays (dft1D 8) ∧
      (rankOneFourStepBSP 9 3 (by omega) (by decide)).ComputesOnArrays (dft1D 9) :=
  ⟨rankOneFourStepBSP_computesOnArrays 8 2 (by omega) (by decide),
    rankOneFourStepBSP_computesOnArrays 9 3 (by omega) (by decide)⟩

/-- Concrete reversal routing table for `dctReversalComm 6 2` ($p = 2$, $n = 6$, $2n / p = 6$,
$p^2 = 4 \mid 12 = 2n$ even though $4 \nmid 6$): on each processor $s \in \{0, 1\}$, lower local
indices `[0, 1, 2]` stay on $P(s)$ at `[0, 1, 2]`, while upper local indices `[3, 4, 5]` move to
$P(1 - s)$ at reversed upper positions `[5, 4, 3]`. -/
theorem dctReversalComm_six_two_routing :
    let step := dctReversalComm 6 2 (by omega) (by decide)
    List.ofFn (fun k : Fin 6 ↦ ((step.targetProc 0 k).val, (step.targetIdx 0 k).val)) =
      [(0, 0), (0, 1), (0, 2), (1, 5), (1, 4), (1, 3)] ∧
    List.ofFn (fun k : Fin 6 ↦ ((step.targetProc 1 k).val, (step.targetIdx 1 k).val)) =
      [(1, 0), (1, 1), (1, 2), (0, 5), (0, 4), (0, 3)] := by decide

/-- Non-degenerate instantiation of `rankOneDCTIIBSP` for $n = 6, p = 2$ ($2^2 \mid 2 \cdot 6$
with $2^2 \nmid 6$) and $n = 9, p = 3$ ($3^2 \mid 2 \cdot 9$). -/
theorem rankOneDCTIIBSP_six_two_and_nine_three :
    (rankOneDCTIIBSP 6 2 (by omega) (by decide)).ComputesOnArrays (dctII1D 6) ∧
      (rankOneDCTIIBSP 9 3 (by omega) (by decide)).ComputesOnArrays (dctII1D 9) :=
  ⟨rankOneDCTIIBSP_computesOnArrays 6 2 (by omega) (by decide),
    rankOneDCTIIBSP_computesOnArrays 9 3 (by omega) (by decide)⟩

end Papers.arxiv_2510_00979
