module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.SelfAdjointCompression

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Continuous Infinite-Dimensional Isometric Compressions of Self-Adjoint Operator Functions

Continuous infinite-dimensional two-scalar-block compressions and arbitrary separable self-adjoint
compressions on `[0, 1]` from Vladimir Müller and Yuri Tomilov, *On regularity of compressions and
diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».twoScalarLpOp`, `Papers.«arxiv-2512.15467».twoScalarPiLpOp`:
  alternating and `PiLp 2` two-scalar diagonal self-adjoint model operators on `ℓ²(ℕ, ℂ)`.
- `Papers.«arxiv-2512.15467».selfAdjoint_twoScalarLpOp_continuous_compression`,
  `Papers.«arxiv-2512.15467».selfAdjoint_twoScalarBlock_continuous_compression_piLp`,
  `Papers.«arxiv-2512.15467».selfAdjoint_twoScalarBlock_continuous_compression`: continuous
  isometric compression onto a stationary two-scalar block operator `a' I ⊕ b' I`
  (`a < a' < b' < b`).
- `Papers.«arxiv-2512.15467».selfAdjoint_continuous_compression`: continuous isometric compression
  of any continuous self-adjoint family `A(t)` with `[a, b] ⊆ Int_ℝ conv σ_e(A(t))` onto any
  continuous self-adjoint family `D(t)` on a separable Hilbert space with `σ(D(t)) ⊆ (a, b)`.
- `Papers.«arxiv-2512.15467».selfAdjoint_continuous_compression_altSignOp_witness`: concrete
  intended-domain witness on `ℓ²(ℕ, ℂ)` via `ContinuousLinearMap.altSignOp`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 7 (`\label{selfd}`, `lines 2023–2031`):
    `twoScalarLpOp`, `twoScalarPiLpOp`, `selfAdjoint_twoScalarLpOp_continuous_compression`,
    `selfAdjoint_twoScalarBlock_continuous_compression_piLp`,
    `selfAdjoint_twoScalarBlock_continuous_compression`.
  - Section 7 (`\label{t2self}`, `lines 2104–2126`):
    `selfAdjoint_continuous_compression`, `selfAdjoint_continuous_compression_altSignOp_witness`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace Papers.arxiv_2512_15467

section TwoScalarModels

/-- Alternating two-scalar diagonal self-adjoint operator on `ℓ²(ℕ, ℂ)` acting as `a'` on even
coordinates and `b'` on odd coordinates. -/
noncomputable def twoScalarLpOp (a' b' : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2)
    ⟨fun n ↦ if n % 2 = 0 then (a' : ℂ) else (b' : ℂ), memℓp_infty ⟨max |a'| |b'|, by
      rintro _ ⟨n, rfl⟩; dsimp
      split_ifs
      · simp [Complex.norm_real]
      · simp [Complex.norm_real]⟩⟩

/-- Coordinatewise evaluation of `twoScalarLpOp`. -/
@[simp, grind =]
theorem twoScalarLpOp_apply (a' b' : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    twoScalarLpOp a' b' x n = (if n % 2 = 0 then (a' : ℂ) else (b' : ℂ)) * x n := by
  simp [twoScalarLpOp]

/-- `twoScalarLpOp a' b'` is self-adjoint for all `a', b' : ℝ`. -/
theorem isSelfAdjoint_twoScalarLpOp (a' b' : ℝ) : IsSelfAdjoint (twoScalarLpOp a' b') := by
  rw [twoScalarLpOp, lp.isSelfAdjoint_diagonalCLM_iff]; intro n; dsimp
  split_ifs <;> simp

private lemma orthonormal_lp_single_two :
    Orthonormal ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
  rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_apply]; split_ifs with h
  · subst h; simp
  · simp

/-- Every closed subinterval `[c, d] ⊂ (a', b')` lies in the interior of the convex hull of the
real essential spectrum of `twoScalarLpOp a' b'`. -/
theorem icc_subset_interior_convexHull_twoScalarLpOp {a' b' c d : ℝ}
    (hc : a' < c) (hd : d < b') :
    Set.Icc c d ⊆ interior
      (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (twoScalarLpOp a' b'))) := by
  by_cases hcd : c ≤ d
  · have hmem (r : ℝ) (idx : ℕ → ℕ) (hinj : Function.Injective idx)
        (hv : ∀ k, (if idx k % 2 = 0 then (a' : ℂ) else (b' : ℂ)) = (r : ℂ)) :
        r ∈ ContinuousLinearMap.realEssentialSpectrum (twoScalarLpOp a' b') := by
      rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
        ContinuousLinearMap.mem_essentialSpectrum_iff_exists_orthonormal_tendsto
          (isSelfAdjoint_twoScalarLpOp a' b')]
      refine ⟨fun k ↦ lp.single 2 (idx k) (1 : ℂ), orthonormal_lp_single_two.comp idx hinj, ?_⟩
      have h0 (k : ℕ) : twoScalarLpOp a' b' (lp.single 2 (idx k) (1 : ℂ)) -
          (r : ℂ) • lp.single 2 (idx k) (1 : ℂ) = 0 := by
        ext n; simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          twoScalarLpOp_apply, lp.single_apply, Pi.single_apply, lp.coeFn_zero, Pi.zero_apply]
        rcases eq_or_ne n (idx k) with rfl | hne
        · simp [hv k]
        · simp [hne]
      simp_rw [h0, norm_zero]; exact tendsto_const_nhds
    have hL := hmem a' (fun k ↦ 2 * k) (fun i j (h : 2 * i = 2 * j) ↦ by omega) (fun k ↦ by simp)
    have hR := hmem b' (fun k ↦ 2 * k + 1) (fun i j (h : 2 * i + 1 = 2 * j + 1) ↦ by omega)
      (fun k ↦ by
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        simp [h1])
    have hint : Set.Ioo a' b' ⊆ interior
        (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (twoScalarLpOp a' b'))) := by
      rw [← interior_Icc]; refine interior_mono ?_
      rw [← segment_eq_Icc (by linarith : a' ≤ b')]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ hL) (subset_convexHull ℝ _ hR)
    exact fun r hr ↦ hint ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [Set.Icc_eq_empty hcd]; exact Set.empty_subset _

/-- Two-scalar block diagonal operator `a' I ⊕ b' I` on `PiLp 2 (fun _ : Bool ↦ ℓ²(ℕ, ℂ))`,
acting as `a'` on `false` and `b'` on `true`. -/
noncomputable def twoScalarPiLpOp (a' b' : ℝ) :
    PiLp 2 (fun _ : Bool ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      PiLp 2 (fun _ : Bool ↦ lp (fun _ : ℕ ↦ ℂ) 2) :=
  ContinuousLinearMap.piLpDirectSum fun b : Bool ↦
    if b then (b' : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    else (a' : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)

/-- Coordinate evaluation of `twoScalarPiLpOp`. -/
@[simp, grind =]
theorem twoScalarPiLpOp_apply (a' b' : ℝ)
    (w : PiLp 2 (fun _ : Bool ↦ lp (fun _ : ℕ ↦ ℂ) 2)) (i : Bool) :
    twoScalarPiLpOp a' b' w i = (if i then (b' : ℂ) else (a' : ℂ)) • w i := by
  rw [twoScalarPiLpOp, ContinuousLinearMap.piLpDirectSum_apply]
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte, smul_apply, one_apply_eq_self]
  · simp only [↓reduceIte, smul_apply, one_apply_eq_self]

private noncomputable def evenEmbedLI : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (orthonormal_lp_single_two.comp (fun k ↦ 2 * k)
    (fun i j (h : 2 * i = 2 * j) ↦ by omega)).orthogonalFamily.linearIsometry

private noncomputable def oddEmbedLI : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (orthonormal_lp_single_two.comp (fun k ↦ 2 * k + 1)
    (fun i j (h : 2 * i + 1 = 2 * j + 1) ↦ by omega)).orthogonalFamily.linearIsometry

private lemma evenEmbedLI_odd_zero (u : lp (fun _ : ℕ ↦ ℂ) 2) {m : ℕ} (hm : m % 2 = 1) :
    evenEmbedLI u m = 0 := by
  let hO := (orthonormal_lp_single_two.comp (fun k ↦ 2 * k)
    (fun i j (h : 2 * i = 2 * j) ↦ by omega)).orthogonalFamily
  have hs := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m).hasSum (hO.hasSum_linearIsometry u)
  refine hs.unique ?_
  convert hasSum_zero with k
  have hne : m ≠ 2 * k := by omega
  change (u k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * k) (1 : ℂ)) m = 0
  simp [lp.single_apply, Pi.single_eq_of_ne hne]

private lemma oddEmbedLI_even_zero (v : lp (fun _ : ℕ ↦ ℂ) 2) {m : ℕ} (hm : m % 2 = 0) :
    oddEmbedLI v m = 0 := by
  let hO := (orthonormal_lp_single_two.comp (fun k ↦ 2 * k + 1)
    (fun i j (h : 2 * i + 1 = 2 * j + 1) ↦ by omega)).orthogonalFamily
  have hs := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 m).hasSum (hO.hasSum_linearIsometry v)
  refine hs.unique ?_
  convert hasSum_zero with k
  have hne : m ≠ 2 * k + 1 := by omega
  change (v k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * k + 1) (1 : ℂ)) m = 0
  simp [lp.single_apply, Pi.single_eq_of_ne hne]

private lemma inner_evenEmbedLI_oddEmbedLI (u v : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪evenEmbedLI u, oddEmbedLI v⟫_ℂ = 0 := by
  have h0 (m : ℕ) : ⟪evenEmbedLI u m, oddEmbedLI v m⟫_ℂ = 0 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [oddEmbedLI_even_zero v hm, inner_zero_right]
    · rw [evenEmbedLI_odd_zero u hm, inner_zero_left]
  rw [lp.inner_eq_tsum]; simp_rw [h0]; exact tsum_zero

private lemma twoScalarLpOp_even_and_odd (a' b' : ℝ) (u v : lp (fun _ : ℕ ↦ ℂ) 2) :
    twoScalarLpOp a' b' (evenEmbedLI u) = (a' : ℂ) • evenEmbedLI u ∧
      twoScalarLpOp a' b' (oddEmbedLI v) = (b' : ℂ) • oddEmbedLI v := by
  constructor <;> ext m
  · simp only [twoScalarLpOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · simp [hm]
    · simp [hm, evenEmbedLI_odd_zero u hm]
  · simp only [twoScalarLpOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · simp [hm, oddEmbedLI_even_zero v hm]
    · simp [hm]

end TwoScalarModels

section FiniteBlockHelpers

private abbrev BlockSpace (k : ℕ) := EuclideanSpace ℂ (Fin (2 * (k + 1)))

private lemma ofLp_finset_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (∑ c ∈ s, f c).ofLp i = ∑ c ∈ s, (f c).ofLp i := by
  induction s using Finset.cons_induction <;> simp [*]

private noncomputable def modelFinOp (a' b' : ℝ) (m : ℕ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  ∑ i : Fin m, (if i.1 % 2 = 0 then (a' : ℂ) else (b' : ℂ)) •
    (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight (EuclideanSpace.single i (1 : ℂ))

private lemma modelFinOp_apply (a' b' : ℝ) (m : ℕ) (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (modelFinOp a' b' m x).ofLp i = (if i.1 % 2 = 0 then (a' : ℂ) else (b' : ℂ)) * x.ofLp i := by
  rw [modelFinOp, sum_apply, ofLp_finset_sum, Finset.sum_eq_single i]
  · split_ifs <;> simp [mul_comm]
  · intro b _ hne
    have hne' : i ≠ b := hne.symm
    split_ifs <;> simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isSelfAdjoint_modelFinOp (a' b' : ℝ) (m : ℕ) :
    IsSelfAdjoint (modelFinOp a' b' m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  change ∀ x y, ⟪modelFinOp a' b' m x, y⟫_ℂ = ⟪x, modelFinOp a' b' m y⟫_ℂ; intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modelFinOp_apply, modelFinOp_apply, RCLike.inner_apply, RCLike.inner_apply]
  split_ifs <;> simp [mul_assoc, mul_left_comm]

private lemma spectrum_modelFinOp_subset_Icc {a' b' : ℝ} (hab : a' ≤ b') (m : ℕ) :
    spectrum ℝ (modelFinOp a' b' m) ⊆ Set.Icc a' b' := by
  rw [ContinuousLinearMap.spectrum_real_subset_Icc_iff_nonneg (isSelfAdjoint_modelFinOp a' b' m)]
  have hpos (T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
      (hsa : IsSelfAdjoint T)
      (hcoord : ∀ x i, ∃ c : ℝ, 0 ≤ c ∧ (T x).ofLp i = (c : ℂ) * x.ofLp i) : 0 ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hsa, fun x ↦ ?_⟩; change 0 ≤ (⟪T x, x⟫_ℂ).re
    rw [PiLp.inner_apply, Complex.re_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
    obtain ⟨c, hc, hTx⟩ := hcoord x i
    rw [hTx, RCLike.inner_apply, show x.ofLp i * conj ((c : ℂ) * x.ofLp i) =
      (c : ℂ) * (x.ofLp i * conj (x.ofLp i)) by simp [mul_left_comm],
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    positivity
  have h1sa (c : ℝ) :
      IsSelfAdjoint (c • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
  refine ⟨hpos _ ((h1sa b').sub (isSelfAdjoint_modelFinOp a' b' m)) fun x i ↦ ?_,
    hpos _ ((isSelfAdjoint_modelFinOp a' b' m).sub (h1sa a')) fun x i ↦ ?_⟩
  · refine ⟨b' - if i.1 % 2 = 0 then a' else b', by split_ifs <;> linarith, ?_⟩
    simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      PiLp.sub_apply, PiLp.smul_apply, modelFinOp_apply, Complex.real_smul]
    split_ifs <;> push_cast <;> ring
  · refine ⟨(if i.1 % 2 = 0 then a' else b') - a', by split_ifs <;> linarith, ?_⟩
    simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      PiLp.sub_apply, PiLp.smul_apply, modelFinOp_apply, Complex.real_smul]
    split_ifs <;> push_cast <;> ring

private noncomputable def projHead (k : ℕ) : BlockSpace (k + 1) →L[ℂ] BlockSpace k :=
  ∑ i : Fin (2 * (k + 1)), (EuclideanSpace.proj (𝕜 := ℂ) (Fin.castAdd 2 i)).smulRight
    (EuclideanSpace.single i (1 : ℂ))

private noncomputable def projTail (k : ℕ) :
    BlockSpace (k + 1) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ∑ j : Fin 2, (EuclideanSpace.proj (𝕜 := ℂ) (Fin.natAdd (2 * (k + 1)) j)).smulRight
    (EuclideanSpace.single j (1 : ℂ))

private noncomputable def inclHead (k : ℕ) : BlockSpace k →L[ℂ] BlockSpace (k + 1) :=
  ∑ i : Fin (2 * (k + 1)), (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight
    (EuclideanSpace.single (Fin.castAdd 2 i) (1 : ℂ))

private lemma projHead_apply (k : ℕ) (z : BlockSpace (k + 1)) (i : Fin (2 * (k + 1))) :
    (projHead k z).ofLp i = z.ofLp (Fin.castAdd 2 i) := by
  rw [projHead, sum_apply, ofLp_finset_sum, Finset.sum_eq_single i]
  · simp
  · intro b _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma projTail_apply (k : ℕ) (z : BlockSpace (k + 1)) (j : Fin 2) :
    (projTail k z).ofLp j = z.ofLp (Fin.natAdd (2 * (k + 1)) j) := by
  rw [projTail, sum_apply, ofLp_finset_sum, Finset.sum_eq_single j]
  · simp
  · intro b _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma inclHead_apply (k : ℕ) (x : BlockSpace k) (m : Fin (2 * (k + 2))) :
    (inclHead k x).ofLp m = if hm : m.1 < 2 * (k + 1) then x.ofLp ⟨m.1, hm⟩ else 0 := by
  rw [inclHead, sum_apply, ofLp_finset_sum]
  by_cases hm : m.1 < 2 * (k + 1)
  · simp only [hm, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨m.1, hm⟩]
    · simp
    · intro b _ hne
      have hne' : m ≠ Fin.castAdd 2 b := by
        intro heq; apply hne; ext; exact (congrArg Fin.val heq).symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : m ≠ Fin.castAdd 2 b := by intro heq; apply hm; rw [heq]; exact b.isLt
    simp [hne]

private lemma projHead_inclHead_and_projTail (k : ℕ) (x : BlockSpace k) :
    projHead k (inclHead k x) = x ∧ projTail k (inclHead k x) = 0 := by
  constructor <;> ext i
  · rw [projHead_apply, inclHead_apply]; simp [i.isLt]
  · rw [projTail_apply, inclHead_apply]; simp [show ¬ (2 * (k + 1) + i.1 < 2 * (k + 1)) by omega]

private lemma norm_sq_projHead_add_projTail (k : ℕ) (z : BlockSpace (k + 1)) :
    ‖projHead k z‖ ^ 2 + ‖projTail k z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ i : Fin (2 * (k + 1)), ‖(projHead k z).ofLp i‖ ^ 2) +
    (∑ j : Fin 2, ‖(projTail k z).ofLp j‖ ^ 2) =
    ∑ m : Fin (2 * (k + 1) + 2), ‖z.ofLp m‖ ^ 2
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [projHead_apply]
  · rw [projTail_apply]

private lemma inner_modelFinOp_split (a' b' : ℝ) (k : ℕ) (x y : BlockSpace (k + 1)) :
    ⟪y, modelFinOp a' b' (2 * (k + 2)) x⟫_ℂ =
      ⟪projHead k y, modelFinOp a' b' (2 * (k + 1)) (projHead k x)⟫_ℂ +
        ⟪projTail k y, modelFinOp a' b' 2 (projTail k x)⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  change (∑ m : Fin (2 * (k + 1) + 2),
      ⟪y.ofLp m, (modelFinOp a' b' (2 * (k + 2)) x).ofLp m⟫_ℂ) = _
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [projHead_apply, modelFinOp_apply]
  · have hmod : (2 * (k + 1) + i.1) % 2 = i.1 % 2 := by omega
    simp [projTail_apply, modelFinOp_apply, hmod]

private noncomputable def orthSumCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (V : BlockSpace k →L[ℂ] H) (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] H) :
    BlockSpace (k + 1) →L[ℂ] H :=
  V.comp (projHead k) + R.comp (projTail k)

private lemma orthSumCLM_comp_inclHead {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (V : BlockSpace k →L[ℂ] H) (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] H) :
    (orthSumCLM k V R).comp (inclHead k) = V := by
  ext x; simp [orthSumCLM, (projHead_inclHead_and_projTail k x).1,
    (projHead_inclHead_and_projTail k x).2]

private lemma isometry_orthSumCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} {V : BlockSpace k →L[ℂ] H} {R : EuclideanSpace ℂ (Fin 2) →L[ℂ] H}
    (hV : Isometry V) (hR : Isometry R) (horth : ∀ x y, ⟪V x, R y⟫_ℂ = 0) :
    Isometry (orthSumCLM k V R) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun z ↦ ?_
  have hsq : ‖orthSumCLM k V R z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [orthSumCLM, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth _ _), ← sq, ← sq,
      hV.norm_map_of_map_zero (map_zero _), hR.norm_map_of_map_zero (map_zero _),
      norm_sq_projHead_add_projTail]
  nlinarith [norm_nonneg (orthSumCLM k V R z), norm_nonneg z]

private lemma norm_orthSumCLM_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} {V : BlockSpace k →L[ℂ] H} {R : EuclideanSpace ℂ (Fin 2) →L[ℂ] H}
    {C : ℝ} (hC : 0 ≤ C) (hV : ‖V‖ ≤ C) (hR : ‖R‖ ≤ C) (horth : ∀ x y, ⟪V x, R y⟫_ℂ = 0) :
    ‖orthSumCLM k V R‖ ≤ C := by
  refine (orthSumCLM k V R).opNorm_le_bound hC fun z ↦ ?_
  have hb1 : ‖V (projHead k z)‖ ^ 2 ≤ C ^ 2 * ‖projHead k z‖ ^ 2 := by
    have h := (V.le_opNorm (projHead k z)).trans
      (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
    nlinarith [norm_nonneg (V (projHead k z)), mul_nonneg hC (norm_nonneg (projHead k z))]
  have hb2 : ‖R (projTail k z)‖ ^ 2 ≤ C ^ 2 * ‖projTail k z‖ ^ 2 := by
    have h := (R.le_opNorm (projTail k z)).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    nlinarith [norm_nonneg (R (projTail k z)), mul_nonneg hC (norm_nonneg (projTail k z))]
  have hsq : ‖orthSumCLM k V R z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [orthSumCLM, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth _ _), ← sq, ← sq, mul_pow,
      ← norm_sq_projHead_add_projTail k z]
    linarith
  nlinarith [norm_nonneg (orthSumCLM k V R z), mul_nonneg hC (norm_nonneg z)]

private lemma compression_orthSumCLM_err_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : H →L[ℂ] H} {a' b' : ℝ} {k : ℕ}
    {V : BlockSpace k →L[ℂ] H} {R : EuclideanSpace ℂ (Fin 2) →L[ℂ] H}
    (hV_iso : Isometry V) (hR_iso : Isometry R) {eV eR η : ℝ} (heV : 0 ≤ eV) (hη : 0 ≤ η)
    (herrV : ‖B.compression V - modelFinOp a' b' (2 * (k + 1))‖ ≤ eV)
    (herrR : ‖B.compression R - modelFinOp a' b' 2‖ ≤ eR)
    (hcr1 : ∀ x y, ‖⟪R y, B (V x)⟫_ℂ‖ ≤ η * ‖V x‖ * ‖R y‖)
    (hcr2 : ∀ x y, ‖⟪V x, B (R y)⟫_ℂ‖ ≤ η * ‖V x‖ * ‖R y‖) :
    ‖B.compression (orthSumCLM k V R) - modelFinOp a' b' (2 * (k + 2))‖ ≤ max eV eR + η := by
  have hM : 0 ≤ max eV eR := heV.trans (le_max_left _ _)
  refine opNorm_le_of_unit_inner_le _ (add_nonneg hM hη) fun x y hx hy ↦ ?_
  let x₁ := projHead k x; let x₂ := projTail k x
  let y₁ := projHead k y; let y₂ := projTail k y
  have hx_sq : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1 := by rw [norm_sq_projHead_add_projTail, hx, one_pow]
  have hy_sq : ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 = 1 := by rw [norm_sq_projHead_add_projTail, hy, one_pow]
  rw [sub_apply, inner_sub_right, ContinuousLinearMap.inner_compression_apply,
    inner_modelFinOp_split]
  change ‖⟪V y₁ + R y₂, B (V x₁ + R x₂)⟫_ℂ -
    (⟪y₁, modelFinOp a' b' (2 * (k + 1)) x₁⟫_ℂ + ⟪y₂, modelFinOp a' b' 2 x₂⟫_ℂ)‖ ≤ _
  have hid : ⟪V y₁ + R y₂, B (V x₁ + R x₂)⟫_ℂ -
      (⟪y₁, modelFinOp a' b' (2 * (k + 1)) x₁⟫_ℂ + ⟪y₂, modelFinOp a' b' 2 x₂⟫_ℂ) =
      (⟪y₁, (B.compression V - modelFinOp a' b' (2 * (k + 1))) x₁⟫_ℂ +
        ⟪y₂, (B.compression R - modelFinOp a' b' 2) x₂⟫_ℂ) +
      (⟪V y₁, B (R x₂)⟫_ℂ + ⟪R y₂, B (V x₁)⟫_ℂ) := by
    simp only [map_add, inner_add_left, inner_add_right, sub_apply, inner_sub_right,
      ContinuousLinearMap.inner_compression_apply]; ring
  rw [hid]
  have hd1 : ‖⟪y₁, (B.compression V - modelFinOp a' b' (2 * (k + 1))) x₁⟫_ℂ‖ ≤
      max eV eR * (‖y₁‖ * ‖x₁‖) := by
    have h := (norm_inner_le_norm (𝕜 := ℂ) y₁ _).trans (mul_le_mul_of_nonneg_left
      ((B.compression V - modelFinOp a' b' (2 * (k + 1))).le_opNorm x₁) (norm_nonneg y₁))
    have h2 : ‖B.compression V - modelFinOp a' b' (2 * (k + 1))‖ ≤ max eV eR :=
      herrV.trans (le_max_left _ _)
    nlinarith [mul_nonneg (norm_nonneg y₁) (norm_nonneg x₁)]
  have hd2 : ‖⟪y₂, (B.compression R - modelFinOp a' b' 2) x₂⟫_ℂ‖ ≤
      max eV eR * (‖y₂‖ * ‖x₂‖) := by
    have h := (norm_inner_le_norm (𝕜 := ℂ) y₂ _).trans (mul_le_mul_of_nonneg_left
      ((B.compression R - modelFinOp a' b' 2).le_opNorm x₂) (norm_nonneg y₂))
    have h2 : ‖B.compression R - modelFinOp a' b' 2‖ ≤ max eV eR :=
      herrR.trans (le_max_right _ _)
    nlinarith [mul_nonneg (norm_nonneg y₂) (norm_nonneg x₂)]
  have hc1 : ‖⟪V y₁, B (R x₂)⟫_ℂ‖ ≤ η * (‖y₁‖ * ‖x₂‖) := by
    have h := hcr2 y₁ x₂
    rwa [hV_iso.norm_map_of_map_zero (map_zero _) y₁,
      hR_iso.norm_map_of_map_zero (map_zero _) x₂, mul_assoc] at h
  have hc2 : ‖⟪R y₂, B (V x₁)⟫_ℂ‖ ≤ η * (‖y₂‖ * ‖x₁‖) := by
    have h := hcr1 x₁ y₂
    rw [hV_iso.norm_map_of_map_zero (map_zero _) x₁,
      hR_iso.norm_map_of_map_zero (map_zero _) y₂] at h
    linarith
  have hsum_diag : ‖y₁‖ * ‖x₁‖ + ‖y₂‖ * ‖x₂‖ ≤ 1 := by
    nlinarith [sq_nonneg (‖y₁‖ - ‖x₁‖), sq_nonneg (‖y₂‖ - ‖x₂‖)]
  have hsum_cross : ‖y₁‖ * ‖x₂‖ + ‖y₂‖ * ‖x₁‖ ≤ 1 := by
    nlinarith [sq_nonneg (‖y₁‖ - ‖x₂‖), sq_nonneg (‖y₂‖ - ‖x₁‖)]
  let u₁ := ⟪y₁, (B.compression V - modelFinOp a' b' (2 * (k + 1))) x₁⟫_ℂ
  let u₂ := ⟪y₂, (B.compression R - modelFinOp a' b' 2) x₂⟫_ℂ
  let v₁ := ⟪V y₁, B (R x₂)⟫_ℂ; let v₂ := ⟪R y₂, B (V x₁)⟫_ℂ
  have ht := (norm_add_le (u₁ + u₂) (v₁ + v₂)).trans
    (add_le_add (norm_add_le u₁ u₂) (norm_add_le v₁ v₂))
  dsimp only [u₁, u₂, v₁, v₂] at ht; nlinarith

private noncomputable def orthSumCont {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (V : C(Set.Icc (0 : ℝ) 1, BlockSpace k →L[ℂ] H))
    (R : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℂ (Fin 2) →L[ℂ] H)) :
    C(Set.Icc (0 : ℝ) 1, BlockSpace (k + 1) →L[ℂ] H) :=
  ⟨fun t ↦ orthSumCLM k (V t) (R t), by
    refine Continuous.add ?_ ?_
    · exact ((ContinuousLinearMap.compL ℂ (BlockSpace (k + 1)) (BlockSpace k) H).flip
        (projHead k)).continuous.comp V.continuous
    · exact ((ContinuousLinearMap.compL ℂ (BlockSpace (k + 1)) (EuclideanSpace ℂ (Fin 2)) H).flip
        (projTail k)).continuous.comp R.continuous⟩

end FiniteBlockHelpers

section TwoDimInductionAndLimit

private structure BlockStage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (a' b' θ : ℝ) (δ_A : ℝ → ℝ) (k : ℕ) where
  V : Fin (k + 1) → C(Set.Icc (0 : ℝ) 1, BlockSpace k →L[ℂ] H)
  lip : Fin (k + 1) → ℝ
  lip_ge : ∀ i, saT5LipSeq θ δ_A (fun _ ↦ 0) i.1 ≤ lip i
  iso : ∀ i t, Isometry (V i t)
  fin : ∀ i, FiniteDimensional ℂ (closedSpanOpRange (V i))
  hasLip : ∀ i, HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) (V i)) (Set.Icc 0 1) (lip i)
  err : ∀ i t, ‖(A t).compression (V i t) - modelFinOp a' b' (2 * (k + 1))‖ ≤
    (θ / (2 : ℝ) ^ (i.1 + 1)) * (2 - (1 / 2 : ℝ) ^ k)
  step : ∀ j : Fin k, ∀ t, ‖V j.succ t - V j.castSucc t‖ ≤ (1 / Real.sqrt 2) ^ j.1

private lemma hasModulusOfContinuity_const_zero {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (c : β) :
    HasModulusOfContinuity (ContinuousMap.const α c) (fun _ ↦ 0) :=
  ⟨⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, rfl, tendsto_const_nhds⟩, fun _ _ ↦ by simp⟩

private noncomputable def blockStageBase {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a' b' θ : ℝ} (hab' : a' ≤ b') (hθ : 0 < θ)
    (hIcc2 : ∀ t, Set.Icc (a' - 2 * θ) (b' + 2 * θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    {δ_A : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A) :
    BlockStage A a' b' θ δ_A 0 := by
  let D₀ : C(Set.Icc (0 : ℝ) 1, BlockSpace 0 →L[ℂ] BlockSpace 0) :=
    ContinuousMap.const _ (modelFinOp a' b' 2)
  let hex := selfAdjoint_approx_finiteDim_compression_lip_of_modulus hA
    (show a' - θ / 2 < b' + θ / 2 by linarith)
    (fun t r hr ↦ hIcc2 t ⟨by linarith [hr.1], by linarith [hr.2]⟩) D₀
    (fun _ ↦ isSelfAdjoint_modelFinOp a' b' 2)
    (fun _ r hr ↦ ⟨by linarith [(spectrum_modelFinOp_subset_Icc hab' 2 hr).1],
      by linarith [(spectrum_modelFinOp_subset_Icc hab' 2 hr).2]⟩)
    hδA (hasModulusOfContinuity_const_zero _) ⊤ isClosed_univ (half_pos hθ)
  obtain ⟨hIso, hFin, -, hErr, hLip, -⟩ := Classical.choose_spec hex
  exact
    { V := fun _ ↦ Classical.choose hex
      lip := fun _ ↦ saT5LipSeq θ δ_A (fun _ ↦ 0) 0
      lip_ge := fun i ↦ by rw [Fin.eq_zero i]; exact le_rfl
      iso := fun _ ↦ hIso
      fin := fun _ ↦ hFin
      hasLip := fun _ ↦ hLip
      err := fun i t ↦ by
        rw [Fin.eq_zero i]
        exact (hErr t).trans_eq (by simp only [Fin.val_zero, zero_add, pow_one, pow_zero]; ring)
      step := fun j ↦ Fin.elim0 j }

private noncomputable def blockStageInitTuple {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a' b' θ : ℝ} (hab' : a' ≤ b') (hθ : 0 < θ)
    (hIcc2 : ∀ t, Set.Icc (a' - 2 * θ) (b' + 2 * θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    {δ_A : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A)
    (k : ℕ) (st : BlockStage A a' b' θ δ_A k) :
    { W : Fin (k + 1) → C(Set.Icc (0 : ℝ) 1, BlockSpace (k + 1) →L[ℂ] H) //
      (∀ i t, Isometry (W i t)) ∧
      (∀ i, FiniteDimensional ℂ (closedSpanOpRange (W i))) ∧
      (∀ i, HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) (W i)) (Set.Icc 0 1) (st.lip i)) ∧
      (∀ i t, ‖(A t).compression (W i t) - modelFinOp a' b' (2 * (k + 2))‖ ≤
        (θ / (2 : ℝ) ^ (i.1 + 1)) * (2 - (1 / 2 : ℝ) ^ (k + 1))) ∧
      (∀ j : Fin k, ∀ t, ‖W j.succ t - W j.castSucc t‖ ≤ (1 / Real.sqrt 2) ^ j.1) ∧
      (∀ i t, (W i t).comp (inclHead k) = st.V i t) } := by
  let Sseq (m : ℕ) : Submodule ℂ H :=
    if hm : m < k + 1 then closedSpanOpRange (st.V ⟨m, hm⟩) else ⊥
  have htr {U T : Submodule ℂ H} (h : U = T) (hT : FiniteDimensional ℂ T) :
      FiniteDimensional ℂ U := by subst h; exact hT
  have hSfin (m : ℕ) : FiniteDimensional ℂ (Sseq m) := by
    by_cases hm : m < k + 1
    · exact htr (by dsimp only [Sseq]; simp only [hm, ↓reduceDIte]) (st.fin ⟨m, hm⟩)
    · exact htr (T := ⊥) (by dsimp only [Sseq]; simp only [hm, ↓reduceDIte]) inferInstance
  let Fk : Submodule ℂ H := finPrefixSup Sseq k
  have : FiniteDimensional ℂ Fk := finiteDimensional_finPrefixSup Sseq hSfin k
  have hV_in_Fk (i : Fin (k + 1)) (t) (x) : st.V i t x ∈ Fk := by
    refine le_finPrefixSup Sseq (Nat.le_of_lt_succ i.isLt) ?_
    dsimp only [Sseq]; simp only [i.isLt, ↓reduceDIte]
    exact apply_mem_closedSpanOpRange (st.V i) t x
  let η : ℝ := θ * (1 / 2 : ℝ) ^ (2 * k + 2)
  let hexM := exists_near_orthogonal_selfAdjoint hA Fk ⊤ isClosed_univ (by positivity : 0 < η)
  let M := Classical.choose hexM
  obtain ⟨hM_le, hM_cl, hM_codim, hM_ortho1, hM_ortho2⟩ := Classical.choose_spec hexM
  have : FiniteDimensional ℂ (H ⧸ M) := hM_codim
  let DY : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ContinuousMap.const _ (modelFinOp a' b' 2)
  let hexR := selfAdjoint_finiteDim_approx_seq hA hab' hθ
    (fun t r hr ↦ hIcc2 t ⟨by linarith [hr.1], by linarith [hr.2]⟩) DY
    (fun _ ↦ isSelfAdjoint_modelFinOp a' b' 2)
    (fun _ ↦ spectrum_modelFinOp_subset_Icc hab' 2) hδA
    (hasModulusOfContinuity_const_zero _) M hM_cl
  let Rseq := Classical.choose hexR
  obtain ⟨hR_iso, hR_fin, hR_le, hR_err, hR_lip, -, hR_step⟩ := Classical.choose_spec hexR
  have hR_in_M (n : ℕ) (t) (y) : Rseq n t y ∈ M :=
    hR_le n (apply_mem_closedSpanOpRange (Rseq n) t y)
  have horth_VR (i : Fin (k + 1)) (n : ℕ) (t) (x) (y) : ⟪st.V i t x, Rseq n t y⟫_ℂ = 0 :=
    (hM_le (hR_in_M n t y)).2 _ (hV_in_Fk i t x)
  let W_init (i : Fin (k + 1)) : C(Set.Icc (0 : ℝ) 1, BlockSpace (k + 1) →L[ℂ] H) :=
    orthSumCont k (st.V i) (Rseq i.1)
  have hW_iso (i : Fin (k + 1)) (t) : Isometry (W_init i t) :=
    isometry_orthSumCLM (st.iso i t) (hR_iso i.1 t) (horth_VR i i.1 t)
  have hW_fin (i : Fin (k + 1)) : FiniteDimensional ℂ (closedSpanOpRange (W_init i)) := by
    let Fall := closedSpanOpRange (st.V i) ⊔ closedSpanOpRange (Rseq i.1)
    have : FiniteDimensional ℂ Fall := by
      have := st.fin i; have := hR_fin i.1; exact Submodule.finiteDimensional_sup _ _
    refine finiteDimensional_closedSpanOpRange_of_le (W_init i) (F := Fall) ?_
    rw [closedSpanOpRange_le_iff _ Fall.isClosed_of_finiteDimensional]; intro t z
    exact Fall.add_mem (Submodule.mem_sup_left (apply_mem_closedSpanOpRange _ t _))
      (Submodule.mem_sup_right (apply_mem_closedSpanOpRange _ t _))
  have hW_lip (i : Fin (k + 1)) :
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) (W_init i)) (Set.Icc 0 1) (st.lip i) := by
    refine ⟨(st.hasLip i).1, fun s hs t ht ↦ ?_⟩
    rw [Set.IccExtend_of_mem (zero_le_one' ℝ) (W_init i) ht,
      Set.IccExtend_of_mem (zero_le_one' ℝ) (W_init i) hs]
    let ts : Set.Icc (0 : ℝ) 1 := ⟨t, ht⟩; let ss : Set.Icc (0 : ℝ) 1 := ⟨s, hs⟩
    have heq : W_init i ts - W_init i ss =
        orthSumCLM k (st.V i ts - st.V i ss) (Rseq i.1 ts - Rseq i.1 ss) := by
      ext z; simp [W_init, orthSumCont, orthSumCLM, sub_add_sub_comm]
    rw [heq]
    have hbV := (st.hasLip i).2 s hs t ht
    rw [Set.IccExtend_of_mem (zero_le_one' ℝ) _ ht,
      Set.IccExtend_of_mem (zero_le_one' ℝ) _ hs] at hbV
    have hbR := (hR_lip i.1).2 s hs t ht
    rw [Set.IccExtend_of_mem (zero_le_one' ℝ) _ ht,
      Set.IccExtend_of_mem (zero_le_one' ℝ) _ hs] at hbR
    refine norm_orthSumCLM_le (mul_nonneg (st.hasLip i).1 (abs_nonneg _)) hbV
      (hbR.trans (mul_le_mul_of_nonneg_right (st.lip_ge i) (abs_nonneg _))) fun x y ↦ ?_
    rw [sub_apply, sub_apply]
    exact (hM_le (M.sub_mem (hR_in_M i.1 ts y) (hR_in_M i.1 ss y))).2 _
      (Fk.sub_mem (hV_in_Fk i ts x) (hV_in_Fk i ss x))
  have hW_err (i : Fin (k + 1)) (t) :
      ‖(A t).compression (W_init i t) - modelFinOp a' b' (2 * (k + 2))‖ ≤
        (θ / (2 : ℝ) ^ (i.1 + 1)) * (2 - (1 / 2 : ℝ) ^ (k + 1)) := by
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have heV_nn : 0 ≤ (θ / (2 : ℝ) ^ (i.1 + 1)) * (2 - (1 / 2 : ℝ) ^ k) :=
      mul_nonneg (by positivity) (by linarith)
    have hbd := compression_orthSumCLM_err_le (st.iso i t) (hR_iso i.1 t) heV_nn
      (by positivity : 0 ≤ η) (st.err i t) (hR_err i.1 t)
      (fun x y ↦ hM_ortho1 t _ (hV_in_Fk i t x) _ (hR_in_M i.1 t y))
      (fun x y ↦ hM_ortho2 t _ (hV_in_Fk i t x) _ (hR_in_M i.1 t y))
    have hmax : max ((θ / (2 : ℝ) ^ (i.1 + 1)) * (2 - (1 / 2 : ℝ) ^ k))
        (θ / (2 : ℝ) ^ (i.1 + 1)) = (θ / (2 : ℝ) ^ (i.1 + 1)) * (2 - (1 / 2 : ℝ) ^ k) :=
      max_eq_left (by nlinarith [show 0 ≤ θ / (2 : ℝ) ^ (i.1 + 1) by positivity])
    have hη_le : η ≤ (θ / (2 : ℝ) ^ (i.1 + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
      have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (i.1 + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) i.isLt
      have heq_η : η = θ * (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
        dsimp [η]; rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]; ring
      have heq_r : (θ / (2 : ℝ) ^ (i.1 + 1)) * (1 / 2 : ℝ) ^ (k + 1) =
          θ * (1 / 2 : ℝ) ^ (i.1 + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
        congr 1; rw [one_div, inv_pow, div_eq_mul_inv]
      rw [heq_η, heq_r]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hθ.le) (by positivity)
    rw [hmax] at hbd
    exact hbd.trans (by rw [show (2 : ℝ) - (1 / 2) ^ (k + 1) =
      (2 - (1 / 2) ^ k) + (1 / 2) ^ (k + 1) by ring, mul_add]; linarith)
  have hW_step_init (j : Fin k) (t) :
      ‖W_init j.succ t - W_init j.castSucc t‖ ≤ (1 / Real.sqrt 2) ^ j.1 := by
    have heq : W_init j.succ t - W_init j.castSucc t =
        orthSumCLM k (st.V j.succ t - st.V j.castSucc t)
          (Rseq (j.1 + 1) t - Rseq j.1 t) := by
      ext z; simp [W_init, orthSumCont, orthSumCLM, sub_add_sub_comm]
    rw [heq]
    exact norm_orthSumCLM_le (by positivity) (st.step j t) (hR_step j.1 t) fun x y ↦ by
      rw [sub_apply, sub_apply]
      exact (hM_le (M.sub_mem (hR_in_M (j.1 + 1) t y) (hR_in_M j.1 t y))).2 _
        (Fk.sub_mem (hV_in_Fk j.succ t x) (hV_in_Fk j.castSucc t x))
  exact ⟨W_init, hW_iso, hW_fin, hW_lip, hW_err, hW_step_init,
    fun i t ↦ orthSumCLM_comp_inclHead k (st.V i t) (Rseq i.1 t)⟩

private noncomputable def blockStageStep {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a' b' θ : ℝ} (hab' : a' ≤ b') (hθ : 0 < θ)
    (hIcc2 : ∀ t, Set.Icc (a' - 2 * θ) (b' + 2 * θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    {δ_A : ℝ → ℝ} (hδA : HasModulusOfContinuity A δ_A)
    (k : ℕ) (st : BlockStage A a' b' θ δ_A k) :
    { st' : BlockStage A a' b' θ δ_A (k + 1) //
      (∀ i : Fin (k + 1), st'.lip i.castSucc = st.lip i) ∧
      (∀ i : Fin (k + 1), ∀ t, (st'.V i.castSucc t).comp (inclHead k) = st.V i t) } := by
  let init := blockStageInitTuple hA hab' hθ hIcc2 hδA k st
  let W_init := init.1
  obtain ⟨hW_iso, hW_fin, hW_lip, hW_err, hW_step_init, hW_compat⟩ := init.2
  let Dnext : C(Set.Icc (0 : ℝ) 1, BlockSpace (k + 1) →L[ℂ] BlockSpace (k + 1)) :=
    ContinuousMap.const _ (modelFinOp a' b' (2 * (k + 2)))
  have htop_err (t) :
      ‖(A t).compression (W_init (Fin.last k) t) - Dnext t‖ ≤ θ / (2 : ℝ) ^ k := by
    refine (hW_err (Fin.last k) t).trans ?_
    simp only [Fin.val_last]
    have hlt : 2 - (1 / 2 : ℝ) ^ (k + 1) ≤ 2 := by
      linarith [show (0 : ℝ) ≤ (1 / 2) ^ (k + 1) by positivity]
    calc (θ / (2 : ℝ) ^ (k + 1)) * (2 - (1 / 2 : ℝ) ^ (k + 1))
        ≤ (θ / (2 : ℝ) ^ (k + 1)) * 2 := mul_le_mul_of_nonneg_left hlt (by positivity)
      _ = θ / (2 : ℝ) ^ k := by rw [pow_succ]; ring
  have hε_lt_2θ : θ / (2 : ℝ) ^ k < 2 * θ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    linarith [div_le_self hθ.le h1]
  let hexTop := selfAdjoint_approx_finiteDim_compression_refine hA hab'
    (by positivity : 0 < 2 * θ) hIcc2 Dnext (fun _ ↦ isSelfAdjoint_modelFinOp a' b' _)
    (fun _ ↦ spectrum_modelFinOp_subset_Icc hab' _) (by positivity : 0 < θ / (2 : ℝ) ^ k)
    hε_lt_2θ (by positivity : 0 < θ / (2 : ℝ) ^ (k + 2)) ⊤ isClosed_univ (W_init (Fin.last k))
    (hW_iso (Fin.last k)) (hW_fin (Fin.last k)) le_top (hW_lip (Fin.last k)) htop_err
  let l_top := Classical.choose hexTop
  let ht1 := Classical.choose_spec hexTop
  let W_top := Classical.choose ht1
  obtain ⟨hl_pos, hTop_iso, hTop_fin, -, hTop_lip0, hTop_err0, hTop_dist0⟩ :=
    Classical.choose_spec ht1
  let lip_top : ℝ := max l_top (saT5LipSeq θ δ_A (fun _ ↦ 0) (k + 1))
  have hTop_lip :
      HasLipBoundOn (Set.IccExtend (zero_le_one' ℝ) W_top) (Set.Icc 0 1) lip_top :=
    ⟨hl_pos.le.trans (le_max_left _ _), fun s hs t ht ↦
      (hTop_lip0.2 s hs t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  have hTop_dist (t) : ‖W_top t - W_init (Fin.last k) t‖ ≤ (1 / Real.sqrt 2) ^ k := by
    refine (hTop_dist0 t).trans_eq ?_
    have h1 : 2 * (θ / (2 : ℝ) ^ k) / (2 * θ) = ((1 / Real.sqrt 2) ^ k) ^ 2 := by
      have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      rw [← pow_right_comm, hsq, one_div, inv_pow]; field_simp [hθ.ne']
    rw [h1, Real.sqrt_sq (by positivity)]
  have hTop_err (t) : ‖(A t).compression (W_top t) - modelFinOp a' b' (2 * (k + 2))‖ ≤
      (θ / (2 : ℝ) ^ (k + 2)) * (2 - (1 / 2 : ℝ) ^ (k + 1)) := by
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact (hTop_err0 t).trans (by nlinarith [show 0 ≤ θ / (2 : ℝ) ^ (k + 2) by positivity])
  refine ⟨{
    V := Fin.snoc W_init W_top
    lip := Fin.snoc st.lip lip_top
    lip_ge := fun i ↦ Fin.lastCases (by simp [Fin.snoc_last, lip_top])
      (fun j ↦ by rw [Fin.snoc_castSucc]; exact st.lip_ge j) i
    iso := fun i ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hTop_iso)
      (fun j ↦ by rw [Fin.snoc_castSucc]; exact hW_iso j) i
    fin := fun i ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hTop_fin)
      (fun j ↦ by rw [Fin.snoc_castSucc]; exact hW_fin j) i
    hasLip := fun i ↦ Fin.lastCases
      (by simp only [Fin.snoc_last]; exact hTop_lip)
      (fun j ↦ by simp only [Fin.snoc_castSucc]; exact hW_lip j) i
    err := fun i ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hTop_err)
      (fun j ↦ by rw [Fin.snoc_castSucc]; exact hW_err j) i
    step := fun j t ↦ Fin.lastCases
      (by simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
        using hTop_dist t)
      (fun j₀ ↦ by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hW_step_init j₀ t) j },
    ⟨fun i ↦ by dsimp only; rw [Fin.snoc_castSucc],
     fun i t ↦ by dsimp only; rw [Fin.snoc_castSucc]; exact hW_compat i t⟩⟩

private noncomputable def truncLp (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] BlockSpace k :=
  ∑ i : Fin (2 * (k + 1)), (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i.1).smulRight
    (EuclideanSpace.single i (1 : ℂ))

private noncomputable def embLp (k : ℕ) : BlockSpace k →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑ i : Fin (2 * (k + 1)),
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 i.1).comp (EuclideanSpace.proj (𝕜 := ℂ) i)

private lemma truncLp_apply (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : Fin (2 * (k + 1))) :
    (truncLp k x).ofLp i = x i.1 := by
  rw [truncLp, sum_apply, ofLp_finset_sum, Finset.sum_eq_single i]
  · simp
  · intro b _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma embLp_apply (k : ℕ) (u : BlockSpace k) (m : ℕ) :
    embLp k u m = if hm : m < 2 * (k + 1) then u.ofLp ⟨m, hm⟩ else 0 := by
  rw [embLp, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  change (∑ i : Fin (2 * (k + 1)), Pi.single (M := fun _ : ℕ ↦ ℂ) i.1 (u.ofLp i) m) = _
  by_cases hm : m < 2 * (k + 1)
  · simp only [hm, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hne
      have hne' : m ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [Pi.single_eq_of_ne hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : m ≠ b.1 := by omega
    simp [Pi.single_eq_of_ne hne]

private lemma isometry_embLp (k : ℕ) : Isometry (embLp k) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun u ↦ ?_
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hs := lp.hasSum_norm h2 (embLp k u)
  simp only [ENNReal.toReal_ofNat] at hs
  have hfin : ∑ m ∈ Finset.range (2 * (k + 1)), ‖embLp k u m‖ ^ (2 : ℝ) = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [embLp_apply, i.isLt]
  have hsum_eq : HasSum (fun m : ℕ ↦ ‖embLp k u m‖ ^ (2 : ℝ)) (‖u‖ ^ 2) := by
    rw [← hfin]; refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    simp [embLp_apply, hm, Real.zero_rpow two_ne_zero]
  have heq : ‖embLp k u‖ ^ (2 : ℝ) = ‖u‖ ^ 2 := hs.unique hsum_eq
  rw [Real.rpow_two] at heq
  nlinarith [norm_nonneg (embLp k u), norm_nonneg u]

private lemma embLp_truncLp_eq_truncation (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    embLp k (truncLp k x) =
      lp.diagonalTruncation (p := 2) (1 : lp (fun _ : ℕ ↦ ℂ) ∞)
        (Finset.range (2 * (k + 1))) x := by
  ext m; rw [embLp_apply, lp.diagonalTruncation_apply]
  by_cases hm : m < 2 * (k + 1)
  · simp [hm, truncLp_apply]
  · simp [hm]

private lemma norm_truncLp_le (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖truncLp k x‖ ≤ ‖x‖ := by
  rw [← (isometry_embLp k).norm_map_of_map_zero (map_zero _) (truncLp k x),
    embLp_truncLp_eq_truncation]
  have hle : ‖lp.diagonalTruncation (p := 2) (1 : lp (fun _ : ℕ ↦ ℂ) ∞)
      (Finset.range (2 * (k + 1)))‖ ≤ 1 := by
    rw [lp.diagonalTruncation_eq_diagonalCLM, lp.norm_diagonalCLM]
    refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
    simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
    split_ifs <;> simp
  exact ((lp.diagonalTruncation _ _).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right hle (norm_nonneg x)).trans_eq (one_mul _))

private lemma truncLp_succ_comp_embLp (k : ℕ) :
    (truncLp (k + 1)).comp (embLp k) = inclHead k := by
  ext u m; rw [ContinuousLinearMap.comp_apply, truncLp_apply, embLp_apply, inclHead_apply]

private lemma tendsto_embLp_truncLp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Filter.Tendsto (fun k : ℕ ↦ embLp k (truncLp k x)) Filter.atTop (nhds x) := by
  simp_rw [embLp_truncLp_eq_truncation]
  have hrg : Filter.Tendsto (fun k : ℕ ↦ Finset.range (2 * (k + 1)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun s ↦ Filter.eventually_atTop.mpr
      ⟨s.sup id, fun k hk a ha ↦
        Finset.mem_range.mpr (by have := Finset.le_sup (f := id) ha; dsimp at this; omega)⟩
  simpa [lp.diagonalCLM_one, Function.comp_def] using
    (lp.tendsto_diagonalTruncation_apply (by simp : (2 : ℝ≥0∞) ≠ ∞)
      (1 : lp (fun _ : ℕ ↦ ℂ) ∞) x).comp hrg

private lemma separableSpace_lp_two :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := by
  refine TopologicalSpace.SeparableSpace.of_denseRange
    (fun p : ℕ × ℕ ↦ embLp p.1 (TopologicalSpace.denseSeq (BlockSpace p.1) p.2)) ?_
  rw [Metric.denseRange_iff]; intro x ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_embLp_truncLp x) (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq (BlockSpace N))
    (truncLp N x) (ε / 2) (half_pos hε)
  refine ⟨(N, m), ?_⟩; dsimp
  have hd : dist (embLp N (TopologicalSpace.denseSeq (BlockSpace N) m))
      (embLp N (truncLp N x)) < ε / 2 := by rwa [(isometry_embLp N).dist_eq, dist_comm]
  linarith [dist_triangle x (embLp N (truncLp N x))
    (embLp N (TopologicalSpace.denseSeq (BlockSpace N) m)), dist_comm (embLp N (truncLp N x)) x,
    dist_comm (embLp N (TopologicalSpace.denseSeq (BlockSpace N) m)) (embLp N (truncLp N x)),
    hN N le_rfl]

private lemma inner_twoScalarLpOp_embLp (a' b' : ℝ) (k : ℕ) (u v : BlockSpace k) :
    ⟪embLp k v, twoScalarLpOp a' b' (embLp k u)⟫_ℂ =
      ⟪v, modelFinOp a' b' (2 * (k + 1)) u⟫_ℂ := by
  rw [lp.inner_eq_tsum, PiLp.inner_apply, tsum_eq_sum (s := Finset.range (2 * (k + 1)))]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [twoScalarLpOp_apply, embLp_apply, i.isLt, modelFinOp_apply]
  · intro m hm; rw [Finset.mem_range] at hm
    simp [embLp_apply, hm]

private lemma tendsto_nat_add_left (n : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ n + m) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun m ↦ Nat.le_add_left m n) Filter.tendsto_id

private lemma exists_lp_stage_seq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} {a' b' θ : ℝ} (hθ : 0 < θ) {δ_A : ℝ → ℝ}
    (stSeq : ∀ k : ℕ, BlockStage A a' b' θ δ_A k)
    (hlip_compat : ∀ (k : ℕ) (i : Fin (k + 1)),
      (stSeq (k + 1)).lip i.castSucc = (stSeq k).lip i)
    (hV_compat : ∀ (k : ℕ) (i : Fin (k + 1)) (t),
      ((stSeq (k + 1)).V i.castSucc t).comp (inclHead k) = (stSeq k).V i t) :
    ∃ Vn : ℕ → C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H),
      (∀ n t, Isometry (Vn n t)) ∧
      (∀ n t, ‖Vn (n + 1) t - Vn n t‖ ≤ (1 / Real.sqrt 2) ^ n) ∧
      (∀ n t, ‖(A t).compression (Vn n t) - twoScalarLpOp a' b'‖ ≤ θ / (2 : ℝ) ^ n) := by
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  let W_E (k : ℕ) (i : Fin (k + 1)) (t : Set.Icc (0 : ℝ) 1) : E →L[ℂ] H :=
    ((stSeq k).V i t).comp (truncLp k)
  have hW_norm (k : ℕ) (i : Fin (k + 1)) (t) (x : E) : ‖W_E k i t x‖ ≤ ‖x‖ := by
    dsimp [W_E]; rw [((stSeq k).iso i t).norm_map_of_map_zero (map_zero _)]
    exact norm_truncLp_le k x
  have hW_supp (n : ℕ) : ∀ {k₁ k₂ : ℕ} (hn : n ≤ k₁) (hk : k₁ ≤ k₂) (t) (y : E),
      (∀ m ≥ 2 * (k₁ + 1), y m = 0) →
      W_E k₂ ⟨n, Nat.lt_succ_of_le (hn.trans hk)⟩ t y =
        W_E k₁ ⟨n, Nat.lt_succ_of_le hn⟩ t y := by
    intro k₁ k₂ hn hk
    induction hk with
    | refl => intro _ _ _; rfl
    | @step k hk ih =>
      intro t y hy
      have hk' : k₁ ≤ k := hk
      have hy' : ∀ m ≥ 2 * (k + 1), y m = 0 := fun m hm ↦ hy m (by omega)
      have hemb : embLp k (truncLp k y) = y := by
        ext m; rw [embLp_apply]
        by_cases hm : m < 2 * (k + 1)
        · simp [hm, truncLp_apply]
        · simp [hm, hy' m (by omega)]
      have h1 : W_E (k + 1) ⟨n, Nat.lt_succ_of_le (hn.trans (Nat.le_succ_of_le hk))⟩ t y =
          W_E k ⟨n, Nat.lt_succ_of_le (hn.trans hk)⟩ t y := by
        conv_lhs => rw [← hemb]
        dsimp [W_E]
        have htr := ContinuousLinearMap.ext_iff.mp (truncLp_succ_comp_embLp k) (truncLp k y)
        rw [ContinuousLinearMap.comp_apply] at htr; rw [htr]
        exact ContinuousLinearMap.ext_iff.mp
          (hV_compat k ⟨n, Nat.lt_succ_of_le (hn.trans hk)⟩ t) (truncLp k y)
      exact h1.trans (ih t y hy)
  have hW_diff (n m₁ m₂ : ℕ) (hm : m₁ ≤ m₂) (t) (x : E) :
      ‖W_E (n + m₂) ⟨n, by omega⟩ t x - W_E (n + m₁) ⟨n, by omega⟩ t x‖ ≤
        ‖x - embLp (n + m₁) (truncLp (n + m₁) x)‖ := by
    let y := embLp (n + m₁) (truncLp (n + m₁) x)
    have hy_supp : ∀ idx ≥ 2 * (n + m₁ + 1), y idx = 0 := fun idx hidx ↦ by
      dsimp [y]; rw [embLp_apply]; simp [show ¬ (idx < 2 * (n + m₁ + 1)) by omega]
    have htr_y : truncLp (n + m₁) y = truncLp (n + m₁) x := by
      ext i; rw [truncLp_apply]; dsimp [y]; simp [embLp_apply, i.isLt, truncLp_apply]
    have h1 : W_E (n + m₁) ⟨n, by omega⟩ t x = W_E (n + m₁) ⟨n, by omega⟩ t y := by
      dsimp [W_E]; rw [htr_y]
    have h2 : W_E (n + m₁) ⟨n, by omega⟩ t y = W_E (n + m₂) ⟨n, by omega⟩ t y :=
      (hW_supp n (Nat.le_add_right n m₁) (Nat.add_le_add_left hm n) t y hy_supp).symm
    rw [h1, h2, ← map_sub]; exact hW_norm _ _ t (x - y)
  have hlip_const (n m : ℕ) :
      (stSeq (n + m)).lip ⟨n, by omega⟩ = (stSeq n).lip (Fin.last n) := by
    induction m with
    | zero => rfl
    | succ m ih => exact (hlip_compat (n + m) ⟨n, by omega⟩).trans ih
  have hVn_cauchy (n : ℕ) (t) (x : E) :
      CauchySeq fun m : ℕ ↦ W_E (n + m) ⟨n, by omega⟩ t x := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htend := (tendsto_embLp_truncLp x).comp (tendsto_nat_add_left n)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hd1 : ‖W_E (n + m₁) ⟨n, by omega⟩ t x - W_E (n + N) ⟨n, by omega⟩ t x‖ < ε / 2 :=
      (hW_diff n N m₁ hm₁ t x).trans_lt (by rw [← dist_eq_norm, dist_comm]; exact hN N le_rfl)
    have hd2 : ‖W_E (n + m₂) ⟨n, by omega⟩ t x - W_E (n + N) ⟨n, by omega⟩ t x‖ < ε / 2 :=
      (hW_diff n N m₂ hm₂ t x).trans_lt (by rw [← dist_eq_norm, dist_comm]; exact hN N le_rfl)
    rw [dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub (W_E (n + m₁) ⟨n, by omega⟩ t x)
      (W_E (n + N) ⟨n, by omega⟩ t x) (W_E (n + m₂) ⟨n, by omega⟩ t x)
    rw [norm_sub_rev (W_E (n + N) ⟨n, by omega⟩ t x)] at htri; linarith
  let vLim (n : ℕ) (t) (x : E) : H :=
    Classical.choose (cauchySeq_tendsto_of_complete (hVn_cauchy n t x))
  have hvLim_tend (n : ℕ) (t) (x : E) :
      Filter.Tendsto (fun m ↦ W_E (n + m) ⟨n, by omega⟩ t x) Filter.atTop (nhds (vLim n t x)) :=
    Classical.choose_spec (cauchySeq_tendsto_of_complete (hVn_cauchy n t x))
  let Vn_op (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : E →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := vLim n t
        map_add' := fun x y ↦ tendsto_nhds_unique (hvLim_tend n t (x + y))
          (by simpa only [map_add] using (hvLim_tend n t x).add (hvLim_tend n t y))
        map_smul' := fun c x ↦ tendsto_nhds_unique (hvLim_tend n t (c • x))
          (by simpa only [map_smul, RingHom.id_apply] using (hvLim_tend n t x).const_smul c) }
      1 fun x ↦ by
        rw [one_mul]
        exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hvLim_tend n t x))
          (Filter.Eventually.of_forall fun m ↦ hW_norm _ _ t x)
  have hVn_tend (n : ℕ) (t) (x : E) :
      Filter.Tendsto (fun m ↦ W_E (n + m) ⟨n, by omega⟩ t x) Filter.atTop (nhds (Vn_op n t x)) :=
    hvLim_tend n t x
  have hVn_iso (n : ℕ) (t) : Isometry (Vn_op n t) := by
    refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
    have h1 := continuous_norm.continuousAt.tendsto.comp (hVn_tend n t x)
    have h2 := continuous_norm.continuousAt.tendsto.comp
      ((tendsto_embLp_truncLp x).comp (tendsto_nat_add_left n))
    have heq : ((fun a : H ↦ ‖a‖) ∘ fun m ↦ W_E (n + m) ⟨n, by omega⟩ t x) =
        ((fun a : E ↦ ‖a‖) ∘ (fun k ↦ embLp k (truncLp k x)) ∘ fun m ↦ n + m) := by
      ext m; dsimp [W_E, Function.comp_def]
      rw [((stSeq (n + m)).iso _ t).norm_map_of_map_zero (map_zero _),
        (isometry_embLp (n + m)).norm_map_of_map_zero (map_zero _)]
    rw [heq] at h1; exact tendsto_nhds_unique h1 h2
  have hVn_lip (n : ℕ) (t s : Set.Icc (0 : ℝ) 1) :
      ‖Vn_op n t - Vn_op n s‖ ≤ (stSeq n).lip (Fin.last n) * dist t s := by
    have hL_nn : 0 ≤ (stSeq n).lip (Fin.last n) := ((stSeq n).hasLip (Fin.last n)).1
    refine (Vn_op n t - Vn_op n s).opNorm_le_bound (mul_nonneg hL_nn dist_nonneg) fun x ↦ ?_
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
      ((hVn_tend n t x).sub (hVn_tend n s x))) (Filter.Eventually.of_forall fun m ↦ ?_)
    have hb := ((stSeq (n + m)).hasLip ⟨n, by omega⟩).2 s.1 s.2 t.1 t.2
    rw [Set.IccExtend_of_mem (zero_le_one' ℝ) _ t.2,
      Set.IccExtend_of_mem (zero_le_one' ℝ) _ s.2, hlip_const n m] at hb
    have hd : |t.1 - s.1| = dist t s := rfl; rw [hd] at hb
    dsimp [W_E, Function.comp_def]; rw [← sub_apply]
    exact (((stSeq (n + m)).V ⟨n, by omega⟩ t - _).le_opNorm (truncLp (n + m) x)).trans
      (mul_le_mul hb (norm_truncLp_le _ x) (norm_nonneg _) (mul_nonneg hL_nn dist_nonneg))
  let Vn (n : ℕ) : C(Set.Icc (0 : ℝ) 1, E →L[ℂ] H) :=
    ⟨Vn_op n, Metric.continuous_iff.mpr fun s ε hε ↦ by
      let L := max ((stSeq n).lip (Fin.last n)) 1
      have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨ε / L, div_pos hε hL, fun t ht ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 : ‖Vn_op n t - Vn_op n s‖ ≤ L * dist t s :=
        (hVn_lip n t s).trans
          (mul_le_mul_of_nonneg_right (le_max_left ((stSeq n).lip (Fin.last n)) 1) dist_nonneg)
      have h2 : L * dist t s < ε := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp ht
      linarith⟩
  have hW_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (n : ℕ) (hn : n < k₁ + 1) (t) (x : E) :
      W_E k₁ ⟨n, hn⟩ t x = W_E k₂ ⟨n, h ▸ hn⟩ t x := by subst h; rfl
  have hVn_step (n : ℕ) (t) : ‖Vn (n + 1) t - Vn n t‖ ≤ (1 / Real.sqrt 2) ^ n := by
    refine (Vn (n + 1) t - Vn n t).opNorm_le_bound (by positivity) fun x ↦ ?_
    have ht1 : Filter.Tendsto (fun m ↦ W_E (n + 1 + m) ⟨n + 1, by omega⟩ t x -
        W_E (n + 1 + m) ⟨n, by omega⟩ t x) Filter.atTop (nhds ((Vn (n + 1) t - Vn n t) x)) := by
      have ha := hVn_tend (n + 1) t x
      have hb := (hVn_tend n t x).comp (Filter.tendsto_add_atTop_nat 1)
      exact (ha.sub hb).congr fun m ↦ by
        dsimp only [Function.comp_def]
        rw [hW_cast (by omega : n + (m + 1) = n + 1 + m)]
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp ht1)
      (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp [W_E]; rw [← sub_apply]
    have hst := (stSeq (n + 1 + m)).step ⟨n, by omega⟩ t
    exact (((stSeq (n + 1 + m)).V ⟨n + 1, by omega⟩ t - _).le_opNorm _).trans
      (mul_le_mul hst (norm_truncLp_le _ x) (norm_nonneg _) (by positivity))
  have hVn_err (n : ℕ) (t) :
      ‖(A t).compression (Vn n t) - twoScalarLpOp a' b'‖ ≤ θ / (2 : ℝ) ^ n := by
    refine opNorm_le_of_unit_inner_le _ (by positivity) fun x y hx hy ↦ ?_
    let seq1 (m : ℕ) : ℂ :=
      ⟪W_E (n + m) ⟨n, by omega⟩ t y, A t (W_E (n + m) ⟨n, by omega⟩ t x)⟫_ℂ
    let seq2 (m : ℕ) : ℂ :=
      ⟪embLp (n + m) (truncLp (n + m) y),
        twoScalarLpOp a' b' (embLp (n + m) (truncLp (n + m) x))⟫_ℂ
    have ht1 : Filter.Tendsto seq1 Filter.atTop (nhds ⟪Vn n t y, A t (Vn n t x)⟫_ℂ) :=
      Filter.Tendsto.inner (hVn_tend n t y)
        (((A t).continuous.tendsto _).comp (hVn_tend n t x))
    have ht2 : Filter.Tendsto seq2 Filter.atTop (nhds ⟪y, twoScalarLpOp a' b' x⟫_ℂ) :=
      Filter.Tendsto.inner
        ((tendsto_embLp_truncLp y).comp (tendsto_nat_add_left n))
        (((twoScalarLpOp a' b').continuous.tendsto _).comp
          ((tendsto_embLp_truncLp x).comp (tendsto_nat_add_left n)))
    rw [sub_apply, inner_sub_right, ContinuousLinearMap.inner_compression_apply]
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (ht1.sub ht2))
      (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp [Function.comp_def, seq1, seq2, W_E]
    rw [inner_twoScalarLpOp_embLp, ← ContinuousLinearMap.inner_compression_apply,
      ← inner_sub_right, ← sub_apply]
    let diffOp := (A t).compression ((stSeq (n + m)).V ⟨n, by omega⟩ t) -
      modelFinOp a' b' (2 * (n + m + 1))
    have herr_m : ‖diffOp‖ ≤ θ / (2 : ℝ) ^ n := by
      refine ((stSeq (n + m)).err ⟨n, by omega⟩ t).trans ?_
      have hlt : 2 - (1 / 2 : ℝ) ^ (n + m) ≤ 2 := by
        linarith [show (0 : ℝ) ≤ (1 / 2) ^ (n + m) by positivity]
      calc (θ / (2 : ℝ) ^ (n + 1)) * (2 - (1 / 2 : ℝ) ^ (n + m))
          ≤ (θ / (2 : ℝ) ^ (n + 1)) * 2 := mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = θ / (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hny : ‖truncLp (n + m) y‖ ≤ 1 := (norm_truncLp_le _ y).trans_eq hy
    have hnx : ‖truncLp (n + m) x‖ ≤ 1 := (norm_truncLp_le _ x).trans_eq hx
    calc ‖⟪truncLp (n + m) y, diffOp (truncLp (n + m) x)⟫_ℂ‖
        ≤ ‖truncLp (n + m) y‖ * ‖diffOp (truncLp (n + m) x)‖ :=
          norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ 1 * (‖diffOp‖ * 1) := mul_le_mul hny
          ((diffOp.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnx (norm_nonneg _)))
          (norm_nonneg _) zero_le_one
      _ ≤ θ / (2 : ℝ) ^ n := by linarith [herr_m]
  exact ⟨Vn, hVn_iso, hVn_step, hVn_err⟩

/-- Continuous isometric compression of a self-adjoint operator family `A(t)` onto the alternating
two-scalar diagonal model `twoScalarLpOp a' b'` on `ℓ²(ℕ, ℂ)` when `a < a' < b' < b` and
`[a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum (A t)))`. -/
theorem selfAdjoint_twoScalarLpOp_continuous_compression
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b a' b' : ℝ} (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧ ∀ t, (A t).compression (V t) = twoScalarLpOp a' b' := by
  let θ : ℝ := min (a' - a) (b - b') / 2
  have hθ : 0 < θ := half_pos (lt_min (sub_pos.mpr haa') (sub_pos.mpr hb'b))
  have hIcc2 (t) : Set.Icc (a' - 2 * θ) (b' + 2 * θ) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))) := by
    refine fun r hr ↦ hIcc t ⟨?_, ?_⟩
    · have := min_le_left (a' - a) (b - b'); dsimp [θ] at hr; linarith [hr.1]
    · have := min_le_right (a' - a) (b - b'); dsimp [θ] at hr; linarith [hr.2]
  let hδA := hasModulusOfContinuity_modulusOfContinuity A
  let stSeq : ∀ k : ℕ, BlockStage A a' b' θ A.modulusOfContinuity k := fun k ↦
    Nat.rec (blockStageBase hA ha'b'.le hθ hIcc2 hδA)
      (fun m prev ↦ (blockStageStep hA ha'b'.le hθ hIcc2 hδA m prev).1) k
  obtain ⟨Vn, hVn_iso, hVn_step, hVn_err⟩ := exists_lp_stage_seq hθ stSeq
    (fun k i ↦ (blockStageStep hA ha'b'.le hθ hIcc2 hδA k (stSeq k)).2.1 i)
    (fun k i t ↦ (blockStageStep hA ha'b'.le hθ hIcc2 hδA k (stSeq k)).2.2 i t)
  have hr_lt : 1 / Real.sqrt 2 < 1 := by
    refine (div_lt_one (by positivity)).mpr ?_
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hdist_step (n : ℕ) : dist (Vn n) (Vn (n + 1)) ≤ 1 * (1 / Real.sqrt 2) ^ n := by
    rw [one_mul, dist_comm, dist_eq_norm]
    exact (ContinuousMap.norm_le _ (by positivity)).mpr (hVn_step n)
  obtain ⟨V, hV_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / Real.sqrt 2) 1 hr_lt hdist_step)
  have hpt_lim (t) : Filter.Tendsto (fun n ↦ Vn n t) Filter.atTop (nhds (V t)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun _ ↦ ContinuousMap.dist_apply_le_dist t) (tendsto_iff_dist_tendsto_zero.mp hV_lim)
  have hV_iso (t) : Isometry (V t) := by
    refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
    have h1 := continuous_norm.continuousAt.tendsto.comp
      (((ContinuousLinearMap.apply ℂ H x).continuous.tendsto (V t)).comp (hpt_lim t))
    have heq : ((fun a : H ↦ ‖a‖) ∘ ⇑(ContinuousLinearMap.apply ℂ H x) ∘ fun n ↦ Vn n t) =
        fun _ : ℕ ↦ ‖x‖ :=
      funext fun n ↦ (hVn_iso n t).norm_map_of_map_zero (map_zero _) x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨V, hV_iso, fun t ↦ ?_⟩
  apply sub_eq_zero.mp; rw [← norm_le_zero_iff]
  have hbd (n : ℕ) : ‖(A t).compression (V t) - twoScalarLpOp a' b'‖ ≤
      2 * ‖A t‖ * dist (Vn n) V + θ * (1 / 2 : ℝ) ^ n := by
    have htri := norm_sub_le_norm_sub_add_norm_sub ((A t).compression (V t))
      ((A t).compression (Vn n t)) (twoScalarLpOp a' b')
    have hd : ‖V t - Vn n t‖ ≤ dist (Vn n) V := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist t
    have hc1 := (opNorm_compression_sub_compression_le_of_isometry (A t) (hV_iso t)
      (hVn_iso n t)).trans (mul_le_mul_of_nonneg_left hd (by positivity))
    have hc2 : ‖(A t).compression (Vn n t) - twoScalarLpOp a' b'‖ ≤ θ * (1 / 2 : ℝ) ^ n := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using hVn_err n t
    linarith
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ 2 * ‖A t‖ * dist (Vn n) V + θ * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_iff_dist_tendsto_zero.mp hV_lim).const_mul (2 * ‖A t‖)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by positivity) (by norm_num)).const_mul θ)
  exact ge_of_tendsto hrhs (Filter.Eventually.of_forall hbd)

end TwoDimInductionAndLimit

section MainInfiniteCompressions

private lemma ext_inner_clm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {T₁ T₂ : X →L[ℂ] X} (h : ∀ y x, ⟪y, T₁ x⟫_ℂ = ⟪y, T₂ x⟫_ℂ) : T₁ = T₂ := by
  ext x; exact ext_inner_left ℂ fun y ↦ h y x

/-- Continuous isometric compression of a self-adjoint operator family `A(t)` onto the `PiLp 2`
two-scalar block operator `twoScalarPiLpOp a' b'` when `a < a' < b' < b` and
`[a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum (A t)))`. -/
theorem selfAdjoint_twoScalarBlock_continuous_compression_piLp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b a' b' : ℝ} (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) :
    ∃ V : C(Set.Icc (0 : ℝ) 1,
        PiLp 2 (fun _ : Bool ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧ ∀ t, (A t).compression (V t) = twoScalarPiLpOp a' b' := by
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  obtain ⟨V₀, hV₀_iso, hV₀_comp⟩ :=
    selfAdjoint_twoScalarLpOp_continuous_compression hA haa' ha'b' hb'b hIcc
  let J : PiLp 2 (fun _ : Bool ↦ E) →L[ℂ] E :=
    evenEmbedLI.toContinuousLinearMap.comp (PiLp.proj 2 (fun _ : Bool ↦ E) false) +
      oddEmbedLI.toContinuousLinearMap.comp (PiLp.proj 2 (fun _ : Bool ↦ E) true)
  have hJ_iso : Isometry J := by
    refine AddMonoidHomClass.isometry_of_norm _ fun w ↦ ?_
    have hsq : ‖J w‖ ^ 2 = ‖w‖ ^ 2 := by
      change ‖evenEmbedLI (w false) + oddEmbedLI (w true)‖ ^ 2 = ‖w‖ ^ 2
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (inner_evenEmbedLI_oddEmbedLI _ _), ← sq, ← sq, evenEmbedLI.norm_map, oddEmbedLI.norm_map,
        PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, add_comm]
    nlinarith [norm_nonneg (J w), norm_nonneg w]
  have hJ_comp : (twoScalarLpOp a' b').compression J = twoScalarPiLpOp a' b' := by
    refine ext_inner_clm fun w₁ w₂ ↦ ?_
    rw [ContinuousLinearMap.inner_compression_apply]
    change ⟪evenEmbedLI (w₁ false) + oddEmbedLI (w₁ true),
      twoScalarLpOp a' b' (evenEmbedLI (w₂ false) + oddEmbedLI (w₂ true))⟫_ℂ = _
    rw [map_add, (twoScalarLpOp_even_and_odd a' b' (w₂ false) (w₂ true)).1,
      (twoScalarLpOp_even_and_odd a' b' (w₂ false) (w₂ true)).2]
    simp only [inner_add_left, inner_add_right, inner_smul_right, evenEmbedLI.inner_map_map,
      oddEmbedLI.inner_map_map, inner_evenEmbedLI_oddEmbedLI,
      show ⟪oddEmbedLI (w₁ true), evenEmbedLI (w₂ false)⟫_ℂ = 0 by
        rw [← inner_conj_symm, inner_evenEmbedLI_oddEmbedLI, map_zero],
      add_zero, zero_add]
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp only [twoScalarPiLpOp_apply, Bool.false_eq_true, ↓reduceIte, inner_smul_right]
    exact add_comm _ _
  let V : C(Set.Icc (0 : ℝ) 1, PiLp 2 (fun _ : Bool ↦ E) →L[ℂ] H) :=
    ⟨fun t ↦ (V₀ t).comp J, V₀.continuous.clm_comp continuous_const⟩
  exact ⟨V, fun t ↦ (hV₀_iso t).comp hJ_iso, fun t ↦ by
    dsimp [V]; rw [ContinuousLinearMap.compression_comp, hV₀_comp t, hJ_comp]⟩

/-- Continuous isometric compression of a self-adjoint operator family `A(t)` onto any stationary
two-scalar block operator `D` (`D|_{X₁} = a' I`, `D|_{X₂} = b' I`, `a < a' < b' < b`) on a
separable Hilbert space `X = X₁ ⊕₂ X₂`. -/
theorem selfAdjoint_twoScalarBlock_continuous_compression
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b a' b' : ℝ} (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (X₁ X₂ : Submodule ℂ X) (hX₁ : IsClosed (X₁ : Set X)) (hX₂ : IsClosed (X₂ : Set X))
    (horth : X₁ ⟂ X₂) (hdense : (X₁ ⊔ X₂).topologicalClosure = ⊤)
    (D : X →L[ℂ] X) (hD₁ : ∀ x₁ ∈ X₁, D x₁ = (a' : ℂ) • x₁)
    (hD₂ : ∀ x₂ ∈ X₂, D x₂ = (b' : ℂ) • x₂) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧ ∀ t, (A t).compression (V t) = D := by
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  have : CompleteSpace X₂ := hX₂.completeSpace_coe
  have hE_inf : ¬ FiniteDimensional ℂ E := fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite
  obtain ⟨U₁⟩ := ContinuousLinearMap.exists_linearIsometry_of_separable (𝕜 := ℂ) (X := X₁) hE_inf
  obtain ⟨U₂⟩ := ContinuousLinearMap.exists_linearIsometry_of_separable (𝕜 := ℂ) (X := X₂) hE_inf
  let P₁ : X →L[ℂ] X₁ := X₁.orthogonalProjectionOnto
  let P₂ : X →L[ℂ] X₂ := X₂.orthogonalProjectionOnto
  have hsum_id : ∀ x : X, (P₁ x : X) + (P₂ x : X) = x := by
    let T : X →L[ℂ] X := X₁.subtypeL.comp P₁ + X₂.subtypeL.comp P₂
    have hT_sub : X₁ ⊔ X₂ ≤ LinearMap.eqLocus T.toLinearMap LinearMap.id := by
      refine sup_le (fun x₁ hx₁ ↦ ?_) (fun x₂ hx₂ ↦ ?_)
      · change (P₁ x₁ : X) + (P₂ x₁ : X) = x₁
        have hp1 : P₁ x₁ = ⟨x₁, hx₁⟩ := X₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x₁, hx₁⟩
        have hp2 : P₂ x₁ = 0 := X₂.orthogonalProjectionOnto_apply_of_mem_orthogonal (horth hx₁)
        simp [hp1, hp2]
      · change (P₁ x₂ : X) + (P₂ x₂ : X) = x₂
        have hp1 : P₁ x₂ = 0 := X₁.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (horth.symm hx₂)
        have hp2 : P₂ x₂ = ⟨x₂, hx₂⟩ := X₂.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x₂, hx₂⟩
        simp [hp1, hp2]
    have hcl : IsClosed ((LinearMap.eqLocus T.toLinearMap LinearMap.id : Submodule ℂ X) : Set X) :=
      isClosed_eq T.continuous continuous_id
    have hall := Submodule.topologicalClosure_minimal _ hT_sub hcl
    rw [hdense] at hall; exact fun x ↦ hall trivial
  obtain ⟨V_pi, hV_iso, hV_comp⟩ :=
    selfAdjoint_twoScalarBlock_continuous_compression_piLp hA haa' ha'b' hb'b hIcc
  let jFun (x : X) : PiLp 2 (fun _ : Bool ↦ E) :=
    WithLp.toLp 2 fun b : Bool ↦ if b then U₂ (P₂ x) else U₁ (P₁ x)
  have hjFun_norm (x : X) : ‖jFun x‖ = ‖x‖ := by
    have hsq : ‖jFun x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
      change ‖U₂ (P₂ x)‖ ^ 2 + ‖U₁ (P₁ x)‖ ^ 2 = ‖x‖ ^ 2
      rw [U₁.norm_map, U₂.norm_map]
      have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P₁ x : X) (P₂ x : X)
        (horth.inner_eq (P₁ x).2 (P₂ x).2)
      rw [hsum_id x] at hp
      change ‖(P₂ x : X)‖ ^ 2 + ‖(P₁ x : X)‖ ^ 2 = ‖x‖ ^ 2
      nlinarith [hp]
    nlinarith [norm_nonneg (jFun x), norm_nonneg x]
  let J : X →L[ℂ] PiLp 2 (fun _ : Bool ↦ E) :=
    LinearMap.mkContinuous
      { toFun := jFun
        map_add' := fun x y ↦ by ext b; cases b <;> simp [jFun]
        map_smul' := fun c x ↦ by ext b; cases b <;> simp [jFun] }
      1 fun x ↦ by change ‖jFun x‖ ≤ 1 * ‖x‖; rw [one_mul, hjFun_norm]
  have hJ_iso : Isometry J := AddMonoidHomClass.isometry_of_norm _ hjFun_norm
  have hJ_comp : (twoScalarPiLpOp a' b').compression J = D := by
    refine ext_inner_clm fun y x ↦ ?_
    rw [ContinuousLinearMap.inner_compression_apply, PiLp.inner_apply, Fintype.sum_bool]
    simp only [twoScalarPiLpOp_apply]
    change ⟪U₂ (P₂ y), (b' : ℂ) • U₂ (P₂ x)⟫_ℂ + ⟪U₁ (P₁ y), (a' : ℂ) • U₁ (P₁ x)⟫_ℂ = ⟪y, D x⟫_ℂ
    rw [inner_smul_right, inner_smul_right, U₁.inner_map_map, U₂.inner_map_map]
    conv_rhs => rw [← hsum_id y, ← hsum_id x, map_add, hD₁ _ (P₁ x).2, hD₂ _ (P₂ x).2]
    simp only [inner_add_left, inner_add_right, inner_smul_right,
      horth.inner_eq (P₁ y).2 (P₂ x).2, horth.symm.inner_eq (P₂ y).2 (P₁ x).2,
      add_zero, zero_add]
    exact add_comm _ _
  let V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H) :=
    ⟨fun t ↦ (V_pi t).comp J, V_pi.continuous.clm_comp continuous_const⟩
  exact ⟨V, fun t ↦ (hV_iso t).comp hJ_iso, fun t ↦ by
    dsimp [V]; rw [ContinuousLinearMap.compression_comp, hV_comp t, hJ_comp]⟩

private lemma exists_shrunk_Icc_of_spectrum_subset_Ioo {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    {a b : ℝ} (hab : a < b) (D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z))
    (hD_sa : ∀ t, IsSelfAdjoint (D t)) (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Ioo a b) :
    ∃ a₁ a₂ b₂ b₁ : ℝ, a < a₁ ∧ a₁ < a₂ ∧ a₂ < b₂ ∧ b₂ < b₁ ∧ b₁ < b ∧
      ∀ t, spectrum ℝ (D t) ⊆ Set.Icc a₂ b₂ := by
  have hloc (t₀ : Set.Icc (0 : ℝ) 1) :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ (b - a) / 8 ∧
        ∀ᶠ t in nhds t₀, spectrum ℝ (D t) ⊆ Set.Icc (a + 2 * δ) (b - 2 * δ) := by
    have hK : IsCompact (spectrum ℝ (D t₀)) := spectrum.isCompact (D t₀)
    obtain ⟨δ, hδ_pos, hδ_le, hsp₀⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (b - a) / 8 ∧
        spectrum ℝ (D t₀) ⊆ Set.Icc (a + 3 * δ) (b - 3 * δ) := by
      rcases (spectrum ℝ (D t₀)).eq_empty_or_nonempty with hemp | hne
      · exact ⟨(b - a) / 8, by linarith, le_rfl, by rw [hemp]; exact Set.empty_subset _⟩
      · obtain ⟨r_min, hr_min_mem, hr_min⟩ := hK.exists_isLeast hne
        obtain ⟨r_max, hr_max_mem, hr_max⟩ := hK.exists_isGreatest hne
        have ha_lt := (hD_spec t₀ hr_min_mem).1
        have hb_gt := (hD_spec t₀ hr_max_mem).2
        let δ := min ((b - a) / 8) (min ((r_min - a) / 4) ((b - r_max) / 4))
        have hδ1 : δ ≤ (r_min - a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hδ2 : δ ≤ (b - r_max) / 4 := (min_le_right _ _).trans (min_le_right _ _)
        have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
        refine ⟨δ, hδ_pos, min_le_left _ _, fun r hr ↦ ?_⟩
        exact ⟨by linarith [hr_min hr], by linarith [hr_max hr]⟩
    refine ⟨δ, hδ_pos, hδ_le, ?_⟩
    filter_upwards [D.continuous.tendsto t₀ (Metric.ball_mem_nhds (D t₀) hδ_pos)] with t ht
    change dist (D t) (D t₀) < δ at ht; rw [dist_eq_norm] at ht
    have h := spectrum_real_subset_Icc_of_norm_sub_le (hD_sa t₀) (hD_sa t) hsp₀ ht.le
    exact fun r hr ↦ ⟨by linarith [(h hr).1], by linarith [(h hr).2]⟩
  choose δ hδ_pos hδ_le hδ_nhds using hloc
  obtain ⟨s, -, hs_cov⟩ := isCompact_univ.elim_nhds_subcover (fun t₀ ↦ {t |
      spectrum ℝ (D t) ⊆ Set.Icc (a + 2 * δ t₀) (b - 2 * δ t₀)})
    (fun t₀ _ ↦ hδ_nhds t₀)
  have hs_ne : s.Nonempty := by
    have h0 : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ (Set.univ : Set _) := trivial
    obtain ⟨t₀, ht₀, -⟩ := Set.mem_iUnion₂.mp (hs_cov h0)
    exact ⟨t₀, ht₀⟩
  let δ_min := s.inf' hs_ne δ
  have hδm_pos : 0 < δ_min := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hδ_pos i
  obtain ⟨i₀, hi₀⟩ := hs_ne
  have hδm_le : δ_min ≤ (b - a) / 8 := (Finset.inf'_le δ hi₀).trans (hδ_le i₀)
  refine ⟨a + δ_min, a + 2 * δ_min, b - 2 * δ_min, b - δ_min,
    by linarith, by linarith, by linarith, by linarith, by linarith, fun t ↦ ?_⟩
  obtain ⟨i, hi_s, hti⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ t))
  dsimp at hti
  have hle_i : δ_min ≤ δ i := Finset.inf'_le δ hi_s
  exact fun r hr ↦ ⟨by linarith [(hti hr).1], by linarith [(hti hr).2]⟩

/-- Continuous isometric compression theorem for self-adjoint operator families: if `A(t)` is
self-adjoint with `[a, b] ⊆ interior (convexHull ℝ (realEssentialSpectrum (A t)))` (`a < b`), `Z`
is a separable Hilbert space, and `D : C([0, 1], Z →L[ℂ] Z)` is self-adjoint with
`spectrum ℝ (D t) ⊆ Set.Ioo a b` for all `t ∈ [0, 1]`, then there exists a continuous family of
isometries `S : C([0, 1], Z →L[ℂ] H)` such that `(A t).compression (S t) = D t` for all `t`. -/
theorem selfAdjoint_continuous_compression
    {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z]
    {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)} (hA : ∀ t, IsSelfAdjoint (A t))
    {a b : ℝ} (hab : a < b)
    (hIcc : ∀ t, Set.Icc a b ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))))
    (D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z))
    (hD_sa : ∀ t, IsSelfAdjoint (D t))
    (hD_spec : ∀ t, spectrum ℝ (D t) ⊆ Set.Ioo a b) :
    ∃ S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H),
      (∀ t, Isometry (S t)) ∧ ∀ t, (A t).compression (S t) = D t := by
  obtain ⟨a₁, a₂, b₂, b₁, haa₁, ha₁a₂, ha₂b₂, hb₂b₁, hb₁b, hD_Icc⟩ :=
    exists_shrunk_Icc_of_spectrum_subset_Ioo hab D hD_sa hD_spec
  obtain ⟨V, hV_iso, hV_comp⟩ := selfAdjoint_twoScalarLpOp_continuous_compression hA haa₁
    (ha₁a₂.trans (ha₂b₂.trans hb₂b₁)) hb₁b hIcc
  obtain ⟨W, hW_iso, hW_comp⟩ := selfAdjoint_const_continuous_compression
    (isSelfAdjoint_twoScalarLpOp a₁ b₁) ha₂b₂
    (icc_subset_interior_convexHull_twoScalarLpOp ha₁a₂ hb₂b₁) D hD_sa hD_Icc
  let S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H) :=
    ⟨fun t ↦ (V t).comp (W t), V.continuous.clm_comp W.continuous⟩
  exact ⟨S, fun t ↦ (hV_iso t).comp (hW_iso t), fun t ↦ by
    dsimp [S]; rw [ContinuousLinearMap.compression_comp, hV_comp t, hW_comp t]⟩

private lemma spectrum_ofReal_smul_one_subset {B : Type*} [Ring B] [Algebra ℝ B] [Algebra ℂ B]
    [IsScalarTower ℝ ℂ B] (c : ℝ) : spectrum ℝ ((c : ℂ) • (1 : B)) ⊆ Set.Icc c c := by
  intro r hr
  suffices r = c by simp [this]
  by_contra hne
  have hd : ((r - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [spectrum.mem_iff] at hr
  refine hr (isUnit_iff_exists.mpr ⟨(((r - c : ℝ) : ℂ)⁻¹) • (1 : B), ?_, ?_⟩)
  · rw [IsScalarTower.algebraMap_apply ℝ ℂ B, Algebra.algebraMap_eq_smul_one]
    change ((r : ℂ) • (1 : B) - (c : ℂ) • (1 : B)) * (((r - c : ℝ) : ℂ)⁻¹ • (1 : B)) = 1
    rw [← sub_smul, ← Complex.ofReal_sub, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hd,
      one_smul]
  · rw [IsScalarTower.algebraMap_apply ℝ ℂ B, Algebra.algebraMap_eq_smul_one]
    change (((r - c : ℝ) : ℂ)⁻¹ • (1 : B)) * ((r : ℂ) • (1 : B) - (c : ℂ) • (1 : B)) = 1
    rw [← sub_smul, ← Complex.ofReal_sub, smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hd,
      one_smul]

/-- Intended-domain non-vacuity witness for `selfAdjoint_continuous_compression` on `ℓ²(ℕ, ℂ)`
using `ContinuousLinearMap.altSignOp`. -/
theorem selfAdjoint_continuous_compression_altSignOp_witness :
    let A : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
      ContinuousMap.const _ ContinuousLinearMap.altSignOp
    let D : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨fun t ↦ ((t.1 / 2 - 1 / 4 : ℝ) : ℂ) •
          (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        (Complex.continuous_ofReal.comp
          ((continuous_subtype_val.div_const 2).sub continuous_const)).smul continuous_const⟩
    (∀ t, IsSelfAdjoint (A t)) ∧
      (∀ t, Set.Icc (-3 / 4 : ℝ) (3 / 4) ⊆
        interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t)))) ∧
      (∀ t, IsSelfAdjoint (D t)) ∧
      (∀ t, spectrum ℝ (D t) ⊆ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) ∧
      ∃ S : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ t, Isometry (S t)) ∧ (∀ t, (A t).compression (S t) = D t) ∧
        S ⟨1, zero_le_one, le_rfl⟩ ≠ S ⟨0, le_rfl, zero_le_one⟩ := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := separableSpace_lp_two
  let A : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    ContinuousMap.const _ ContinuousLinearMap.altSignOp
  let D : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨fun t ↦ ((t.1 / 2 - 1 / 4 : ℝ) : ℂ) •
        (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (Complex.continuous_ofReal.comp
        ((continuous_subtype_val.div_const 2).sub continuous_const)).smul continuous_const⟩
  have hA_sa (t) : IsSelfAdjoint (A t) := ContinuousLinearMap.isSelfAdjoint_altSignOp
  have hA_Icc (t) : Set.Icc (-3 / 4 : ℝ) (3 / 4) ⊆
      interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))) := by
    dsimp [A]; rw [ContinuousLinearMap.realEssentialSpectrum_altSignOp,
      convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1), interior_Icc]
    exact fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hD_sa (t) : IsSelfAdjoint (D t) := by
    rw [IsSelfAdjoint, show D t = ((t.1 / 2 - 1 / 4 : ℝ) : ℂ) •
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) from rfl,
      star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hD_spec (t) : spectrum ℝ (D t) ⊆ Set.Ioo (-3 / 4 : ℝ) (3 / 4) := by
    have hsub := spectrum_ofReal_smul_one_subset
      (B := lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (t.1 / 2 - 1 / 4)
    exact fun r hr ↦ ⟨by linarith [(hsub hr).1, t.2.1], by linarith [(hsub hr).2, t.2.2]⟩
  obtain ⟨S, hS_iso, hS_comp⟩ :=
    selfAdjoint_continuous_compression hA_sa (by norm_num) hA_Icc D hD_sa hD_spec
  refine ⟨hA_sa, hA_Icc, hD_sa, hD_spec, S, hS_iso, hS_comp, fun hEq ↦ ?_⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h1 := hS_comp t₁; have h0 := hS_comp t₀
  have hAt : A t₁ = A t₀ := rfl
  rw [← hAt, ← hEq] at h0
  have heval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    T (lp.single 2 0 (1 : ℂ)) 0) (h1.symm.trans h0)
  change ((((1 : ℝ) / 2 - 1 / 4 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) 0 =
    ((((0 : ℝ) / 2 - 1 / 4 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) 0 at heval
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self, smul_eq_mul, mul_one] at heval
  have hre := congrArg Complex.re heval
  norm_num at hre

end MainInfiniteCompressions

end Papers.arxiv_2512_15467
