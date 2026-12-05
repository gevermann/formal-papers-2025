module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01044.Equicontinuity
public import Papers.arxiv_2507_01044.ExponentialKernel
public import Papers.arxiv_2507_01044.MinkowskiEpigraphs
public import Papers.arxiv_2507_01044.MinkowskiSums
public import Papers.arxiv_2507_01044.Notation

/-!
# Cesàro Epigraph Limits, Two-Sided Enumerations, and Kernel Equicontinuity

This module formalizes the first part of Section IV (Lemma IV.1 `\label{Cesaro}`, Remark IV.2, and
Lemma IV.3) of Vivek S. Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural
networks"* (`arXiv:2507.01044v1`), under standard Lean axioms:

1. **One-sided and symmetric two-sided Cesàro averages & Remark IV.2**:
   `oneSidedCesaroMean`, `symmCesaroMean`, `twoSidedEnum`, and `foldedSeq`, with finite-sum
   identities connecting `symmIcc N` to `Finset.range (2 * N + 1)` and `Finset.range (N + 1)`.
2. **Lemma IV.1**: via Sturmian interleaving, the set of Cesàro limits of
   sequences in `A` is convex and contains `convexHull ℝ A`; combined with
   `truncatedEpigraph_convexMinorant_eq_convexHull`, `(x, y) ∈ \widetilde{\mathrm{epi}}(q_*)`
   iff `(x, y)` is a (0-indexed one-sided, 1-indexed one-sided, or symmetric two-sided) Cesàro
   limit of a sequence in `\widetilde{\mathrm{epi}}(q)`.
3. **Lemma IV.3**: uniform boundedness and uniform equicontinuity on `D` of the finite-width
   kernel-weighted combinations `β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i * g i β` (and vector
   combinations `∑ i ∈ symmIcc N, kernelFinite α N i • g i β` for general `s : ℕ`) and symmetric
   Cesàro averages `β ↦ symmCesaroMean (fun i ↦ g i β) N`.

## Source correspondence

* Section IV, Lemma IV.1 (`\label{Cesaro}`, lines 191–201):
  `mem_truncatedEpigraph_convexMinorant_iff_exists_cesaro_tendsto`,
  `mem_truncatedEpigraph_convexMinorant_iff_exists_cesaro_Icc_tendsto`,
  `mem_truncatedEpigraph_convexMinorant_iff_exists_symmCesaro_tendsto`.
* Section IV, Remark IV.2 (lines 205–209): `twoSidedEnum`, `foldedSeq`,
  `symmCesaroMean_eq_oneSidedCesaroMean_twoSidedEnum`, `sum_symmIcc_eq_sum_range_foldedSeq`.
* Section IV, Lemma IV.3 (lines 215–219): `uniformEquicontinuousOn_errorVec`,
  `uniformEquicontinuousOn_norm_errorVec`, `norm_sum_kernelFinite_smul_le`,
  `uniformEquicontinuousOn_sum_kernelFinite_smul`, `uniformEquicontinuousOn_errorFun`,
  `lemma_4_3_bounded_and_equicontinuous`.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset
open scoped NNReal Uniformity

variable {p d s : ℕ}

/-! ### 1. One-Sided and Symmetric Two-Sided Cesàro Averages & Remark IV.2 -/

/-- The one-sided Cesàro average $\frac{1}{n} \sum_{i=0}^{n-1} u_i$ of $u : \mathbb{N} \to E$. -/
noncomputable def oneSidedCesaroMean {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : ℕ → E) (n : ℕ) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, u i

theorem oneSidedCesaroMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : ℕ → E) (n : ℕ) :
    oneSidedCesaroMean u n = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, u i := by rfl

@[simp, grind =]
theorem oneSidedCesaroMean_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) :
    oneSidedCesaroMean u 0 = 0 := by simp [oneSidedCesaroMean]

@[simp, grind =]
theorem oneSidedCesaroMean_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) :
    oneSidedCesaroMean u 1 = u 0 := by simp [oneSidedCesaroMean]

theorem oneSidedCesaroMean_const {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : E) {n : ℕ} (hn : n ≠ 0) : oneSidedCesaroMean (fun _ ↦ a) n = a := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [oneSidedCesaroMean, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn', one_smul]

theorem oneSidedCesaroMean_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u v : ℕ → E) (n : ℕ) :
    oneSidedCesaroMean (fun i ↦ u i + v i) n =
      oneSidedCesaroMean u n + oneSidedCesaroMean v n := by
  simp only [oneSidedCesaroMean, Finset.sum_add_distrib, smul_add]

theorem oneSidedCesaroMean_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (u : ℕ → E) (n : ℕ) :
    oneSidedCesaroMean (fun i ↦ c • u i) n = c • oneSidedCesaroMean u n := by
  rw [oneSidedCesaroMean, oneSidedCesaroMean, ← Finset.smul_sum, smul_comm]

theorem oneSidedCesaroMean_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u v : ℕ → E) (n : ℕ) :
    oneSidedCesaroMean (fun i ↦ u i - v i) n =
      oneSidedCesaroMean u n - oneSidedCesaroMean v n := by
  simp only [oneSidedCesaroMean, Finset.sum_sub_distrib, smul_sub]

/-- For every sequence $u : \mathbb{N} \to A$, `oneSidedCesaroMean u n ∈ scaledMinkowskiSum A n`. -/
theorem oneSidedCesaroMean_mem_scaledMinkowskiSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {u : ℕ → E} (hu : ∀ i, u i ∈ A) (n : ℕ) :
    oneSidedCesaroMean u n ∈ scaledMinkowskiSum A n := by
  rw [mem_scaledMinkowskiSum_iff]
  exact ⟨fun i : Fin n ↦ u i.1, fun i ↦ hu i.1, by
    rw [oneSidedCesaroMean_def, Fin.sum_univ_eq_sum_range]⟩

/-- The symmetric Cesàro average $\frac{1}{2N+1} \sum_{i=-N}^N u_i$ of $u : \mathbb{Z} \to E$. -/
noncomputable def symmCesaroMean {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : ℤ → E) (N : ℕ) : E :=
  ((2 * N + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ symmIcc N, u i

theorem symmCesaroMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : ℤ → E) (N : ℕ) :
    symmCesaroMean u N = ((2 * N + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ symmIcc N, u i := by rfl

@[simp, grind =]
theorem symmCesaroMean_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℤ → E) :
    symmCesaroMean u 0 = u 0 := by simp [symmCesaroMean]

@[simp]
theorem symmCesaroMean_const {E : Type*} [AddCommMonoid E] [Module ℝ E] (a : E) (N : ℕ) :
    symmCesaroMean (fun _ ↦ a) N = a := by
  have hpos : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [symmCesaroMean, Finset.sum_const, card_symmIcc, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hpos, one_smul]

theorem symmCesaroMean_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u v : ℤ → E) (N : ℕ) :
    symmCesaroMean (fun i ↦ u i + v i) N = symmCesaroMean u N + symmCesaroMean v N := by
  simp only [symmCesaroMean, Finset.sum_add_distrib, smul_add]

theorem symmCesaroMean_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (u : ℤ → E) (N : ℕ) :
    symmCesaroMean (fun i ↦ c • u i) N = c • symmCesaroMean u N := by
  rw [symmCesaroMean, symmCesaroMean, ← Finset.smul_sum, smul_comm]

theorem symmCesaroMean_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u v : ℤ → E) (N : ℕ) :
    symmCesaroMean (fun i ↦ u i - v i) N = symmCesaroMean u N - symmCesaroMean v N := by
  simp only [symmCesaroMean, Finset.sum_sub_distrib, smul_sub]

@[simp]
theorem symmCesaroMean_prod_fst {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (u : ℤ → E × F) (N : ℕ) :
    (symmCesaroMean u N).1 = symmCesaroMean (fun i ↦ (u i).1) N := by
  simp [symmCesaroMean, Prod.fst_sum]

@[simp]
theorem symmCesaroMean_prod_snd {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (u : ℤ → E × F) (N : ℕ) :
    (symmCesaroMean u N).2 = symmCesaroMean (fun i ↦ (u i).2) N := by
  simp [symmCesaroMean, Prod.snd_sum]

theorem symmCesaroMean_prod_mk {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (u : ℤ → E) (v : ℤ → F) (N : ℕ) :
    symmCesaroMean (fun i ↦ (u i, v i)) N = (symmCesaroMean u N, symmCesaroMean v N) := by
  ext <;> simp

/-- Standard one-sided enumeration of $x : \mathbb{Z} \to \alpha$, mapping $0 \mapsto x_0$,
$2m + 1 \mapsto x_{m+1}$, and $2m + 2 \mapsto x_{-(m+1)}$ (Remark IV.2). -/
def twoSidedEnum {α : Type*} (x : ℤ → α) (k : ℕ) : α :=
  if k = 0 then x 0 else if k % 2 = 1 then x ((k / 2 + 1 : ℕ) : ℤ) else x (-((k / 2 : ℕ) : ℤ))

theorem twoSidedEnum_def {α : Type*} (x : ℤ → α) (k : ℕ) :
    twoSidedEnum x k =
      if k = 0 then x 0
      else if k % 2 = 1 then x ((k / 2 + 1 : ℕ) : ℤ)
      else x (-((k / 2 : ℕ) : ℤ)) := by rfl

@[simp, grind =]
theorem twoSidedEnum_zero {α : Type*} (x : ℤ → α) : twoSidedEnum x 0 = x 0 := by rfl

@[simp, grind =]
theorem twoSidedEnum_two_mul_add_one {α : Type*} (x : ℤ → α) (m : ℕ) :
    twoSidedEnum x (2 * m + 1) = x ((m + 1 : ℕ) : ℤ) := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [twoSidedEnum, hmod, hdiv]

@[simp, grind =]
theorem twoSidedEnum_two_mul_add_two {α : Type*} (x : ℤ → α) (m : ℕ) :
    twoSidedEnum x (2 * m + 2) = x (-((m + 1 : ℕ) : ℤ)) := by
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  simp [twoSidedEnum, hmod, hdiv]

theorem twoSidedEnum_mem {α : Type*} {A : Set α} {x : ℤ → α} (hx : ∀ i, x i ∈ A) (k : ℕ) :
    twoSidedEnum x k ∈ A := by
  dsimp only [twoSidedEnum]; split_ifs <;> exact hx _

theorem sum_symmIcc_eq_sum_range_twoSidedEnum {E : Type*} [AddCommMonoid E]
    (x : ℤ → E) (N : ℕ) :
    ∑ i ∈ symmIcc N, x i = ∑ k ∈ Finset.range (2 * N + 1), twoSidedEnum x k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hnot1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (symmIcc N) := by
      simp only [Finset.mem_insert, mem_symmIcc_iff]; omega
    have hnot2 : ((N : ℤ) + 1) ∉ symmIcc N := by simp only [mem_symmIcc_iff]; omega
    have hrange1 : 2 * (N + 1) + 1 = (2 * N + 2) + 1 := by omega
    have hrange2 : 2 * N + 2 = (2 * N + 1) + 1 := by omega
    rw [symmIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      hrange1, Finset.sum_range_succ (twoSidedEnum x) (2 * N + 2),
      twoSidedEnum_two_mul_add_two, hrange2,
      Finset.sum_range_succ (twoSidedEnum x) (2 * N + 1),
      twoSidedEnum_two_mul_add_one]
    simp only [Nat.cast_add, Nat.cast_one]; abel

theorem symmCesaroMean_eq_oneSidedCesaroMean_twoSidedEnum {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (x : ℤ → E) (N : ℕ) :
    symmCesaroMean x N = oneSidedCesaroMean (twoSidedEnum x) (2 * N + 1) := by
  rw [symmCesaroMean_def, oneSidedCesaroMean_def, sum_symmIcc_eq_sum_range_twoSidedEnum]

theorem symmCesaroMean_mem_scaledMinkowskiSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {u : ℤ → E} (hu : ∀ i, u i ∈ A) (N : ℕ) :
    symmCesaroMean u N ∈ scaledMinkowskiSum A (2 * N + 1) := by
  rw [symmCesaroMean_eq_oneSidedCesaroMean_twoSidedEnum]
  exact oneSidedCesaroMean_mem_scaledMinkowskiSum (twoSidedEnum_mem hu) (2 * N + 1)

theorem symmCesaroMean_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {u : ℤ → E} (hu : ∀ i, u i ∈ A) (N : ℕ) :
    symmCesaroMean u N ∈ convexHull ℝ A :=
  scaledMinkowskiSum_subset_convexHull (by omega)
    (symmCesaroMean_mem_scaledMinkowskiSum hu N)

/-- Folded one-sided sequence mapping $0 \mapsto x_0$ and $m + 1 \mapsto x_{m+1} + x_{-(m+1)}$. -/
def foldedSeq {E : Type*} [AddCommMonoid E] (x : ℤ → E) : ℕ → E
  | 0 => x 0
  | m + 1 => x ((m + 1 : ℕ) : ℤ) + x (-((m + 1 : ℕ) : ℤ))

@[simp, grind =]
theorem foldedSeq_zero {E : Type*} [AddCommMonoid E] (x : ℤ → E) : foldedSeq x 0 = x 0 := by rfl

@[simp, grind =]
theorem foldedSeq_succ {E : Type*} [AddCommMonoid E] (x : ℤ → E) (m : ℕ) :
    foldedSeq x (m + 1) = x ((m + 1 : ℕ) : ℤ) + x (-((m + 1 : ℕ) : ℤ)) := by rfl

theorem sum_symmIcc_eq_sum_range_foldedSeq {E : Type*} [AddCommMonoid E]
    (x : ℤ → E) (N : ℕ) :
    ∑ i ∈ symmIcc N, x i = ∑ m ∈ Finset.range (N + 1), foldedSeq x m := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hnot1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (symmIcc N) := by
      simp only [Finset.mem_insert, mem_symmIcc_iff]; omega
    have hnot2 : ((N : ℤ) + 1) ∉ symmIcc N := by simp only [mem_symmIcc_iff]; omega
    rw [symmIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      Finset.sum_range_succ (foldedSeq x) (N + 1), foldedSeq_succ]
    simp only [Nat.cast_add, Nat.cast_one]; abel

theorem sum_symmIcc_natAbs_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℕ → E) (N : ℕ) :
    ∑ i ∈ symmIcc N, u i.natAbs =
      (2 : ℝ) • (∑ m ∈ Finset.range (N + 1), u m) - u 0 := by
  induction N with
  | zero => simp [two_smul]
  | succ N ih =>
    have hnot1 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (symmIcc N) := by
      simp only [Finset.mem_insert, mem_symmIcc_iff]; omega
    have hnot2 : ((N : ℤ) + 1) ∉ symmIcc N := by simp only [mem_symmIcc_iff]; omega
    have hneg : (-((N : ℤ) + 1)).natAbs = N + 1 := by omega
    have hpos : ((N : ℤ) + 1).natAbs = N + 1 := by omega
    rw [symmIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot2, hneg, hpos, ih,
      Finset.sum_range_succ u (N + 1), smul_add, two_smul ℝ (u (N + 1))]
    abel

theorem tendsto_symmCesaroMean_natAbs_of_tendsto_oneSidedCesaroMean
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {p : E} (hu : Tendsto (oneSidedCesaroMean u) atTop (𝓝 p)) :
    Tendsto (symmCesaroMean (fun i : ℤ ↦ u i.natAbs)) atTop (𝓝 p) := by
  have hid (N : ℕ) : symmCesaroMean (fun i : ℤ ↦ u i.natAbs) N =
      ((2 * ((N + 1 : ℕ) : ℝ)) / ((2 * N + 1 : ℕ) : ℝ)) • oneSidedCesaroMean u (N + 1) -
        ((2 * N + 1 : ℕ) : ℝ)⁻¹ • u 0 := by
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [symmCesaroMean_def, sum_symmIcc_natAbs_eq, smul_sub, oneSidedCesaroMean_def,
      smul_smul, smul_smul]; congr 2; field_simp [hN1]
  have hinv : Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * N + 1) tendsto_id))
  have hratio :
      Tendsto (fun N : ℕ ↦ (2 * ((N + 1 : ℕ) : ℝ)) / ((2 * N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + ((2 * N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    refine h1.congr' (Eventually.of_forall fun N ↦ ?_)
    have hpos : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; push_cast; ring
  have hlim := (hratio.smul (hu.comp (tendsto_add_atTop_nat 1))).sub (hinv.smul_const (u 0))
  simp only [one_smul, zero_smul, sub_zero] at hlim
  exact hlim.congr fun N ↦ (hid N).symm

/-! ### 2. Lemma IV.1 — Cesàro Limit Characterization of $\widetilde{\mathrm{epi}}(q_*)$ -/

private lemma floor_mul_le_self {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) : ⌊(n : ℝ) * t⌋₊ ≤ n :=
  (Nat.floor_mono (mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg n))).trans_eq (by simp)

private lemma floor_succ_mul_eq_or_eq_succ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ ∨
      ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ + 1 := by
  have hmono : ⌊(n : ℝ) * t⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) ht0)
  have hlt : ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ < ⌊(n : ℝ) * t⌋₊ + 2 := by
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) ht0)]
    have hfl := Nat.lt_floor_add_one ((n : ℝ) * t)
    push_cast at hfl ⊢; linarith
  omega

private noncomputable def sturmianInterleave {E : Type*} (t : ℝ) (u v : ℕ → E) (n : ℕ) : E :=
  if ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ then u (n - ⌊(n : ℝ) * t⌋₊)
  else v ⌊(n : ℝ) * t⌋₊

private lemma sturmianInterleave_mem {E : Type*} {A : Set E} (t : ℝ) {u v : ℕ → E}
    (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) (n : ℕ) :
    sturmianInterleave t u v n ∈ A := by
  dsimp only [sturmianInterleave]; split_ifs <;> [exact hu _; exact hv _]

private lemma sum_range_sturmianInterleave {E : Type*} [AddCommMonoid E]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.range n, sturmianInterleave t u v i =
      (∑ j ∈ Finset.range (n - ⌊(n : ℝ) * t⌋₊), u j) +
        (∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, v j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : ⌊(n : ℝ) * t⌋₊ ≤ n := floor_mul_le_self ht1 n
    dsimp only [sturmianInterleave]
    split_ifs with hEq
    · have hsub : n + 1 - ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = (n - ⌊(n : ℝ) * t⌋₊) + 1 := by omega
      rw [hsub, hEq, Finset.sum_range_succ]; abel
    · have hsucc : ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ + 1 :=
        (floor_succ_mul_eq_or_eq_succ ht0 ht1 n).resolve_left hEq
      have hsub : n + 1 - ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = n - ⌊(n : ℝ) * t⌋₊ := by omega
      rw [hsub, hsucc, Finset.sum_range_succ]; abel

private lemma tendsto_floor_mul_div_atTop {t : ℝ} (ht0 : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * t⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hn)
  have hnN₀ : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)
  have hfl_le : (⌊(n : ℝ) * t⌋₊ : ℝ) ≤ (n : ℝ) * t :=
    Nat.floor_le (mul_nonneg hn_pos.le ht0)
  have hfl_gt : (n : ℝ) * t - 1 < (⌊(n : ℝ) * t⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) * t); linarith
  have h1 : (⌊(n : ℝ) * t⌋₊ : ℝ) / (n : ℝ) - t ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hn_pos]; linarith
  have h2 : -((n : ℝ)⁻¹) < (⌊(n : ℝ) * t⌋₊ : ℝ) / (n : ℝ) - t := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hn_pos]
    have hmul : (-((n : ℝ)⁻¹) + t) * (n : ℝ) = (n : ℝ) * t - 1 := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hinv_lt : (n : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ hn_pos hε, ← one_div]; exact hN₀.trans_le hnN₀
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma tendsto_inv_smul_sum_range_floor {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht0 : 0 ≤ t) {v : ℕ → E} {b : E}
    (hv : Tendsto (oneSidedCesaroMean v) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, v j)
      atTop (𝓝 (t • b)) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using tendsto_const_nhds
  · have hfloor_top : Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro m
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((m : ℝ) / t)
      refine ⟨N₀, fun n hn ↦ Nat.le_floor ?_⟩
      calc
        (m : ℝ) = ((m : ℝ) / t) * t := (div_mul_cancel₀ _ ht_pos.ne').symm
        _ ≤ (N₀ : ℝ) * t := mul_le_mul_of_nonneg_right hN₀.le ht_pos.le
        _ ≤ (n : ℝ) * t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht_pos.le
    refine ((tendsto_floor_mul_div_atTop ht0).smul (hv.comp hfloor_top)).congr' ?_
    filter_upwards [hfloor_top.eventually (eventually_ge_atTop 1)] with n hn
    have hk_ne : (⌊(n : ℝ) * t⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((⌊(n : ℝ) * t⌋₊ : ℝ) / (n : ℝ)) * (⌊(n : ℝ) * t⌋₊ : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
      field_simp [hk_ne]
    dsimp only [Function.comp]; rw [oneSidedCesaroMean_def, smul_smul, hmul]

private lemma tendsto_inv_smul_sum_range_sub_floor {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {u : ℕ → E} {a : E}
    (hu : Tendsto (oneSidedCesaroMean u) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ j ∈ Finset.range (n - ⌊(n : ℝ) * t⌋₊), u j)
      atTop (𝓝 ((1 - t) • a)) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using tendsto_const_nhds
  · have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
    have hsub_top : Tendsto (fun n : ℕ ↦ n - ⌊(n : ℝ) * t⌋₊) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro m
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((m : ℝ) / (1 - t))
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hfl : (⌊(n : ℝ) * t⌋₊ : ℝ) ≤ (n : ℝ) * t :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht0)
      have hm_le : (m : ℝ) ≤ ((n - ⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ) := by
        rw [Nat.cast_sub (floor_mul_le_self ht1 n)]
        calc
          (m : ℝ) = ((m : ℝ) / (1 - t)) * (1 - t) := (div_mul_cancel₀ _ h1t.ne').symm
          _ ≤ (N₀ : ℝ) * (1 - t) := mul_le_mul_of_nonneg_right hN₀.le h1t.le
          _ ≤ (n : ℝ) * (1 - t) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) h1t.le
          _ ≤ (n : ℝ) - (⌊(n : ℝ) * t⌋₊ : ℝ) := by linarith
      exact Nat.cast_le.mp hm_le
    have hratio :
        Tendsto (fun n : ℕ ↦ ((n - ⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - t)) := by
      refine (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_floor_mul_div_atTop ht0)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (floor_mul_le_self ht1 n), sub_div, div_self hn_ne]
    refine (hratio.smul (hu.comp hsub_top)).congr' ?_
    filter_upwards [hsub_top.eventually (eventually_ge_atTop 1)] with n hn
    have hk_ne : ((n - ⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul :
        (((n - ⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ) / (n : ℝ)) * ((n - ⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ)⁻¹ =
          (n : ℝ)⁻¹ := by field_simp [hk_ne]
    dsimp only [Function.comp]; rw [oneSidedCesaroMean_def, smul_smul, hmul]

/-- The set of one-sided Cesàro limits of sequences in $A \subseteq E$ is convex. -/
theorem convex_setOf_exists_oneSidedCesaroMean_tendsto
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) :
    Convex ℝ
      {p : E | ∃ u : ℕ → E, (∀ i, u i ∈ A) ∧ Tendsto (oneSidedCesaroMean u) atTop (𝓝 p)} := by
  rintro a ⟨u, huA, hu⟩ b ⟨v, hvA, hv⟩ s t hs ht hst
  have ht1 : t ≤ 1 := by linarith
  have hs_eq : s = 1 - t := by linarith
  refine ⟨sturmianInterleave t u v, sturmianInterleave_mem t huA hvA, ?_⟩
  rw [hs_eq]
  have hsum :
      oneSidedCesaroMean (sturmianInterleave t u v) =
        fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range (n - ⌊(n : ℝ) * t⌋₊), u j) +
            ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, v j) := by
    ext n; rw [oneSidedCesaroMean_def, sum_range_sturmianInterleave ht ht1, smul_add]
  rw [hsum]
  exact (tendsto_inv_smul_sum_range_sub_floor ht ht1 hu).add
    (tendsto_inv_smul_sum_range_floor ht hv)

/-- Every point of `convexHull ℝ A` is the one-sided Cesàro limit of a sequence in $A$. -/
theorem convexHull_subset_setOf_exists_oneSidedCesaroMean_tendsto
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) :
    convexHull ℝ A ⊆
      {p : E | ∃ u : ℕ → E, (∀ i, u i ∈ A) ∧ Tendsto (oneSidedCesaroMean u) atTop (𝓝 p)} := by
  refine convexHull_min (fun a ha ↦ ⟨fun _ ↦ a, fun _ ↦ ha, ?_⟩)
    (convex_setOf_exists_oneSidedCesaroMean_tendsto A)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (oneSidedCesaroMean_const a hn).symm

/-- Every point of `convexHull ℝ A` is the symmetric two-sided Cesàro limit of a sequence in $A$. -/
theorem convexHull_subset_setOf_exists_symmCesaroMean_tendsto
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) :
    convexHull ℝ A ⊆
      {p : E | ∃ u : ℤ → E, (∀ i, u i ∈ A) ∧ Tendsto (symmCesaroMean u) atTop (𝓝 p)} := by
  intro p hp
  obtain ⟨u, huA, hu⟩ := convexHull_subset_setOf_exists_oneSidedCesaroMean_tendsto A hp
  exact ⟨fun i : ℤ ↦ u i.natAbs, fun i ↦ huA i.natAbs,
    tendsto_symmCesaroMean_natAbs_of_tendsto_oneSidedCesaroMean hu⟩

/-- **Lemma IV.1 (`\label{Cesaro}`, One-Sided Form)**:
for compact convex $D \subseteq E$, continuous $q : E \to \mathbb{R}$ on $D$, and $M \ge \sup_D q$,
$p \in \widetilde{\mathrm{epi}}(q_*)$ iff $p$ is the one-sided Cesàro limit of a sequence
$u_i \in \widetilde{\mathrm{epi}}(q)$. -/
theorem mem_truncatedEpigraph_convexMinorant_iff_exists_cesaro_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) {p : E × ℝ} :
    p ∈ truncatedEpigraph D (convexMinorant D q) M ↔
      ∃ u : ℕ → E × ℝ,
        (∀ i, u i ∈ truncatedEpigraph D q M) ∧
          Tendsto (oneSidedCesaroMean u) atTop (𝓝 p) := by
  constructor
  · intro hp
    rw [truncatedEpigraph_convexMinorant_eq_convexHull hD hD_conv hq hM] at hp
    exact convexHull_subset_setOf_exists_oneSidedCesaroMean_tendsto (truncatedEpigraph D q M) hp
  · rintro ⟨u, huA, hu⟩
    refine (isClosed_truncatedEpigraph_convexMinorant M hD hD_conv hq).mem_of_tendsto hu ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [truncatedEpigraph_convexMinorant_eq_convexHull hD hD_conv hq hM]
    exact scaledMinkowskiSum_subset_convexHull hn
      (oneSidedCesaroMean_mem_scaledMinkowskiSum huA n)

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E]
    (u : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, u i = ∑ k ∈ Finset.range n, u (k + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' u 0 n 1, zero_add,
    ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]

/-- **Lemma IV.1 (`\label{Cesaro}`, 1-Indexed One-Sided Form)**:
for compact convex $D \subseteq E$, continuous $q : E \to \mathbb{R}$ on $D$, and $M \ge \sup_D q$,
$p \in \widetilde{\mathrm{epi}}(q_*)$ iff $p$ is the 1-indexed Cesàro limit
$\lim_{n \to \infty} \frac{1}{n} \sum_{i=1}^n u_i$ of a sequence
$u_i \in \widetilde{\mathrm{epi}}(q)$ ($i \ge 1$). -/
theorem mem_truncatedEpigraph_convexMinorant_iff_exists_cesaro_Icc_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) {p : E × ℝ} :
    p ∈ truncatedEpigraph D (convexMinorant D q) M ↔
      ∃ u : ℕ → E × ℝ,
        (∀ i ≥ 1, u i ∈ truncatedEpigraph D q M) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, u i) atTop (𝓝 p) := by
  rw [mem_truncatedEpigraph_convexMinorant_iff_exists_cesaro_tendsto hD hD_conv hq hM]
  constructor
  · rintro ⟨v, hv, hv_lim⟩
    refine ⟨fun i ↦ v (i - 1), fun i _ ↦ hv (i - 1), ?_⟩
    refine hv_lim.congr fun n ↦ ?_
    rw [oneSidedCesaroMean_def, sum_Icc_one_eq_sum_range_succ]
    simp only [Nat.add_sub_cancel]
  · rintro ⟨u, hu, hu_lim⟩
    refine ⟨fun k ↦ u (k + 1), fun k ↦ hu (k + 1) (by omega), ?_⟩
    refine hu_lim.congr fun n ↦ ?_
    rw [oneSidedCesaroMean_def, sum_Icc_one_eq_sum_range_succ]

/-- **Lemma IV.1 (`\label{Cesaro}`, Symmetric Two-Sided Form)**:
for compact convex $D \subseteq E$, continuous $q : E \to \mathbb{R}$ on $D$, and $M \ge \sup_D q$,
$p \in \widetilde{\mathrm{epi}}(q_*)$ iff $p$ is the symmetric two-sided Cesàro limit of a sequence
$u_i \in \widetilde{\mathrm{epi}}(q)$. -/
theorem mem_truncatedEpigraph_convexMinorant_iff_exists_symmCesaro_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) {p : E × ℝ} :
    p ∈ truncatedEpigraph D (convexMinorant D q) M ↔
      ∃ u : ℤ → E × ℝ,
        (∀ i, u i ∈ truncatedEpigraph D q M) ∧
          Tendsto (symmCesaroMean u) atTop (𝓝 p) := by
  constructor
  · intro hp
    rw [truncatedEpigraph_convexMinorant_eq_convexHull hD hD_conv hq hM] at hp
    exact convexHull_subset_setOf_exists_symmCesaroMean_tendsto (truncatedEpigraph D q M) hp
  · rintro ⟨u, huA, hu⟩
    refine (isClosed_truncatedEpigraph_convexMinorant M hD hD_conv hq).mem_of_tendsto hu
      (Eventually.of_forall fun N ↦ ?_)
    rw [truncatedEpigraph_convexMinorant_eq_convexHull hD hD_conv hq hM]
    exact symmCesaroMean_mem_convexHull huA N

/-! ### 3. Lemma IV.3 — Boundedness and Equicontinuity of Kernel-Weighted Combinations -/

/-- If `|a i| ≤ M` for all `i ∈ ℤ`, then `|symmCesaroMean a N| ≤ M`. -/
theorem abs_symmCesaroMean_seq_le {M : ℝ} {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M) (N : ℕ) :
    |symmCesaroMean a N| ≤ M := by
  have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  rw [symmCesaroMean_def, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    ((2 * N + 1 : ℕ) : ℝ)⁻¹ * |∑ i ∈ symmIcc N, a i|
      ≤ ((2 * N + 1 : ℕ) : ℝ)⁻¹ * ∑ _i ∈ symmIcc N, M :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ha i))
          (inv_nonneg.mpr hpos.le)
    _ = M := by rw [Finset.sum_const, card_symmIcc, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- If `|g i β| ≤ M` on `D`, then `|∑ i ∈ symmIcc N, kernelFinite α N i * g i β| ≤ M` on `D`. -/
theorem abs_sum_kernelFinite_mul_le {α M : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |g i β| ≤ M) (N : ℕ) {β : EuclideanSpace ℝ (Fin p)} (hβ : β ∈ D) :
    |∑ i ∈ symmIcc N, kernelFinite α N i * g i β| ≤ M := by
  calc
    |∑ i ∈ symmIcc N, kernelFinite α N i * g i β|
      ≤ ∑ i ∈ symmIcc N, kernelFinite α N i * M :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (kernelFinite_nonneg hα0 N i)]
          exact mul_le_mul_of_nonneg_left (hM i β hβ) (kernelFinite_nonneg hα0 N i))
    _ = M := by rw [← Finset.sum_mul, sum_kernelFinite hα0 N, one_mul]

/-- If `‖g i β‖ ≤ M` on `D` in `ℝ^s`, then
`‖∑ i ∈ symmIcc N, kernelFinite α N i • g i β‖ ≤ M` on `D`. -/
theorem norm_sum_kernelFinite_smul_le {α M : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s)}
    (hM : ∀ i : ℤ, ∀ β ∈ D, ‖g i β‖ ≤ M) (N : ℕ)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : β ∈ D) :
    ‖∑ i ∈ symmIcc N, kernelFinite α N i • g i β‖ ≤ M := by
  calc
    ‖∑ i ∈ symmIcc N, kernelFinite α N i • g i β‖
      ≤ ∑ i ∈ symmIcc N, kernelFinite α N i * M :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (kernelFinite_nonneg hα0 N i)]
          exact mul_le_mul_of_nonneg_left (hM i β hβ) (kernelFinite_nonneg hα0 N i))
    _ = M := by rw [← Finset.sum_mul, sum_kernelFinite hα0 N, one_mul]

/-- If `|g i β| ≤ M` on `D`, then `|symmCesaroMean (fun i ↦ g i β) N| ≤ M` on `D`. -/
theorem abs_symmCesaroMean_le {M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |g i β| ≤ M) (N : ℕ) {β : EuclideanSpace ℝ (Fin p)} (hβ : β ∈ D) :
    |symmCesaroMean (fun i ↦ g i β) N| ≤ M :=
  abs_symmCesaroMean_seq_le (fun i ↦ hM i β hβ) N

/-- Uniform equicontinuity on `D` of `N ↦ (β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i * g i β)`. -/
theorem uniformEquicontinuousOn_sum_kernelFinite_mul {α : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hg : UniformEquicontinuousOn g D) :
    UniformEquicontinuousOn
      (fun N : ℕ ↦ fun β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i * g i β) D := by
  rw [(Metric.uniformity_basis_dist.inf_principal (D ×ˢ D)).uniformEquicontinuousOn_iff
    Metric.uniformity_basis_dist] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hg ε hε
  refine ⟨δ, hδ, fun β₁ β₂ hβ N ↦ ?_⟩
  change dist (∑ i ∈ symmIcc N, kernelFinite α N i * g i β₁)
    (∑ i ∈ symmIcc N, kernelFinite α N i * g i β₂) < ε
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ symmIcc N, (kernelFinite α N i * g i β₁ - kernelFinite α N i * g i β₂)|
      ≤ ∑ i ∈ symmIcc N, |kernelFinite α N i * (g i β₁ - g i β₂)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub])
    _ < ∑ i ∈ symmIcc N, kernelFinite α N i * ε := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨0, zero_mem_symmIcc N, ?_⟩
        · rw [abs_mul, abs_of_nonneg (kernelFinite_nonneg hα0 N i)]
          have hi : |g i β₁ - g i β₂| < ε := by
            simpa only [Set.mem_ofPred_eq, Real.dist_eq] using H β₁ β₂ hβ i
          exact mul_le_mul_of_nonneg_left hi.le (kernelFinite_nonneg hα0 N i)
        · rw [abs_mul, kernelFinite_zero, abs_of_nonneg (kernelNormConst_nonneg hα0 N)]
          have h0 : |g 0 β₁ - g 0 β₂| < ε := by
            simpa only [Set.mem_ofPred_eq, Real.dist_eq] using H β₁ β₂ hβ 0
          exact mul_lt_mul_of_pos_left h0 (kernelNormConst_pos hα0 N)
    _ = ε := by rw [← Finset.sum_mul, sum_kernelFinite hα0 N, one_mul]

theorem equicontinuousOn_sum_kernelFinite_mul {α : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hg : UniformEquicontinuousOn g D) :
    EquicontinuousOn
      (fun N : ℕ ↦ fun β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i * g i β) D :=
  (uniformEquicontinuousOn_sum_kernelFinite_mul hα0 hg).equicontinuousOn

/-- Vector-valued uniform equicontinuity on `D` of
`N ↦ (β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i • g i β)` in `ℝ^s` for arbitrary `s : ℕ`. -/
theorem uniformEquicontinuousOn_sum_kernelFinite_smul {α : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {g : ℤ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin s)}
    (hg : UniformEquicontinuousOn g D) :
    UniformEquicontinuousOn
      (fun N : ℕ ↦ fun β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i • g i β) D := by
  rw [(Metric.uniformity_basis_dist.inf_principal (D ×ˢ D)).uniformEquicontinuousOn_iff
    Metric.uniformity_basis_dist] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hg ε hε
  refine ⟨δ, hδ, fun β₁ β₂ hβ N ↦ ?_⟩
  change dist (∑ i ∈ symmIcc N, kernelFinite α N i • g i β₁)
    (∑ i ∈ symmIcc N, kernelFinite α N i • g i β₂) < ε
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ symmIcc N, (kernelFinite α N i • g i β₁ - kernelFinite α N i • g i β₂)‖
      ≤ ∑ i ∈ symmIcc N, ‖kernelFinite α N i • (g i β₁ - g i β₂)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_sub])
    _ < ∑ i ∈ symmIcc N, kernelFinite α N i * ε := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨0, zero_mem_symmIcc N, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (kernelFinite_nonneg hα0 N i)]
          have hi : ‖g i β₁ - g i β₂‖ < ε := by
            simpa only [Set.mem_ofPred_eq, dist_eq_norm] using H β₁ β₂ hβ i
          exact mul_le_mul_of_nonneg_left hi.le (kernelFinite_nonneg hα0 N i)
        · rw [norm_smul, kernelFinite_zero, Real.norm_of_nonneg (kernelNormConst_nonneg hα0 N)]
          have h0 : ‖g 0 β₁ - g 0 β₂‖ < ε := by
            simpa only [Set.mem_ofPred_eq, dist_eq_norm] using H β₁ β₂ hβ 0
          exact mul_lt_mul_of_pos_left h0 (kernelNormConst_pos hα0 N)
    _ = ε := by rw [← Finset.sum_mul, sum_kernelFinite hα0 N, one_mul]

/-- Uniform equicontinuity on `D` of `N ↦ (β ↦ symmCesaroMean (fun i ↦ g i β) N)`. -/
theorem uniformEquicontinuousOn_symmCesaroMean
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hg : UniformEquicontinuousOn g D) :
    UniformEquicontinuousOn
      (fun N : ℕ ↦ fun β ↦ symmCesaroMean (fun i ↦ g i β) N) D := by
  rw [(Metric.uniformity_basis_dist.inf_principal (D ×ˢ D)).uniformEquicontinuousOn_iff
    Metric.uniformity_basis_dist] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hg ε hε
  refine ⟨δ, hδ, fun β₁ β₂ hβ N ↦ ?_⟩
  have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  change dist (symmCesaroMean (fun i ↦ g i β₁) N) (symmCesaroMean (fun i ↦ g i β₂) N) < ε
  rw [Real.dist_eq, symmCesaroMean_def, symmCesaroMean_def, smul_eq_mul, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), ← Finset.sum_sub_distrib]
  calc
    ((2 * N + 1 : ℕ) : ℝ)⁻¹ * |∑ i ∈ symmIcc N, (g i β₁ - g i β₂)|
      ≤ ((2 * N + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ symmIcc N, |g i β₁ - g i β₂| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ < ((2 * N + 1 : ℕ) : ℝ)⁻¹ * ∑ _i ∈ symmIcc N, ε :=
        mul_lt_mul_of_pos_left
          (Finset.sum_lt_sum_of_nonempty (symmIcc_nonempty N) fun i _ ↦
            by simpa only [Set.mem_ofPred_eq, Real.dist_eq] using H β₁ β₂ hβ i)
          (inv_pos.mpr hpos)
    _ = ε := by rw [Finset.sum_const, card_symmIcc, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

theorem equicontinuousOn_symmCesaroMean
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hg : UniformEquicontinuousOn g D) :
    EquicontinuousOn
      (fun N : ℕ ↦ fun β ↦ symmCesaroMean (fun i ↦ g i β) N) D :=
  (uniformEquicontinuousOn_symmCesaroMean hg).equicontinuousOn

private lemma uniformEquicontinuousOn_of_dist_le_paramModulus
    {E : Type*} [PseudoMetricSpace E] {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hf : HasUniformParameterModulus D f) (X : ℤ → EuclideanSpace ℝ (Fin d))
    {g : ℤ → EuclideanSpace ℝ (Fin p) → E}
    (hg : ∀ i β₁ β₂, dist (g i β₁) (g i β₂) ≤ dist (f β₁ (X i)) (f β₂ (X i))) :
    UniformEquicontinuousOn g D := by
  rw [(Metric.uniformity_basis_dist.inf_principal (D ×ˢ D)).uniformEquicontinuousOn_iff
    Metric.uniformity_basis_dist]
  rw [hasUniformParameterModulus_iff] at hf
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  exact ⟨δ, hδ, fun β₁ β₂ ⟨hdist, hβ₁, hβ₂⟩ i ↦
    (hg i β₁ β₂).trans_lt (H (X i) β₁ hβ₁ β₂ hβ₂ hdist)⟩

/-- Under `HasUniformParameterModulus D f`, `i ↦ (β ↦ errorVec f (X i) (Y i) β)` is uniformly
equicontinuous on `D` for arbitrary output dimension `s : ℕ`. -/
theorem uniformEquicontinuousOn_errorVec {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hf : HasUniformParameterModulus D f)
    (X : ℤ → EuclideanSpace ℝ (Fin d)) (Y : ℤ → EuclideanSpace ℝ (Fin s)) :
    UniformEquicontinuousOn (fun i : ℤ ↦ fun β ↦ errorVec f (X i) (Y i) β) D :=
  uniformEquicontinuousOn_of_dist_le_paramModulus hf X fun i β₁ β₂ ↦ by
    rw [errorVec_def, errorVec_def, dist_eq_norm,
      show (Y i - f β₁ (X i)) - (Y i - f β₂ (X i)) = -(f β₁ (X i) - f β₂ (X i)) by abel,
      norm_neg, ← dist_eq_norm]

/-- Under `HasUniformParameterModulus D f`, `i ↦ (β ↦ ‖errorVec f (X i) (Y i) β‖)` is uniformly
equicontinuous on `D` for arbitrary output dimension `s : ℕ`. -/
theorem uniformEquicontinuousOn_norm_errorVec {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hf : HasUniformParameterModulus D f)
    (X : ℤ → EuclideanSpace ℝ (Fin d)) (Y : ℤ → EuclideanSpace ℝ (Fin s)) :
    UniformEquicontinuousOn (fun i : ℤ ↦ fun β ↦ ‖errorVec f (X i) (Y i) β‖) D :=
  uniformEquicontinuousOn_of_dist_le_paramModulus hf X fun i β₁ β₂ ↦ by
    rw [Real.dist_eq]
    calc
      |‖errorVec f (X i) (Y i) β₁‖ - ‖errorVec f (X i) (Y i) β₂‖|
        ≤ ‖errorVec f (X i) (Y i) β₁ - errorVec f (X i) (Y i) β₂‖ := abs_norm_sub_norm_le _ _
      _ = dist (f β₁ (X i)) (f β₂ (X i)) := by
          rw [errorVec_def, errorVec_def,
            show (Y i - f β₁ (X i)) - (Y i - f β₂ (X i)) = -(f β₁ (X i) - f β₂ (X i)) by abel,
            norm_neg, ← dist_eq_norm]

/-- Under `HasUniformParameterModulus D f`, `i ↦ (β ↦ errorFun f (X i) (Y i) β)` is uniformly
equicontinuous on `D`. -/
theorem uniformEquicontinuousOn_errorFun {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)}
    (hf : HasUniformParameterModulus D f)
    (X : ℤ → EuclideanSpace ℝ (Fin d)) (Y : ℤ → ℝ) :
    UniformEquicontinuousOn
      (fun i : ℤ ↦ fun β ↦ errorFun (fun β x ↦ f β x 0) (X i) (Y i) β) D :=
  uniformEquicontinuousOn_of_dist_le_paramModulus hf X fun i β₁ β₂ ↦ by
    rw [Real.dist_eq, errorFun_apply, errorFun_apply,
      show (Y i - f β₁ (X i) 0) - (Y i - f β₂ (X i) 0) = -(f β₁ (X i) 0 - f β₂ (X i) 0) by ring,
      abs_neg]
    simpa only [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (f β₁ (X i) - f β₂ (X i)) 0

/-- **Lemma IV.3 (Boundedness and Equicontinuity of $\sum_{i=-N}^N K_N^\alpha(i) g_i(\cdot)$)**:
if `g` is uniformly bounded by `M` on `D` and uniformly equicontinuous on `D`, then for every
`α ≥ 0` the finite-width kernel-weighted and symmetric Cesàro families are uniformly bounded by
`M` and uniformly equicontinuous on `D`. -/
theorem lemma_4_3_bounded_and_equicontinuous {α M : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |g i β| ≤ M)
    (hg : UniformEquicontinuousOn g D) :
    (∀ N : ℕ, ∀ β ∈ D, |∑ i ∈ symmIcc N, kernelFinite α N i * g i β| ≤ M) ∧
      (∀ N : ℕ, ∀ β ∈ D, |symmCesaroMean (fun i ↦ g i β) N| ≤ M) ∧
      UniformEquicontinuousOn
        (fun N : ℕ ↦ fun β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i * g i β) D ∧
      EquicontinuousOn
        (fun N : ℕ ↦ fun β ↦ ∑ i ∈ symmIcc N, kernelFinite α N i * g i β) D ∧
      UniformEquicontinuousOn
        (fun N : ℕ ↦ fun β ↦ symmCesaroMean (fun i ↦ g i β) N) D ∧
      EquicontinuousOn
        (fun N : ℕ ↦ fun β ↦ symmCesaroMean (fun i ↦ g i β) N) D :=
  ⟨fun N _ hβ ↦ abs_sum_kernelFinite_mul_le hα0 hM N hβ,
    fun N _ hβ ↦ abs_symmCesaroMean_le hM N hβ,
    uniformEquicontinuousOn_sum_kernelFinite_mul hα0 hg,
    equicontinuousOn_sum_kernelFinite_mul hα0 hg,
    uniformEquicontinuousOn_symmCesaroMean hg,
    equicontinuousOn_symmCesaroMean hg⟩

end Papers.arxiv_2507_01044
