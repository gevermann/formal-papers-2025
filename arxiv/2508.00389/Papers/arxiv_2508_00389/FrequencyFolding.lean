module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Krishan Malhotra, Manisha Chhillar,
   Lalit Kumar Vashisht, "Discrete frames of non-uniform shifts in frequency domain",
   arXiv:2508.00389, https://arxiv.org/abs/2508.00389. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00389.FourierTransform

/-!
# Frequency-Domain Folding and Characterization Matrices (`arXiv:2508.00389v1`)

Establishes the `4N`-fold partition of $\Omega = [0, 1/2) \cup [N/2, (N+1)/2)$ into translates of
$[0, 1/(4N))$ (`omegaFoldPt`), the integral and almost-everywhere folding equivalences
(`integral_omegaSet_eq_sum_Ico`, `integral_omegaSet_eq_sum_Ioo`,
`ae_omegaSet_iff_forall_omegaFoldPt`, `ae_omegaSet_iff_forall_omegaFoldPt_Ioo`), and the Section 2
characterization vectors and matrix $\Upsilon_{j,m,k}$, $\mathbf{E}$, $\Psi_{j,m,k}$,
$\Gamma_{m,k}$, and $\mathscr{G}_{\mathbf{f}_{m,k}}$ (`lalitkv-2.tex` L483–559).

## Main declarations

- `Papers.arxiv_2508_00389.omegaFoldPt`, `Papers.arxiv_2508_00389.omegaFoldOffset`,
  `Papers.arxiv_2508_00389.foldUpperIdx`, `Papers.arxiv_2508_00389.foldLowerIdx`
- `Papers.arxiv_2508_00389.integral_omegaSet_eq_sum_Ico`,
  `Papers.arxiv_2508_00389.integral_omegaSet_eq_sum_Ioo`,
  `Papers.arxiv_2508_00389.ae_omegaSet_iff_forall_omegaFoldPt`,
  `Papers.arxiv_2508_00389.ae_omegaSet_iff_forall_omegaFoldPt_Ioo`
- `Papers.arxiv_2508_00389.upsilonVec`, `Papers.arxiv_2508_00389.phaseVec`,
  `Papers.arxiv_2508_00389.psiVec`, `Papers.arxiv_2508_00389.gammaMat`,
  `Papers.arxiv_2508_00389.gfVec`

## Source correspondence

- `lalitkv-2.tex` L395–397, L644–647, L758 (Integral and a.e. folding over `[0, 1/(4N))`):
  `omegaFoldPt`, `integral_omegaSet_eq_sum_Ico`, `ae_omegaSet_iff_forall_omegaFoldPt`
- `lalitkv-2.tex` L483–559:
  `upsilonVec`, `phaseVec`, `psiVec`, `gammaMat`, `gfVec`

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2508_00389

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Frobenius lp

/-! ### 1. `4N`-Fold Partition of $\Omega$ over $[0, 1/(4N))$ -/

/-- Translation offset for the `idx`-th subinterval of `Ω` (`g/(4N)` for `idx < 2N` and
`N/2 + (idx - 2N)/(4N)` for `2N ≤ idx < 4N`). -/
def omegaFoldOffset (N : ℕ) (idx : Fin (4 * N)) : ℝ :=
  if idx.1 < 2 * N then
    (idx.1 : ℝ) / (4 * (N : ℝ))
  else
    (N : ℝ) / 2 + ((idx.1 - 2 * N : ℕ) : ℝ) / (4 * (N : ℝ))

/-- The `4N` translated frequency evaluation points `x + g/(4N)` (`idx < 2N`) and
`x + N/2 + g/(4N)` (`2N ≤ idx < 4N`) partitioning `Ω` over `[0, 1/(4N))`. -/
def omegaFoldPt (N : ℕ) (x : ℝ) (idx : Fin (4 * N)) : ℝ :=
  if idx.1 < 2 * N then
    x + (idx.1 : ℝ) / (4 * (N : ℝ))
  else
    x + (N : ℝ) / 2 + ((idx.1 - 2 * N : ℕ) : ℝ) / (4 * (N : ℝ))

theorem omegaFoldPt_eq_add_offset (N : ℕ) (x : ℝ) (idx : Fin (4 * N)) :
    omegaFoldPt N x idx = x + omegaFoldOffset N idx := by
  simp only [omegaFoldPt, omegaFoldOffset]
  split_ifs <;> ring

theorem omegaFoldPt_of_lt {N : ℕ} (x : ℝ) {idx : Fin (4 * N)} (h : idx.1 < 2 * N) :
    omegaFoldPt N x idx = x + (idx.1 : ℝ) / (4 * (N : ℝ)) := by
  simp [omegaFoldPt, h]

theorem omegaFoldPt_of_ge {N : ℕ} (x : ℝ) {idx : Fin (4 * N)} (h : 2 * N ≤ idx.1) :
    omegaFoldPt N x idx = x + (N : ℝ) / 2 + ((idx.1 - 2 * N : ℕ) : ℝ) / (4 * (N : ℝ)) := by
  have hnot : ¬ idx.1 < 2 * N := not_lt.mpr h
  simp [omegaFoldPt, hnot]

/-- Upper block index `g ↦ g` in `Fin (4 * N)` (`g : Fin (2 * N)`). -/
def foldUpperIdx {N : ℕ} (g : Fin (2 * N)) : Fin (4 * N) :=
  ⟨g.1, by omega⟩

/-- Lower block index `g ↦ 2N + g` in `Fin (4 * N)` (`g : Fin (2 * N)`). -/
def foldLowerIdx {N : ℕ} (g : Fin (2 * N)) : Fin (4 * N) :=
  ⟨2 * N + g.1, by omega⟩

@[simp]
theorem omegaFoldPt_foldUpperIdx {N : ℕ} (x : ℝ) (g : Fin (2 * N)) :
    omegaFoldPt N x (foldUpperIdx g) = x + (g.1 : ℝ) / (4 * (N : ℝ)) :=
  omegaFoldPt_of_lt x g.2

@[simp]
theorem omegaFoldPt_foldLowerIdx {N : ℕ} (x : ℝ) (g : Fin (2 * N)) :
    omegaFoldPt N x (foldLowerIdx g) = x + (N : ℝ) / 2 + (g.1 : ℝ) / (4 * (N : ℝ)) := by
  rw [omegaFoldPt_of_ge x (by simp [foldLowerIdx])]
  simp [foldLowerIdx]

/-- Splitting a finite sum over `Fin (4 * N)` into the `v₁` (`foldUpperIdx`) and `v₂`
(`foldLowerIdx`) blocks of length `2N`. -/
theorem sum_fin_four_mul_eq_add {M : Type*} [AddCommMonoid M] {N : ℕ} (φ : Fin (4 * N) → M) :
    (∑ idx : Fin (4 * N), φ idx) =
      (∑ g : Fin (2 * N), φ (foldUpperIdx g)) + (∑ g : Fin (2 * N), φ (foldLowerIdx g)) := by
  let e : Fin (2 * N) ⊕ Fin (2 * N) ≃ Fin (4 * N) :=
    (finSumFinEquiv (m := 2 * N) (n := 2 * N)).trans (finCongr (by omega))
  rw [← e.sum_comp φ, Fintype.sum_sum_type]
  rfl

/-- Each translated interval `[0, 1/(4N)) + offset` lies inside `omegaSet N`. -/
theorem omegaFoldPt_mem_omegaSet {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ)))) (idx : Fin (4 * N)) :
    omegaFoldPt N x idx ∈ omegaSet N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hx0 : 0 ≤ x := hx.1
  have hhalf : (2 * (N : ℝ)) / (4 * (N : ℝ)) = 1 / 2 := by field_simp [hN0]; ring
  rw [omegaSet_def]
  by_cases hlt : idx.1 < 2 * N
  · rw [omegaFoldPt_of_lt x hlt]
    left
    refine ⟨by positivity, ?_⟩
    have hle : (idx.1 : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hlt
    calc x + (idx.1 : ℝ) / (4 * (N : ℝ))
        < 1 / (4 * (N : ℝ)) + (idx.1 : ℝ) / (4 * (N : ℝ)) := by linarith [hx.2]
      _ = ((idx.1 : ℝ) + 1) / (4 * (N : ℝ)) := by ring
      _ ≤ (2 * (N : ℝ)) / (4 * (N : ℝ)) := by gcongr
      _ = 1 / 2 := hhalf
  · have hge : 2 * N ≤ idx.1 := not_lt.mp hlt
    rw [omegaFoldPt_of_ge x hge]
    right
    have hnonneg : (0 : ℝ) ≤ x + ((idx.1 - 2 * N : ℕ) : ℝ) / (4 * (N : ℝ)) := by
      linarith [hx0, div_nonneg (Nat.cast_nonneg (idx.1 - 2 * N)) hNpos.le]
    refine ⟨by linarith, ?_⟩
    have hle : ((idx.1 - 2 * N : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      exact_mod_cast (by omega : idx.1 - 2 * N + 1 ≤ 2 * N)
    have hstep :
        x + ((idx.1 - 2 * N : ℕ) : ℝ) / (4 * (N : ℝ)) < 1 / 2 := by
      calc x + ((idx.1 - 2 * N : ℕ) : ℝ) / (4 * (N : ℝ))
          < 1 / (4 * (N : ℝ)) + ((idx.1 - 2 * N : ℕ) : ℝ) / (4 * (N : ℝ)) := by linarith [hx.2]
        _ = (((idx.1 - 2 * N : ℕ) : ℝ) + 1) / (4 * (N : ℝ)) := by ring
        _ ≤ (2 * (N : ℝ)) / (4 * (N : ℝ)) := by gcongr
        _ = 1 / 2 := hhalf
    linarith

/-- Every point of `omegaSet N` is represented as `omegaFoldPt N x idx` for some `idx : Fin (4 * N)`
and `x ∈ [0, 1/(4N))`. -/
theorem exists_omegaFoldPt_of_mem_omegaSet {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : y ∈ omegaSet N) :
    ∃ idx : Fin (4 * N), ∃ x ∈ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ))), omegaFoldPt N x idx = y := by
  have hNpos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  rw [omegaSet_def] at hy
  rcases hy with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
  · let g : ℕ := ⌊4 * (N : ℝ) * y⌋₊
    have hlt : 4 * (N : ℝ) * y < (2 * N : ℕ) := by push_cast; nlinarith
    have hg : g < 2 * N := (Nat.floor_lt (by positivity)).mpr hlt
    refine ⟨foldUpperIdx ⟨g, hg⟩, y - (g : ℝ) / (4 * (N : ℝ)), ?_, ?_⟩
    · have h1 : (g : ℝ) ≤ 4 * (N : ℝ) * y := Nat.floor_le (by positivity)
      have h2 : 4 * (N : ℝ) * y < (g : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨?_, ?_⟩
      · have : (g : ℝ) / (4 * (N : ℝ)) ≤ y := (div_le_iff₀ hNpos).mpr (by linarith)
        linarith
      · have : y < ((g : ℝ) + 1) / (4 * (N : ℝ)) := (lt_div_iff₀ hNpos).mpr (by linarith)
        linarith [show ((g : ℝ) + 1) / (4 * (N : ℝ)) =
          (g : ℝ) / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) by ring]
    · rw [omegaFoldPt_foldUpperIdx]; dsimp; ring
  · let y' : ℝ := y - (N : ℝ) / 2
    have hy'0 : 0 ≤ y' := by dsimp [y']; linarith
    have hy'1 : y' < 1 / 2 := by dsimp [y']; linarith
    let g : ℕ := ⌊4 * (N : ℝ) * y'⌋₊
    have hlt : 4 * (N : ℝ) * y' < (2 * N : ℕ) := by push_cast; nlinarith
    have hg : g < 2 * N := (Nat.floor_lt (by positivity)).mpr hlt
    refine ⟨foldLowerIdx ⟨g, hg⟩, y' - (g : ℝ) / (4 * (N : ℝ)), ?_, ?_⟩
    · have h1 : (g : ℝ) ≤ 4 * (N : ℝ) * y' := Nat.floor_le (by positivity)
      have h2 : 4 * (N : ℝ) * y' < (g : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨?_, ?_⟩
      · have : (g : ℝ) / (4 * (N : ℝ)) ≤ y' := (div_le_iff₀ hNpos).mpr (by linarith)
        linarith
      · have : y' < ((g : ℝ) + 1) / (4 * (N : ℝ)) := (lt_div_iff₀ hNpos).mpr (by linarith)
        linarith [show ((g : ℝ) + 1) / (4 * (N : ℝ)) =
          (g : ℝ) / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) by ring]
    · rw [omegaFoldPt_foldLowerIdx]; dsimp [y']; ring

/-- Almost-everywhere equivalence between `omegaSet N` and the `4N` folded subintervals over
`[0, 1/(4N))`. -/
theorem ae_omegaSet_iff_forall_omegaFoldPt {N : ℕ} (hN : 0 < N) (P : ℝ → Prop) :
    (∀ᵐ y ∂volume.restrict (omegaSet N), P y) ↔
      ∀ idx : Fin (4 * N),
        ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ)))), P (omegaFoldPt N x idx) := by
  refine ⟨fun h idx ↦ ?_, fun h ↦ ?_⟩
  · rw [ae_iff, Measure.restrict_apply' (measurableSet_omegaSet N)] at h
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ico]
    have hsub : {x : ℝ | ¬ P (omegaFoldPt N x idx)} ∩ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ))) ⊆
        (· + omegaFoldOffset N idx) ⁻¹' ({y : ℝ | ¬ P y} ∩ omegaSet N) := by
      rintro x ⟨hnP, hx⟩
      refine ⟨?_, ?_⟩
      · simpa only [Set.mem_preimage, Set.mem_ofPred, ← omegaFoldPt_eq_add_offset] using hnP
      · simpa only [Set.mem_preimage, ← omegaFoldPt_eq_add_offset] using
          omegaFoldPt_mem_omegaSet hN hx idx
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
    rw [measure_preimage_add_right, h]
  · rw [ae_iff, Measure.restrict_apply' (measurableSet_omegaSet N)]
    have hnull : ∀ idx : Fin (4 * N),
        volume ((· + (-omegaFoldOffset N idx)) ⁻¹'
          ({x : ℝ | ¬ P (omegaFoldPt N x idx)} ∩ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ))))) = 0 := by
      intro idx
      have hi := h idx
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hi
      rw [measure_preimage_add_right, hi]
    have hsub : {y : ℝ | ¬ P y} ∩ omegaSet N ⊆
        ⋃ idx : Fin (4 * N), (· + (-omegaFoldOffset N idx)) ⁻¹'
          ({x : ℝ | ¬ P (omegaFoldPt N x idx)} ∩ Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ)))) := by
      rintro y ⟨hnP, hy⟩
      obtain ⟨idx, x, hx, rfl⟩ := exists_omegaFoldPt_of_mem_omegaSet hN hy
      refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
      have heq : omegaFoldPt N x idx + (-omegaFoldOffset N idx) = x := by
        rw [omegaFoldPt_eq_add_offset]; ring
      simp only [Set.mem_preimage, heq]
      exact ⟨hnP, hx⟩
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (measure_iUnion_null hnull).le)

/-- Open-interval version of `ae_omegaSet_iff_forall_omegaFoldPt` on `(0, 1/(4N))`. -/
theorem ae_omegaSet_iff_forall_omegaFoldPt_Ioo {N : ℕ} (hN : 0 < N) (P : ℝ → Prop) :
    (∀ᵐ y ∂volume.restrict (omegaSet N), P y) ↔
      ∀ idx : Fin (4 * N),
        ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / (4 * (N : ℝ)))), P (omegaFoldPt N x idx) := by
  rw [ae_omegaSet_iff_forall_omegaFoldPt hN P]
  refine forall_congr' fun idx ↦ ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]

/-! ### 2. Integral Folding over `[0, 1/(4N))` and `(0, 1/(4N))` -/

private lemma setIntegral_Ico_half_eq_sum_shifts {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) (a : ℝ) {φ : ℝ → E}
    (hφ : IntegrableOn φ (Set.Ico a (a + 1 / 2)) volume) :
    (∫ x in Set.Ico a (a + 1 / 2), φ x) =
      ∑ g : Fin (2 * N),
        ∫ x in Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ))),
          φ (x + a + (g.1 : ℝ) / (4 * (N : ℝ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let δ : ℝ := 1 / (4 * (N : ℝ))
  have hδ : 0 ≤ δ := by positivity
  have h2Nδ : a + (2 * N : ℕ) * δ = a + 1 / 2 := by
    dsimp only [δ]; push_cast; field_simp [hN0]; ring
  have hIcc : IntegrableOn φ (Set.Icc a (a + 1 / 2)) volume :=
    (integrableOn_congr_set_ae Ico_ae_eq_Icc).mp hφ
  have hsub : ∀ k : ℕ, k ≤ 2 * N →
      IntegrableOn φ (Set.Icc a (a + (k : ℝ) * δ)) volume := by
    intro k hk
    refine hIcc.mono_set (Set.Icc_subset_Icc_right ?_)
    have hkδ : (k : ℝ) * δ ≤ (2 * N : ℕ) * δ := by gcongr
    linarith
  have hind : ∀ k : ℕ, k ≤ 2 * N →
      (∫ x in a..(a + (k : ℝ) * δ), φ x) =
        ∑ g ∈ Finset.range k, ∫ x in (0 : ℝ)..δ, φ (x + (a + (g : ℝ) * δ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ 2 * N := Nat.le_of_succ_le hk
      have hle1 : a ≤ a + (m : ℝ) * δ :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hδ)
      have hle2 : a + (m : ℝ) * δ ≤ a + ((m + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
      have hint1 : IntervalIntegrable φ volume a (a + (m : ℝ) * δ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hle1).mpr (hsub m hm)
      have hint2 : IntervalIntegrable φ volume (a + (m : ℝ) * δ) (a + ((m + 1 : ℕ) : ℝ) * δ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hle2).mpr
          ((hsub (m + 1) hk).mono_set (Set.Icc_subset_Icc_left hle1))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih hm,
        Finset.sum_range_succ]
      congr 1
      have hshift := intervalIntegral.integral_comp_add_right φ (a + (m : ℝ) * δ) (a := 0) (b := δ)
      simpa only [zero_add, show δ + (a + (m : ℝ) * δ) = a + ((m + 1 : ℕ) : ℝ) * δ by
        push_cast; ring] using hshift.symm
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← h2Nδ, hind (2 * N) le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [intervalIntegral.integral_of_le hδ, ← setIntegral_congr_set Ico_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
  dsimp only [δ]; ring_nf

/-- Folding formula over `omegaSet N`: any integral over `Ω` splits into the `4N` shifted
integrals over `[0, 1/(4N))`. -/
theorem integral_omegaSet_eq_sum_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 0 < N) {φ : ℝ → E} (hφ : IntegrableOn φ (omegaSet N) volume) :
    (∫ x in omegaSet N, φ x) =
      ∑ idx : Fin (4 * N),
        ∫ x in Set.Ico (0 : ℝ) (1 / (4 * (N : ℝ))), φ (omegaFoldPt N x idx) := by
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2))
      (Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h1 : IntegrableOn φ (Set.Ico (0 : ℝ) (1 / 2)) volume :=
    hφ.mono_set (by rw [omegaSet_def]; exact Set.subset_union_left)
  have h2 : IntegrableOn φ (Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)) volume :=
    hφ.mono_set (by rw [omegaSet_def]; exact Set.subset_union_right)
  rw [omegaSet_def, setIntegral_union hdisj measurableSet_Ico h1 h2]
  have h1' : IntegrableOn φ (Set.Ico (0 : ℝ) (0 + 1 / 2)) volume := by
    rwa [zero_add]
  have h2' : IntegrableOn φ (Set.Ico ((N : ℝ) / 2) ((N : ℝ) / 2 + 1 / 2)) volume := by
    rwa [show (N : ℝ) / 2 + 1 / 2 = ((N : ℝ) + 1) / 2 by ring]
  have ha0 := setIntegral_Ico_half_eq_sum_shifts hN 0 h1'
  have haN := setIntegral_Ico_half_eq_sum_shifts hN ((N : ℝ) / 2) h2'
  rw [zero_add] at ha0
  rw [show (N : ℝ) / 2 + 1 / 2 = ((N : ℝ) + 1) / 2 by ring] at haN
  rw [ha0, haN, sum_fin_four_mul_eq_add]
  congr 1
  · refine Finset.sum_congr rfl fun g _ ↦ setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
    simp [omegaFoldPt_foldUpperIdx]
  · refine Finset.sum_congr rfl fun g _ ↦ setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
    simp [omegaFoldPt_foldLowerIdx]

/-- Open-interval version of `integral_omegaSet_eq_sum_Ico` on `(0, 1/(4N))`. -/
theorem integral_omegaSet_eq_sum_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 0 < N) {φ : ℝ → E} (hφ : IntegrableOn φ (omegaSet N) volume) :
    (∫ x in omegaSet N, φ x) =
      ∑ idx : Fin (4 * N),
        ∫ x in Set.Ioo (0 : ℝ) (1 / (4 * (N : ℝ))), φ (omegaFoldPt N x idx) := by
  rw [integral_omegaSet_eq_sum_Ico hN hφ]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  exact setIntegral_congr_set Ioo_ae_eq_Ico.symm

/-! ### 3. Characterization Vectors and Matrix $\Gamma_{m,k}(x)$ -/

/-- Column vector $\Upsilon_{j,m,k}(x) \in \mathbb{C}^{4N}$ evaluating the `(m, k)` entry of
$\mathcal{F}(\mathbf{f}_j)$ across the `4N` folded frequency points `omegaFoldPt N x idx`. -/
def upsilonVec {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (j : Fin p) (m k : Fin n) (x : ℝ) :
    EuclideanSpace ℂ (Fin (4 * N)) :=
  WithLp.toLp 2 fun idx : Fin (4 * N) ↦
    (fourierEquiv hN hr (f j) : ℝ → Mat n) (omegaFoldPt N x idx) m k

@[simp]
theorem upsilonVec_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (j : Fin p) (m k : Fin n) (x : ℝ) (idx : Fin (4 * N)) :
    upsilonVec hN hr f j m k x idx =
      (fourierEquiv hN hr (f j) : ℝ → Mat n) (omegaFoldPt N x idx) m k := by rfl

/-- Phase vector $\mathbf{E}(x) = [\mathbf{E}_1(x); \mathbf{E}_1(x)] \in \mathbb{C}^{4N}$ with
entries $e^{4\pi i r (x + g/(4N))}$. -/
def phaseVec (N : ℕ) (r : ℤ) (x : ℝ) : EuclideanSpace ℂ (Fin (4 * N)) :=
  WithLp.toLp 2 fun idx : Fin (4 * N) ↦
    Complex.exp (4 * Real.pi * Complex.I * (r : ℂ) *
      (((x + ((idx.1 % (2 * N) : ℕ) : ℝ) / (4 * (N : ℝ))) : ℝ) : ℂ))

@[simp]
theorem phaseVec_apply (N : ℕ) (r : ℤ) (x : ℝ) (idx : Fin (4 * N)) :
    phaseVec N r x idx =
      Complex.exp (4 * Real.pi * Complex.I * (r : ℂ) *
        (((x + ((idx.1 % (2 * N) : ℕ) : ℝ) / (4 * (N : ℝ))) : ℝ) : ℂ)) := by rfl

/-- Modulated column vector $\Psi_{j,m,k}(x) = \mathbf{E}(x) \odot \Upsilon_{j,m,k}(x) \in
\mathbb{C}^{4N}$. -/
def psiVec {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (j : Fin p) (m k : Fin n) (x : ℝ) :
    EuclideanSpace ℂ (Fin (4 * N)) :=
  WithLp.toLp 2 fun idx : Fin (4 * N) ↦
    phaseVec N r x idx * upsilonVec hN hr f j m k x idx

@[simp]
theorem psiVec_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (j : Fin p) (m k : Fin n) (x : ℝ) (idx : Fin (4 * N)) :
    psiVec hN hr f j m k x idx = phaseVec N r x idx * upsilonVec hN hr f j m k x idx := by rfl

/-- The `4N × 2p` characterization matrix $\Gamma_{m,k}(x) =
[\Upsilon_{1,m,k}(x), \Psi_{1,m,k}(x), \dots, \Upsilon_{p,m,k}(x), \Psi_{p,m,k}(x)]$. -/
def gammaMat {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (m k : Fin n) (x : ℝ) :
    Matrix (Fin (4 * N)) (Fin (2 * p)) ℂ :=
  Matrix.of fun idx col ↦
    let j : Fin p := ⟨col.1 / 2, by omega⟩
    if col.1 % 2 = 0 then
      upsilonVec hN hr f j m k x idx
    else
      psiVec hN hr f j m k x idx

@[simp]
theorem gammaMat_even_col {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (m k : Fin n) (x : ℝ) (idx : Fin (4 * N)) (j : Fin p) :
    gammaMat hN hr f m k x idx ⟨2 * j.1, by omega⟩ = upsilonVec hN hr f j m k x idx := by
  simp [gammaMat]

@[simp]
theorem gammaMat_odd_col {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n p : ℕ}
    (f : Fin p → l2Matrix N r n) (m k : Fin n) (x : ℝ) (idx : Fin (4 * N)) (j : Fin p) :
    gammaMat hN hr f m k x idx ⟨2 * j.1 + 1, by omega⟩ = psiVec hN hr f j m k x idx := by
  have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
  have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
  simp [gammaMat, hmod, hdiv]

/-- Folded signal vector $\mathscr{G}_{\mathbf{g}_{m,k}}(x) \in \mathbb{C}^{4N}$ evaluating the
`(m, k)` entry of $\mathcal{F}(\mathbf{g})$ across `omegaFoldPt N x idx`. -/
def gfVec {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (g : l2Matrix N r n) (m k : Fin n) (x : ℝ) :
    EuclideanSpace ℂ (Fin (4 * N)) :=
  WithLp.toLp 2 fun idx : Fin (4 * N) ↦
    (fourierEquiv hN hr g : ℝ → Mat n) (omegaFoldPt N x idx) m k

@[simp]
theorem gfVec_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (g : l2Matrix N r n) (m k : Fin n) (x : ℝ) (idx : Fin (4 * N)) :
    gfVec hN hr g m k x idx =
      (fourierEquiv hN hr g : ℝ → Mat n) (omegaFoldPt N x idx) m k := by rfl

end Papers.arxiv_2508_00389
