module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Wang, Guanghui Wang, Zhaojun Wang,
   Changliang Zou, "Power Enhancement of Permutation-Augmented Partial-Correlation Tests via
   Fixed-Row Permutations", arXiv:2506.02906 (v1), https://arxiv.org/abs/2506.02906. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02906.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Paired Designs, Target Row-Set Analysis, and Necessity of the Initial Shield

Formalization of Example 1 (Paired Designs), the target row-set analysis in Section 1.2, and
Appendix A.3 (Necessity of the Initial Shield), together with the fiber cardinality and uniform
probability bounds used in those derivations, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.02906».card_fixedRowSubgroup_eq`,
  `Papers.«arxiv-2506.02906».card_fixedRowFiber`,
  `Papers.«arxiv-2506.02906».uniformFixedRowLaw_real_fixedRowFiber`,
  `Papers.«arxiv-2506.02906».collinearityProb_ge_of_fiber_subset`: Cardinality and uniform
  fiber-probability bounds for $\mathcal{S}_{n \mid \mathcal{R}}$ and
  $\mathcal{S}_{n \mid \mathcal{R}, k \to j}$.
- `Papers.«arxiv-2506.02906».pairedDesignX`, `Papers.«arxiv-2506.02906».pairedDesignZ`: Paired
  design covariate vector $X \in \mathbb{R}^n$ and nuisance matrix $Z \in \mathbb{R}^{n \times p}$
  from Example 1.
- `Papers.«arxiv-2506.02906».example1_pairedDesign_swap_identity`,
  `Papers.«arxiv-2506.02906».example1_pairedDesign_mem_span_of_swap`,
  `Papers.«arxiv-2506.02906».example1_pairedDesign_mem_augSpace_of_swap`: Row-swap identity
  $X = P_\pi(Z_k - X) + Z_k$ for any permutation $\pi$ swapping rows $0$ and $k + 1$, and
  resulting membership in $\mathcal{C}(P_\pi X, Z_k, P_\pi Z_k)$ and
  $\mathcal{C}(P_\pi X, Z, P_\pi Z)$.
- `Papers.«arxiv-2506.02906».pairedDesignX_not_mem_colSpace`,
  `Papers.«arxiv-2506.02906».pairedTargetRowSet`,
  `Papers.«arxiv-2506.02906».pairedDesignZ_permRows_eq_of_mem_target`,
  `Papers.«arxiv-2506.02906».pairedDesign_mem_augSpace_target_iff`,
  `Papers.«arxiv-2506.02906».pairedDesign_target_collinearityProb`,
  `Papers.«arxiv-2506.02906».pairedDesign_target_augCollinearityProb`: Identifiability
  $X \notin \mathcal{C}(Z)$, invariance $P_{\pi \mid \mathcal{R}} Z = Z$ on the target row set,
  and exact collinearity probabilities.
- `Papers.«arxiv-2506.02906».appendixA3_single_last_row`,
  `Papers.«arxiv-2506.02906».appendixA3_single_middle_row`,
  `Papers.«arxiv-2506.02906».appendixA3_initial_shield_necessity`: Lower bounds $p/(n-1)$ and
  $(p-1)/(n-1)$ proving that fixing any single row in the target set fails to shield $X$ when
  $p \ge \alpha(n-1) + 1$.

## Source correspondence

- Section 1.1 (`exam:paired`), `pairedDesignX`, `pairedDesignZ`,
  `example1_pairedDesign_swap_identity`, `example1_pairedDesign_mem_span_of_swap`,
  `example1_pairedDesign_mem_augSpace_of_swap`.
- Section 1.2 (`sec:contribution`), `pairedDesignX_not_mem_colSpace`, `pairedTargetRowSet`,
  `pairedDesignZ_permRows_eq_of_mem_target`, `pairedDesign_mem_augSpace_target_iff`,
  `pairedDesign_target_collinearityProb`, `pairedDesign_target_augCollinearityProb`.
- Appendix A.3 (`sec:initial_shield`), `card_fixedRowSubgroup_eq`, `card_fixedRowFiber`,
  `uniformFixedRowLaw_real_fixedRowFiber`, `collinearityProb_ge_of_fiber_subset`,
  `appendixA3_single_last_row`, `appendixA3_single_middle_row`,
  `appendixA3_initial_shield_necessity`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2506_02906

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-! ### Fiber Cardinality and Uniform Measure Bounds -/

private theorem mem_fixedRowSubgroup_notMem_iff {n : ℕ} {R : Finset (Fin n)}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ fixedRowSubgroup R) (i : Fin n) :
    π i ∉ R ↔ i ∉ R := by
  rw [mem_fixedRowSubgroup_iff] at hπ
  refine ⟨fun hnot hiR ↦ hnot (by rwa [hπ i hiR]), fun hiR hπR ↦ hiR ?_⟩
  have hfix : π (π i) = π i := hπ (π i) hπR
  rwa [π.injective hfix] at hπR

private theorem symm_mem_fixedRowSubgroup {n : ℕ} {R : Finset (Fin n)}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ fixedRowSubgroup R) :
    π.symm ∈ fixedRowSubgroup R := by
  rw [mem_fixedRowSubgroup_iff] at hπ ⊢
  intro i hiR
  exact π.injective (by simp [hπ i hiR])

private def fixedRowSubgroupEquivCompl {n : ℕ} (R : Finset (Fin n)) :
    fixedRowSubgroup R ≃ Equiv.Perm {i : Fin n // i ∉ R} where
  toFun π :=
    { toFun := fun x ↦ ⟨π.1 x.1, (mem_fixedRowSubgroup_notMem_iff π.2 x.1).mpr x.2⟩
      invFun := fun x ↦
        ⟨π.1.symm x.1,
          (mem_fixedRowSubgroup_notMem_iff (symm_mem_fixedRowSubgroup π.2) x.1).mpr x.2⟩
      left_inv := fun x ↦ Subtype.ext (π.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (π.1.apply_symm_apply x.1) }
  invFun τ :=
    ⟨{ toFun := fun i ↦ if hi : i ∈ R then i else (τ ⟨i, hi⟩).1
       invFun := fun i ↦ if hi : i ∈ R then i else (τ.symm ⟨i, hi⟩).1
       left_inv := fun i ↦ by
         by_cases hi : i ∈ R
         · simp [hi]
         · simp only [hi, ↓reduceDIte]
           have hy : (τ ⟨i, hi⟩).1 ∉ R := (τ ⟨i, hi⟩).2
           simp [hy]
       right_inv := fun i ↦ by
         by_cases hi : i ∈ R
         · simp [hi]
         · simp only [hi, ↓reduceDIte]
           have hy : (τ.symm ⟨i, hi⟩).1 ∉ R := (τ.symm ⟨i, hi⟩).2
           simp [hy] },
     by
       rw [mem_fixedRowSubgroup_iff]
       intro i hi
       simp [hi]⟩
  left_inv π := by
    ext i
    by_cases hi : i ∈ R
    · simp [hi, mem_fixedRowSubgroup_iff.mp π.2 i hi]
    · simp [hi]
  right_inv τ := by
    ext x
    simp [x.2]

private def fixedRowFiberSubtypeEquiv {n : ℕ} (R : Finset (Fin n)) (k j : Fin n) :
    {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} ≃ fixedRowFiber R k j where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, (mem_fixedRowFiber_iff.mp y.2).1⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem matrixCol_mem_colSpace {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    matrixCol M j ∈ colSpace M := by
  rw [colSpace_def]
  exact Submodule.subset_span (Set.mem_range_self j)

public section

/-- Finiteness of each fixed-row fiber $\mathcal{S}_{n \mid \mathcal{R}, k \to j}$. -/
noncomputable instance instFintypeFixedRowFiber {n : ℕ} (R : Finset (Fin n)) (k j : Fin n) :
    Fintype (fixedRowFiber R k j) :=
  @Subtype.fintype _ _ (Classical.decPred _) _

/-- Cardinality of the fixed-row permutation subgroup:
$|\mathcal{S}_{n \mid \mathcal{R}}| = (n - |\mathcal{R}|)!$. -/
theorem card_fixedRowSubgroup_eq {n : ℕ} (R : Finset (Fin n)) :
    Fintype.card (fixedRowSubgroup R) = (n - R.card)! := by
  rw [Fintype.card_congr (fixedRowSubgroupEquivCompl R), Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Cardinality of each nonempty fixed-row fiber:
$|\mathcal{S}_{n \mid \mathcal{R}, k \to j}| = (n - |\mathcal{R}| - 1)!$ for
$k, j \notin \mathcal{R}$. -/
theorem card_fixedRowFiber {n : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    (hk : k ∉ R) (hj : j ∉ R) :
    Fintype.card (fixedRowFiber R k j) = (n - R.card - 1)! := by
  rw [Fintype.card_congr (fixedRowFiberEquiv hk hj), card_fixedRowSubgroup_eq,
    Finset.card_insert_of_notMem hk, Nat.sub_sub]

/-- Under $\pi \sim \mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})$, each fiber
$\mathcal{S}_{n \mid \mathcal{R}, k \to j}$ ($k, j \notin \mathcal{R}$) has probability
$1 / (n - |\mathcal{R}|)$. -/
theorem uniformFixedRowLaw_real_fixedRowFiber {n : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    (hk : k ∉ R) (hj : j ∉ R) :
    (uniformFixedRowLaw R).real {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} =
      1 / ((n - R.card : ℕ) : ℝ) := by
  classical
  have hlt : R.card < n := by
    have hsub : R ⊂ Finset.univ := ⟨Finset.subset_univ R, fun h ↦ hk (h (Finset.mem_univ k))⟩
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hsub
  have hcard_fiber :
      Fintype.card {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} = (n - R.card - 1)! := by
    rw [Fintype.card_congr (fixedRowFiberSubtypeEquiv R k j), card_fixedRowFiber hk hj]
  have hcount :
      Measure.count {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} =
        (Fintype.card {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} : ℝ≥0∞) := by
    let s : Finset (fixedRowSubgroup R) :=
      Finset.univ.filter fun π : fixedRowSubgroup R ↦ π.1 ∈ fixedRowFiber R k j
    have hs : {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} =
        (s : Set (fixedRowSubgroup R)) := by
      ext π
      simp [s]
    have hscard : s.card = Fintype.card {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} :=
      (Fintype.card_subtype _).symm
    conv_lhs => rw [hs]
    rw [Measure.count_apply_finset, hscard]
  have hmeas : (uniformFixedRowLaw R) {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} =
      ((Fintype.card (fixedRowSubgroup R) : ℝ≥0∞)⁻¹) *
        (Fintype.card {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j} : ℝ≥0∞) := by
    rw [uniformFixedRowLaw_def, smul_apply, smul_eq_mul, hcount]
  rw [Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hcard_fiber, card_fixedRowSubgroup_eq,
    ← Nat.mul_factorial_pred (by omega : n - R.card ≠ 0), Nat.cast_mul]
  have hpos1 : ((n - R.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos2 : (((n - R.card - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpos1, hpos2]

/-- If every permutation in $\mathcal{S}_{n \mid \mathcal{R}, k \to j}$ for $k \in S$ places $X$
inside $\mathcal{C}(Z, P_\pi Z)$, then the collinearity probability is at least
$|S| / (n - |\mathcal{R}|)$. -/
theorem collinearityProb_ge_of_fiber_subset {n p : ℕ} {R : Finset (Fin n)}
    {X : EuclideanSpace ℝ (Fin n)} {Z : Matrix (Fin n) (Fin p) ℝ}
    {S : Finset (Fin n)} {j : Fin n}
    (hS : ∀ k ∈ S, k ∉ R) (hj : j ∉ R)
    (hmem : ∀ k ∈ S, ∀ π ∈ fixedRowFiber R k j,
      X ∈ colSpace Z ⊔ colSpace (permRows π Z)) :
    (S.card : ℝ) / ((n - R.card : ℕ) : ℝ) ≤ collinearityProb R X Z := by
  let E : Fin n → Set (fixedRowSubgroup R) :=
    fun k ↦ {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R k j}
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint E := by
    intro k₁ _ k₂ _ hne
    change Disjoint (E k₁) (E k₂)
    rw [Set.disjoint_left]
    intro π h₁ h₂
    exact Set.disjoint_left.mp (fixedRowFiber_disjoint R hne) h₁ h₂
  have hsub : (⋃ k ∈ S, E k) ⊆
      {π : fixedRowSubgroup R | X ∈ colSpace Z ⊔ colSpace (permRows π.1 Z)} := by
    intro π hπ
    rcases Set.mem_iUnion₂.mp hπ with ⟨k, hkS, hkπ⟩
    exact hmem k hkS π.1 hkπ
  have hmono : (uniformFixedRowLaw R).real (⋃ k ∈ S, E k) ≤ collinearityProb R X Z := by
    rw [collinearityProb_def]
    exact measureReal_mono hsub
  rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)] at hmono
  have hsum : ∑ k ∈ S, (uniformFixedRowLaw R).real (E k) =
      (S.card : ℝ) / ((n - R.card : ℕ) : ℝ) := by
    have hterm : ∀ k ∈ S, (uniformFixedRowLaw R).real (E k) = 1 / ((n - R.card : ℕ) : ℝ) :=
      fun k hkS ↦ uniformFixedRowLaw_real_fixedRowFiber (hS k hkS) hj
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  linarith

/-! ### Example 1: Paired Designs -/

/-- Covariate vector $X = (1, 0_{1\times p}, 1, 0_{1\times(n-p-2)})^\top \in \mathbb{R}^n$ of
the paired design in Example 1 ($p + 2 \le n$). -/
noncomputable def pairedDesignX (n p : ℕ) (hn : p + 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if i = ⟨0, by omega⟩ ∨ i = ⟨p + 1, by omega⟩ then (1 : ℝ) else 0

theorem pairedDesignX_def (n p : ℕ) (hn : p + 2 ≤ n) :
    pairedDesignX n p hn =
      WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 ∨ i.1 = p + 1 then (1 : ℝ) else 0) := by
  ext i
  simp [pairedDesignX, Fin.ext_iff]

@[simp]
theorem pairedDesignX_apply (n p : ℕ) (hn : p + 2 ≤ n) (i : Fin n) :
    pairedDesignX n p hn i = if i.1 = 0 ∨ i.1 = p + 1 then (1 : ℝ) else 0 := by
  simp [pairedDesignX, Fin.ext_iff]

/-- Nuisance design matrix $Z \in \mathbb{R}^{n \times p}$ of the paired design in Example 1
($p + 2 \le n$), with rows $0_{1\times p}$, $I_p$, $1_{1\times p}$, and $0_{(n-p-2)\times p}$. -/
def pairedDesignZ (n p : ℕ) (hn : p + 2 ≤ n) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if i = ⟨j.1 + 1, by omega⟩ ∨ i = ⟨p + 1, by omega⟩ then (1 : ℝ) else 0

theorem pairedDesignZ_def (n p : ℕ) (hn : p + 2 ≤ n) :
    pairedDesignZ n p hn =
      Matrix.of fun i j ↦ if i.1 = j.1 + 1 ∨ i.1 = p + 1 then (1 : ℝ) else 0 := by
  ext i j
  simp [pairedDesignZ, Fin.ext_iff]

@[simp]
theorem pairedDesignZ_apply (n p : ℕ) (hn : p + 2 ≤ n) (i : Fin n) (j : Fin p) :
    pairedDesignZ n p hn i j = if i.1 = j.1 + 1 ∨ i.1 = p + 1 then (1 : ℝ) else 0 := by
  simp [pairedDesignZ, Fin.ext_iff]

private theorem pairedDesignX_apply_of_eq {n p : ℕ} (hn : p + 2 ≤ n) {i : Fin n}
    (h : i.1 = 0 ∨ i.1 = p + 1) : pairedDesignX n p hn i = 1 := by
  rw [pairedDesignX_apply]
  exact ite_eq_left_iff.mpr fun hn' ↦ False.elim (hn' h)

private theorem pairedDesignX_apply_of_ne {n p : ℕ} (hn : p + 2 ≤ n) {i : Fin n}
    (h0 : i.1 ≠ 0) (hp : i.1 ≠ p + 1) : pairedDesignX n p hn i = 0 := by
  rw [pairedDesignX_apply]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim h0 hp)

private theorem pairedDesignZ_apply_of_eq {n p : ℕ} (hn : p + 2 ≤ n) {i : Fin n} {j : Fin p}
    (h : i.1 = j.1 + 1 ∨ i.1 = p + 1) : pairedDesignZ n p hn i j = 1 := by
  rw [pairedDesignZ_apply]
  exact ite_eq_left_iff.mpr fun hn' ↦ False.elim (hn' h)

private theorem pairedDesignZ_apply_of_ne {n p : ℕ} (hn : p + 2 ≤ n) {i : Fin n} {j : Fin p}
    (hj : i.1 ≠ j.1 + 1) (hp : i.1 ≠ p + 1) : pairedDesignZ n p hn i j = 0 := by
  rw [pairedDesignZ_apply]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hj hp)

private theorem pairedDesignZ_sub_pairedDesignX_eq_zero {n p : ℕ} (hn : p + 2 ≤ n) (k : Fin p)
    {j : Fin n} (hj0 : j.1 ≠ 0) (hjk : j.1 ≠ k.1 + 1) :
    pairedDesignZ n p hn j k - pairedDesignX n p hn j = 0 := by
  by_cases hjp : j.1 = p + 1
  · rw [pairedDesignZ_apply_of_eq hn (Or.inr hjp), pairedDesignX_apply_of_eq hn (Or.inr hjp),
      sub_self]
  · rw [pairedDesignZ_apply_of_ne hn hjk hjp, pairedDesignX_apply_of_ne hn hj0 hjp, sub_self]

/-- Algebraic swap identity in Example 1: for any permutation $\pi$ swapping row $0$ and row
$k + 1$ ($\pi(0) = k + 1$ and $\pi(k + 1) = 0$), $X = P_\pi(Z_k - X) + Z_k$. -/
theorem example1_pairedDesign_swap_identity {n p : ℕ} (hn : p + 2 ≤ n) (k : Fin p)
    {π : Equiv.Perm (Fin n)}
    (h0 : π ⟨0, by omega⟩ = ⟨k.1 + 1, by omega⟩)
    (hk : π ⟨k.1 + 1, by omega⟩ = ⟨0, by omega⟩) :
    pairedDesignX n p hn =
      permVec π (matrixCol (pairedDesignZ n p hn) k - pairedDesignX n p hn) +
        matrixCol (pairedDesignZ n p hn) k := by
  let r₀ : Fin n := ⟨0, by omega⟩
  let rk : Fin n := ⟨k.1 + 1, by omega⟩
  have hklt : k.1 < p := k.isLt
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, permVec_apply, matrixCol_apply]
  by_cases hi0 : i = r₀
  · subst hi0
    have hπ0 : π r₀ = rk := h0
    rw [hπ0,
      pairedDesignX_apply_of_eq hn (Or.inl rfl),
      pairedDesignZ_apply_of_eq hn (Or.inl rfl),
      pairedDesignX_apply_of_ne hn (by dsimp [rk]; omega) (by dsimp [rk]; omega),
      pairedDesignZ_apply_of_ne hn (by dsimp [r₀]; omega) (by dsimp [r₀]; omega)]
    norm_num
  · by_cases hik : i = rk
    · subst hik
      have hπk : π rk = r₀ := hk
      rw [hπk,
        pairedDesignX_apply_of_ne hn (by dsimp [rk]; omega) (by dsimp [rk]; omega),
        pairedDesignZ_apply_of_ne hn (by dsimp [r₀]; omega) (by dsimp [r₀]; omega),
        pairedDesignX_apply_of_eq hn (Or.inl rfl),
        pairedDesignZ_apply_of_eq hn (Or.inl rfl)]
      norm_num
    · have hπ0 : (π i).1 ≠ 0 :=
        fun h ↦ hik (π.injective ((Fin.ext h).trans hk.symm))
      have hπk : (π i).1 ≠ k.1 + 1 :=
        fun h ↦ hi0 (π.injective ((Fin.ext h).trans h0.symm))
      have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hik' : i.1 ≠ k.1 + 1 := fun h ↦ hik (Fin.ext h)
      have h1 := pairedDesignZ_sub_pairedDesignX_eq_zero hn k hπ0 hπk
      have h2 := pairedDesignZ_sub_pairedDesignX_eq_zero hn k hi0' hik'
      linarith

/-- Consequence of the swap identity in Example 1: for any permutation $\pi$ swapping row $0$ and
row $k + 1$, $X \in \mathcal{C}(P_\pi X, Z_k, P_\pi Z_k)$. -/
theorem example1_pairedDesign_mem_span_of_swap {n p : ℕ} (hn : p + 2 ≤ n) (k : Fin p)
    {π : Equiv.Perm (Fin n)}
    (h0 : π ⟨0, by omega⟩ = ⟨k.1 + 1, by omega⟩)
    (hk : π ⟨k.1 + 1, by omega⟩ = ⟨0, by omega⟩) :
    pairedDesignX n p hn ∈
      (ℝ ∙ permVec π (pairedDesignX n p hn)) ⊔
        (ℝ ∙ matrixCol (pairedDesignZ n p hn) k) ⊔
        (ℝ ∙ permVec π (matrixCol (pairedDesignZ n p hn) k)) := by
  set X := pairedDesignX n p hn
  set Z := pairedDesignZ n p hn
  set S :=
    (ℝ ∙ permVec π X) ⊔ (ℝ ∙ matrixCol Z k) ⊔ (ℝ ∙ permVec π (matrixCol Z k))
  have hid : X = permVec π (matrixCol Z k - X) + matrixCol Z k :=
    example1_pairedDesign_swap_identity hn k h0 hk
  have h1 : permVec π (matrixCol Z k) ∈ S :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h2 : permVec π X ∈ S :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h3 : matrixCol Z k ∈ S :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hrhs : permVec π (matrixCol Z k - X) + matrixCol Z k ∈ S := by
    rw [permVec_sub]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) h3
  exact hid ▸ hrhs

/-- Augmented-space collinearity in Example 1: for any permutation $\pi$ swapping row $0$ and row
$k + 1$, $X \in \mathcal{C}(P_\pi X, Z, P_\pi Z)$. -/
theorem example1_pairedDesign_mem_augSpace_of_swap {n p : ℕ} (hn : p + 2 ≤ n) (k : Fin p)
    {π : Equiv.Perm (Fin n)}
    (h0 : π ⟨0, by omega⟩ = ⟨k.1 + 1, by omega⟩)
    (hk : π ⟨k.1 + 1, by omega⟩ = ⟨0, by omega⟩) :
    pairedDesignX n p hn ∈
      augSpace (permVec π (pairedDesignX n p hn))
        (pairedDesignZ n p hn) (permRows π (pairedDesignZ n p hn)) := by
  set X := pairedDesignX n p hn
  set Z := pairedDesignZ n p hn
  have hle :
      (ℝ ∙ permVec π X) ⊔ (ℝ ∙ matrixCol Z k) ⊔ (ℝ ∙ permVec π (matrixCol Z k)) ≤
        augSpace (permVec π X) Z (permRows π Z) := by
    rw [augSpace_def]
    refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) ?_
    · exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (matrixCol_mem_colSpace Z k)).trans
        (le_sup_right.trans le_sup_left)
    · rw [permVec_matrixCol]
      exact ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (matrixCol_mem_colSpace (permRows π Z) k)).trans le_sup_right
  exact hle (example1_pairedDesign_mem_span_of_swap hn k h0 hk)

/-! ### Section 2.2: Target Row-Set Analysis -/

private theorem pairedDesign_colSpace_apply_zero {n p : ℕ} (hn : p + 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ colSpace (pairedDesignZ n p hn)) :
    v ⟨0, by omega⟩ = 0 := by
  rw [colSpace_def] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨j, rfl⟩
    simp
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul c _ _ ha => simp [ha]

/-- In the paired design ($p + 2 \le n$), $X \notin \mathcal{C}(Z)$, so $\beta$ is identifiable. -/
theorem pairedDesignX_not_mem_colSpace {n p : ℕ} (hn : p + 2 ≤ n) :
    pairedDesignX n p hn ∉ colSpace (pairedDesignZ n p hn) := by
  intro hmem
  have h0 := pairedDesign_colSpace_apply_zero hn hmem
  simp at h0

/-- The target fixed-row set $\{2, \ldots, p+2\}$ (in $0$-indexed `Fin n`, $\{1, \ldots, p+1\}$)
for the paired design. -/
def pairedTargetRowSet (n p : ℕ) (hn : p + 2 ≤ n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 ≤ (⟨p + 1, by omega⟩ : Fin n).1

theorem pairedTargetRowSet_def (n p : ℕ) (hn : p + 2 ≤ n) :
    pairedTargetRowSet n p hn = Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 ≤ p + 1 := by
  rfl

@[simp]
theorem mem_pairedTargetRowSet_iff (n p : ℕ) (hn : p + 2 ≤ n) (i : Fin n) :
    i ∈ pairedTargetRowSet n p hn ↔ 1 ≤ i.1 ∧ i.1 ≤ p + 1 := by
  simp [pairedTargetRowSet]

private theorem card_filter_one_le_le {n m : ℕ} (hm : m + 1 ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 ≤ m).card = m := by
  let f : Fin m → Fin n := fun k ↦ ⟨k.1 + 1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    ext
    have := congrArg Fin.val hab
    dsimp [f] at this
    omega
  have himg : Finset.univ.image f = Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 ≤ m := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      dsimp [f]
      omega
    · rintro ⟨hi1, hi2⟩
      refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      ext
      dsimp [f]
      omega
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private theorem perm_val_eq_iff_val_eq {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : Fin n}
    (hπa : π a = b) (i : Fin n) :
    (π i).1 = b.1 ↔ i.1 = a.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : π i = b := Fin.ext h
    exact congrArg Fin.val (π.injective (h1.trans hπa.symm))
  · have h1 : i = a := Fin.ext h
    rw [h1, hπa]

/-- The target row set has cardinality $p + 1$. -/
theorem card_pairedTargetRowSet (n p : ℕ) (hn : p + 2 ≤ n) :
    (pairedTargetRowSet n p hn).card = p + 1 :=
  card_filter_one_le_le (by omega)

/-- Fixing $\mathcal{R} = \{1, \ldots, p+1\}$ leaves $Z$ completely invariant:
$P_{\pi \mid \mathcal{R}} Z = Z$ for every $\pi \in \mathcal{S}_{n \mid \mathcal{R}}$. -/
theorem pairedDesignZ_permRows_eq_of_mem_target {n p : ℕ} (hn : p + 2 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ fixedRowSubgroup (pairedTargetRowSet n p hn)) :
    permRows π (pairedDesignZ n p hn) = pairedDesignZ n p hn := by
  ext i j
  simp only [permRows_apply, pairedDesignZ_apply]
  by_cases hi : i ∈ pairedTargetRowSet n p hn
  · rw [mem_fixedRowSubgroup_iff.mp hπ i hi]
  · have hπi : π i ∉ pairedTargetRowSet n p hn :=
      (mem_fixedRowSubgroup_notMem_iff hπ i).mpr hi
    rw [mem_pairedTargetRowSet_iff] at hi hπi
    have hi_zero : ¬ (i.1 = j.1 + 1 ∨ i.1 = p + 1) := by omega
    have hπi_zero : ¬ ((π i).1 = j.1 + 1 ∨ (π i).1 = p + 1) := by omega
    simp [hi_zero, hπi_zero]

/-- For $\pi \in \mathcal{S}_{n \mid \mathcal{R}}$ with $\mathcal{R} = \{1, \ldots, p+1\}$,
$P_\pi X = X$ if and only if $\pi(0) = 0$. -/
theorem pairedDesign_permVec_eq_self_iff_of_mem_target {n p : ℕ} (hn : p + 2 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ fixedRowSubgroup (pairedTargetRowSet n p hn)) :
    permVec π (pairedDesignX n p hn) = pairedDesignX n p hn ↔
      π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  let r₀ : Fin n := ⟨0, by omega⟩
  let rlast : Fin n := ⟨p + 1, by omega⟩
  have hrlast_mem : rlast ∈ pairedTargetRowSet n p hn := by
    rw [mem_pairedTargetRowSet_iff]
    dsimp [rlast]
    omega
  have hπ_rlast : π rlast = rlast := mem_fixedRowSubgroup_iff.mp hπ rlast hrlast_mem
  refine ⟨fun heq ↦ ?_, fun hfix0 ↦ ?_⟩
  · have h0 := congrArg (fun v ↦ v r₀) heq
    simp only [permVec_apply, pairedDesignX_apply, r₀] at h0
    by_cases hcase : (π ⟨0, by omega⟩).1 = 0 ∨ (π ⟨0, by omega⟩).1 = p + 1
    · rcases hcase with h0' | hp'
      · exact Fin.ext h0'
      · exfalso
        have hπ0_eq : π r₀ = rlast := Fin.ext hp'
        have : r₀ = rlast := π.injective (hπ0_eq.trans hπ_rlast.symm)
        have := congrArg Fin.val this
        dsimp [r₀, rlast] at this
        omega
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcase h)] at h0
      norm_num at h0
  · ext i
    simp only [permVec_apply, pairedDesignX_apply]
    by_cases hi0 : i = r₀
    · rw [hi0, hfix0]
    · by_cases hilast : i = rlast
      · rw [hilast, hπ_rlast]
      · have hπi0 : π i ≠ r₀ := fun h ↦ hi0 (π.injective (h.trans hfix0.symm))
        have hπilast : π i ≠ rlast := fun h ↦ hilast (π.injective (h.trans hπ_rlast.symm))
        have h1 : ¬ ((π i).1 = 0 ∨ (π i).1 = p + 1) := by
          intro h
          rcases h with h' | h'
          · exact hπi0 (Fin.ext h')
          · exact hπilast (Fin.ext h')
        have h2 : ¬ (i.1 = 0 ∨ i.1 = p + 1) := by
          intro h
          rcases h with h' | h'
          · exact hi0 (Fin.ext h')
          · exact hilast (Fin.ext h')
        simp [h1, h2]

/-- On the target row set $\mathcal{R} = \{1, \ldots, p+1\}$, $X$ falls into
$\mathcal{C}(P_\pi X, Z, P_\pi Z)$ if and only if $P_\pi X = X$ (equivalently $\pi(0) = 0$). -/
theorem pairedDesign_mem_augSpace_target_iff {n p : ℕ} (hn : p + 2 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ fixedRowSubgroup (pairedTargetRowSet n p hn)) :
    pairedDesignX n p hn ∈
      augSpace (permVec π (pairedDesignX n p hn))
        (pairedDesignZ n p hn) (permRows π (pairedDesignZ n p hn)) ↔
      permVec π (pairedDesignX n p hn) = pairedDesignX n p hn := by
  let r₀ : Fin n := ⟨0, by omega⟩
  let rlast : Fin n := ⟨p + 1, by omega⟩
  have hZ : permRows π (pairedDesignZ n p hn) = pairedDesignZ n p hn :=
    pairedDesignZ_permRows_eq_of_mem_target hn hπ
  refine ⟨fun hmem ↦ ?_, fun heq ↦ ?_⟩
  · rw [augSpace_def, hZ, sup_assoc, sup_idem, Submodule.mem_sup] at hmem
    rcases hmem with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hv0 : v r₀ = 0 := pairedDesign_colSpace_apply_zero hn hv
    have heval := congrArg (fun w ↦ w r₀) huv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, permVec_apply, hv0, add_zero] at heval
    have hXr0 : pairedDesignX n p hn r₀ = 1 := by simp [r₀]
    rw [hXr0] at heval
    have hXπ0_ne : pairedDesignX n p hn (π r₀) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at heval
      norm_num at heval
    have hrlast_mem : rlast ∈ pairedTargetRowSet n p hn := by
      rw [mem_pairedTargetRowSet_iff]
      dsimp [rlast]
      omega
    have hπ_rlast : π rlast = rlast := mem_fixedRowSubgroup_iff.mp hπ rlast hrlast_mem
    simp only [pairedDesignX_apply] at hXπ0_ne
    by_cases hcase : (π r₀).1 = 0 ∨ (π r₀).1 = p + 1
    · rcases hcase with h0' | hp'
      · exact (pairedDesign_permVec_eq_self_iff_of_mem_target hn hπ).mpr (Fin.ext h0')
      · exfalso
        have hπ0_eq : π r₀ = rlast := Fin.ext hp'
        have : r₀ = rlast := π.injective (hπ0_eq.trans hπ_rlast.symm)
        have := congrArg Fin.val this
        dsimp [r₀, rlast] at this
        omega
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcase h)] at hXπ0_ne
      exact False.elim (hXπ0_ne rfl)
  · rw [augSpace_def, heq]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))

/-- Because $P_{\pi \mid \mathcal{R}} Z = Z$ and $X \notin \mathcal{C}(Z)$, the safety probability
$\Pr(X \in \mathcal{C}(Z, P_{\pi \mid \mathcal{R}} Z))$ vanishes identically on the target
row set $\mathcal{R}$. -/
theorem pairedDesign_target_collinearityProb (n p : ℕ) (hn : p + 2 ≤ n) :
    collinearityProb (pairedTargetRowSet n p hn)
      (pairedDesignX n p hn) (pairedDesignZ n p hn) = 0 := by
  rw [collinearityProb_def]
  have hempty :
      {π : fixedRowSubgroup (pairedTargetRowSet n p hn) |
        pairedDesignX n p hn ∈
          colSpace (pairedDesignZ n p hn) ⊔ colSpace (permRows π.1 (pairedDesignZ n p hn))} =
        ∅ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [pairedDesignZ_permRows_eq_of_mem_target hn π.2, sup_idem]
    exact pairedDesignX_not_mem_colSpace hn
  rw [hempty, measureReal_empty]

/-- On the target row set $\mathcal{R} = \{1, \ldots, p+1\}$, the augmented collinearity event
$X \in \mathcal{C}(P_{\pi \mid \mathcal{R}} X, Z, P_{\pi \mid \mathcal{R}} Z)$ occurs with
exact probability $1 / (n - p - 1)$. -/
theorem pairedDesign_target_augCollinearityProb (n p : ℕ) (hn : p + 2 ≤ n) :
    (uniformFixedRowLaw (pairedTargetRowSet n p hn)).real
      {π : fixedRowSubgroup (pairedTargetRowSet n p hn) |
        pairedDesignX n p hn ∈
          augSpace (permVec π.1 (pairedDesignX n p hn))
            (pairedDesignZ n p hn) (permRows π.1 (pairedDesignZ n p hn))} =
      1 / ((n : ℝ) - (p : ℝ) - 1) := by
  let R := pairedTargetRowSet n p hn
  let r₀ : Fin n := ⟨0, by omega⟩
  have hr0 : r₀ ∉ R := by
    rw [mem_pairedTargetRowSet_iff]
    dsimp [r₀]
    omega
  have hevent :
      {π : fixedRowSubgroup R |
        pairedDesignX n p hn ∈
          augSpace (permVec π.1 (pairedDesignX n p hn))
            (pairedDesignZ n p hn) (permRows π.1 (pairedDesignZ n p hn))} =
        {π : fixedRowSubgroup R | π.1 ∈ fixedRowFiber R r₀ r₀} := by
    ext π
    simp only [Set.mem_ofPred_eq, pairedDesign_mem_augSpace_target_iff hn π.2,
      pairedDesign_permVec_eq_self_iff_of_mem_target hn π.2, mem_fixedRowFiber_iff, π.2, true_and]
    rfl
  rw [hevent, uniformFixedRowLaw_real_fixedRowFiber hr0 hr0, card_pairedTargetRowSet]
  have hcast : ((n - (p + 1) : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast]

/-! ### Appendix A.3: Necessity of the Initial Shield -/

/-- Appendix A.3 (Case $\mathcal{R} = \{p+2\}$ in $1$-indexed notation, i.e., $\{p+1\}$ in
`Fin n`): fixing only the last active row yields
$\Pr(X \in \mathcal{C}(Z, P_{\pi \mid \mathcal{R}} Z)) \ge p / (n - 1)$. -/
theorem appendixA3_single_last_row {n p : ℕ} (hn : p + 2 ≤ n) :
    (p : ℝ) / ((n : ℝ) - 1) ≤
      collinearityProb ({⟨p + 1, by omega⟩} : Finset (Fin n))
        (pairedDesignX n p hn) (pairedDesignZ n p hn) := by
  let r_last : Fin n := ⟨p + 1, by omega⟩
  let r₀ : Fin n := ⟨0, by omega⟩
  let R : Finset (Fin n) := {r_last}
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.1 ∧ k.1 ≤ p
  have hr₀ : r₀ ∉ R := by
    simp only [R, Finset.mem_singleton, Fin.ext_iff, r₀, r_last]
    omega
  have hS : ∀ k ∈ S, k ∉ R := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [R, Finset.mem_singleton, Fin.ext_iff, r_last]
    omega
  have hScard : S.card = p := card_filter_one_le_le (by omega)
  have hmem : ∀ k ∈ S, ∀ π ∈ fixedRowFiber R k r₀,
      pairedDesignX n p hn ∈
        colSpace (pairedDesignZ n p hn) ⊔ colSpace (permRows π (pairedDesignZ n p hn)) := by
    intro k hkS π hπ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
    rw [mem_fixedRowFiber_iff, mem_fixedRowSubgroup_iff] at hπ
    have hπ_last : π r_last = r_last := hπ.1 r_last (Finset.mem_singleton_self r_last)
    have hπ_zero : π r₀ = k := hπ.2
    let jk : Fin p := ⟨k.1 - 1, by omega⟩
    have hcol : pairedDesignX n p hn = permVec π (matrixCol (pairedDesignZ n p hn) jk) := by
      ext i
      simp only [permVec_apply, matrixCol_apply]
      have hjk : jk.1 + 1 = k.1 := by dsimp [jk]; omega
      have hiff0 := perm_val_eq_iff_val_eq π hπ_zero i
      have hiffp := perm_val_eq_iff_val_eq π hπ_last i
      by_cases hi0 : i.1 = 0
      · rw [pairedDesignX_apply_of_eq hn (Or.inl hi0),
          pairedDesignZ_apply_of_eq hn (Or.inl ((hiff0.mpr hi0).trans hjk.symm))]
      · by_cases hip : i.1 = p + 1
        · rw [pairedDesignX_apply_of_eq hn (Or.inr hip),
            pairedDesignZ_apply_of_eq hn (Or.inr (hiffp.mpr hip))]
        · have hπi0 : (π i).1 ≠ jk.1 + 1 := by
            rw [hjk]
            exact fun h ↦ hi0 (hiff0.mp h)
          have hπip : (π i).1 ≠ p + 1 := fun h ↦ hip (hiffp.mp h)
          rw [pairedDesignX_apply_of_ne hn hi0 hip,
            pairedDesignZ_apply_of_ne hn hπi0 hπip]
    rw [hcol, permVec_matrixCol]
    exact Submodule.mem_sup_right (matrixCol_mem_colSpace (permRows π (pairedDesignZ n p hn)) jk)
  have hge := collinearityProb_ge_of_fiber_subset hS hr₀ hmem
  rw [hScard, Finset.card_singleton, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hge
  exact hge

/-- Appendix A.3 (Case $\mathcal{R} = \{j+1\}$ for $j \in \{1, \ldots, p\}$ in $1$-indexed
notation, i.e., $\{j + 1\}$ in `Fin n`): fixing any single interior row yields
$\Pr(X \in \mathcal{C}(Z, P_{\pi \mid \mathcal{R}} Z)) \ge (p - 1) / (n - 1)$. -/
theorem appendixA3_single_middle_row {n p : ℕ} (hn : p + 2 ≤ n) (j : Fin p) :
    ((p : ℝ) - 1) / ((n : ℝ) - 1) ≤
      collinearityProb ({⟨j.1 + 1, by omega⟩} : Finset (Fin n))
        (pairedDesignX n p hn) (pairedDesignZ n p hn) := by
  let r_mid : Fin n := ⟨j.1 + 1, by omega⟩
  let r₀ : Fin n := ⟨0, by omega⟩
  let R : Finset (Fin n) := {r_mid}
  let S₀ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.1 ∧ k.1 ≤ p
  let S : Finset (Fin n) := S₀.erase r_mid
  have hr₀ : r₀ ∉ R := by
    simp only [R, Finset.mem_singleton, Fin.ext_iff, r₀, r_mid]
    omega
  have hS : ∀ k ∈ S, k ∉ R := by
    intro k hk
    have hne : k ≠ r_mid := (Finset.mem_erase.mp hk).1
    simp only [R, Finset.mem_singleton]
    exact hne
  have hS₀card : S₀.card = p := card_filter_one_le_le (by omega)
  have hr_mid_mem : r_mid ∈ S₀ := by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, r_mid]
    omega
  have hScard : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem hr_mid_mem, hS₀card]
  have hmem : ∀ k ∈ S, ∀ π ∈ fixedRowFiber R k r₀,
      pairedDesignX n p hn ∈
        colSpace (pairedDesignZ n p hn) ⊔ colSpace (permRows π (pairedDesignZ n p hn)) := by
    intro k hkS π hπ
    rcases Finset.mem_erase.mp hkS with ⟨hk_ne, hkS₀⟩
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hkS₀
    rw [mem_fixedRowFiber_iff, mem_fixedRowSubgroup_iff] at hπ
    have hπ_mid : π r_mid = r_mid := hπ.1 r_mid (Finset.mem_singleton_self r_mid)
    have hπ_zero : π r₀ = k := hπ.2
    let jk : Fin p := ⟨k.1 - 1, by omega⟩
    have hjk : jk.1 + 1 = k.1 := by dsimp [jk]; omega
    have hk_ne_mid : k.1 ≠ j.1 + 1 := fun h ↦ hk_ne (Fin.ext h)
    have hcol : pairedDesignX n p hn =
        permVec π (matrixCol (pairedDesignZ n p hn) jk - matrixCol (pairedDesignZ n p hn) j) +
          matrixCol (pairedDesignZ n p hn) j := by
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, permVec_apply, matrixCol_apply]
      have hiff0 := perm_val_eq_iff_val_eq π hπ_zero i
      have hiffmid := perm_val_eq_iff_val_eq π hπ_mid i
      by_cases hi0 : i.1 = 0
      · have hπi0 : (π i).1 = k.1 := hiff0.mpr hi0
        rw [pairedDesignX_apply_of_eq hn (Or.inl hi0),
          pairedDesignZ_apply_of_eq hn (Or.inl (hπi0.trans hjk.symm)),
          pairedDesignZ_apply_of_ne hn (by omega) (by omega),
          pairedDesignZ_apply_of_ne hn (by omega) (by omega)]
        norm_num
      · by_cases himid : i.1 = j.1 + 1
        · have hπimid : (π i).1 = j.1 + 1 := hiffmid.mpr himid
          rw [pairedDesignX_apply_of_ne hn hi0 (by omega),
            pairedDesignZ_apply_of_ne hn (by omega) (by omega),
            pairedDesignZ_apply_of_eq hn (Or.inl hπimid),
            pairedDesignZ_apply_of_eq hn (Or.inl himid)]
          norm_num
        · have hπi0 : (π i).1 ≠ jk.1 + 1 := by
            rw [hjk]
            exact fun h ↦ hi0 (hiff0.mp h)
          have hπimid : (π i).1 ≠ j.1 + 1 := fun h ↦ himid (hiffmid.mp h)
          have hZdiff : pairedDesignZ n p hn (π i) jk - pairedDesignZ n p hn (π i) j = 0 := by
            by_cases hπip : (π i).1 = p + 1
            · rw [pairedDesignZ_apply_of_eq hn (Or.inr hπip),
                pairedDesignZ_apply_of_eq hn (Or.inr hπip), sub_self]
            · rw [pairedDesignZ_apply_of_ne hn hπi0 hπip,
                pairedDesignZ_apply_of_ne hn hπimid hπip, sub_self]
          rw [hZdiff, zero_add]
          by_cases hip : i.1 = p + 1
          · rw [pairedDesignX_apply_of_eq hn (Or.inr hip),
              pairedDesignZ_apply_of_eq hn (Or.inr hip)]
          · rw [pairedDesignX_apply_of_ne hn hi0 hip,
              pairedDesignZ_apply_of_ne hn himid hip]
    rw [hcol, permVec_sub, permVec_matrixCol, permVec_matrixCol]
    have h1 : matrixCol (permRows π (pairedDesignZ n p hn)) jk ∈
        colSpace (pairedDesignZ n p hn) ⊔ colSpace (permRows π (pairedDesignZ n p hn)) :=
      Submodule.mem_sup_right (matrixCol_mem_colSpace (permRows π (pairedDesignZ n p hn)) jk)
    have h2 : matrixCol (permRows π (pairedDesignZ n p hn)) j ∈
        colSpace (pairedDesignZ n p hn) ⊔ colSpace (permRows π (pairedDesignZ n p hn)) :=
      Submodule.mem_sup_right (matrixCol_mem_colSpace (permRows π (pairedDesignZ n p hn)) j)
    have h3 : matrixCol (pairedDesignZ n p hn) j ∈
        colSpace (pairedDesignZ n p hn) ⊔ colSpace (permRows π (pairedDesignZ n p hn)) :=
      Submodule.mem_sup_left (matrixCol_mem_colSpace (pairedDesignZ n p hn) j)
    exact Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) h3
  have hjlt : j.1 < p := j.isLt
  have hp1 : 1 ≤ p := by omega
  have hn1 : 1 ≤ n := by omega
  have hge := collinearityProb_ge_of_fiber_subset hS hr₀ hmem
  rw [hScard, Finset.card_singleton, Nat.cast_sub hp1, Nat.cast_sub hn1, Nat.cast_one] at hge
  exact hge

/-- Appendix A.3 summary: fixing any single row $r$ in the target row set
$\{2, \ldots, p+2\}$ forces $\Pr(X \in \mathcal{C}(Z, P_{\pi \mid \{r\}} Z)) \ge \alpha$
whenever $p \ge \alpha(n - 1) + 1$. -/
theorem appendixA3_initial_shield_necessity {n p : ℕ} (hn : p + 2 ≤ n)
    {r : Fin n} (hr : r ∈ pairedTargetRowSet n p hn) {α : ℝ}
    (hpα : α * ((n : ℝ) - 1) + 1 ≤ (p : ℝ)) :
    α ≤ collinearityProb ({r} : Finset (Fin n))
      (pairedDesignX n p hn) (pairedDesignZ n p hn) := by
  rw [mem_pairedTargetRowSet_iff] at hr
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  by_cases hlast : r.1 = p + 1
  · have hr_eq : r = ⟨p + 1, by omega⟩ := Fin.ext hlast
    rw [hr_eq]
    have hge := appendixA3_single_last_row hn
    have hα : α ≤ (p : ℝ) / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hn1]
      linarith
    exact hα.trans hge
  · let j : Fin p := ⟨r.1 - 1, by omega⟩
    have hr_eq : r = ⟨j.1 + 1, by omega⟩ := by
      ext
      dsimp [j]
      omega
    rw [hr_eq]
    have hge := appendixA3_single_middle_row hn j
    have hα : α ≤ ((p : ℝ) - 1) / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hn1]
      linarith
    exact hα.trans hge

end

end Papers.arxiv_2506_02906
