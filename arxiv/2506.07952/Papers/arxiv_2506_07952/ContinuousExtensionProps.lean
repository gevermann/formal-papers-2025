module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.ContinuousExtension
public import Papers.arxiv_2506_07952.DCProgramming

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgradients, Convexity, and Lipschitz Bounds for Continuous Extensions (`arXiv:2506.07952`)

Formalization of `prop:LEproperties` items (d)–(g), `lem:SubgradBd`, continuity and lower
semicontinuity of Bach's continuous extension `f_↓`, the global DC decomposition identity for
`bachExt`, and a counterexample witnessing the missing row-stability hypothesis in
`prop:LEproperties` item (e) (`preliminaries.tex:185`) from George Orfanides, Tim Hoheisel, and
Marwa El Halabi, *Discrete and Continuous Difference of Submodular Minimization*
(`arXiv:2506.07952v1`).

## Main declarations

- **Subgradients & convexity (`prop:LEproperties` items (d)–(f))**:
  `Papers.arxiv_2506_07952.frobeniusPairing_thetaInv_bachSubgrad_le`,
  `Papers.arxiv_2506_07952.mem_subdifferential_bachExt_iff_posHom`,
  `Papers.arxiv_2506_07952.prop_LE_subgradient`,
  `Papers.arxiv_2506_07952.prop_LE_convex_iff`,
  `Papers.arxiv_2506_07952.prop_LE_sub`,
  `Papers.arxiv_2506_07952.bachExt_dcObjective_eq`.
- **Subgradient norm, Lipschitz bounds & regularity (`lem:SubgradBd`, item (g))**:
  `Papers.arxiv_2506_07952.IsUnitMarginalBound`,
  `Papers.arxiv_2506_07952.norm_bachSubgrad_le`,
  `Papers.arxiv_2506_07952.norm_bachSubgrad_le_of_monotone`,
  `Papers.arxiv_2506_07952.lem_SubgradBd`,
  `Papers.arxiv_2506_07952.prop_LE_lipschitz_monotone`,
  `Papers.arxiv_2506_07952.exists_unitMarginalBound`,
  `Papers.arxiv_2506_07952.continuousOn_bachExtReal_of_isSubmodularOn`,
  `Papers.arxiv_2506_07952.lowerSemicontinuous_bachExt_of_isSubmodularOn`.
- **Erratum 1 witness**:
  `Papers.arxiv_2506_07952.erratum_le_subgradient_nonRowStable_counterexample`.

## Source correspondence

- `preliminaries.tex` (`\label{prop:LEproperties}` items (d)–(g)) and
  `appendix-proofs.tex`: all declarations.

## Formalization Notes

- `preliminaries.tex:185` (`\label{prop:LEproperties}` item (e)): omits the hypothesis that `(p, q)`
  is row-stable; `prop_LE_subgradient` requires `IsRowStablePerm σ`, and
  `erratum_le_subgradient_nonRowStable_counterexample` constructs a counterexample with `n = 1`,
  `m = 3` (`k = 4`) when row-stability fails.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section SubgradientAndConvexity

/-- Core base-polyhedron inequality: for any normalized submodular `F`, any row-stable permutation
`σ`, and any `x : Fin n → Fin (m + 1)`,
`frobeniusPairing n m (thetaInv x) (bachSubgrad F σ) ≤ F x`. -/
theorem frobeniusPairing_thetaInv_bachSubgrad_le {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    (hF0 : F 0 = 0) (hFsub : IsSubmodularOn Set.univ F)
    {σ : Equiv.Perm (Fin (n * m))} (hσ : IsRowStablePerm σ) (x : Fin n → Fin (m + 1)) :
    frobeniusPairing n m (thetaInv x) (bachSubgrad F σ) ≤ F x := by
  rw [frobeniusPairing_apply, sum_matIdx_perm σ]
  have hterm : ∀ r : Fin (n * m),
      thetaInv x (matIdx (σ r)).1 (matIdx (σ r)).2 *
        bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2 ≤
      F (chainVec σ r.succ ⊓ x) - F (chainVec σ r.castSucc ⊓ x) := by
    intro r
    rw [bachSubgrad_apply_perm, thetaInv_apply, ← chainVec_castSucc_rowStable hσ r]
    set i := (matIdx (σ r)).1
    set u := chainVec σ r.castSucc
    set v := chainVec σ r.succ
    by_cases hlt : (u i : ℕ) < (x i : ℕ)
    · have hinf : u ⊓ (v ⊓ x) = u ⊓ x := by
        rw [← inf_assoc, inf_of_le_left (chainVec_monotone σ (Fin.castSucc_le_succ r))]
      have hsup : u ⊔ (v ⊓ x) = v := by
        ext k
        by_cases hki : k = i
        · subst hki
          have hv_val : (v i : ℕ) = (u i : ℕ) + 1 := by
            simp [u, v, chainVec_succ_val, show i = (matIdx (σ r)).1 from rfl]
          have hv_le : v i ≤ x i := Fin.le_def.2 (by rw [hv_val]; exact hlt)
          have huv : u i ≤ v i := chainVec_monotone σ (Fin.castSucc_le_succ r) i
          simp [min_eq_left hv_le, max_eq_right huv]
        · have huvk : v k = u k :=
            Fin.ext (by simp [u, v, chainVec_succ_val, show k ≠ (matIdx (σ r)).1 from hki])
          simp [huvk]
      have hsub := hFsub u (Set.mem_univ u) (v ⊓ x) (Set.mem_univ _)
      rw [hsup, hinf] at hsub
      simp only [hlt, ↓reduceIte, one_mul]
      linarith
    · have hvx : v ⊓ x = u ⊓ x := by
        ext k
        by_cases hki : k = i
        · subst hki
          have hxu : x i ≤ u i := Fin.le_def.2 (not_lt.1 hlt)
          have huv : u i ≤ v i := chainVec_monotone σ (Fin.castSucc_le_succ r) i
          simp [min_eq_right hxu, min_eq_right (hxu.trans huv)]
        · have huvk : v k = u k :=
            Fin.ext (by simp [u, v, chainVec_succ_val, show k ≠ (matIdx (σ r)).1 from hki])
          simp [huvk]
      simp only [hlt, ↓reduceIte, zero_mul, hvx, sub_self, le_refl]
  calc ∑ r : Fin (n * m),
        thetaInv x (matIdx (σ r)).1 (matIdx (σ r)).2 *
          bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2
      ≤ ∑ r : Fin (n * m), (F (chainVec σ r.succ ⊓ x) - F (chainVec σ r.castSucc ⊓ x)) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = F (chainVec σ (Fin.last (n * m)) ⊓ x) - F (chainVec σ 0 ⊓ x) :=
        sum_fin_sub_eq (fun r ↦ F (chainVec σ r ⊓ x))
    _ = F x := by
        have hmin0 : (0 : Fin n → Fin (m + 1)) ⊓ x = 0 := by
          ext i; exact min_eq_left (Fin.zero_le (x i))
        have hmaxm : (fun _ : Fin n ↦ Fin.last m) ⊓ x = x := by
          ext i; exact min_eq_right (Fin.le_last (x i))
        rw [chainVec_last, chainVec_zero, hmin0, hmaxm, hF0, sub_zero]

private lemma all_chain_dot_le_of_rowStable {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    (hF0 : F 0 = 0) (hFsub : IsSubmodularOn Set.univ F)
    {σ : Equiv.Perm (Fin (n * m))} (hσ : IsRowStablePerm σ)
    {X' : Matrix (Fin n) (Fin m) ℝ} (hX' : X' ∈ rowAntitoneMat n m) :
    frobeniusPairing n m X' (bachSubgrad F σ) ≤ bachExtReal F X' := by
  by_cases h0 : n * m = 0
  · have hempty : IsEmpty (Fin (n * m)) := ⟨fun r ↦ absurd r.isLt (by omega)⟩
    have huniv : (Finset.univ : Finset (Fin (n * m))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun r _ ↦ hempty.elim r
    have h1 : frobeniusPairing n m X' (bachSubgrad F σ) = 0 := by
      rw [frobeniusPairing_apply, sum_matIdx_perm σ, huniv, Finset.sum_empty]
    have h2 : bachExtReal F X' = 0 := by rw [bachExtReal_def, huniv, Finset.sum_empty]
    rw [h1, h2]
  · set M := n * m - 1
    have hNM : n * m = M + 1 := by omega
    let τ := canonicalPerm X'
    have hτ : IsNonIncreasingPerm X' τ := isNonIncreasingPerm_canonicalPerm X'
    have hτ_stab : IsRowStablePerm τ := isRowStablePerm_canonicalPerm hX'
    let e : Fin (M + 1) ≃ Fin (n * m) := finCongr hNM.symm
    let e' : Fin (M + 2) ≃ Fin (n * m + 1) := finCongr (by omega)
    let b : Fin (M + 1) → ℝ := fun r ↦ matFlat X' (τ (e r))
    have hX'_entry : ∀ (i : Fin n) (j : Fin m),
        X' i j = (∑ k : Fin M, (b k.castSucc - b k.succ) *
          thetaInv (chainVec τ (e' k.succ.castSucc)) i j) + b (Fin.last M) := by
      intro i j
      let s : Fin (M + 1) := e.symm (τ.symm (finProdFinEquiv (i, j)))
      have hrs : τ (e s) = finProdFinEquiv (i, j) := by simp [s]
      have hflat : X' i j = b s := by
        simp only [b]; rw [hrs, matFlat_finProdFinEquiv]
      have hterm1 : ∀ k : Fin M,
          (b k.castSucc - b k.succ) * thetaInv (chainVec τ (e' k.succ.castSucc)) i j =
            if (s : ℕ) ≤ (k : ℕ) then b k.castSucc - b k.succ else 0 := fun k ↦ by
        have hmat : thetaInv (chainVec τ (e' k.succ.castSucc)) i j =
            matFlat (thetaInv (chainVec τ (e' k.succ.castSucc))) (τ (e s)) := by
          rw [hrs, matFlat_finProdFinEquiv]
        rw [hmat, matFlat_thetaInv_chainVec hτ_stab (e' k.succ.castSucc) (e s)]
        have he_s : ((e s : Fin (n * m)) : ℕ) = (s : ℕ) := rfl
        have he'_k : ((e' k.succ.castSucc : Fin (n * m + 1)) : ℕ) = (k : ℕ) + 1 := rfl
        simp only [he_s, he'_k, Nat.lt_succ_iff]
        split_ifs <;> simp
      simp_rw [hterm1]
      rw [sum_fin_sub_drop b s, hflat]; ring
    have hinner_decomp : frobeniusPairing n m X' (bachSubgrad F σ) =
        (∑ k : Fin M, (b k.castSucc - b k.succ) *
          frobeniusPairing n m (thetaInv (chainVec τ (e' k.succ.castSucc))) (bachSubgrad F σ)) +
        b (Fin.last M) * F (fun _ ↦ Fin.last m) := by
      rw [frobeniusPairing_apply]
      have hsum_ij : (∑ i : Fin n, ∑ j : Fin m, X' i j * bachSubgrad F σ i j) =
          (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin M, (b k.castSucc - b k.succ) *
            (thetaInv (chainVec τ (e' k.succ.castSucc)) i j * bachSubgrad F σ i j)) +
          b (Fin.last M) * (∑ i : Fin n, ∑ j : Fin m, 1 * bachSubgrad F σ i j) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hX'_entry i j, add_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        · ring
      have hswap : (∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin M, (b k.castSucc - b k.succ) *
            (thetaInv (chainVec τ (e' k.succ.castSucc)) i j * bachSubgrad F σ i j)) =
          ∑ k : Fin M, (b k.castSucc - b k.succ) *
            frobeniusPairing n m
              (thetaInv (chainVec τ (e' k.succ.castSucc))) (bachSubgrad F σ) := by
        have h1 : ∀ i : Fin n, (∑ j : Fin m, ∑ k : Fin M, (b k.castSucc - b k.succ) *
              (thetaInv (chainVec τ (e' k.succ.castSucc)) i j * bachSubgrad F σ i j)) =
            ∑ k : Fin M, ∑ j : Fin m, (b k.castSucc - b k.succ) *
              (thetaInv (chainVec τ (e' k.succ.castSucc)) i j * bachSubgrad F σ i j) :=
          fun i ↦ Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [frobeniusPairing_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have hall1 := frobeniusPairing_allOnes_bachSubgrad F σ
      rw [frobeniusPairing_apply] at hall1
      simp only [Matrix.of_apply] at hall1
      rw [hsum_ij, hswap, hall1, hF0, sub_zero]
    rw [hinner_decomp, bachExtReal_eq_abel_of_zero hNM hF0 X']
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
    have hw : 0 ≤ b k.castSucc - b k.succ :=
      sub_nonneg.2 (hτ (Fin.mk_le_mk.2 (Nat.le_succ _)))
    exact mul_le_mul_of_nonneg_left
      (frobeniusPairing_thetaInv_bachSubgrad_le hF0 hFsub hσ _) hw

/-- Positive-homogeneity characterization of the subdifferential `∂f_↓(X)` for normalized
`F`. -/
theorem mem_subdifferential_bachExt_iff_posHom {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (X Y : Matrix (Fin n) (Fin m) ℝ) :
    Y ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt F) X ↔
      X ∈ rowAntitoneMat n m ∧ frobeniusPairing n m X Y = bachExtReal F X ∧
        ∀ X' ∈ rowAntitoneMat n m, frobeniusPairing n m X' Y ≤ bachExtReal F X' := by
  constructor
  · intro hY
    have hX : X ∈ rowAntitoneMat n m := by
      rw [← bachExt_ne_top_iff F X]
      exact TauCeti.ne_top_of_mem_subdifferential _ hY
    classical
    have hiff := (TauCeti.mem_subdifferential_ite_iff (frobeniusPairing n m)
      (Ω := rowAntitoneMat n m) (u := bachExtReal F) hX (y := Y)).1 (by
        simpa [bachExt_def] using hY)
    simp only [map_sub, LinearMap.sub_apply] at hiff
    have h0 := hiff 0 (zero_mem_rowAntitoneMat n m)
    rw [map_zero, LinearMap.zero_apply, zero_sub, bachExtReal_zero] at h0
    have h2 := hiff ((2 : ℝ) • X) (hX.smul_nonneg (by norm_num))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    rw [bachExtReal_smul_nonneg_mat F X (by norm_num)] at h2
    have hXY : frobeniusPairing n m X Y = bachExtReal F X := by linarith
    refine ⟨hX, hXY, fun X' hX' ↦ ?_⟩
    have := hiff X' hX'
    linarith
  · rintro ⟨hX, hXY, hall⟩
    classical
    have hiff : ∀ X' ∈ rowAntitoneMat n m,
        bachExtReal F X + frobeniusPairing n m (X' - X) Y ≤ bachExtReal F X' := by
      intro X' hX'
      rw [map_sub, LinearMap.sub_apply, hXY]
      linarith [hall X' hX']
    simpa [bachExt_def] using (TauCeti.mem_subdifferential_ite_iff
      (frobeniusPairing n m) (Ω := rowAntitoneMat n m) (u := bachExtReal F) hX
      (y := Y)).2 hiff

/-- **Repaired subgradient formula (`prop:LEproperties` item (e))**: for normalized submodular
`F` and a **row-stable** non-increasing permutation `σ` of `X ∈ ℝ_↓^{n×m}`, `bachSubgrad F σ` is a
subgradient of `bachExt F` at `X`. -/
theorem prop_LE_subgradient {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0)
    (hFsub : IsSubmodularOn Set.univ F) {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ rowAntitoneMat n m) {σ : Equiv.Perm (Fin (n * m))}
    (hσ_dec : IsNonIncreasingPerm X σ) (hσ_stab : IsRowStablePerm σ) :
    bachSubgrad F σ ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt F) X :=
  (mem_subdifferential_bachExt_iff_posHom F X (bachSubgrad F σ)).2
    ⟨hX, frobeniusPairing_bachSubgrad_eq_bachExtReal F hσ_dec,
      fun _ hX' ↦ all_chain_dot_le_of_rowStable hF0 hFsub hσ_stab hX'⟩

private lemma thetaInv_midpoint_eq {n m : ℕ} (x y : Fin n → Fin (m + 1)) :
    (1 / 2 : ℝ) • thetaInv x + (1 / 2 : ℝ) • thetaInv y =
      (1 / 2 : ℝ) • thetaInv (x ⊔ y) + (1 / 2 : ℝ) • thetaInv (x ⊓ y) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, thetaInv_apply]
  rcases le_total (x i) (y i) with hxy | hyx
  · simp only [Pi.sup_apply, Pi.inf_apply, max_eq_right hxy, min_eq_left hxy]
    by_cases h1 : (j : ℕ) < (x i : ℕ) <;> by_cases h2 : (j : ℕ) < (y i : ℕ) <;>
      simp [h1, h2]
  · simp only [Pi.sup_apply, Pi.inf_apply, max_eq_left hyx, min_eq_right hyx]

/-- **Convexity characterization (`prop:LEproperties` item (d))**: for normalized `F`,
`bachExtReal F` is convex on `ℝ_↓^{n×m}` iff `F` is submodular. -/
theorem prop_LE_convex_iff {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0) :
    ConvexOn ℝ (rowAntitoneMat n m) (bachExtReal F) ↔ IsSubmodularOn Set.univ F := by
  constructor
  · intro hconv x _ y _
    let U := thetaInv (x ⊓ y)
    let V := thetaInv (x ⊔ y)
    have hU : U ∈ rowAntitoneBinMat n m := thetaInv_mem_rowAntitoneBinMat (x ⊓ y)
    have hV : V ∈ rowAntitoneBinMat n m := thetaInv_mem_rowAntitoneBinMat (x ⊔ y)
    have hUV : ∀ i j, U i j ≤ V i j := thetaInv_le_iff.2 inf_le_sup
    obtain ⟨σ, hσU, hσV, _⟩ := exists_common_rowStable_perm_of_le hU hV hUV
    have hσM : IsNonIncreasingPerm ((1 / 2 : ℝ) • V + (1 / 2 : ℝ) • U) σ :=
      isNonIncreasingPerm_add (isNonIncreasingPerm_smul_nonneg hσV (by norm_num))
        (isNonIncreasingPerm_smul_nonneg hσU (by norm_num))
    have hmid_val : bachExtReal F ((1 / 2 : ℝ) • V + (1 / 2 : ℝ) • U) =
        (1 / 2 : ℝ) * F (x ⊔ y) + (1 / 2 : ℝ) * F (x ⊓ y) := by
      rw [← bachExtReal_eq_sum_of_perm F hσM]
      have hlin : ∑ r : Fin (n * m),
          matFlat ((1 / 2 : ℝ) • V + (1 / 2 : ℝ) • U) (σ r) *
            (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) =
          (1 / 2 : ℝ) * (∑ r : Fin (n * m), matFlat V (σ r) *
            (F (chainVec σ r.succ) - F (chainVec σ r.castSucc))) +
          (1 / 2 : ℝ) * (∑ r : Fin (n * m), matFlat U (σ r) *
            (F (chainVec σ r.succ) - F (chainVec σ r.castSucc))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [matFlat_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hlin, bachExtReal_eq_sum_of_perm F hσV, bachExtReal_eq_sum_of_perm F hσU,
        bachExtReal_thetaInv hF0 (x ⊔ y), bachExtReal_thetaInv hF0 (x ⊓ y)]
    have hineq := hconv.2
      (rowAntitoneUnitMat_subset_rowAntitoneMat n m
        (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat x)))
      (rowAntitoneUnitMat_subset_rowAntitoneMat n m
        (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat y)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hineq
    rw [thetaInv_midpoint_eq x y, hmid_val, bachExtReal_thetaInv hF0 x,
      bachExtReal_thetaInv hF0 y] at hineq
    linarith
  · intro hFsub
    refine ⟨convex_rowAntitoneMat n m, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
    set X := a • X₁ + b • X₂
    have hX : X ∈ rowAntitoneMat n m := (convex_rowAntitoneMat n m) hX₁ hX₂ ha hb hab
    set Y := bachSubgrad F (canonicalPerm X)
    have hY := prop_LE_subgradient hF0 hFsub hX (isNonIncreasingPerm_canonicalPerm X)
      (isRowStablePerm_canonicalPerm hX)
    obtain ⟨_, heq, hall⟩ := (mem_subdifferential_bachExt_iff_posHom F X Y).1 hY
    have h1 := hall X₁ hX₁
    have h2 := hall X₂ hX₂
    have hlin : frobeniusPairing n m X Y =
        a * frobeniusPairing n m X₁ Y + b * frobeniusPairing n m X₂ Y := by
      simp only [X, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← heq, hlin]
    simp only [smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **Difference formula (`prop:LEproperties` item (f))**: if `F = G - H`, then `f_↓ = g_↓ - h_↓`
on real extensions. -/
theorem prop_LE_sub {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ} (hEq : ∀ x, F x = G x - H x)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExtReal F X = bachExtReal G X - bachExtReal H X := by
  have hfn : F = fun x ↦ G x - H x := funext hEq
  rw [hfn]
  exact bachExtReal_sub G H X

/-- Global DC identity `bachExt F = dcObjective (bachExt G) (bachExt H)` when `F = G - H`. -/
theorem bachExt_dcObjective_eq {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hEq : ∀ x, F x = G x - H x) (X : Matrix (Fin n) (Fin m) ℝ) :
    bachExt F X = dcObjective (bachExt G) (bachExt H) X := by
  by_cases hX : X ∈ rowAntitoneMat n m
  · rw [bachExt_of_mem F hX, dcObjective_of_ne_top (by simp [hX]),
      bachExt_of_mem G hX, bachExt_of_mem H hX, ← EReal.coe_sub, prop_LE_sub hEq X]
  · rw [bachExt_of_notMem F hX, dcObjective_eq_top_of_eq_top (bachExt_of_notMem G hX)]

end SubgradientAndConvexity

section LipschitzBounds

/-- Predicate that `B ≥ 0` bounds all unit-step marginal differences `|F(x + e_i) - F(x)|`
on `[0:m]^n`. -/
def IsUnitMarginalBound {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (x : Fin n → Fin (m + 1)) (i : Fin n) (hx : (x i : ℕ) + 1 < m + 1),
    |F (Function.update x i ⟨(x i : ℕ) + 1, hx⟩) - F x| ≤ B

theorem isUnitMarginalBound_def {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (B : ℝ) :
    IsUnitMarginalBound F B =
      (0 ≤ B ∧ ∀ (x : Fin n → Fin (m + 1)) (i : Fin n) (hx : (x i : ℕ) + 1 < m + 1),
        |F (Function.update x i ⟨(x i : ℕ) + 1, hx⟩) - F x| ≤ B) := rfl

private lemma chainVec_succ_eq_update {n m : ℕ} (σ : Equiv.Perm (Fin (n * m)))
    (r : Fin (n * m)) :
    let i := (matIdx (σ r)).1
    ∃ hlt : (chainVec σ r.castSucc i : ℕ) + 1 < m + 1,
      chainVec σ r.succ =
        Function.update (chainVec σ r.castSucc) i ⟨(chainVec σ r.castSucc i : ℕ) + 1, hlt⟩ := by
  intro i
  have heq_val : (chainVec σ r.succ i : ℕ) = (chainVec σ r.castSucc i : ℕ) + 1 := by
    simp [chainVec_succ_val, show i = (matIdx (σ r)).1 from rfl]
  have hlt : (chainVec σ r.castSucc i : ℕ) + 1 < m + 1 := heq_val ▸ (chainVec σ r.succ i).isLt
  refine ⟨hlt, ?_⟩
  ext k
  by_cases hki : k = i
  · subst hki; rw [Function.update_self]; exact heq_val
  · rw [Function.update_of_ne hki]
    simp [chainVec_succ_val, show k ≠ (matIdx (σ r)).1 from hki]

open scoped Matrix Matrix.Norms.Frobenius in
/-- Frobenius norm bound on any subgradient matrix `bachSubgrad F σ`. -/
theorem norm_bachSubgrad_le {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} {B : ℝ}
    (hB : IsUnitMarginalBound F B) (σ : Equiv.Perm (Fin (n * m))) :
    ‖bachSubgrad F σ‖ ≤ √((n * m : ℕ) : ℝ) * B := by
  have hsq : ‖bachSubgrad F σ‖ ^ 2 ≤ ((n * m : ℕ) : ℝ) * B ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hrpow : ∀ i : Fin n, ∀ j : Fin m,
        ‖bachSubgrad F σ i j‖ ^ (2 : ℝ) = bachSubgrad F σ i j * bachSubgrad F σ i j :=
      fun i j ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hrpow]
    rw [sum_matIdx_perm σ]
    have hterm : ∀ r : Fin (n * m),
        bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2 *
          bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2 ≤ B ^ 2 := fun r ↦ by
      rw [bachSubgrad_apply_perm]
      obtain ⟨hlt, hupd⟩ := chainVec_succ_eq_update σ r
      have hstep : |F (chainVec σ r.succ) - F (chainVec σ r.castSucc)| ≤ B := by
        rw [hupd]; exact hB.2 _ _ hlt
      have hsq_step : (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) ^ 2 ≤ B ^ 2 := by
        nlinarith [abs_nonneg (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)),
          sq_abs (F (chainVec σ r.succ) - F (chainVec σ r.castSucc))]
      linarith [sq (F (chainVec σ r.succ) - F (chainVec σ r.castSucc))]
    calc ∑ r : Fin (n * m),
          bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2 *
            bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2
        ≤ ∑ _r : Fin (n * m), B ^ 2 := Finset.sum_le_sum fun r _ ↦ hterm r
      _ = ((n * m : ℕ) : ℝ) * B ^ 2 := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB.1] at hsqrt
  exact hsqrt

open scoped Matrix Matrix.Norms.Frobenius in
/-- Frobenius norm bound on `bachSubgrad F σ` when `F` is normalized and non-decreasing. -/
theorem norm_bachSubgrad_le_of_monotone {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    (hF0 : F 0 = 0) (hFmono : Monotone F) (σ : Equiv.Perm (Fin (n * m))) :
    ‖bachSubgrad F σ‖ ≤ F (fun _ ↦ Fin.last m) := by
  have hnn : ∀ r : Fin (n * m), 0 ≤ F (chainVec σ r.succ) - F (chainVec σ r.castSucc) :=
    fun r ↦ sub_nonneg.2 (hFmono (chainVec_monotone σ (Fin.castSucc_le_succ r)))
  have hsq : ‖bachSubgrad F σ‖ ^ 2 ≤ (F (fun _ ↦ Fin.last m)) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hrpow : ∀ i : Fin n, ∀ j : Fin m,
        ‖bachSubgrad F σ i j‖ ^ (2 : ℝ) = bachSubgrad F σ i j * bachSubgrad F σ i j :=
      fun i j ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hrpow]
    rw [sum_matIdx_perm σ]
    have hsum_eq : ∑ r : Fin (n * m),
        (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) = F (fun _ ↦ Fin.last m) := by
      have h1 := frobeniusPairing_allOnes_bachSubgrad F σ
      rw [frobeniusPairing_apply, sum_matIdx_perm σ] at h1
      simp only [Matrix.of_apply, one_mul, bachSubgrad_apply_perm] at h1
      linarith
    have hle_sum_sq : ∀ (s : Finset (Fin (n * m))) (a : Fin (n * m) → ℝ),
        (∀ x ∈ s, 0 ≤ a x) → ∑ x ∈ s, a x * a x ≤ (∑ x ∈ s, a x) ^ 2 := by
      intro s a ha
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x t hx ih =>
        have hat : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy ↦ ha y (Finset.mem_cons_of_mem hy)
        have hax : 0 ≤ a x := ha x (Finset.mem_cons_self _ _)
        rw [Finset.sum_cons, Finset.sum_cons, add_sq]
        have iht := ih fun y hy ↦ ha y (Finset.mem_cons_of_mem hy)
        nlinarith [mul_nonneg hax hat]
    calc ∑ r : Fin (n * m),
          bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2 *
            bachSubgrad F σ (matIdx (σ r)).1 (matIdx (σ r)).2
        = ∑ r : Fin (n * m), (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) *
            (F (chainVec σ r.succ) - F (chainVec σ r.castSucc)) :=
          Finset.sum_congr rfl fun r _ ↦ by simp [bachSubgrad_apply_perm]
      _ ≤ (∑ r : Fin (n * m), (F (chainVec σ r.succ) - F (chainVec σ r.castSucc))) ^ 2 :=
          hle_sum_sq Finset.univ
            (fun r ↦ F (chainVec σ r.succ) - F (chainVec σ r.castSucc))
            fun r _ ↦ hnn r
      _ = (F (fun _ ↦ Fin.last m)) ^ 2 := by rw [hsum_eq]
  have hFm_nn : 0 ≤ F (fun _ ↦ Fin.last m) := by
    rw [← hF0]; exact hFmono (fun _ ↦ Fin.zero_le _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hFm_nn] at hsqrt

open scoped InnerProductSpace Matrix.Norms.Frobenius in
private lemma abs_frobeniusPairing_sub_le_norm {n m : ℕ} (X₁ X₂ Y : Matrix (Fin n) (Fin m) ℝ) :
    |frobeniusPairing n m X₁ Y - frobeniusPairing n m X₂ Y| ≤ ‖X₁ - X₂‖ * ‖Y‖ := by
  have hinner : frobeniusPairing n m X₁ Y - frobeniusPairing n m X₂ Y = ⟪X₁ - X₂, Y⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [frobeniusPairing_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hinner]
  exact abs_real_inner_le_norm (X₁ - X₂) Y

open scoped Matrix.Norms.Frobenius in
/-- **Lipschitz continuity on `ℝ_↓^{n×m}` (`prop:LEproperties` item (g), `lem:SubgradBd`)**:
if `F` is normalized submodular with step-marginal bound `B ≥ 0`, then `f_↓` is
`(√(nm) * B)`-Lipschitz on `rowAntitoneMat n m` with respect to the Frobenius norm. -/
theorem lem_SubgradBd {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0)
    (hFsub : IsSubmodularOn Set.univ F) {B : ℝ} (hB : IsUnitMarginalBound F B) :
    ∀ X₁ ∈ rowAntitoneMat n m, ∀ X₂ ∈ rowAntitoneMat n m,
      |bachExtReal F X₁ - bachExtReal F X₂| ≤ √((n * m : ℕ) : ℝ) * B * ‖X₁ - X₂‖ := by
  intro X₁ hX₁ X₂ hX₂
  let Y₁ := bachSubgrad F (canonicalPerm X₁)
  let Y₂ := bachSubgrad F (canonicalPerm X₂)
  have hY₁ := prop_LE_subgradient hF0 hFsub hX₁ (isNonIncreasingPerm_canonicalPerm X₁)
    (isRowStablePerm_canonicalPerm hX₁)
  have hY₂ := prop_LE_subgradient hF0 hFsub hX₂ (isNonIncreasingPerm_canonicalPerm X₂)
    (isRowStablePerm_canonicalPerm hX₂)
  obtain ⟨_, heq₁, hall₁⟩ := (mem_subdifferential_bachExt_iff_posHom F X₁ Y₁).1 hY₁
  obtain ⟨_, heq₂, hall₂⟩ := (mem_subdifferential_bachExt_iff_posHom F X₂ Y₂).1 hY₂
  have hcs₁ := abs_frobeniusPairing_sub_le_norm X₁ X₂ Y₁
  have hcs₂ := abs_frobeniusPairing_sub_le_norm X₂ X₁ Y₂
  have hn₁ := norm_bachSubgrad_le hB (canonicalPerm X₁)
  have hn₂ := norm_bachSubgrad_le hB (canonicalPerm X₂)
  have hdiff₁ : bachExtReal F X₁ - bachExtReal F X₂ ≤
      frobeniusPairing n m X₁ Y₁ - frobeniusPairing n m X₂ Y₁ := by
    rw [heq₁]; linarith [hall₁ X₂ hX₂]
  have hdiff₂ : bachExtReal F X₂ - bachExtReal F X₁ ≤
      frobeniusPairing n m X₂ Y₂ - frobeniusPairing n m X₁ Y₂ := by
    rw [heq₂]; linarith [hall₂ X₁ hX₁]
  have hub₁ : bachExtReal F X₁ - bachExtReal F X₂ ≤ √((n * m : ℕ) : ℝ) * B * ‖X₁ - X₂‖ := by
    calc bachExtReal F X₁ - bachExtReal F X₂
        ≤ |frobeniusPairing n m X₁ Y₁ - frobeniusPairing n m X₂ Y₁| := hdiff₁.trans (le_abs_self _)
      _ ≤ ‖X₁ - X₂‖ * ‖Y₁‖ := hcs₁
      _ ≤ ‖X₁ - X₂‖ * (√((n * m : ℕ) : ℝ) * B) := mul_le_mul_of_nonneg_left hn₁ (norm_nonneg _)
      _ = √((n * m : ℕ) : ℝ) * B * ‖X₁ - X₂‖ := mul_comm _ _
  have hub₂ : bachExtReal F X₂ - bachExtReal F X₁ ≤ √((n * m : ℕ) : ℝ) * B * ‖X₁ - X₂‖ := by
    calc bachExtReal F X₂ - bachExtReal F X₁
        ≤ |frobeniusPairing n m X₂ Y₂ - frobeniusPairing n m X₁ Y₂| := hdiff₂.trans (le_abs_self _)
      _ ≤ ‖X₂ - X₁‖ * ‖Y₂‖ := hcs₂
      _ = ‖X₁ - X₂‖ * ‖Y₂‖ := by rw [norm_sub_rev]
      _ ≤ ‖X₁ - X₂‖ * (√((n * m : ℕ) : ℝ) * B) := mul_le_mul_of_nonneg_left hn₂ (norm_nonneg _)
      _ = √((n * m : ℕ) : ℝ) * B * ‖X₁ - X₂‖ := mul_comm _ _
  exact abs_le.2 ⟨by linarith, hub₁⟩

open scoped Matrix.Norms.Frobenius in
/-- **Monotone Lipschitz bound (`prop:LEproperties` item (g), `lem:SubgradBd`)**: if `F` is
normalized, submodular, and non-decreasing, then `f_↓` is `F((m, ..., m))`-Lipschitz on
`rowAntitoneMat n m`. -/
theorem prop_LE_lipschitz_monotone {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} (hF0 : F 0 = 0)
    (hFsub : IsSubmodularOn Set.univ F) (hFmono : Monotone F) :
    ∀ X₁ ∈ rowAntitoneMat n m, ∀ X₂ ∈ rowAntitoneMat n m,
      |bachExtReal F X₁ - bachExtReal F X₂| ≤ F (fun _ ↦ Fin.last m) * ‖X₁ - X₂‖ := by
  intro X₁ hX₁ X₂ hX₂
  let Y₁ := bachSubgrad F (canonicalPerm X₁)
  let Y₂ := bachSubgrad F (canonicalPerm X₂)
  have hY₁ := prop_LE_subgradient hF0 hFsub hX₁ (isNonIncreasingPerm_canonicalPerm X₁)
    (isRowStablePerm_canonicalPerm hX₁)
  have hY₂ := prop_LE_subgradient hF0 hFsub hX₂ (isNonIncreasingPerm_canonicalPerm X₂)
    (isRowStablePerm_canonicalPerm hX₂)
  obtain ⟨_, heq₁, hall₁⟩ := (mem_subdifferential_bachExt_iff_posHom F X₁ Y₁).1 hY₁
  obtain ⟨_, heq₂, hall₂⟩ := (mem_subdifferential_bachExt_iff_posHom F X₂ Y₂).1 hY₂
  have hcs₁ := abs_frobeniusPairing_sub_le_norm X₁ X₂ Y₁
  have hcs₂ := abs_frobeniusPairing_sub_le_norm X₂ X₁ Y₂
  have hn₁ := norm_bachSubgrad_le_of_monotone hF0 hFmono (canonicalPerm X₁)
  have hn₂ := norm_bachSubgrad_le_of_monotone hF0 hFmono (canonicalPerm X₂)
  have hdiff₁ : bachExtReal F X₁ - bachExtReal F X₂ ≤
      frobeniusPairing n m X₁ Y₁ - frobeniusPairing n m X₂ Y₁ := by
    rw [heq₁]; linarith [hall₁ X₂ hX₂]
  have hdiff₂ : bachExtReal F X₂ - bachExtReal F X₁ ≤
      frobeniusPairing n m X₂ Y₂ - frobeniusPairing n m X₁ Y₂ := by
    rw [heq₂]; linarith [hall₂ X₁ hX₁]
  refine abs_le.2 ⟨?_, ?_⟩
  · have hbound := calc bachExtReal F X₂ - bachExtReal F X₁
        ≤ |frobeniusPairing n m X₂ Y₂ - frobeniusPairing n m X₁ Y₂| := hdiff₂.trans (le_abs_self _)
      _ ≤ ‖X₂ - X₁‖ * ‖Y₂‖ := hcs₂
      _ = ‖X₁ - X₂‖ * ‖Y₂‖ := by rw [norm_sub_rev]
      _ ≤ ‖X₁ - X₂‖ * F (fun _ ↦ Fin.last m) := mul_le_mul_of_nonneg_left hn₂ (norm_nonneg _)
      _ = F (fun _ ↦ Fin.last m) * ‖X₁ - X₂‖ := mul_comm _ _
    linarith
  · calc bachExtReal F X₁ - bachExtReal F X₂
        ≤ |frobeniusPairing n m X₁ Y₁ - frobeniusPairing n m X₂ Y₁| := hdiff₁.trans (le_abs_self _)
      _ ≤ ‖X₁ - X₂‖ * ‖Y₁‖ := hcs₁
      _ ≤ ‖X₁ - X₂‖ * F (fun _ ↦ Fin.last m) := mul_le_mul_of_nonneg_left hn₁ (norm_nonneg _)
      _ = F (fun _ ↦ Fin.last m) * ‖X₁ - X₂‖ := mul_comm _ _

/-- Every function on the finite lattice `Fin n → Fin (m + 1)` admits a finite step-marginal
bound `B ≥ 0`. -/
theorem exists_unitMarginalBound {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) :
    ∃ B : ℝ, IsUnitMarginalBound F B := by
  let B : ℝ := Finset.univ.sum fun x : Fin n → Fin (m + 1) ↦ Finset.univ.sum fun y ↦ |F y - F x|
  refine ⟨B, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun x i hx ↦ ?_⟩
  let y := Function.update x i ⟨(x i : ℕ) + 1, hx⟩
  exact le_trans (Finset.single_le_sum (fun z _ ↦ abs_nonneg (F z - F x)) (Finset.mem_univ y))
    (Finset.single_le_sum
      (fun u _ ↦ Finset.sum_nonneg fun z _ ↦ abs_nonneg (F z - F u)) (Finset.mem_univ x))

open scoped Matrix.Norms.Frobenius in
/-- Continuity of `bachExtReal F` on `ℝ_↓^{n×m}` for normalized submodular `F`. -/
theorem continuousOn_bachExtReal_of_isSubmodularOn {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    (hF0 : F 0 = 0) (hFsub : IsSubmodularOn Set.univ F) :
    ContinuousOn (bachExtReal F) (rowAntitoneMat n m) := by
  obtain ⟨B, hB⟩ := exists_unitMarginalBound F
  have hlip := lem_SubgradBd hF0 hFsub hB
  let L : NNReal := ⟨√((n * m : ℕ) : ℝ) * B, mul_nonneg (Real.sqrt_nonneg _) hB.1⟩
  have hL : LipschitzOnWith L (bachExtReal F) (rowAntitoneMat n m) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro X₁ hX₁ X₂ hX₂
    change |bachExtReal F X₁ - bachExtReal F X₂| ≤ (L : ℝ) * ‖X₁ - X₂‖
    exact hlip X₁ hX₁ X₂ hX₂
  exact hL.continuousOn

/-- Lower semicontinuity of `bachExt F` on `ℝ^{n × m}` for normalized submodular `F`. -/
theorem lowerSemicontinuous_bachExt_of_isSubmodularOn {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    (hF0 : F 0 = 0) (hFsub : IsSubmodularOn Set.univ F) :
    LowerSemicontinuous (bachExt F) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ht
  · convert isClosed_univ using 1; ext X; simp
  rcases eq_or_ne a ⊥ with rfl | hb
  · convert isClosed_empty using 1; ext X; simp
  set r : ℝ := a.toReal
  have ha : a = (r : EReal) := (EReal.coe_toReal ht hb).symm
  have hpre : bachExt F ⁻¹' Set.Iic a =
      {X ∈ rowAntitoneMat n m | bachExtReal F X ≤ r} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_Iic, ha, Set.mem_ofPred_eq]
    by_cases hX : X ∈ rowAntitoneMat n m
    · simp [hX, EReal.coe_le_coe_iff]
    · simp [hX, EReal.coe_ne_top]
  rw [hpre]
  exact (continuousOn_bachExtReal_of_isSubmodularOn hF0 hFsub).preimage_isClosed_of_isClosed
    (isClosed_rowAntitoneMat n m) isClosed_Iic

end LipschitzBounds

section ErratumOne

/-- Counterexample witnessing `preliminaries.tex:185` (`prop:LEproperties` item (e)):
for `n = 1, m = 3` (`k = 4`), `F(x) = x₀²` is normalized (`F 0 = 0`) and submodular, `X = [1, 1, 0]`
lies in `ℝ_↓^{1×3}`, and the non-increasing permutation `σ = ((0,1), (0,0), (0,2))` (which is not
row-stable) yields `bachSubgrad F σ = [3, 1, 5] ∉ ∂f_↓(X)` (failing at `X' = [1, 0, 0]`). -/
theorem erratum_le_subgradient_nonRowStable_counterexample :
    let F : (Fin 1 → Fin 4) → ℝ := fun x ↦ ((x 0 : ℕ) : ℝ) ^ 2
    let X : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) < 2 then 1 else 0
    let σ : Equiv.Perm (Fin (1 * 3)) := Equiv.swap (0 : Fin 3) (1 : Fin 3)
    F 0 = 0 ∧ IsSubmodularOn Set.univ F ∧ X ∈ rowAntitoneMat 1 3 ∧
      IsNonIncreasingPerm X σ ∧ ¬ IsRowStablePerm σ ∧
      bachSubgrad F σ ∉ TauCeti.subdifferential (frobeniusPairing 1 3) (bachExt F) X := by
  intro F X σ
  have hF0 : F 0 = 0 := by simp [F]
  have hFsub : IsSubmodularOn Set.univ F := fun u _ v _ ↦ by
    rcases le_total (u 0) (v 0) with h | h
    · have hle : u ≤ v := fun i ↦ by rw [Fin.eq_zero i]; exact h
      rw [sup_of_le_right hle, inf_of_le_left hle, add_comm]
    · have hle : v ≤ u := fun i ↦ by rw [Fin.eq_zero i]; exact h
      rw [sup_of_le_left hle, inf_of_le_right hle, add_comm]
  have hX : X ∈ rowAntitoneMat 1 3 := by
    rw [mem_rowAntitoneMat_iff, isRowAntitone_iff]
    intro i j₁ j₂ hj
    fin_cases i; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [X]
  have hσ_dec : IsNonIncreasingPerm X σ := by
    rw [isNonIncreasingPerm_iff]
    intro r₁ r₂ hr
    have h0 : σ 0 = 1 := by decide
    have h1 : σ 1 = 0 := by decide
    have h2 : σ 2 = 2 := by decide
    fin_cases r₁ <;> fin_cases r₂ <;>
      simp [matFlat_def, matIdx_def, finProdFinEquiv, h0, h1, h2, X] at hr ⊢
  have hσ_not_stab : ¬ IsRowStablePerm σ := by
    rw [isRowStablePerm_iff]
    push Not
    refine ⟨0, 1, by decide, ?_, ?_⟩
    · simp only [σ, matIdx_def, finProdFinEquiv]; decide
    · simp only [σ, matIdx_def, finProdFinEquiv]; decide
  refine ⟨hF0, hFsub, hX, hσ_dec, hσ_not_stab, fun hmem ↦ ?_⟩
  obtain ⟨_, _, hall⟩ := (mem_subdifferential_bachExt_iff_posHom F X (bachSubgrad F σ)).1 hmem
  let X' : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) < 1 then 1 else 0
  have hX' : X' ∈ rowAntitoneMat 1 3 := by
    rw [mem_rowAntitoneMat_iff, isRowAntitone_iff]
    intro i j₁ j₂ hj
    fin_cases i; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [X']
  have hle := hall X' hX'
  have hX'_ext : bachExtReal F X' = 1 := by
    have heq : X' = thetaInv (fun _ : Fin 1 ↦ (1 : Fin 4)) := by
      ext i j; fin_cases i; fin_cases j <;> simp [X', thetaInv_apply]
    rw [heq, bachExtReal_thetaInv hF0]
    simp [F]
  have hsub0 : bachSubgrad F σ 0 0 = 3 := by
    rw [bachSubgrad_def]
    have hpre : σ.symm (finProdFinEquiv ((0 : Fin 1), (0 : Fin 3))) = (1 : Fin 3) := by decide
    have hch1 : chainVec σ (1 : Fin 3).castSucc 0 = 1 := by
      rw [Fin.ext_iff, chainVec_val_eq_sum_lt]
      simp only [σ, matIdx_def, finProdFinEquiv]
      decide
    have hch2 : chainVec σ (1 : Fin 3).succ 0 = 2 := by
      rw [Fin.ext_iff, chainVec_val_eq_sum_lt]
      simp only [σ, matIdx_def, finProdFinEquiv]
      decide
    change F (chainVec σ (σ.symm (finProdFinEquiv (0, 0))).succ) -
        F (chainVec σ (σ.symm (finProdFinEquiv (0, 0))).castSucc) = 3
    rw [hpre]
    simp only [F, hch1, hch2]
    norm_num
  have hinner : frobeniusPairing 1 3 X' (bachSubgrad F σ) = 3 := by
    rw [frobeniusPairing_apply]
    simp [X', hsub0]
  linarith

end ErratumOne

end Papers.arxiv_2506_07952
