module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova, Julien
   Ugon, "KKT-based optimality conditions for neural network approximation", arXiv:2506.17305,
   https://arxiv.org/abs/2506.17305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17305.Derivatives
public import Papers.arxiv_2506_17305.ConvexGeometry

/-!
# KKT and Zonotope Optimality Conditions for Manhattan ($L_1$) Approximation

Formalization of Section 3.2 of Vinesha Peiris, Nadezda Sukhorukova, and Julien Ugon,
*KKT-based optimality conditions for neural network approximation* (`arXiv:2506.17305v1`):

1. **General Manhattan-epigraph KKT extraction**: multiplier equations `λ⁺_i = 1` on `posSet r`,
   `λ⁻_i = 1` on `negSet r`, `λ⁺_i + λ⁻_i = 1` on `zeroSet r`, and directional stationarity.
2. **No-hidden-layer Manhattan approximation (`\label{eq:KKT3}`–`\label{eq:478}`)**: exact KKT
   equations, Minkowski-sum zonotope inclusion
   `∑_{i ∈ ℙ} g_i - ∑_{i ∈ ℕ} g_i ∈ ∑_{i ∈ ℂ} co{g_i, -g_i}`, and singleton simplification
   `∑_{i ∈ ℙ} g_i = ∑_{i ∈ ℕ} g_i` when `ℂ = ∅`.
3. **One-hidden-layer Manhattan approximation (`\label{eq:KKT3hidden}`–`\label{eq:714}`)**: exact
   KKT equations, exact coupled zonotope inclusion
   `∑_{i ∈ ℙ} g_i - ∑_{i ∈ ℕ} g_i ∈ ∑_{i ∈ ℂ} co{g_i, -g_i}`, singleton simplification when
   `ℂ = ∅`, and inclusion into the decoupled block-product set.

## Main declarations

- `Papers.arxiv_2506_17305.manhattanEpigraphNLP_isKKTPoint_iff`.
- `Papers.arxiv_2506_17305.manhattanNoHidden_isKKTPoint_iff`,
  `Papers.arxiv_2506_17305.manhattanNoHidden_localMin_zonotope`,
  `Papers.arxiv_2506_17305.manhattanNoHidden_localMin_no_zero_residual`.
- `Papers.arxiv_2506_17305.manhattanSingleHidden_isKKTPoint_iff`,
  `Papers.arxiv_2506_17305.manhattanSingleHidden_localMin_zonotope`,
  `Papers.arxiv_2506_17305.manhattanSingleHidden_localMin_no_zero_residual`,
  `Papers.arxiv_2506_17305.singleHiddenBlockSet`,
  `Papers.arxiv_2506_17305.singleHiddenZonotope_subset_blockSet`,
  `Papers.arxiv_2506_17305.manhattanSingleHidden_localMin_blockSet`.

## Source correspondence

- `\label{eq:KKT3}`–`\label{eq:KKT31}`: `manhattanNoHidden_isKKTPoint_iff`.
- Equations (3.13)–(3.15) (zonotope & singleton simplification, no hidden layer):
  `manhattanNoHidden_localMin_zonotope`, `manhattanNoHidden_localMin_no_zero_residual`.
- `\label{eq:KKT3hidden}`–`\label{eq:KKT31}` (one hidden layer):
  `manhattanSingleHidden_isKKTPoint_iff`.
- Equations (3.19)–(3.21) (zonotope, block relaxation, & singleton simplification, one hidden
  layer): `manhattanSingleHidden_localMin_zonotope`,
  `manhattanSingleHidden_localMin_no_zero_residual`, `singleHiddenZonotope_subset_blockSet`,
  `manhattanSingleHidden_localMin_blockSet`.

## Formalization notes

In `ArxivCOT.tex` lines 649–675, the set `ℚ` for one hidden layer is displayed as a Cartesian
product of componentwise convex hulls rather than the coupled Minkowski sum
`∑_{i ∈ ℂ} co{g_i, -g_i}` (with a single scalar `α_i ∈ [-1, 1]` per zero-residual point), and
line 674 writes `σ(w^1 T_i + w_0^1)` in the final block in place of `σ(w^n T_i + w_0^n)`. See
`Papers/arxiv_2506_17305/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology BigOperators
open scoped Pointwise
open NeuralNetwork Optimization

namespace Papers.arxiv_2506_17305

/-! ### 1. General Manhattan-Epigraph KKT Characterization -/

/-- Exact KKT characterization for `manhattanEpigraphNLP F y` at `(x, fun i ↦ |F x i - y i|)`:
KKT multipliers exist iff there exist `α : Fin N → ℝ` with `α i ∈ [-1, 1]` for `i ∈ zeroSet r`
balancing the directional derivatives across `posSet r`, `negSet r`, and `zeroSet r`. -/
theorem manhattanEpigraphNLP_isKKTPoint_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N : ℕ} (F : P → Fin N → ℝ) (y : Fin N → ℝ) {x : P}
    (hF : ∀ i : Fin N, DifferentiableAt ℝ (fun p ↦ F p i) x) :
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (manhattanEpigraphNLP F y).IsKKTPoint (x, fun i ↦ |F x i - y i|) μ lam) ↔
    ∃ α : Fin N → ℝ,
      (∀ i ∈ zeroSet (residualVec (F x) y), α i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ dx : P,
        (∑ i ∈ posSet (residualVec (F x) y), fderiv ℝ (fun p ↦ F p i) x dx) -
        (∑ i ∈ negSet (residualVec (F x) y), fderiv ℝ (fun p ↦ F p i) x dx) =
        ∑ i ∈ zeroSet (residualVec (F x) y), α i * fderiv ℝ (fun p ↦ F p i) x dx := by
  classical
  let r := residualVec (F x) y
  let z : Fin N → ℝ := fun i ↦ |r i|
  constructor
  · rintro ⟨_, lam, _, hnn, hcomp, hstat⟩
    have hz_sum : ∀ i : Fin N, lam (Sum.inl i) + lam (Sum.inr i) = 1 := by
      intro i
      have hi := ContinuousLinearMap.ext_iff.mp hstat (0, Pi.single i 1)
      simp only [sub_apply, zero_apply, add_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, Fintype.sum_empty, sub_zero, smul_eq_mul,
        Fintype.sum_sum_type] at hi
      have hobj : fderiv ℝ (manhattanEpigraphNLP F y).obj (x, z) (0, Pi.single i 1) = 1 := by
        have hlin : HasFDerivAt (fun xz : P × (Fin N → ℝ) ↦ ∑ j : Fin N, xz.2 j)
            (∑ j : Fin N,
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
                (ContinuousLinearMap.snd ℝ P (Fin N → ℝ))) (x, z) :=
          HasFDerivAt.fun_sum fun j _ ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt.comp
              (x, z) hasFDerivAt_snd
        change fderiv ℝ (fun xz : P × (Fin N → ℝ) ↦ ∑ j : Fin N, xz.2 j) (x, z)
          (0, Pi.single i 1) = 1
        rw [hlin.fderiv]
        simp [Pi.single_apply]
      have hinl : ∀ j, fderiv ℝ ((manhattanEpigraphNLP F y).ineqCon (Sum.inl j)) (x, z)
          (0, Pi.single i 1) = if j = i then 1 else 0 := by
        intro j
        rw [(hasFDerivAt_manhattanInl (hF j).hasFDerivAt).fderiv]
        simp [Pi.single_apply]
      have hinr : ∀ j, fderiv ℝ ((manhattanEpigraphNLP F y).ineqCon (Sum.inr j)) (x, z)
          (0, Pi.single i 1) = if j = i then 1 else 0 := by
        intro j
        rw [(hasFDerivAt_manhattanInr (hF j).hasFDerivAt).fderiv]
        simp [Pi.single_apply]
      dsimp only [z, r] at hobj hinl hinr
      simp only [residualVec_apply] at hobj hinl hinr
      rw [hobj] at hi
      simp_rw [hinl, hinr] at hi
      simp at hi
      linarith
    have hpos_val : ∀ i ∈ posSet r, lam (Sum.inl i) = 1 ∧ lam (Sum.inr i) = 0 := by
      intro i hi
      rw [mem_posSet_iff] at hi
      have hne : z i - (y i - F x i) ≠ 0 := by
        dsimp only [z, r] at hi ⊢
        simp only [residualVec_apply] at hi ⊢
        rw [abs_of_pos hi]
        linarith
      have hneg0 : lam (Sum.inr i) = 0 :=
        (mul_eq_zero.mp (hcomp (Sum.inr i))).resolve_right hne
      exact ⟨by linarith [hz_sum i], hneg0⟩
    have hneg_val : ∀ i ∈ negSet r, lam (Sum.inl i) = 0 ∧ lam (Sum.inr i) = 1 := by
      intro i hi
      rw [mem_negSet_iff] at hi
      have hne : z i - (F x i - y i) ≠ 0 := by
        dsimp only [z, r] at hi ⊢
        simp only [residualVec_apply] at hi ⊢
        rw [abs_of_neg hi]
        linarith
      have hpos0 : lam (Sum.inl i) = 0 :=
        (mul_eq_zero.mp (hcomp (Sum.inl i))).resolve_right hne
      exact ⟨hpos0, by linarith [hz_sum i]⟩
    refine ⟨fun i ↦ lam (Sum.inr i) - lam (Sum.inl i), ?_, ?_⟩
    · intro i _
      have h1 := hnn (Sum.inl i)
      have h2 := hnn (Sum.inr i)
      have h3 := hz_sum i
      exact ⟨by linarith, by linarith⟩
    · intro dx
      have hdx := ContinuousLinearMap.ext_iff.mp hstat (dx, 0)
      simp only [sub_apply, zero_apply, add_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, Fintype.sum_empty, sub_zero, smul_eq_mul,
        Fintype.sum_sum_type] at hdx
      have hobj : fderiv ℝ (manhattanEpigraphNLP F y).obj (x, z) (dx, 0) = 0 := by
        have hlin : HasFDerivAt (fun xz : P × (Fin N → ℝ) ↦ ∑ j : Fin N, xz.2 j)
            (∑ j : Fin N,
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
                (ContinuousLinearMap.snd ℝ P (Fin N → ℝ))) (x, z) :=
          HasFDerivAt.fun_sum fun j _ ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt.comp
              (x, z) hasFDerivAt_snd
        change fderiv ℝ (fun xz : P × (Fin N → ℝ) ↦ ∑ j : Fin N, xz.2 j) (x, z) (dx, 0) = 0
        rw [hlin.fderiv]
        simp
      have hinl : ∀ i, fderiv ℝ ((manhattanEpigraphNLP F y).ineqCon (Sum.inl i)) (x, z) (dx, 0) =
          -fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_manhattanInl (hF i).hasFDerivAt).fderiv]; simp
      have hinr : ∀ i, fderiv ℝ ((manhattanEpigraphNLP F y).ineqCon (Sum.inr i)) (x, z) (dx, 0) =
          fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_manhattanInr (hF i).hasFDerivAt).fderiv]; simp
      dsimp only [z, r] at hobj hinl hinr
      simp only [residualVec_apply] at hobj hinl hinr
      rw [hobj] at hdx
      simp_rw [hinl, hinr] at hdx
      simp only [mul_neg] at hdx
      obtain ⟨hd1, hd2, hunion⟩ := signSets_disjoint_and_union r
      have hpart : ∀ g : Fin N → ℝ,
          ∑ i : Fin N, g i =
            (∑ i ∈ posSet r, g i) + (∑ i ∈ negSet r, g i) + (∑ i ∈ zeroSet r, g i) := by
        intro g
        rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
      have htot : ∑ i : Fin N, (lam (Sum.inl i) - lam (Sum.inr i)) *
          fderiv ℝ (fun p ↦ F p i) x dx = 0 := by
        have hrew : (∑ i : Fin N, -(lam (Sum.inl i) * fderiv ℝ (fun p ↦ F p i) x dx)) +
            (∑ i : Fin N, lam (Sum.inr i) * fderiv ℝ (fun p ↦ F p i) x dx) =
            -(∑ i : Fin N, (lam (Sum.inl i) - lam (Sum.inr i)) *
              fderiv ℝ (fun p ↦ F p i) x dx) := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
          ring
        linarith
      rw [hpart] at htot
      have hsumP : ∑ i ∈ posSet r, (lam (Sum.inl i) - lam (Sum.inr i)) *
          fderiv ℝ (fun p ↦ F p i) x dx =
          ∑ i ∈ posSet r, fderiv ℝ (fun p ↦ F p i) x dx :=
        Finset.sum_congr rfl fun i hi ↦ by
          obtain ⟨h1, h2⟩ := hpos_val i hi; rw [h1, h2]; ring
      have hsumN : ∑ i ∈ negSet r, (lam (Sum.inl i) - lam (Sum.inr i)) *
          fderiv ℝ (fun p ↦ F p i) x dx =
          -(∑ i ∈ negSet r, fderiv ℝ (fun p ↦ F p i) x dx) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          obtain ⟨h1, h2⟩ := hneg_val i hi; rw [h1, h2]; ring
      have hsumC : ∑ i ∈ zeroSet r, (lam (Sum.inl i) - lam (Sum.inr i)) *
          fderiv ℝ (fun p ↦ F p i) x dx =
          -(∑ i ∈ zeroSet r, (lam (Sum.inr i) - lam (Sum.inl i)) *
            fderiv ℝ (fun p ↦ F p i) x dx) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsumP, hsumN, hsumC] at htot
      linarith
  · rintro ⟨α, hα, hbal⟩
    let lamPos : Fin N → ℝ := fun i ↦
      if i ∈ posSet r then 1 else if i ∈ negSet r then 0 else (1 - α i) / 2
    let lamNeg : Fin N → ℝ := fun i ↦
      if i ∈ posSet r then 0 else if i ∈ negSet r then 1 else (1 + α i) / 2
    refine ⟨isEmptyElim, Sum.elim lamPos lamNeg,
      (manhattanEpigraphNLP_isFeasible_iff F y _).mpr fun _ ↦ le_rfl, ?_, ?_, ?_⟩
    · rintro (i | i)
      · dsimp [lamPos]
        split_ifs with hp hn
        · norm_num
        · exact le_rfl
        · have hz_mem : i ∈ zeroSet r := by
            obtain ⟨_, _, hunion⟩ := signSets_disjoint_and_union r
            have hi : i ∈ posSet r ∪ negSet r ∪ zeroSet r := hunion ▸ Finset.mem_univ i
            simp only [Finset.mem_union, hp, hn, false_or] at hi
            exact hi
          linarith [(hα i hz_mem).2]
      · dsimp [lamNeg]
        split_ifs with hp hn
        · exact le_rfl
        · norm_num
        · have hz_mem : i ∈ zeroSet r := by
            obtain ⟨_, _, hunion⟩ := signSets_disjoint_and_union r
            have hi : i ∈ posSet r ∪ negSet r ∪ zeroSet r := hunion ▸ Finset.mem_univ i
            simp only [Finset.mem_union, hp, hn, false_or] at hi
            exact hi
          linarith [(hα i hz_mem).1]
    · rintro (i | i)
      · dsimp [lamPos]
        split_ifs with hp hn
        · rw [mem_posSet_iff] at hp
          dsimp only [z, r] at hp ⊢
          simp only [residualVec_apply] at hp ⊢
          rw [abs_of_pos hp]; linarith
        · simp
        · have hz_mem : i ∈ zeroSet r := by
            obtain ⟨_, _, hunion⟩ := signSets_disjoint_and_union r
            have hi : i ∈ posSet r ∪ negSet r ∪ zeroSet r := hunion ▸ Finset.mem_univ i
            simp only [Finset.mem_union, hp, hn, false_or] at hi
            exact hi
          rw [mem_zeroSet_iff] at hz_mem
          dsimp only [z, r] at hz_mem ⊢
          simp only [residualVec_apply] at hz_mem
          simp [hz_mem]
      · dsimp [lamNeg]
        split_ifs with hp hn
        · simp
        · rw [mem_negSet_iff] at hn
          dsimp only [z, r] at hn ⊢
          simp only [residualVec_apply] at hn ⊢
          rw [abs_of_neg hn]; linarith
        · have hz_mem : i ∈ zeroSet r := by
            obtain ⟨_, _, hunion⟩ := signSets_disjoint_and_union r
            have hi : i ∈ posSet r ∪ negSet r ∪ zeroSet r := hunion ▸ Finset.mem_univ i
            simp only [Finset.mem_union, hp, hn, false_or] at hi
            exact hi
          rw [mem_zeroSet_iff] at hz_mem
          dsimp only [z, r] at hz_mem ⊢
          simp only [residualVec_apply] at hz_mem
          simp [hz_mem]
    · refine ContinuousLinearMap.ext fun ⟨dx, dz⟩ ↦ ?_
      simp only [sub_apply, zero_apply, add_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_apply, Fintype.sum_empty, sub_zero, smul_eq_mul,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      have hobj : fderiv ℝ (manhattanEpigraphNLP F y).obj (x, z) (dx, dz) = ∑ i : Fin N, dz i := by
        have hlin : HasFDerivAt (fun xz : P × (Fin N → ℝ) ↦ ∑ j : Fin N, xz.2 j)
            (∑ j : Fin N,
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
                (ContinuousLinearMap.snd ℝ P (Fin N → ℝ))) (x, z) :=
          HasFDerivAt.fun_sum fun j _ ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt.comp
              (x, z) hasFDerivAt_snd
        change fderiv ℝ (fun xz : P × (Fin N → ℝ) ↦ ∑ j : Fin N, xz.2 j) (x, z) (dx, dz) =
          ∑ i : Fin N, dz i
        rw [hlin.fderiv]; simp
      have hinl : ∀ i, fderiv ℝ ((manhattanEpigraphNLP F y).ineqCon (Sum.inl i)) (x, z) (dx, dz) =
          dz i - fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_manhattanInl (hF i).hasFDerivAt).fderiv]; simp
      have hinr : ∀ i, fderiv ℝ ((manhattanEpigraphNLP F y).ineqCon (Sum.inr i)) (x, z) (dx, dz) =
          dz i + fderiv ℝ (fun p ↦ F p i) x dx := by
        intro i
        rw [(hasFDerivAt_manhattanInr (hF i).hasFDerivAt).fderiv]; simp
      dsimp only [z, r] at hobj hinl hinr
      simp only [residualVec_apply] at hobj hinl hinr
      rw [hobj]
      simp_rw [hinl, hinr]
      have hsum_lam : ∀ i : Fin N, lamPos i + lamNeg i = 1 := by
        intro i; dsimp [lamPos, lamNeg]; split_ifs <;> ring
      have hdiff_lam : ∀ i : Fin N, lamNeg i - lamPos i =
          if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i := by
        intro i; dsimp [lamPos, lamNeg]; split_ifs <;> ring
      have hcomb : (∑ i : Fin N, lamPos i * (dz i - fderiv ℝ (fun p ↦ F p i) x dx)) +
          (∑ i : Fin N, lamNeg i * (dz i + fderiv ℝ (fun p ↦ F p i) x dx)) =
          (∑ i : Fin N, (lamPos i + lamNeg i) * dz i) +
          (∑ i : Fin N, (lamNeg i - lamPos i) * fderiv ℝ (fun p ↦ F p i) x dx) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcomb]
      simp_rw [hsum_lam, one_mul, hdiff_lam]
      obtain ⟨hd1, hd2, hunion⟩ := signSets_disjoint_and_union r
      have hpart : ∑ i : Fin N, (if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i) *
          fderiv ℝ (fun p ↦ F p i) x dx =
          (∑ i ∈ posSet r, (if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i) *
            fderiv ℝ (fun p ↦ F p i) x dx) +
          (∑ i ∈ negSet r, (if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i) *
            fderiv ℝ (fun p ↦ F p i) x dx) +
          (∑ i ∈ zeroSet r, (if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i) *
            fderiv ℝ (fun p ↦ F p i) x dx) := by
        rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
      rw [hpart]
      have h1 : ∑ i ∈ posSet r, (if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i) *
          fderiv ℝ (fun p ↦ F p i) x dx =
          -(∑ i ∈ posSet r, fderiv ℝ (fun p ↦ F p i) x dx) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      have h2 : ∑ i ∈ negSet r, (if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i) *
          fderiv ℝ (fun p ↦ F p i) x dx =
          ∑ i ∈ negSet r, fderiv ℝ (fun p ↦ F p i) x dx := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnp : i ∉ posSet r := Finset.disjoint_right.mp hd1 hi
        simp [hnp, hi]
      have h3 : ∑ i ∈ zeroSet r, (if i ∈ posSet r then -1 else if i ∈ negSet r then 1 else α i) *
          fderiv ℝ (fun p ↦ F p i) x dx =
          ∑ i ∈ zeroSet r, α i * fderiv ℝ (fun p ↦ F p i) x dx := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnpn : i ∉ posSet r ∪ negSet r := Finset.disjoint_right.mp hd2 hi
        rw [Finset.mem_union, not_or] at hnpn
        simp [hnpn.1, hnpn.2]
      rw [h1, h2, h3]
      linarith [hbal dx]

/-! ### 2. No-Hidden-Layer Manhattan Optimality (`\label{eq:KKT3}`–`\label{eq:478}`) -/

/-- Exact KKT zonotope characterization for no-hidden-layer Manhattan approximation:
KKT holds at `(p, fun i ↦ |r_i|)` iff
`∑_{i ∈ ℙ} g_i - ∑_{i ∈ ℕ} g_i ∈ ∑_{i ∈ ℂ} co{g_i, -g_i}`. -/
theorem manhattanNoHidden_isKKTPoint_iff {d N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param0 d}
    (hσ : ∀ i : Fin N, HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i))) :
    let r := residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    let g := featureGradNoHidden σ' p ∘ T
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (manhattanNoHiddenNLP σ T f).IsKKTPoint (p, fun i ↦ |r i|) μ lam) ↔
    (∑ i ∈ posSet r, g i) - (∑ i ∈ negSet r, g i) ∈
      ∑ i ∈ zeroSet r, convexHull ℝ ({g i, -g i} : Set (Param0 d)) := by
  intro r g
  rw [manhattanNoHiddenNLP_def]
  have hiff := manhattanEpigraphNLP_isKKTPoint_iff
    (fun q i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i)) (x := p)
    fun i ↦ (hasFDerivAt_evalNoHidden (hσ i)).differentiableAt
  change (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
    (manhattanEpigraphNLP (fun q i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))).IsKKTPoint
      (p, fun i ↦ |r i|) μ lam) ↔ _ at hiff
  rw [hiff, mem_finset_sum_convexHull_pair_neg_iff]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hdir
    ext k
    · have h := hdir (Pi.single k 1, 0)
      simp only [fderiv_evalNoHidden_apply (hσ _), Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero] at h
      have h' : (∑ i ∈ posSet r, (featureGradNoHidden σ' p (T i)).1 k) -
          (∑ i ∈ negSet r, (featureGradNoHidden σ' p (T i)).1 k) =
          ∑ i ∈ zeroSet r, α i * (featureGradNoHidden σ' p (T i)).1 k := by
        simpa [r, mul_assoc, mul_left_comm, mul_comm] using h
      simpa [g, Prod.fst_sum, Prod.fst_sub, Finset.sum_apply] using h'.symm
    · have h := hdir (0, 1)
      simp only [fderiv_evalNoHidden_apply (hσ _), Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        zero_add, mul_one] at h
      simpa [r, g, Prod.snd_sum, Prod.snd_sub] using h.symm
  · intro hvec dp
    have hb := congr_arg Prod.snd hvec
    simp only [g, Function.comp_apply, Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
      featureGradNoHidden_snd] at hb
    have hw : ∀ k : Fin d,
        (∑ i ∈ posSet r, σ' (affineNoHidden p (T i)) * T i k) -
        (∑ i ∈ negSet r, σ' (affineNoHidden p (T i)) * T i k) =
        ∑ i ∈ zeroSet r, α i * (σ' (affineNoHidden p (T i)) * T i k) := by
      intro k
      have hk := congr_fun (congr_arg Prod.fst hvec) k
      simpa [g, Function.comp_apply, Prod.fst_sub, Prod.fst_sum, Finset.sum_apply] using hk.symm
    simp only [fderiv_evalNoHidden_apply (hσ _)]
    have hsplit : ∀ I : Finset (Fin N),
        (∑ i ∈ I, σ' (affineNoHidden p (T i)) * ((∑ k : Fin d, dp.1 k * T i k) + dp.2)) =
        (∑ k : Fin d, dp.1 k * ∑ i ∈ I, σ' (affineNoHidden p (T i)) * T i k) +
        dp.2 * ∑ i ∈ I, σ' (affineNoHidden p (T i)) := by
      intro I
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsplitC :
        (∑ i ∈ zeroSet r, α i * (σ' (affineNoHidden p (T i)) *
          ((∑ k : Fin d, dp.1 k * T i k) + dp.2))) =
        (∑ k : Fin d, dp.1 k * ∑ i ∈ zeroSet r, α i * (σ' (affineNoHidden p (T i)) * T i k)) +
        dp.2 * ∑ i ∈ zeroSet r, α i * σ' (affineNoHidden p (T i)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit (posSet r), hsplit (negSet r), hsplitC]
    have hsumk : (∑ k : Fin d, dp.1 k * ∑ i ∈ posSet r, σ' (affineNoHidden p (T i)) * T i k) -
        (∑ k : Fin d, dp.1 k * ∑ i ∈ negSet r, σ' (affineNoHidden p (T i)) * T i k) =
        ∑ k : Fin d, dp.1 k * ∑ i ∈ zeroSet r, α i * (σ' (affineNoHidden p (T i)) * T i k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, hw k]
    have hb' : dp.2 * ∑ i ∈ posSet r, σ' (affineNoHidden p (T i)) -
        dp.2 * ∑ i ∈ negSet r, σ' (affineNoHidden p (T i)) =
        dp.2 * ∑ i ∈ zeroSet r, α i * σ' (affineNoHidden p (T i)) := by
      rw [← mul_sub, hb]
    linarith [hsumk, hb']

/-- **Main necessary optimality condition (no hidden layer, Manhattan loss)**: at any local
minimizer `p` of the Manhattan loss,
`∑_{i ∈ ℙ} g_i - ∑_{i ∈ ℕ} g_i ∈ ∑_{i ∈ ℂ} co{g_i, -g_i}`. -/
theorem manhattanNoHidden_localMin_zonotope {d N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param0 d}
    (hmin : IsLocalMin
      (fun q ↦ manhattanLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ i : Fin N, ContDiffAt ℝ 1 σ (affineNoHidden p (T i)))
    (hderiv : ∀ i : Fin N, HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i))) :
    let r := residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    let g := featureGradNoHidden σ' p ∘ T
    (∑ i ∈ posSet r, g i) - (∑ i ∈ negSet r, g i) ∈
      ∑ i ∈ zeroSet r, convexHull ℝ ({g i, -g i} : Set (Param0 d)) := by
  intro r g
  have hfeas : (manhattanNoHiddenNLP σ T f).IsFeasible (p, fun i ↦ |r i|) :=
    (manhattanEpigraphNLP_isFeasible_iff _ _ _).mpr fun _ ↦ le_rfl
  have hminOn := (manhattanNoHidden_isLocalMinOn_iff T f fun i ↦
    (hσ i).continuousAt).mp hmin
  have hObjC1 : DifferentiableAt ℝ (manhattanNoHiddenNLP σ T f).obj (p, fun i ↦ |r i|) := by
    change DifferentiableAt ℝ (fun xz : Param0 d × (Fin N → ℝ) ↦ ∑ i : Fin N, xz.2 i)
      (p, fun i ↦ |r i|)
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).comp
        (contDiff_snd (𝕜 := ℝ) (E := Param0 d) (F := Fin N → ℝ))).contDiffAt.differentiableAt
        one_ne_zero
  have hIneqC1 : ∀ j : Fin N ⊕ Fin N,
      ContDiffAt ℝ 1 ((manhattanNoHiddenNLP σ T f).ineqCon j) (p, fun i ↦ |r i|) := by
    rintro (i | i)
    · exact ((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).comp
        (contDiff_snd (𝕜 := ℝ) (E := Param0 d) (F := Fin N → ℝ))).contDiffAt.sub
        ((ContDiffAt.comp (p, fun i ↦ |r i|) (g := fun q ↦ evalNoHidden σ q (T i))
            (contDiffAt_evalNoHidden (hσ i)) contDiffAt_fst).sub
          contDiffAt_const)
    · exact ((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).comp
        (contDiff_snd (𝕜 := ℝ) (E := Param0 d) (F := Fin N → ℝ))).contDiffAt.sub
        (contDiffAt_const.sub
          (ContDiffAt.comp (p, fun i ↦ |r i|) (g := fun q ↦ evalNoHidden σ q (T i))
            (contDiffAt_evalNoHidden (hσ i)) contDiffAt_fst))
  obtain ⟨μ, lam, hkkt⟩ :=
    (manhattanNoHiddenNLP σ T f).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      hfeas hminOn hObjC1 (fun i ↦ isEmptyElim i) hIneqC1
      (manhattanNoHiddenNLP_hasMFCQ T f _ fun i ↦ (hderiv i).differentiableAt)
  exact (manhattanNoHidden_isKKTPoint_iff T f hderiv).mp ⟨μ, lam, hkkt⟩

/-- Singleton simplification (`ArxivCOT.tex` line 490) when no discretisation point has zero
deviation (`zeroSet r = ∅`): `∑_{i ∈ ℙ} g_i = ∑_{i ∈ ℕ} g_i`. -/
theorem manhattanNoHidden_localMin_no_zero_residual {d N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param0 d}
    (hmin : IsLocalMin
      (fun q ↦ manhattanLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ i : Fin N, ContDiffAt ℝ 1 σ (affineNoHidden p (T i)))
    (hderiv : ∀ i : Fin N, HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i)))
    (hnozero : ∀ i : Fin N, evalNoHidden σ p (T i) ≠ f (T i)) :
    let r := residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    let g := featureGradNoHidden σ' p ∘ T
    ∑ i ∈ posSet r, g i = ∑ i ∈ negSet r, g i := by
  intro r g
  have hz := manhattanNoHidden_localMin_zonotope T f hmin hσ hderiv
  dsimp only at hz
  have hemp : zeroSet r = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false, mem_zeroSet_iff]
    dsimp only [r]
    rw [residualVec_apply]
    exact sub_ne_zero.mpr (hnozero i)
  rw [hemp, Finset.sum_empty, Set.mem_zero, sub_eq_zero] at hz
  exact hz

/-! ### 3. One-Hidden-Layer Manhattan Optimality
(`\label{eq:KKT3hidden}`–`\label{eq:714}`) -/

/-- Exact KKT zonotope characterization for one-hidden-layer Manhattan approximation:
KKT holds at `(p, fun i ↦ |r_i|)` iff
`∑_{i ∈ ℙ} g_i - ∑_{i ∈ ℕ} g_i ∈ ∑_{i ∈ ℂ} co{g_i, -g_i}`. -/
theorem manhattanSingleHidden_isKKTPoint_iff {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n}
    (hσ : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i))) :
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    let g := featureGradSingleHidden σ σ' p ∘ T
    (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
      (manhattanSingleHiddenNLP σ T f).IsKKTPoint (p, fun i ↦ |r i|) μ lam) ↔
    (∑ i ∈ posSet r, g i) - (∑ i ∈ negSet r, g i) ∈
      ∑ i ∈ zeroSet r, convexHull ℝ ({g i, -g i} : Set (Param1 d n)) := by
  intro r g
  rw [manhattanSingleHiddenNLP_def]
  have hiff := manhattanEpigraphNLP_isKKTPoint_iff
    (fun q i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i)) (x := p)
    fun i ↦ (hasFDerivAt_evalSingleHidden fun j ↦ hσ i j).differentiableAt
  change (∃ (μ : Empty → ℝ) (lam : Fin N ⊕ Fin N → ℝ),
    (manhattanEpigraphNLP (fun q i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))).IsKKTPoint
      (p, fun i ↦ |r i|) μ lam) ↔ _ at hiff
  rw [hiff, mem_finset_sum_convexHull_pair_neg_iff]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hdir
    ext j k
    · have h := hdir ((Pi.single j (Pi.single k 1), 0), 0)
      simp only [fderiv_evalSingleHidden_apply (hσ _), Pi.zero_apply, zero_mul, zero_add,
        add_zero] at h
      have hj : ∀ (i : Fin N) (j' : Fin n),
          (∑ k' : Fin d, ((Pi.single j (Pi.single k (1 : ℝ)) : Fin n → Fin d → ℝ) j' k') * T i k') =
            if j' = j then T i k else 0 := by
        intro i j'
        by_cases hjj : j' = j
        · subst hjj; simp [Pi.single_apply]
        · simp [hjj]
      simp only [hj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      have h' : (∑ i ∈ posSet r, (featureGradSingleHidden σ σ' p (T i)).1.1 j k) -
          (∑ i ∈ negSet r, (featureGradSingleHidden σ σ' p (T i)).1.1 j k) =
          ∑ i ∈ zeroSet r, α i * (featureGradSingleHidden σ σ' p (T i)).1.1 j k := by
        simpa [r, mul_assoc, mul_left_comm, mul_comm] using h
      simpa [g, Prod.fst_sum, Prod.fst_sub, Finset.sum_apply] using h'.symm
    · have h := hdir ((0, Pi.single j 1), 0)
      simp only [fderiv_evalSingleHidden_apply (hσ _), Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      have h' : (∑ i ∈ posSet r, (featureGradSingleHidden σ σ' p (T i)).1.2 j) -
          (∑ i ∈ negSet r, (featureGradSingleHidden σ σ' p (T i)).1.2 j) =
          ∑ i ∈ zeroSet r, α i * (featureGradSingleHidden σ σ' p (T i)).1.2 j := by
        simpa [r, mul_assoc, mul_left_comm, mul_comm] using h
      simpa [g, Prod.fst_sum, Prod.fst_sub, Prod.snd_sum, Prod.snd_sub, Finset.sum_apply] using
        h'.symm
    · have h := hdir ((0, 0), Pi.single j 1)
      simp only [fderiv_evalSingleHidden_apply (hσ _), Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, mul_zero, Pi.single_apply, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      have h' : (∑ i ∈ posSet r, (featureGradSingleHidden σ σ' p (T i)).2 j) -
          (∑ i ∈ negSet r, (featureGradSingleHidden σ σ' p (T i)).2 j) =
          ∑ i ∈ zeroSet r, α i * (featureGradSingleHidden σ σ' p (T i)).2 j := by
        simpa [r, mul_comm] using h
      simpa [g, Prod.snd_sum, Prod.snd_sub, Finset.sum_apply] using h'.symm
  · intro hvec dp
    have ha : ∀ j : Fin n,
        (∑ i ∈ posSet r, σ (affineHiddenUnit p j (T i))) -
        (∑ i ∈ negSet r, σ (affineHiddenUnit p j (T i))) =
        ∑ i ∈ zeroSet r, α i * σ (affineHiddenUnit p j (T i)) := by
      intro j
      have hj := congr_fun (congr_arg Prod.snd hvec) j
      simpa [g, Function.comp_apply, Prod.snd_sub, Prod.snd_sum, Finset.sum_apply] using hj.symm
    have hb : ∀ j : Fin n,
        (∑ i ∈ posSet r, p.2 j * σ' (affineHiddenUnit p j (T i))) -
        (∑ i ∈ negSet r, p.2 j * σ' (affineHiddenUnit p j (T i))) =
        ∑ i ∈ zeroSet r, α i * (p.2 j * σ' (affineHiddenUnit p j (T i))) := by
      intro j
      have hj := congr_fun (congr_arg Prod.snd (congr_arg Prod.fst hvec)) j
      simpa [g, Function.comp_apply, Prod.fst_sub, Prod.fst_sum, Prod.snd_sub, Prod.snd_sum,
        Finset.sum_apply] using hj.symm
    have hw : ∀ (j : Fin n) (k : Fin d),
        (∑ i ∈ posSet r, p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k) -
        (∑ i ∈ negSet r, p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k) =
        ∑ i ∈ zeroSet r, α i * (p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k) := by
      intro j k
      have hjk := congr_fun (congr_fun (congr_arg Prod.fst (congr_arg Prod.fst hvec)) j) k
      simpa [g, Function.comp_apply, Prod.fst_sub, Prod.fst_sum, Finset.sum_apply] using hjk.symm
    simp only [fderiv_evalSingleHidden_apply (hσ _)]
    have hrewrite : ∀ (I : Finset (Fin N)) (w : Fin N → ℝ),
        (∑ i ∈ I, w i * ∑ j : Fin n, (dp.2 j * σ (affineHiddenUnit p j (T i)) +
          p.2 j * σ' (affineHiddenUnit p j (T i)) *
            ((∑ k : Fin d, dp.1.1 j k * T i k) + dp.1.2 j))) =
        (∑ j : Fin n, dp.2 j * ∑ i ∈ I, w i * σ (affineHiddenUnit p j (T i))) +
        (∑ j : Fin n, ∑ k : Fin d, dp.1.1 j k *
          ∑ i ∈ I, w i * (p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k)) +
        (∑ j : Fin n, dp.1.2 j *
          ∑ i ∈ I, w i * (p.2 j * σ' (affineHiddenUnit p j (T i)))) := by
      intro I w
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_assoc]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hP := hrewrite (posSet r) (fun _ ↦ 1)
    have hN := hrewrite (negSet r) (fun _ ↦ 1)
    have hC := hrewrite (zeroSet r) α
    simp only [one_mul] at hP hN
    rw [hP, hN, hC]
    have hA : (∑ j : Fin n, dp.2 j * ∑ i ∈ posSet r, σ (affineHiddenUnit p j (T i))) -
        (∑ j : Fin n, dp.2 j * ∑ i ∈ negSet r, σ (affineHiddenUnit p j (T i))) =
        ∑ j : Fin n, dp.2 j * ∑ i ∈ zeroSet r, α i * σ (affineHiddenUnit p j (T i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, ha j]
    have hW : (∑ j : Fin n, ∑ k : Fin d, dp.1.1 j k *
        ∑ i ∈ posSet r, p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k) -
        (∑ j : Fin n, ∑ k : Fin d, dp.1.1 j k *
        ∑ i ∈ negSet r, p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k) =
        ∑ j : Fin n, ∑ k : Fin d, dp.1.1 j k *
          ∑ i ∈ zeroSet r, α i * (p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, hw j k]
    have hB : (∑ j : Fin n, dp.1.2 j * ∑ i ∈ posSet r, p.2 j * σ' (affineHiddenUnit p j (T i))) -
        (∑ j : Fin n, dp.1.2 j * ∑ i ∈ negSet r, p.2 j * σ' (affineHiddenUnit p j (T i))) =
        ∑ j : Fin n, dp.1.2 j *
          ∑ i ∈ zeroSet r, α i * (p.2 j * σ' (affineHiddenUnit p j (T i))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, hb j]
    linarith

/-- **Main necessary optimality condition (one hidden layer, Manhattan loss)**: at any local
minimizer `p` of the Manhattan loss,
`∑_{i ∈ ℙ} g_i - ∑_{i ∈ ℕ} g_i ∈ ∑_{i ∈ ℂ} co{g_i, -g_i}`. -/
theorem manhattanSingleHidden_localMin_zonotope {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n}
    (hmin : IsLocalMin
      (fun q ↦ manhattanLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ (i : Fin N) (j : Fin n), ContDiffAt ℝ 1 σ (affineHiddenUnit p j (T i)))
    (hderiv : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i))) :
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    let g := featureGradSingleHidden σ σ' p ∘ T
    (∑ i ∈ posSet r, g i) - (∑ i ∈ negSet r, g i) ∈
      ∑ i ∈ zeroSet r, convexHull ℝ ({g i, -g i} : Set (Param1 d n)) := by
  intro r g
  have hfeas : (manhattanSingleHiddenNLP σ T f).IsFeasible (p, fun i ↦ |r i|) :=
    (manhattanEpigraphNLP_isFeasible_iff _ _ _).mpr fun _ ↦ le_rfl
  have hminOn := (manhattanSingleHidden_isLocalMinOn_iff T f fun i j ↦
    (hσ i j).continuousAt).mp hmin
  have hObjC1 : DifferentiableAt ℝ (manhattanSingleHiddenNLP σ T f).obj (p, fun i ↦ |r i|) := by
    change DifferentiableAt ℝ (fun xz : Param1 d n × (Fin N → ℝ) ↦ ∑ i : Fin N, xz.2 i)
      (p, fun i ↦ |r i|)
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).comp
        (contDiff_snd (𝕜 := ℝ) (E := Param1 d n) (F := Fin N → ℝ))).contDiffAt.differentiableAt
        one_ne_zero
  have hIneqC1 : ∀ j : Fin N ⊕ Fin N,
      ContDiffAt ℝ 1 ((manhattanSingleHiddenNLP σ T f).ineqCon j) (p, fun i ↦ |r i|) := by
    rintro (i | i)
    · exact ((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).comp
        (contDiff_snd (𝕜 := ℝ) (E := Param1 d n) (F := Fin N → ℝ))).contDiffAt.sub
        ((ContDiffAt.comp (p, fun i ↦ |r i|) (g := fun q ↦ evalSingleHidden σ q (T i))
            (contDiffAt_evalSingleHidden (hσ i)) contDiffAt_fst).sub
          contDiffAt_const)
    · exact ((contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).comp
        (contDiff_snd (𝕜 := ℝ) (E := Param1 d n) (F := Fin N → ℝ))).contDiffAt.sub
        (contDiffAt_const.sub
          (ContDiffAt.comp (p, fun i ↦ |r i|) (g := fun q ↦ evalSingleHidden σ q (T i))
            (contDiffAt_evalSingleHidden (hσ i)) contDiffAt_fst))
  obtain ⟨μ, lam, hkkt⟩ :=
    (manhattanSingleHiddenNLP σ T f).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      hfeas hminOn hObjC1 (fun i ↦ isEmptyElim i) hIneqC1
      (manhattanSingleHiddenNLP_hasMFCQ T f _ fun i j ↦ (hderiv i j).differentiableAt)
  exact (manhattanSingleHidden_isKKTPoint_iff T f hderiv).mp ⟨μ, lam, hkkt⟩

/-- Singleton simplification (`ArxivCOT.tex` lines 678–714) when no discretisation point has zero
deviation (`zeroSet r = ∅`): `∑_{i ∈ ℙ} g_i = ∑_{i ∈ ℕ} g_i`. -/
theorem manhattanSingleHidden_localMin_no_zero_residual {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n}
    (hmin : IsLocalMin
      (fun q ↦ manhattanLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ (i : Fin N) (j : Fin n), ContDiffAt ℝ 1 σ (affineHiddenUnit p j (T i)))
    (hderiv : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i)))
    (hnozero : ∀ i : Fin N, evalSingleHidden σ p (T i) ≠ f (T i)) :
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    let g := featureGradSingleHidden σ σ' p ∘ T
    ∑ i ∈ posSet r, g i = ∑ i ∈ negSet r, g i := by
  intro r g
  have hz := manhattanSingleHidden_localMin_zonotope T f hmin hσ hderiv
  dsimp only at hz
  have hemp : zeroSet r = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false, mem_zeroSet_iff]
    dsimp only [r]
    rw [residualVec_apply]
    exact sub_ne_zero.mpr (hnozero i)
  rw [hemp, Finset.sum_empty, Set.mem_zero, sub_eq_zero] at hz
  exact hz

/-- Block-decoupled set corresponding to the Cartesian product of componentwise convex hulls in
`ArxivCOT.tex` lines 649–675 (corrected so the `j`-th output block uses unit `j`). -/
def singleHiddenBlockSet {d n N : ℕ} (σ σ' : ℝ → ℝ) (T : Fin N → (Fin d → ℝ))
    (p : Param1 d n) (C : Finset (Fin N)) : Set (Param1 d n) :=
  {q | ∃ (αW : Fin N → Fin n → ℝ) (αA : Fin N → Fin n → ℝ),
    (∀ i ∈ C, ∀ j : Fin n, αW i j ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ i ∈ C, ∀ j : Fin n, αA i j ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ (j : Fin n) (k : Fin d),
      q.1.1 j k = ∑ i ∈ C, αW i j * (p.2 j * σ' (affineHiddenUnit p j (T i)) * T i k)) ∧
    (∀ j : Fin n,
      q.1.2 j = ∑ i ∈ C, αW i j * (p.2 j * σ' (affineHiddenUnit p j (T i)))) ∧
    (∀ j : Fin n,
      q.2 j = ∑ i ∈ C, αA i j * σ (affineHiddenUnit p j (T i)))}

/-- The exact KKT zonotope `∑ i ∈ C, co{g_i, -g_i}` is always contained in `singleHiddenBlockSet`
(taking `αW i j = α i` and `αA i j = α i`). -/
theorem singleHiddenZonotope_subset_blockSet {d n N : ℕ} (σ σ' : ℝ → ℝ)
    (T : Fin N → (Fin d → ℝ)) (p : Param1 d n) (C : Finset (Fin N)) :
    (∑ i ∈ C, convexHull ℝ
      ({featureGradSingleHidden σ σ' p (T i), -featureGradSingleHidden σ σ' p (T i)} :
        Set (Param1 d n))) ⊆
      singleHiddenBlockSet σ σ' T p C := by
  intro q hq
  rw [mem_finset_sum_convexHull_pair_neg_iff] at hq
  obtain ⟨α, hα, rfl⟩ := hq
  refine ⟨fun i _ ↦ α i, fun i _ ↦ α i,
    fun i hi _ ↦ hα i hi, fun i hi _ ↦ hα i hi, ?_, ?_, ?_⟩
  · intro j k
    simp [Prod.fst_sum, Finset.sum_apply]
  · intro j
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  · intro j
    simp [Prod.snd_sum, Finset.sum_apply]

/-- Relaxed block-product necessary condition (`ArxivCOT.tex` lines 649–675, with unit index `j`
in the `j`-th output block): immediate consequence of `manhattanSingleHidden_localMin_zonotope`
and `singleHiddenZonotope_subset_blockSet`. -/
theorem manhattanSingleHidden_localMin_blockSet {d n N : ℕ} {σ σ' : ℝ → ℝ}
    (T : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) {p : Param1 d n}
    (hmin : IsLocalMin
      (fun q ↦ manhattanLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))) p)
    (hσ : ∀ (i : Fin N) (j : Fin n), ContDiffAt ℝ 1 σ (affineHiddenUnit p j (T i)))
    (hderiv : ∀ (i : Fin N) (j : Fin n),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i))) :
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    let g := featureGradSingleHidden σ σ' p ∘ T
    (∑ i ∈ posSet r, g i) - (∑ i ∈ negSet r, g i) ∈
      singleHiddenBlockSet σ σ' T p (zeroSet r) :=
  singleHiddenZonotope_subset_blockSet σ σ' T p _
    (manhattanSingleHidden_localMin_zonotope T f hmin hσ hderiv)

end Papers.arxiv_2506_17305
