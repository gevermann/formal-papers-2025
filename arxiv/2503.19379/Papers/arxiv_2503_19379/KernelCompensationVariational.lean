module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19379.KernelCompensation

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Kernel Compensation Method: Variational Characterization and Threshold Criterion

This module formalizes the Courant–Fischer variational characterization, min-max eigenvalue merge
identity, subspace-splitting counterexample (Remark 3.3), and spurious-free penalty threshold
criterion (Section 3.2 of Jin–Xia–Xu, `arXiv:2503.19379v1`) under standard Lean axioms.

## Main results

- `erratum_subspace_splitting_disproof`: `Fin 2` counterexample disproving the naive
  subspace-splitting identity `χ = (im A ⊓ χ) ⊔ (im Bᴴ ⊓ χ)` on `(harmonicSubspace A B)ᗮ`.
- `courantFischerSubspaceMinMax` and `kcmMergeMinMax`.
- `kcmOperator_eigenvalues_courantFischer`: Courant–Fischer and min-max merge characterization on
  `(harmonicSubspace A B)ᗮ`.
- `kcmOperator_spuriousFree_of_gt`: spurious-free threshold criterion for `λ^A_m < γ * λ^B_1`.
-/

public section

namespace Papers.arxiv_2503_19379

open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

section Section32Variational

/-- Counterexample in `Fin 2` disproving the subspace-splitting identity
`χ = (im A ⊓ χ) ⊔ (im Bᴴ ⊓ χ)` for `χ ≤ (harmonicSubspace A B)ᗮ`. -/
theorem erratum_subspace_splitting_disproof :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ)
      (χ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      B * A = 0 ∧ harmonicSubspace A B = ⊥ ∧ χ ≤ (harmonicSubspace A B)ᗮ ∧
      Module.finrank ℂ χ = 1 ∧
      LinearMap.range A.toEuclideanLin ⊓ χ = ⊥ ∧
      LinearMap.range Bᴴ.toEuclideanLin ⊓ χ = ⊥ ∧
      (LinearMap.range A.toEuclideanLin ⊓ χ) ⊔ (LinearMap.range Bᴴ.toEuclideanLin ⊓ χ) ≠ χ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let B : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![0, 1]]
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let χ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ℂ ∙ v
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [v] at h0
  have hBA : B * A = 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hH : harmonicSubspace A B = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [mem_harmonicSubspace_iff] at hx
    have hx0 : x.ofLp 0 = 0 := by
      have hA0 := congrFun (congrArg WithLp.ofLp hx.1) 0
      simpa [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hA0
    have hx1 : x.ofLp 1 = 0 := by
      have hB0 := congrFun (congrArg WithLp.ofLp hx.2) 0
      simpa [B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hB0
    rw [Submodule.mem_bot]; ext j; fin_cases j <;> assumption
  have hχ_orth : χ ≤ (harmonicSubspace A B)ᗮ := fun _ _ y hy ↦ by
    rw [hH, Submodule.mem_bot] at hy; rw [hy, inner_zero_left]
  have hA_inf : LinearMap.range A.toEuclideanLin ⊓ χ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨⟨u, hu⟩, hxχ⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxχ
    have hc : c = 0 := by
      have h1 := congrFun (congrArg WithLp.ofLp hu) 1
      simpa [A, v, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] using h1.symm
    rw [hc, zero_smul]; rfl
  have hB_inf : LinearMap.range Bᴴ.toEuclideanLin ⊓ χ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨⟨w, hw⟩, hxχ⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxχ
    have hc : c = 0 := by
      have h0 := congrFun (congrArg WithLp.ofLp hw) 0
      simpa [B, v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using h0.symm
    rw [hc, zero_smul]; rfl
  refine ⟨A, B, χ, hBA, hH, hχ_orth, finrank_span_singleton hv0, hA_inf, hB_inf, ?_⟩
  rw [hA_inf, hB_inf, bot_sup_eq]; intro hbot
  have hv_mem : v ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :=
    hbot ▸ Submodule.mem_span_singleton_self v
  rw [Submodule.mem_bot] at hv_mem; exact hv0 hv_mem

/-- Variational Courant–Fischer min-max functional over `m`-dimensional subspaces of `W`. -/
def courantFischerSubspaceMinMax {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) (W : Submodule ℂ (EuclideanSpace ℂ n)) (m : ℕ) : ℝ :=
  ⨅ χ : {χ : Submodule ℂ (EuclideanSpace ℂ n) // χ ≤ W ∧ Module.finrank ℂ χ = m},
    ⨆ x : {x : EuclideanSpace ℂ n // x ∈ (χ : Submodule ℂ (EuclideanSpace ℂ n)) ∧ ‖x‖ = 1},
      RCLike.re ⟪T.toEuclideanLin (x : EuclideanSpace ℂ n), (x : EuclideanSpace ℂ n)⟫_ℂ

theorem courantFischerSubspaceMinMax_def {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) (W : Submodule ℂ (EuclideanSpace ℂ n)) (m : ℕ) :
    courantFischerSubspaceMinMax T W m =
      ⨅ χ : {χ : Submodule ℂ (EuclideanSpace ℂ n) // χ ≤ W ∧ Module.finrank ℂ χ = m},
        ⨆ x : {x : EuclideanSpace ℂ n // x ∈ (χ : Submodule ℂ (EuclideanSpace ℂ n)) ∧ ‖x‖ = 1},
          RCLike.re ⟪T.toEuclideanLin (x : EuclideanSpace ℂ n), (x : EuclideanSpace ℂ n)⟫_ℂ :=
  by rfl

@[simp, grind =]
theorem courantFischerSubspaceMinMax_apply {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) (W : Submodule ℂ (EuclideanSpace ℂ n)) (m : ℕ) :
    courantFischerSubspaceMinMax T W m =
      ⨅ χ : {χ : Submodule ℂ (EuclideanSpace ℂ n) // χ ≤ W ∧ Module.finrank ℂ χ = m},
        ⨆ x : {x : EuclideanSpace ℂ n // x ∈ (χ : Submodule ℂ (EuclideanSpace ℂ n)) ∧ ‖x‖ = 1},
          RCLike.re ⟪T.toEuclideanLin (x : EuclideanSpace ℂ n), (x : EuclideanSpace ℂ n)⟫_ℂ :=
  by rfl

/-- The min-max merge value `min_{m₁ + m₂ = m} max(λ^A_{m₁}, γ * λ^B_{m₂})` over valid split
indices `m₁ ≤ rank (A * M₀ * Aᴴ)` and `m - m₁ ≤ rank (Bᴴ * B)`. -/
def kcmMergeMinMax {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (hM₀ : M₀.IsHermitian)
    (γ : ℝ) (m : ℕ) : ℝ :=
  let splits := (Finset.Icc 0 m).filter
    (fun m₁ ↦ m₁ ≤ (A * M₀ * Aᴴ).rank ∧ m - m₁ ≤ (Bᴴ * B).rank)
  if hne : splits.Nonempty then
    splits.inf' hne (fun m₁ ↦ max
      (posEigenvalue (A * M₀ * Aᴴ) (isHermitian_mul_mul_conjTranspose A hM₀) m₁)
      (γ * posEigenvalue (Bᴴ * B) (Matrix.isHermitian_conjTranspose_mul_self B) (m - m₁)))
  else 0

theorem kcmMergeMinMax_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (hM₀ : M₀.IsHermitian)
    (γ : ℝ) (m : ℕ) :
    kcmMergeMinMax A B M₀ hM₀ γ m =
      let splits := (Finset.Icc 0 m).filter
        (fun m₁ ↦ m₁ ≤ (A * M₀ * Aᴴ).rank ∧ m - m₁ ≤ (Bᴴ * B).rank)
      if hne : splits.Nonempty then
        splits.inf' hne (fun m₁ ↦ max
          (posEigenvalue (A * M₀ * Aᴴ) (isHermitian_mul_mul_conjTranspose A hM₀) m₁)
          (γ * posEigenvalue (Bᴴ * B) (Matrix.isHermitian_conjTranspose_mul_self B) (m - m₁)))
      else 0 := by rfl

@[simp, grind =]
theorem kcmMergeMinMax_zero {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (hM₀ : M₀.IsHermitian)
    (γ : ℝ) : kcmMergeMinMax A B M₀ hM₀ γ 0 = 0 := by
  rw [kcmMergeMinMax_def]
  have hne : ((Finset.Icc 0 0).filter
      (fun m₁ ↦ m₁ ≤ (A * M₀ * Aᴴ).rank ∧ 0 - m₁ ≤ (Bᴴ * B).rank)).Nonempty :=
    ⟨0, by simp⟩
  rw [dite_eq_left hne]
  apply le_antisymm
  · exact (Finset.inf'_le _ (by simp : 0 ∈ _)).trans (by simp)
  · rw [Finset.le_inf'_iff]; intro x hx; have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp

private lemma exists_ge_of_card_eq {r m : ℕ} {S : Finset (Fin r)}
    (hm1 : 1 ≤ m) (hmr : m ≤ r) (hcard : S.card = m) :
    ∃ x ∈ S, (⟨m - 1, by omega⟩ : Fin r) ≤ x := by
  by_contra! hlt
  have hc := Finset.card_le_card (fun x hx ↦ Finset.mem_Iio.mpr (hlt x hx))
  rw [hcard, Fin.card_Iio] at hc; dsimp at hc; omega

private lemma fin_filter_lt_card {r m : ℕ} (hm : m ≤ r) :
    (Finset.univ.filter (fun i : Fin r ↦ i.1 < m)).card = m := by
  have h : Finset.univ.filter (fun i : Fin r ↦ i.1 < m) = (Finset.range m).attach.map
      ⟨fun k ↦ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Finset.mem_range, Subtype.exists]
    exact ⟨fun h ↦ ⟨i.1, h, rfl⟩, fun ⟨a, ha, he⟩ ↦ by cases he; exact ha⟩
  rw [h]; simp

/-- Courant–Fischer and min-max merge characterization on `(harmonicSubspace A B)ᗮ`: for
`0 < γ`, `B * A = 0`, and `1 ≤ m ≤ dim Hᗮ`, the `(dim H + m - 1)`-th ascending eigenvalue of
`kcmOperator A B M₀ γ` equals both `courantFischerSubspaceMinMax` over `m`-dimensional
subspaces of `Hᗮ` and `kcmMergeMinMax A B M₀ hM₀.isHermitian γ m`. -/
theorem kcmOperator_eigenvalues_courantFischer {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℂ} {B : Matrix p n ℂ}
    {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) (hBA : B * A = 0) {γ : ℝ} (hγ : 0 < γ)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ Module.finrank ℂ ↥(harmonicSubspace A B)ᗮ) :
    let hT := isHermitian_kcmOperator A B hM₀.isHermitian γ
    let dimH := Module.finrank ℂ (harmonicSubspace A B)
    have hidx : dimH + (m - 1) < Fintype.card n := by
      have h := Submodule.finrank_add_finrank_orthogonal (harmonicSubspace A B)
      rw [finrank_euclideanSpace] at h; omega
    hT.eigenvaluesInc ⟨dimH + (m - 1), hidx⟩ =
        courantFischerSubspaceMinMax (kcmOperator A B M₀ γ) (harmonicSubspace A B)ᗮ m ∧
      hT.eigenvaluesInc ⟨dimH + (m - 1), hidx⟩ =
        kcmMergeMinMax A B M₀ hM₀.isHermitian γ m := by
  classical
  intro hT dimH hidx
  obtain ⟨w, μA, μB, σ, hdim_sum, hμA_mono, hμA_pos, hμA_eq, _, hμB_mono, hμB_pos, hμB_eq, _,
      hμpos_mono, hwR_mem, _, heigR, hInc⟩ := kcm_sorted_eigenbasis hM₀ hBA hγ
  let rA := (A * M₀ * Aᴴ).rank
  let rB := (Bᴴ * B).rank
  let rAB : ℕ := rA + rB
  have hdim_orth : Module.finrank ℂ ↥(harmonicSubspace A B)ᗮ = rAB := by
    have h := Submodule.finrank_add_finrank_orthogonal (harmonicSubspace A B)
    rw [finrank_euclideanSpace] at h; omega
  let eAB : Fin rAB ≃ Fin rA ⊕ Fin rB := finSumFinEquiv.symm
  let νAB : Fin rAB → ℝ := Sum.elim μA (fun j ↦ γ * μB j) ∘ eAB
  let μpos : Fin rAB → ℝ := νAB ∘ σ
  have hμpos_pos : ∀ r, 0 < μpos r := fun r ↦ by
    dsimp only [μpos, νAB, Function.comp_apply]
    rcases eAB (σ r) with i | j; exacts [hμA_pos i, mul_pos hγ (hμB_pos j)]
  let r_m : Fin rAB := ⟨m - 1, by omega⟩
  have heig_val : hT.eigenvaluesInc ⟨dimH + (m - 1), hidx⟩ = μpos r_m := by
    rw [hInc ⟨dimH + (m - 1), hidx⟩, dite_eq_right (show ¬(dimH + (m - 1) < dimH) by omega)]
    exact congrArg μpos (Fin.ext (by change dimH + (m - 1) - dimH = m - 1; omega))
  -- Part 1: Courant–Fischer on W = Hᗮ via restriction of -T
  have hCF : μpos r_m =
      courantFischerSubspaceMinMax (kcmOperator A B M₀ γ) (harmonicSubspace A B)ᗮ m := by
    let T_lin := (kcmOperator A B M₀ γ).toEuclideanLin
    have hT_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hT
    let W := (harmonicSubspace A B)ᗮ
    have hneg_inv : ∀ x ∈ W, (-T_lin) x ∈ W := fun x _ y hy ↦ by
      have hTy : T_lin y = 0 := by
        rw [← LinearMap.mem_ker, ker_kcmOperator_eq_harmonic A B hM₀ hγ]; exact hy
      rw [LinearMap.neg_apply, inner_neg_right, ← hT_symm y x, hTy, inner_zero_left, neg_zero]
    have hneg_symm : (-T_lin).IsSymmetric := fun x y ↦ by
      simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right]
      exact congrArg Neg.neg (hT_symm x y)
    let S_W := (-T_lin).restrict hneg_inv
    have hS_W : S_W.IsSymmetric := hneg_symm.restrict_invariant hneg_inv
    let vW : Fin rAB → W := fun r ↦
      ⟨w (Sum.inr r), fun y hy ↦ by
        have hmem := hwR_mem r
        cases h : eAB (σ r) with
        | inl i =>
          rw [h] at hmem
          exact inner_eq_zero_symm.mp (Submodule.isOrtho_iff_inner_eq.mp
            (isOrtho_range_A_harmonicSubspace A B) _ hmem _ hy)
        | inr j =>
          rw [h] at hmem
          exact inner_eq_zero_symm.mp (Submodule.isOrtho_iff_inner_eq.mp
            (isOrtho_range_B_conjTranspose_harmonicSubspace A B) _ hmem _ hy)⟩
    have hvW_on : Orthonormal ℂ vW := by
      rw [orthonormal_iff_ite]; intro r₁ r₂
      change ⟪w (Sum.inr r₁), w (Sum.inr r₂)⟫_ℂ = _
      rw [w.inner_eq_ite]; simp only [Sum.inr.injEq]
    have hvW_span : ⊤ ≤ Submodule.span ℂ (Set.range vW) :=
      (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hvW_on.linearIndependent).trans
          (by rw [Fintype.card_fin, hdim_orth]))).symm.le
    let bW : OrthonormalBasis (Fin rAB) ℂ W := OrthonormalBasis.mk hvW_on hvW_span
    have hbW_eig : ∀ r, S_W (bW r) = ((-μpos r : ℝ) : ℂ) • bW r := fun r ↦ by
      apply Subtype.ext
      have hcoe : (bW r : EuclideanSpace ℂ n) = w (Sum.inr r) := by simp [bW, vW]
      change (-T_lin) (bW r : EuclideanSpace ℂ n) =
        ((-μpos r : ℝ) : ℂ) • (bW r : EuclideanSpace ℂ n)
      rw [hcoe, LinearMap.neg_apply, Complex.ofReal_neg, neg_smul, neg_inj]; exact heigR r
    have hCF_SW : -μpos r_m =
        ⨆ V : {V : Submodule ℂ W // Module.finrank ℂ V = (r_m : ℕ) + 1},
          ⨅ x : {x : W // x ∈ (V : Submodule ℂ W) ∧ ‖x‖ = 1},
            RCLike.re ⟪S_W (x : W), (x : W)⟫_ℂ := by
      have h := hS_W.eigenvalues_eq_iSup_iInf_re_inner hdim_orth r_m
      rwa [hS_W.eigenvalues_eq_of_eigenbasis hdim_orth bW
        (fun _ _ hab ↦ neg_le_neg (hμpos_mono hab)) hbW_eig] at h
    have hm_eq : (r_m : ℕ) + 1 = m := by simp [r_m]; omega
    let gE : {χ : Submodule ℂ (EuclideanSpace ℂ n) // χ ≤ W ∧ Module.finrank ℂ χ = m} → ℝ :=
      fun χ ↦ ⨆ x : {x : EuclideanSpace ℂ n //
          x ∈ (χ : Submodule ℂ (EuclideanSpace ℂ n)) ∧ ‖x‖ = 1},
        RCLike.re ⟪T_lin (x : EuclideanSpace ℂ n), (x : EuclideanSpace ℂ n)⟫_ℂ
    let subEquiv : {V : Submodule ℂ W // Module.finrank ℂ V = (r_m : ℕ) + 1} ≃
        {χ : Submodule ℂ (EuclideanSpace ℂ n) // χ ≤ W ∧ Module.finrank ℂ χ = m} :=
      { toFun := fun ⟨V, hV⟩ ↦ ⟨V.map W.subtype, Submodule.map_subtype_le W V,
          (Submodule.equivMapOfInjective W.subtype W.injective_subtype V).finrank_eq.symm.trans
            (hV.trans hm_eq)⟩
        invFun := fun ⟨χ, hχW, hχm⟩ ↦ ⟨χ.comap W.subtype, by
          have hmc : (χ.comap W.subtype).map W.subtype = χ :=
            Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
          have heq := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
            (χ.comap W.subtype)).finrank_eq
          rw [hmc, hχm, ← hm_eq] at heq; exact heq⟩
        left_inv := fun ⟨V, _⟩ ↦ Subtype.ext (Submodule.comap_map_eq_of_injective
          W.injective_subtype V)
        right_inv := fun ⟨χ, hχW, _⟩ ↦ Subtype.ext
          (Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])) }
    have hfg : ∀ V : {V : Submodule ℂ W // Module.finrank ℂ V = (r_m : ℕ) + 1},
        (⨅ x : {x : W // x ∈ (V : Submodule ℂ W) ∧ ‖x‖ = 1},
          RCLike.re ⟪S_W (x : W), (x : W)⟫_ℂ) = -gE (subEquiv V) := fun V ↦ by
      let χ := subEquiv V
      let vecEquiv : {x : W // x ∈ (V : Submodule ℂ W) ∧ ‖x‖ = 1} ≃
          {y : EuclideanSpace ℂ n // y ∈ (χ : Submodule ℂ (EuclideanSpace ℂ n)) ∧ ‖y‖ = 1} :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2.1, rfl⟩, x.2.2⟩
          invFun := fun y ↦ ⟨⟨y.1, χ.2.1 y.2.1⟩, by
            obtain ⟨z, hzV, hzy⟩ := Submodule.mem_map.mp y.2.1
            have hzeq : z = ⟨y.1, χ.2.1 y.2.1⟩ := Subtype.ext hzy
            rwa [← hzeq], y.2.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      have hinf1 : (⨅ x : {x : W // x ∈ (V : Submodule ℂ W) ∧ ‖x‖ = 1},
            RCLike.re ⟪S_W (x : W), (x : W)⟫_ℂ) =
          ⨅ x : {x : W // x ∈ (V : Submodule ℂ W) ∧ ‖x‖ = 1},
            -RCLike.re ⟪T_lin (vecEquiv x).1, (vecEquiv x).1⟫_ℂ :=
        iInf_congr fun x ↦ by
          change RCLike.re ⟪(-T_lin) x.1.1, x.1.1⟫_ℂ = -RCLike.re ⟪T_lin x.1.1, x.1.1⟫_ℂ
          rw [LinearMap.neg_apply, inner_neg_left, map_neg]
      rw [hinf1]
      change sInf (Set.range ((fun y : {y : EuclideanSpace ℂ n //
          y ∈ (χ : Submodule ℂ (EuclideanSpace ℂ n)) ∧ ‖y‖ = 1} ↦
          -RCLike.re ⟪T_lin y.1, y.1⟫_ℂ) ∘ vecEquiv)) =
        -sSup (Set.range fun y : {y : EuclideanSpace ℂ n //
          y ∈ (χ : Submodule ℂ (EuclideanSpace ℂ n)) ∧ ‖y‖ = 1} ↦
          RCLike.re ⟪T_lin y.1, y.1⟫_ℂ)
      rw [vecEquiv.surjective.range_comp _, ← Real.sInf_neg]
      congr 1; ext r; simp only [Set.mem_range, Set.mem_neg]
      exact ⟨fun ⟨y, hr⟩ ↦ ⟨y, by linarith⟩, fun ⟨y, hr⟩ ↦ ⟨y, by linarith⟩⟩
    rw [courantFischerSubspaceMinMax_def]; change μpos r_m = ⨅ χ, gE χ
    have hCF2 : -μpos r_m = -(⨅ χ, gE χ) := by
      simp_rw [hfg] at hCF_SW
      rw [hCF_SW]
      change sSup (Set.range ((fun χ ↦ -gE χ) ∘ subEquiv)) = -sInf (Set.range gE)
      rw [subEquiv.surjective.range_comp _, ← Real.sSup_neg]
      congr 1; ext r; simp only [Set.mem_range, Set.mem_neg]
      exact ⟨fun ⟨χ, hr⟩ ↦ ⟨χ, by linarith⟩, fun ⟨χ, hr⟩ ↦ ⟨χ, by linarith⟩⟩
    linarith
  -- Part 2: Combinatorial merge identity `μpos r_m = kcmMergeMinMax`
  have hMerge : μpos r_m = kcmMergeMinMax A B M₀ hM₀.isHermitian γ m := by
    rw [kcmMergeMinMax_def]
    let splits := (Finset.Icc 0 m).filter (fun m₁ ↦ m₁ ≤ rA ∧ m - m₁ ≤ rB)
    let hA_herm := isHermitian_mul_mul_conjTranspose A hM₀.isHermitian
    let hB_herm : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
    let valFn : ℕ → ℝ := fun m₁ ↦ max (posEigenvalue (A * M₀ * Aᴴ) hA_herm m₁)
      (γ * posEigenvalue (Bᴴ * B) hB_herm (m - m₁))
    let head : Finset (Fin rAB) := Finset.Iic r_m
    have hhead_card : head.card = m := by simp [head, Fin.card_Iic, r_m]; omega
    let headSum : Finset (Fin rA ⊕ Fin rB) := head.map (σ.trans eAB).toEmbedding
    let headA : Finset (Fin rA) := Finset.univ.filter (fun i ↦ Sum.inl i ∈ headSum)
    let headB : Finset (Fin rB) := Finset.univ.filter (fun j ↦ Sum.inr j ∈ headSum)
    let m₁₀ := headA.card
    let m₂₀ := headB.card
    let embL : Fin rA ↪ Fin rA ⊕ Fin rB := ⟨Sum.inl, Sum.inl_injective⟩
    let embR : Fin rB ↪ Fin rA ⊕ Fin rB := ⟨Sum.inr, Sum.inr_injective⟩
    have hm12_sum : m₁₀ + m₂₀ = m := by
      have hd : Disjoint (headA.map embL) (headB.map embR) := by
        simp [Finset.disjoint_left, embL, embR]
      have hu : headA.map embL ∪ headB.map embR = headSum := by
        ext (i | j) <;> simp [headA, headB, embL, embR]
      have hc : headA.card + headB.card = headSum.card := by
        rw [← Finset.card_map embL, ← Finset.card_map embR,
          ← Finset.card_union_of_disjoint hd, hu]
      rw [show m₁₀ = headA.card from rfl, show m₂₀ = headB.card from rfl,
        hc, Finset.card_map, hhead_card]
    have hm₁₀_mem : m₁₀ ∈ splits := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.zero_le _, by omega⟩, (Finset.card_le_univ headA).trans (by simp),
        by have := (Finset.card_le_univ headB).trans (by simp : Fintype.card (Fin rB) ≤ rB); omega⟩
    have hne : splits.Nonempty := ⟨m₁₀, hm₁₀_mem⟩
    change μpos r_m = if h : splits.Nonempty then splits.inf' h valFn else 0
    rw [dite_eq_left hne]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro m₁ hm₁
      rw [Finset.mem_filter, Finset.mem_Icc] at hm₁
      obtain ⟨⟨_, hm₁_le_m⟩, hm₁_rA, hm₂_rB⟩ := hm₁
      let m₂ := m - m₁
      let subA : Finset (Fin rA) := Finset.univ.filter (fun i : Fin rA ↦ i.1 < m₁)
      let subB : Finset (Fin rB) := Finset.univ.filter (fun j : Fin rB ↦ j.1 < m₂)
      let S_m12 : Finset (Fin rAB) :=
        ((subA.map embL) ∪ (subB.map embR)).map (σ.trans eAB).symm.toEmbedding
      have hS_card : S_m12.card = m := by
        have hd : Disjoint (subA.map embL) (subB.map embR) := by
          simp [Finset.disjoint_left, embL, embR]
        rw [Finset.card_map, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map,
          fin_filter_lt_card hm₁_rA, fin_filter_lt_card hm₂_rB]; omega
      obtain ⟨r, hrS, hrm_le⟩ := exists_ge_of_card_eq hm1 (by omega : m ≤ rAB) hS_card
      obtain ⟨s, hs, hs_eq⟩ := Finset.mem_map.mp hrS
      have hsr : eAB (σ r) = s := by simpa using (congrArg (σ.trans eAB) hs_eq).symm
      rcases Finset.mem_union.mp hs with hsA | hsB
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hsA
        have hi_lt : i.1 < m₁ := (Finset.mem_filter.mp hi).2
        have hval_r : μpos r = μA i := by simp [μpos, νAB, hsr, embL]
        calc μpos r_m ≤ μpos r := hμpos_mono hrm_le
          _ = μA i := hval_r
          _ ≤ μA ⟨m₁ - 1, by omega⟩ := hμA_mono (show i.1 ≤ m₁ - 1 by omega)
          _ = posEigenvalue (A * M₀ * Aᴴ) hA_herm m₁ := by
            rw [hμA_eq ⟨m₁ - 1, by omega⟩]; congr 1; dsimp only; omega
          _ ≤ valFn m₁ := le_max_left _ _
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hsB
        have hj_lt : j.1 < m₂ := (Finset.mem_filter.mp hj).2
        have hval_r : μpos r = γ * μB j := by simp [μpos, νAB, hsr, embR]
        calc μpos r_m ≤ μpos r := hμpos_mono hrm_le
          _ = γ * μB j := hval_r
          _ ≤ γ * μB ⟨m₂ - 1, by omega⟩ :=
            mul_le_mul_of_nonneg_left (hμB_mono (show j.1 ≤ m₂ - 1 by omega)) hγ.le
          _ = γ * posEigenvalue (Bᴴ * B) hB_herm m₂ := by
            rw [hμB_eq ⟨m₂ - 1, by omega⟩]; congr 2; dsimp only; omega
          _ ≤ valFn m₁ := le_max_right _ _
    · refine (Finset.inf'_le valFn hm₁₀_mem).trans ?_
      dsimp only [valFn]; rw [show m - m₁₀ = m₂₀ by omega]
      refine max_le ?_ ?_
      · by_cases hm₁₀0 : m₁₀ = 0
        · rw [hm₁₀0, posEigenvalue_zero]; exact (hμpos_pos r_m).le
        · have hm₁₀_rA : m₁₀ ≤ rA := ((Finset.mem_filter.mp hm₁₀_mem).2).1
          obtain ⟨i, hi_mem, hi_ge⟩ := exists_ge_of_card_eq (by omega) hm₁₀_rA rfl
          obtain ⟨r, hr_head, hr_eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hi_mem).2
          have hsr : eAB (σ r) = Sum.inl i := hr_eq
          have hμ_r : μA i = μpos r := by
            dsimp only [μpos, νAB, Function.comp_apply]; rw [hsr]; rfl
          calc posEigenvalue (A * M₀ * Aᴴ) hA_herm m₁₀
              = μA ⟨m₁₀ - 1, by omega⟩ := by
                  rw [hμA_eq ⟨m₁₀ - 1, by omega⟩]; congr 1; dsimp only; omega
            _ ≤ μA i := hμA_mono hi_ge
            _ = μpos r := hμ_r
            _ ≤ μpos r_m := hμpos_mono (Finset.mem_Iic.mp hr_head)
      · by_cases hm₂₀0 : m₂₀ = 0
        · rw [hm₂₀0, posEigenvalue_zero, mul_zero]; exact (hμpos_pos r_m).le
        · have hm₂₀_rB : m₂₀ ≤ rB := by
            have := ((Finset.mem_filter.mp hm₁₀_mem).2).2; omega
          obtain ⟨j, hj_mem, hj_ge⟩ := exists_ge_of_card_eq (by omega) hm₂₀_rB rfl
          obtain ⟨r, hr_head, hr_eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hj_mem).2
          have hsr : eAB (σ r) = Sum.inr j := hr_eq
          have hμ_r : γ * μB j = μpos r := by
            dsimp only [μpos, νAB, Function.comp_apply]; rw [hsr]; rfl
          calc γ * posEigenvalue (Bᴴ * B) hB_herm m₂₀
              = γ * μB ⟨m₂₀ - 1, by omega⟩ := by
                rw [hμB_eq ⟨m₂₀ - 1, by omega⟩]; congr 2; dsimp only; omega
            _ ≤ γ * μB j := mul_le_mul_of_nonneg_left (hμB_mono hj_ge) hγ.le
            _ = μpos r := hμ_r
            _ ≤ μpos r_m := hμpos_mono (Finset.mem_Iic.mp hr_head)
  exact ⟨heig_val.trans hCF, heig_val.trans hMerge⟩

/-- Spurious-free threshold criterion: if `0 < γ`, `B * A = 0`, `m ≤ rank (A * M₀ * Aᴴ)`,
and either `rank (Bᴴ * B) = 0` or `λ^A_m < γ * λ^B_1`, then for all `i < m`, the
`(dim H + i)`-th ascending eigenvalue of `kcmOperator A B M₀ γ` equals `λ^A_{i + 1}`. -/
theorem kcmOperator_spuriousFree_of_gt {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℂ} {B : Matrix p n ℂ}
    {M₀ : Matrix n n ℂ} (hM₀ : M₀.PosDef) (hBA : B * A = 0) {γ : ℝ} (hγ : 0 < γ)
    {m : ℕ} (hm : m ≤ (A * M₀ * Aᴴ).rank)
    (hcrit : ∀ (_ : 1 ≤ m) (_ : 1 ≤ (Bᴴ * B).rank),
      posEigenvalue (A * M₀ * Aᴴ) (isHermitian_mul_mul_conjTranspose A hM₀.isHermitian) m <
        γ * posEigenvalue (Bᴴ * B) (Matrix.isHermitian_conjTranspose_mul_self B) 1) :
    let hT := isHermitian_kcmOperator A B hM₀.isHermitian γ
    let dimH := Module.finrank ℂ (harmonicSubspace A B)
    let hA := isHermitian_mul_mul_conjTranspose A hM₀.isHermitian
    ∀ (i : ℕ) (hi : i < m),
      have hidx : dimH + i < Fintype.card n := by
        classical
        obtain ⟨_, _, _, _, hdim_sum, _⟩ := kcm_sorted_eigenbasis hM₀ hBA hγ; omega
      hT.eigenvaluesInc ⟨dimH + i, hidx⟩ = posEigenvalue (A * M₀ * Aᴴ) hA (i + 1) := by
  classical
  intro hT dimH hA i hi hidx
  obtain ⟨_, _, _, _, hdim_sum, _⟩ := kcm_sorted_eigenbasis hM₀ hBA hγ
  have hi_le_orth : i + 1 ≤ Module.finrank ℂ ↥(harmonicSubspace A B)ᗮ := by
    have horth := Submodule.finrank_add_finrank_orthogonal (harmonicSubspace A B)
    rw [finrank_euclideanSpace] at horth; omega
  have hCF := (kcmOperator_eigenvalues_courantFischer hM₀ hBA hγ (by omega) hi_le_orth).2
  have hidx_eq : (⟨dimH + i, hidx⟩ : Fin (Fintype.card n)) =
      ⟨dimH + (i + 1 - 1), by omega⟩ := Fin.ext (by simp)
  rw [hidx_eq, hCF, kcmMergeMinMax_def]
  let hB : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  let splits := (Finset.Icc 0 (i + 1)).filter
    (fun m₁ ↦ m₁ ≤ (A * M₀ * Aᴴ).rank ∧ i + 1 - m₁ ≤ (Bᴴ * B).rank)
  have hm_in : i + 1 ∈ splits := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, le_rfl⟩, by omega, by simp⟩
  have hne : splits.Nonempty := ⟨i + 1, hm_in⟩
  change (if h : splits.Nonempty then
      splits.inf' h (fun m₁ ↦ max (posEigenvalue (A * M₀ * Aᴴ) hA m₁)
        (γ * posEigenvalue (Bᴴ * B) hB (i + 1 - m₁))) else 0) = _
  rw [dite_eq_left hne]
  have hpos_mono : ∀ {P : Matrix n n ℂ} (hP : P.IsHermitian) {a b : ℕ},
      1 ≤ a → a ≤ b → b ≤ P.rank → posEigenvalue P hP a ≤ posEigenvalue P hP b := by
    intro P hP a b ha1 hab hb
    rw [posEigenvalue_of_pos_le hP ha1 (hab.trans hb),
      posEigenvalue_of_pos_le hP (ha1.trans hab) hb]
    exact hP.eigenvaluesInc_mono (show Fintype.card n - P.rank + (a - 1) ≤
      Fintype.card n - P.rank + (b - 1) by omega)
  apply le_antisymm
  · refine (Finset.inf'_le _ hm_in).trans ?_
    have hpos_i1 : 0 ≤ posEigenvalue (A * M₀ * Aᴴ) hA (i + 1) := by
      rw [posEigenvalue_of_pos_le hA (by omega) (by omega)]
      exact (hM₀.posSemidef.mul_mul_conjTranspose_same A).eigenvaluesInc_nonneg _
    rw [Nat.sub_self, posEigenvalue_zero, mul_zero, max_eq_left hpos_i1]
  · rw [Finset.le_inf'_iff]; intro m₁ hm₁
    rw [Finset.mem_filter, Finset.mem_Icc] at hm₁
    obtain ⟨⟨_, hm₁_le⟩, _, hm₂_rB⟩ := hm₁
    by_cases heq : m₁ = i + 1
    · subst heq; exact le_max_left _ _
    · have hm₂_pos : 1 ≤ i + 1 - m₁ := by omega
      have hlt_crit := hcrit (by omega) (hm₂_pos.trans hm₂_rB)
      have hle1 := hpos_mono hA (by omega : 1 ≤ i + 1) (by omega) hm
      have hle2 := mul_le_mul_of_nonneg_left (hpos_mono hB le_rfl hm₂_pos hm₂_rB) hγ.le
      exact ((hle1.trans hlt_crit.le).trans hle2).trans (le_max_right _ _)

end Section32Variational

end

end Papers.arxiv_2503_19379

end
