module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank de Hoog, Markus Hegland,
   "Determinant-Based Error Bounds for CUR Matrix Approximation: Oversampling and Volume
   Sampling", arXiv:2512.15102, https://arxiv.org/abs/2512.15102. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2512_15102.LocalBounds

/-!
# Volume Sampling and Oversampling Interpolation Error Bounds

This module formalizes Sections 3.1–3.3 of `arXiv:2512.15102`, establishing the global randomized
CUR framework under row-oversampled volume sampling and proving exact and upper bounds on the
expected block and global Frobenius errors:

- Volume-sampling normalization factor `volumeSamplingNorm`, probability distribution
  `volumeSamplingProb` (with nonnegativity and unit-mass normalization), and expectation operator
  `volumeSamplingExpectation`.
- Closed-form normalization factor `volumeSamplingNorm_eq` (`ζ = C(m - k, r - k) * ‖C_k(M)‖_F^2`).
- Exact expected error of the `B` block `expected_cur_blockB_error_eq`.
- Upper bound on the expected error of the `D` block `expected_cur_blockD_error_le`.
- Combined oversampling interpolation bound `expected_cur_frobenius_error_le`, together with the
  no-oversampling (`r = k`, factor `(k + 1)^2`) and full-oversampling (`r = m`, factor `k + 1`)
  specializations.

## Main declarations

* `Papers.«arxiv-2512.15102».volumeSamplingNorm`
* `Papers.«arxiv-2512.15102».volumeSamplingProb`
* `Papers.«arxiv-2512.15102».volumeSamplingPMF`
* `Papers.«arxiv-2512.15102».volumeSamplingExpectation`
* `Papers.«arxiv-2512.15102».volumeSamplingExpectation_eq_pmf_sum`
* `Papers.«arxiv-2512.15102».volumeSamplingNorm_eq`
* `Papers.«arxiv-2512.15102».sum_volumeSamplingProb_eq_one`
* `Papers.«arxiv-2512.15102».expected_cur_blockB_error_eq`
* `Papers.«arxiv-2512.15102».expected_cur_blockD_error_le`
* `Papers.«arxiv-2512.15102».oversamplingFactor`
* `Papers.«arxiv-2512.15102».expected_cur_frobenius_error_le`

## Source correspondence

* Volume-sampling probability and normalization factor (`section3.tex`, `def:volume-sampling`,
  `thm:volume-sampling-normalisation`, `arXiv:2512.15102`): `volumeSamplingNorm`,
  `volumeSamplingProb`, `volumeSamplingExpectation`, `volumeSamplingNorm_eq`,
  `sum_volumeSamplingProb_eq_one`.
* Expected error of `B` component (`section3.tex`, `thm:error-B`, `arXiv:2512.15102`):
  `expected_cur_blockB_error_eq`.
* Expected error of `D` component (`section3.tex`, `thm:error-D`, `eq:errD`, `arXiv:2512.15102`):
  `expected_cur_blockD_error_le`.
* Interpolation error bound for oversampling (`section3.tex`, `thm:interpolation-bound`,
  `arXiv:2512.15102`): `oversamplingFactor`, `expected_cur_frobenius_error_le`,
  `oversamplingFactor_at_no_oversampling`, `oversamplingFactor_at_full_oversampling`.
-/

namespace Papers.arxiv_2512_15102

open scoped Matrix Papers.arxiv_2512_15102

public section

section CombinatorialLemmas

private lemma succ_mul_choose_eq (a b : ℕ) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < b + 1),
        Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
      simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      have h3 := Nat.choose_succ_succ (a + 1) (b + 1)
      have h4 := Nat.choose_succ_succ a b
      calc
        (a + 2) * Nat.choose (a + 1) (b + 1)
            = (a + 1) * Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 1) := by ring
        _ = (a + 1) * Nat.choose a b + (a + 1) * Nat.choose a (b + 1) +
              Nat.choose (a + 1) (b + 1) := by rw [h4]; ring
        _ = (b + 1) * Nat.choose (a + 1) (b + 1) + (b + 2) * Nat.choose (a + 1) (b + 2) +
              Nat.choose (a + 1) (b + 1) := by rw [h1, h2]
        _ = (b + 2) * (Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 2)) := by ring
        _ = (b + 2) * Nat.choose (a + 2) (b + 2) := by rw [← h3]

private lemma succ_sub_mul_choose_eq (a b : ℕ) (hb : b ≤ a + 1) :
    (a + 1 - b) * Nat.choose (a + 1) b = (a + 1) * Nat.choose a b := by
  cases b with
  | zero => simp
  | succ b' =>
    have h1 := succ_mul_choose_eq a b'
    have h2 : Nat.choose (a + 1) (b' + 1) = Nat.choose a b' + Nat.choose a (b' + 1) :=
      Nat.choose_succ_succ a b'
    have hsplit : (a + 1 - (b' + 1)) * Nat.choose (a + 1) (b' + 1) +
        (b' + 1) * Nat.choose (a + 1) (b' + 1) =
        (a + 1) * Nat.choose a b' + (a + 1) * Nat.choose a (b' + 1) := by
      calc
        (a + 1 - (b' + 1)) * Nat.choose (a + 1) (b' + 1) +
            (b' + 1) * Nat.choose (a + 1) (b' + 1)
            = (a + 1) * Nat.choose (a + 1) (b' + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hb]
        _ = (a + 1) * (Nat.choose a b' + Nat.choose a (b' + 1)) := by rw [h2]
        _ = (a + 1) * Nat.choose a b' + (a + 1) * Nat.choose a (b' + 1) := by rw [Nat.mul_add]
    rw [← h1] at hsplit
    omega

/-- Number of `r`-element subsets of `Fin m` containing a fixed `p`-element subset `K` equals
`Nat.choose (m - p) (r - p)` whenever `p ≤ r` and `r ≤ m`. -/
theorem card_powersetCard_superset {m r p : ℕ} {K : Finset (Fin m)}
    (hK : K.card = p) (hpr : p ≤ r) (_hrm : r ≤ m) :
    (((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun I ↦ K ⊆ I)).card =
      Nat.choose (m - p) (r - p) := by
  have hbij : (((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun I ↦ K ⊆ I)).card =
      (Kᶜ.powersetCard (r - p)).card := by
    refine Finset.card_bij
      (fun I _ ↦ I \ K)
      (fun I hI ↦ by
        have hIr : I.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
        have hsub : K ⊆ I := (Finset.mem_filter.mp hI).2
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hIr, hK])
      (fun I₁ hI₁ I₂ hI₂ heq ↦ by
        have hsub₁ : K ⊆ I₁ := (Finset.mem_filter.mp hI₁).2
        have hsub₂ : K ⊆ I₂ := (Finset.mem_filter.mp hI₂).2
        rw [← Finset.union_sdiff_of_subset hsub₁, ← Finset.union_sdiff_of_subset hsub₂, heq])
      (fun S hS ↦ by
        have hsub_compl : S ⊆ Kᶜ := (Finset.mem_powersetCard.mp hS).1
        have hScard : S.card = r - p := (Finset.mem_powersetCard.mp hS).2
        have hdisj : Disjoint K S :=
          Finset.disjoint_left.mpr fun x hxK hxS ↦ Finset.mem_compl.mp (hsub_compl hxS) hxK
        refine ⟨K ∪ S, Finset.mem_filter.mpr ⟨?_, Finset.subset_union_left⟩, ?_⟩
        · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_union_of_disjoint hdisj, hK, hScard]
          omega
        · exact Finset.union_sdiff_cancel_left hdisj)
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hK]

/-- Cauchy–Binet subset expansion for `curBlockA M I J` when `J.card = q`: the Gram determinant of
`M_{I, J}` equals the sum of Gram determinants `M_{H, J}` over all `q`-element subsets `H ⊆ I`. -/
theorem gramDet_curBlockA_eq_sum_subsets {m n q : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) {J : Finset (Fin n)} (hJ : J.card = q) :
    gramDet (curBlockA M I J) =
      ∑ H ∈ ((Finset.univ : Finset (Fin m)).powersetCard q).filter (fun H ↦ H ⊆ I),
        gramDet (curBlockA M H J) := by
  let r' := I.card
  let eI : Fin r' ≃ I := (I.orderIsoOfFin rfl).toEquiv
  let eJ : Fin q ≃ J := (J.orderIsoOfFin hJ).toEquiv
  have hre := gramDet_submatrix_equiv (curBlockA M I J) eI eJ
  have hsub : (curBlockA M I J).submatrix eI eJ =
      M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hJ) := by
    ext a b
    simp [eI, eJ]
  rw [hsub] at hre
  rw [← hre, gramDet_eq_sum_row_minors_sq]
  let T := ((Finset.univ : Finset (Fin r')).powersetCard q).attach
  change (∑ S ∈ T, ((M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hJ)).submatrix
    (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2) id).det ^ 2) = _
  refine Finset.sum_bij
    (fun S _ ↦ S.1.map (I.orderEmbOfFin rfl).toEmbedding)
    (fun S _ ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_map, (Finset.mem_powersetCard.mp S.2).2]
      · intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.orderEmbOfFin_mem I rfl a)
    (fun S₁ _ S₂ _ heq ↦ Subtype.ext (Finset.map_inj.mp heq))
    (fun H hH ↦ by
      have hHq : H.card = q := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
      have hHsub : H ⊆ I := (Finset.mem_filter.mp hH).2
      let S0 : Finset (Fin r') := Finset.univ.filter (fun a ↦ I.orderEmbOfFin rfl a ∈ H)
      have hmap : S0.map (I.orderEmbOfFin rfl).toEmbedding = H := by
        ext x
        simp only [S0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
           RelEmbedding.coe_toEmbedding]
        refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
        have hxI : x ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin I rfl]
          exact hHsub hx
        obtain ⟨a, rfl⟩ := hxI
        exact ⟨a, hx, rfl⟩
      have hS0mem : S0 ∈ (Finset.univ : Finset (Fin r')).powersetCard q := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map, hHq] at hc
        exact hc
      exact ⟨⟨S0, hS0mem⟩, Finset.mem_attach _ _, hmap⟩)
    (fun S _ ↦ by
      have hSq : S.1.card = q := (Finset.mem_powersetCard.mp S.2).2
      let H := S.1.map (I.orderEmbOfFin rfl).toEmbedding
      have hHq : H.card = q := by rw [Finset.card_map, hSq]
      have hreH := gramDet_submatrix_equiv (curBlockA M H J)
        (H.orderIsoOfFin hHq).toEquiv eJ
      have hsubH : (curBlockA M H J).submatrix (H.orderIsoOfFin hHq).toEquiv eJ =
          M.submatrix (H.orderEmbOfFin hHq) (J.orderEmbOfFin hJ) := by
        ext a b
        simp [eJ]
      rw [hsubH] at hreH
      rw [← hreH, gramDet_def, Matrix.det_mul, Matrix.det_transpose, ← sq]
      have hemb : ∀ j : Fin q,
          H.orderEmbOfFin hHq j = I.orderEmbOfFin rfl (S.1.orderEmbOfFin hSq j) := by
        classical
        let f := S.1.orderEmbOfFin hSq
        let g := H.orderEmbOfFin hHq
        have hmem : ∀ a : Fin q, ∃ b : Fin q, g b = I.orderEmbOfFin rfl (f a) := by
          intro a
          have ha : I.orderEmbOfFin rfl (f a) ∈ (H : Set (Fin m)) :=
            Finset.mem_coe.mpr
              (Finset.mem_map_of_mem (I.orderEmbOfFin rfl).toEmbedding
                (Finset.orderEmbOfFin_mem S.1 hSq a))
          have hrange := Finset.range_orderEmbOfFin H hHq
          have ha' : I.orderEmbOfFin rfl (f a) ∈ Set.range g := by
            rw [hrange]
            exact ha
          exact Set.mem_range.mp ha'
        let idx : Fin q → Fin q := fun a ↦ Classical.choose (hmem a)
        have hspec : ∀ a : Fin q, g (idx a) = I.orderEmbOfFin rfl (f a) :=
          fun a ↦ Classical.choose_spec (hmem a)
        have hstrict : StrictMono idx := by
          intro a₁ a₂ hlt
          have hglt : g (idx a₁) < g (idx a₂) := by
            rw [hspec a₁, hspec a₂]
            exact (I.orderEmbOfFin rfl).strictMono (f.strictMono hlt)
          exact g.strictMono.lt_iff_lt.mp hglt
        have hid : idx = id := by
          funext x
          have hle : x ≤ idx x := hstrict.id_le x
          let revIdx : Fin q → Fin q := fun y ↦ (idx y.rev).rev
          have hrevStrict : StrictMono revIdx :=
            fun a b hab ↦ Fin.rev_lt_rev.mpr (hstrict (Fin.rev_lt_rev.mpr hab))
          have hge : idx x ≤ x := by
            simpa [revIdx, Fin.rev_rev, Fin.le_rev_iff] using hrevStrict.id_le x.rev
          exact le_antisymm hge hle
        intro j
        have hj := hspec j
        rw [hid, id_eq] at hj
        exact hj
      congr 2
      ext a b
      simp only [Matrix.submatrix_apply, id_eq]
      rw [hemb a])

end CombinatorialLemmas

section VolumeSamplingCore

/-- Volume-sampling normalization factor
`ζ = ∑_{I ∈ S_r(m)} ∑_{J ∈ S_k(n)} det(M_{I,J}ᵀ M_{I,J})`. -/
def volumeSamplingNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r k : ℕ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
    ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      gramDet (curBlockA M I J)

/-- Volume-sampling probability `p(I, J) = ζ⁻¹ * det(M_{I,J}ᵀ M_{I,J})`. -/
noncomputable def volumeSamplingProb {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r k : ℕ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : ℝ :=
  (volumeSamplingNorm M r k)⁻¹ * gramDet (curBlockA M I J)

/-- Expectation `𝔼[f(I, J)] = ∑_{I ∈ S_r(m)} ∑_{J ∈ S_k(n)} p(I, J) * f(I, J)` with respect to
row-oversampled volume sampling. -/
noncomputable def volumeSamplingExpectation {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (r k : ℕ) (f : Finset (Fin m) → Finset (Fin n) → ℝ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
    ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      volumeSamplingProb M r k I J * f I J

theorem volumeSamplingExpectation_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (r k : ℕ) (f : Finset (Fin m) → Finset (Fin n) → ℝ) :
    volumeSamplingExpectation M r k f =
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          volumeSamplingProb M r k I J * f I J := by
  rfl

/-- Every Gram determinant `gramDet A` is nonnegative. -/
theorem gramDet_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    0 ≤ gramDet A := by
  rw [gramDet_def]
  have hHerm : (Aᵀ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  rw [hHerm.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun j _ ↦ by
    simpa using Matrix.eigenvalues_conjTranspose_mul_self_nonneg A j

/-- Volume-sampling probabilities are nonnegative for all subsets `(I, J)`. -/
theorem volumeSamplingProb_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (r k : ℕ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    0 ≤ volumeSamplingProb M r k I J := by
  have hζ : 0 ≤ volumeSamplingNorm M r k :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ gramDet_nonneg _
  exact mul_nonneg (inv_nonneg.mpr hζ) (gramDet_nonneg _)

private lemma compoundMatrix_norm_sq_eq_sum_curBlockA {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (q : ℕ) :
    ‖compoundMatrix M q‖ ^ 2 =
      ∑ H ∈ (Finset.univ : Finset (Fin m)).powersetCard q,
        ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
          gramDet (curBlockA M H K) := by
  rw [frobenius_norm_sq_compoundMatrix]
  refine Finset.sum_congr rfl fun H _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
  congr 1
  ext i j
  simp [curBlockA_apply]

/-- **Volume-sampling normalization factor** (`thm:volume-sampling-normalisation`): for any
`M : Matrix (Fin m) (Fin n) ℝ` and integers `k ≤ r` with `r ≤ m`,
`volumeSamplingNorm M r k = Nat.choose (m - k) (r - k) * ‖compoundMatrix M k‖ ^ 2`. -/
theorem volumeSamplingNorm_eq {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) :
    volumeSamplingNorm M r k = (Nat.choose (m - k) (r - k) : ℝ) * ‖compoundMatrix M k‖ ^ 2 := by
  unfold volumeSamplingNorm
  rw [Finset.sum_comm]
  have hexpand : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r, gramDet (curBlockA M I J)) =
        (Nat.choose (m - k) (r - k) : ℝ) *
          ∑ K ∈ (Finset.univ : Finset (Fin m)).powersetCard k, gramDet (curBlockA M K J) := by
    intro J hJ
    have hJk : J.card = k := (Finset.mem_powersetCard.mp hJ).2
    have hI : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        gramDet (curBlockA M I J) =
          ∑ K ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun K ↦ K ⊆ I),
            gramDet (curBlockA M K J) :=
      fun I _ ↦ gramDet_curBlockA_eq_sum_subsets M I hJk
    rw [Finset.sum_congr rfl hI]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const,
      card_powersetCard_superset (Finset.mem_powersetCard.mp hK).2 hkr hrm, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hexpand, ← Finset.mul_sum, Finset.sum_comm,
    ← compoundMatrix_norm_sq_eq_sum_curBlockA M k]

/-- Under `k ≤ r ≤ m` and `k ≤ M.rank`, `volumeSamplingNorm M r k` is strictly positive and the
volume-sampling probabilities sum to `1`. -/
theorem sum_volumeSamplingProb_eq_one {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hrank : k ≤ M.rank) :
    0 < volumeSamplingNorm M r k ∧
      (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          volumeSamplingProb M r k I J) = 1 := by
  have hchoose_pos : 0 < (Nat.choose (m - k) (r - k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - k ≤ m - k)
  have hcomp_pos : 0 < ‖compoundMatrix M k‖ ^ 2 :=
    (compoundMatrix_norm_sq_pos_iff_le_rank M).mpr hrank
  have hζ_pos : 0 < volumeSamplingNorm M r k := by
    rw [volumeSamplingNorm_eq M hkr hrm]
    exact mul_pos hchoose_pos hcomp_pos
  refine ⟨hζ_pos, ?_⟩
  simp_rw [volumeSamplingProb, ← Finset.mul_sum]
  change (volumeSamplingNorm M r k)⁻¹ * volumeSamplingNorm M r k = 1
  exact inv_mul_cancel₀ hζ_pos.ne'

/-- Discrete probability mass function (`PMF`) on `Finset (Fin m) × Finset (Fin n)` induced by
row-oversampled volume sampling on `S_r(m) × S_k(n)` when `k ≤ r ≤ m` and `k ≤ M.rank`. -/
noncomputable def volumeSamplingPMF {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hrank : k ≤ M.rank) :
    PMF (Finset (Fin m) × Finset (Fin n)) :=
  ⟨fun p ↦ if p.1.card = r ∧ p.2.card = k then
      ENNReal.ofReal (volumeSamplingProb M r k p.1 p.2) else 0, by
    have hsum : (∑ p : Finset (Fin m) × Finset (Fin n),
        if p.1.card = r ∧ p.2.card = k then
          ENNReal.ofReal (volumeSamplingProb M r k p.1 p.2) else 0) = 1 := by
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ I : Finset (Fin m),
          (∑ J : Finset (Fin n),
            if I.card = r ∧ J.card = k then
              ENNReal.ofReal (volumeSamplingProb M r k I J) else 0) =
          if I.card = r then
            ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ENNReal.ofReal (volumeSamplingProb M r k I J)
          else 0 := by
        intro I
        by_cases hI : I.card = r
        · simp only [hI, true_and, ↓reduceIte, ← Finset.sum_filter]
          congr 1
          ext J
          simp [Finset.mem_powersetCard]
        · simp [hI]
      simp_rw [hsplit, ← Finset.sum_filter]
      have hIset : (Finset.univ : Finset (Finset (Fin m))).filter (fun I ↦ I.card = r) =
          (Finset.univ : Finset (Fin m)).powersetCard r := by
        ext I
        simp [Finset.mem_powersetCard]
      rw [hIset]
      have hofReal1 : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ENNReal.ofReal (volumeSamplingProb M r k I J)) =
          ENNReal.ofReal (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            volumeSamplingProb M r k I J) :=
        fun I _ ↦
          (ENNReal.ofReal_sum_of_nonneg fun J _ ↦ volumeSamplingProb_nonneg M r k I J).symm
      rw [Finset.sum_congr rfl hofReal1, ← ENNReal.ofReal_sum_of_nonneg
        (fun I _ ↦ Finset.sum_nonneg fun J _ ↦ volumeSamplingProb_nonneg M r k I J),
        (sum_volumeSamplingProb_eq_one M hkr hrm hrank).2, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
theorem volumeSamplingPMF_apply {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hrank : k ≤ M.rank)
    (p : Finset (Fin m) × Finset (Fin n)) :
    volumeSamplingPMF M hkr hrm hrank p =
      if p.1.card = r ∧ p.2.card = k then
        ENNReal.ofReal (volumeSamplingProb M r k p.1 p.2) else 0 := by
  rfl

/-- `volumeSamplingExpectation M r k f` coincides with the discrete expectation against the
probability mass function `volumeSamplingPMF M hkr hrm hrank`. -/
theorem volumeSamplingExpectation_eq_pmf_sum {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hrank : k ≤ M.rank)
    (f : Finset (Fin m) → Finset (Fin n) → ℝ) :
    volumeSamplingExpectation M r k f =
      ∑ p : Finset (Fin m) × Finset (Fin n),
        (volumeSamplingPMF M hkr hrm hrank p).toReal * f p.1 p.2 := by
  rw [volumeSamplingExpectation_def, Fintype.sum_prod_type]
  symm
  have hsplit : ∀ I : Finset (Fin m),
      (∑ J : Finset (Fin n), (volumeSamplingPMF M hkr hrm hrank (I, J)).toReal * f I J) =
      if I.card = r then
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          volumeSamplingProb M r k I J * f I J
      else 0 := by
    intro I
    by_cases hI : I.card = r
    · simp only [hI, ↓reduceIte]
      have hJ : ∀ J : Finset (Fin n),
          (volumeSamplingPMF M hkr hrm hrank (I, J)).toReal * f I J =
          if J.card = k then volumeSamplingProb M r k I J * f I J else 0 := by
        intro J
        rw [volumeSamplingPMF_apply]
        dsimp only
        by_cases hJk : J.card = k
        · simp only [hI, hJk, and_self, ↓reduceIte,
            ENNReal.toReal_ofReal (volumeSamplingProb_nonneg M r k I J)]
        · simp only [hI, hJk, and_false, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
      simp_rw [hJ, ← Finset.sum_filter]
      congr 1
      ext J
      simp [Finset.mem_powersetCard]
    · simp only [hI, ↓reduceIte]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      rw [volumeSamplingPMF_apply]
      dsimp only
      simp only [hI, false_and, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  simp_rw [hsplit, ← Finset.sum_filter]
  congr 1
  ext I
  simp [Finset.mem_powersetCard]

end VolumeSamplingCore

section BlockErrorExpectations

private noncomputable def finInsertLastEquiv {n k : ℕ} {J : Finset (Fin n)} (hJ : J.card = k)
    {j : Fin n} (hj : j ∉ J) :
    Fin (k + 1) ≃ (↑(insert j J) : Type _) :=
  let f : Fin (k + 1) → (↑(insert j J) : Type _) :=
    Fin.lastCases ⟨j, Finset.mem_insert_self j J⟩ fun a ↦
      ⟨J.orderEmbOfFin hJ a, Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem J hJ a)⟩
  have hinj : Function.Injective f := by
    intro x y
    refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y <;>
      intro hxy
    · rfl
    · dsimp only [f] at hxy
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
      have hv : j = J.orderEmbOfFin hJ y' := Subtype.mk.inj hxy
      exact False.elim (hj (hv ▸ Finset.orderEmbOfFin_mem J hJ y'))
    · dsimp only [f] at hxy
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
      have hv : J.orderEmbOfFin hJ x' = j := Subtype.mk.inj hxy
      exact False.elim (hj (hv ▸ Finset.orderEmbOfFin_mem J hJ x'))
    · dsimp only [f] at hxy
      simp only [Fin.lastCases_castSucc] at hxy
      exact congrArg Fin.castSucc
        ((J.orderEmbOfFin hJ).injective (Subtype.mk.inj hxy))
  have hcard : Fintype.card (Fin (k + 1)) = Fintype.card (↑(insert j J) : Type _) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    simp [hj, hJ]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma finInsertLastEquiv_castSucc {n k : ℕ} {J : Finset (Fin n)} (hJ : J.card = k)
    {j : Fin n} (hj : j ∉ J) (a : Fin k) :
    (finInsertLastEquiv hJ hj (Fin.castSucc a)).1 = J.orderEmbOfFin hJ a := by
  simp [finInsertLastEquiv]

private lemma finInsertLastEquiv_last {n k : ℕ} {J : Finset (Fin n)} (hJ : J.card = k)
    {j : Fin n} (hj : j ∉ J) :
    (finInsertLastEquiv hJ hj (Fin.last k)).1 = j := by
  simp [finInsertLastEquiv]

private lemma gramDet_mul_blockB_error_sq {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) {J : Finset (Fin n)} (hJ : J.card = k) :
    gramDet (curBlockA M I J) *
        ‖(1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J‖ ^ 2 =
      ∑ K ∈ ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter (fun K ↦ J ⊆ K),
        gramDet (curBlockA M I K) := by
  let r' := I.card
  let eI : Fin r' ≃ I := (I.orderIsoOfFin rfl).toEquiv
  let eJ : Fin k ≃ J := (J.orderIsoOfFin hJ).toEquiv
  let A₀ : Matrix (Fin r') (Fin k) ℝ := (curBlockA M I J).submatrix eI eJ
  have hA_det : gramDet (curBlockA M I J) = gramDet A₀ :=
    (gramDet_submatrix_equiv (curBlockA M I J) eI eJ).symm
  have hpA : pseudoInverse A₀ = (pseudoInverse (curBlockA M I J)).submatrix eJ eI :=
    pseudoInverse_submatrix_equiv (curBlockA M I J) eI eJ
  have hsub_prod :
      ((1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J).submatrix
        eI (Equiv.refl _) =
      (1 - A₀ * pseudoInverse A₀) * (curBlockB M I J).submatrix eI (Equiv.refl _) := by
    have h1 : (1 - curBlockA M I J * pseudoInverse (curBlockA M I J)).submatrix eI eI =
        1 - A₀ * pseudoInverse A₀ := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, eI.injective.eq_iff]
      congr 1
      have hmul := Matrix.submatrix_mul_equiv (curBlockA M I J)
        (pseudoInverse (curBlockA M I J)) eI eJ eI
      rw [← hpA] at hmul
      exact (congrFun (congrFun hmul a) b).symm
    rw [← h1]
    exact (Matrix.submatrix_mul_equiv
      (1 - curBlockA M I J * pseudoInverse (curBlockA M I J))
      (curBlockB M I J) eI eI (Equiv.refl _)).symm
  have hB_cols : ‖(1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) *
      curBlockB M I J‖ ^ 2 =
      ∑ j ∈ Jᶜ.attach,
        ‖WithLp.toLp 2 ((1 - A₀ * pseudoInverse A₀) *ᵥ
          (fun i : Fin r' ↦ M (eI i).1 j.1))‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, ← eI.sum_comp]
    have hswap : (∑ i : Fin r', ∑ j : ↑Jᶜ,
        (((1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) *
          curBlockB M I J).submatrix eI (Equiv.refl _) i j) ^ 2) =
        ∑ j ∈ Jᶜ.attach,
          ‖WithLp.toLp 2 ((1 - A₀ * pseudoInverse A₀) *ᵥ
            (fun i : Fin r' ↦ M (eI i).1 j.1))‖ ^ 2 := by
      rw [hsub_prod, Finset.sum_comm, Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [euclidean_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, curBlockB_apply]
    exact hswap
  rw [hA_det, hB_cols, Finset.mul_sum]
  refine Finset.sum_bij
    (fun j _ ↦ insert j.1 J)
    (fun j _ ↦ by
      have hj : j.1 ∉ J := Finset.mem_compl.mp j.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.subset_insert j.1 J⟩
      simp [hj, hJ])
    (fun j₁ _ j₂ _ heq ↦ by
      have hj₁ : j₁.1 ∉ J := Finset.mem_compl.mp j₁.2
      have hj₂ : j₂.1 ∉ J := Finset.mem_compl.mp j₂.2
      apply Subtype.ext
      have hmem : j₁.1 ∈ insert j₂.1 J := heq ▸ Finset.mem_insert_self j₁.1 J
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h
      · exact False.elim (hj₁ h))
    (fun K hK ↦ by
      have hKk : K.card = k + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).2
      have hsub : J ⊆ K := (Finset.mem_filter.mp hK).2
      have hsdiff : (K \ J).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hKk, hJ]
        omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hj_mem : j ∈ K \ J := hj_eq ▸ Finset.mem_singleton_self j
      have hjc : j ∈ Jᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj_mem).2
      refine ⟨⟨j, hjc⟩, Finset.mem_attach _ _, ?_⟩
      calc
        insert j J = J ∪ {j} := by rw [Finset.union_comm]; rfl
        _ = J ∪ (K \ J) := by rw [← hj_eq]
        _ = K := Finset.union_sdiff_of_subset hsub)
    (fun j _ ↦ by
      have hj : j.1 ∉ J := Finset.mem_compl.mp j.2
      rw [← gramDet_addCol_any A₀ (fun i : Fin r' ↦ M (eI i).1 j.1)]
      let eIns := finInsertLastEquiv hJ hj
      have hre := gramDet_submatrix_equiv (curBlockA M I (insert j.1 J)) eI eIns
      have hsub : (curBlockA M I (insert j.1 J)).submatrix eI eIns =
          addCol A₀ (fun i : Fin r' ↦ M (eI i).1 j.1) := by
        ext i a
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · simp [curBlockA_apply, eIns, finInsertLastEquiv_last]
        · simp [A₀, eJ, curBlockA_apply, eIns, finInsertLastEquiv_castSucc]
      rw [hsub] at hre
      exact hre)

/-- **Expected error of the `B` component** (`thm:error-B`): for `M : Matrix (Fin m) (Fin n) ℝ`
with `k ≤ r ≤ m`, `k < m`, and `k ≤ M.rank`, under volume sampling on `S_r(m) × S_k(n)`,
`𝔼[‖A * A⁺ * B - B‖_F^2] = ((k + 1) * (r - k) / (m - k)) * (‖C_{k+1}(M)‖_F^2 / ‖C_k(M)‖_F^2)`. -/
theorem expected_cur_blockB_error_eq {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) (hrank : k ≤ M.rank) :
    volumeSamplingExpectation M r k
        (fun I J ↦
          ‖curBlockA M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
            curBlockB M I J‖ ^ 2) =
      ((k + 1 : ℝ) * (r - k) / (m - k)) *
        (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
  have hζ_pos : 0 < volumeSamplingNorm M r k := (sum_volumeSamplingProb_eq_one M hkr hrm hrank).1
  have hcomp_pos : 0 < ‖compoundMatrix M k‖ ^ 2 :=
    (compoundMatrix_norm_sq_pos_iff_le_rank M).mpr hrank
  unfold volumeSamplingExpectation volumeSamplingProb
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hneg : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      ‖curBlockA M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
          curBlockB M I J‖ ^ 2 =
        ‖(1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J‖ ^ 2 := by
    intro I J
    have heq : curBlockA M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
        curBlockB M I J =
        -((1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J) := by
      rw [Matrix.sub_mul, Matrix.one_mul, neg_sub]
    rw [heq, norm_neg]
  simp_rw [hneg]
  have hsumJ : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        gramDet (curBlockA M I J) *
          ‖(1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J‖ ^ 2) =
      (k + 1 : ℝ) *
        ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1), gramDet (curBlockA M I K) := by
    intro I _
    have hstep : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        gramDet (curBlockA M I J) *
          ‖(1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J‖ ^ 2 =
        ∑ K ∈ ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter (fun K ↦ J ⊆ K),
          gramDet (curBlockA M I K) :=
      fun J hJ ↦ gramDet_mul_blockB_error_sq M I (Finset.mem_powersetCard.mp hJ).2
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    have hsubK : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun J ↦ J ⊆ K)) =
        K.powersetCard k := by
      ext J
      simp [Finset.mem_powersetCard, and_comm]
    rw [hsubK, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hK).2,
      Nat.choose_succ_self_right, nsmul_eq_mul]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hsumJ, ← Finset.mul_sum, Finset.sum_comm]
  rcases eq_or_lt_of_le hkr with rfl | hlt
  · have hzero : ∀ K ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k, gramDet (curBlockA M I K)) = 0 := by
      intro K hK
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      rw [gramDet_curBlockA_eq_sum_subsets M I (Finset.mem_powersetCard.mp hK).2]
      refine Finset.sum_eq_zero fun H hH ↦ ?_
      have hHc : H.card = k + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
      have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
      have hle := Finset.card_le_card (Finset.mem_filter.mp hH).2
      omega
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    simp
  · have hk1r : k + 1 ≤ r := hlt
    have hexpK : ∀ K ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r, gramDet (curBlockA M I K)) =
          (Nat.choose (m - (k + 1)) (r - (k + 1)) : ℝ) *
            ∑ H ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
              gramDet (curBlockA M H K) := by
      intro K hK
      have hKk : K.card = k + 1 := (Finset.mem_powersetCard.mp hK).2
      have hI : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          gramDet (curBlockA M I K) =
            ∑ H ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter (fun H ↦ H ⊆ I),
              gramDet (curBlockA M H K) :=
        fun I _ ↦ gramDet_curBlockA_eq_sum_subsets M I hKk
      rw [Finset.sum_congr rfl hI]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const,
        card_powersetCard_superset (Finset.mem_powersetCard.mp hH).2 hk1r hrm, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hexpK, ← Finset.mul_sum, Finset.sum_comm,
      ← compoundMatrix_norm_sq_eq_sum_curBlockA M (k + 1), volumeSamplingNorm_eq M hkr hrm]
    have hbin_nat : (m - k) * Nat.choose (m - (k + 1)) (r - (k + 1)) =
        (r - k) * Nat.choose (m - k) (r - k) := by
      have h := succ_mul_choose_eq (m - k - 1) (r - k - 1)
      have hm1 : m - k - 1 + 1 = m - k := by omega
      have hr1 : r - k - 1 + 1 = r - k := by omega
      have hmk1 : m - (k + 1) = m - k - 1 := by omega
      have hrk1 : r - (k + 1) = r - k - 1 := by omega
      rw [hm1, hr1] at h
      rw [hmk1, hrk1, h]
    have hbin : ((m - k : ℝ)) * (Nat.choose (m - (k + 1)) (r - (k + 1)) : ℝ) =
        ((r - k : ℝ)) * (Nat.choose (m - k) (r - k) : ℝ) := by
      have hcast : ((m - k : ℕ) : ℝ) * (Nat.choose (m - (k + 1)) (r - (k + 1)) : ℝ) =
          ((r - k : ℕ) : ℝ) * (Nat.choose (m - k) (r - k) : ℝ) := by
        exact_mod_cast hbin_nat
      rw [Nat.cast_sub hkm.le, Nat.cast_sub hkr] at hcast
      exact hcast
    have hmk_pos : (0 : ℝ) < (m : ℝ) - k := by
      have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
      linarith
    have hchoose_pos : (0 : ℝ) < (Nat.choose (m - k) (r - k) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r - k ≤ m - k)
    have hnorm_ne : ‖compoundMatrix M k‖ ≠ 0 := fun h ↦ by simp [h] at hcomp_pos
    have hdiv : ((Nat.choose (m - (k + 1)) (r - (k + 1)) : ℝ) /
        (Nat.choose (m - k) (r - k) : ℝ)) = ((r : ℝ) - k) / ((m : ℝ) - k) := by
      rw [div_eq_div_iff hchoose_pos.ne' hmk_pos.ne']
      linear_combination hbin
    calc
      ((Nat.choose (m - k) (r - k) : ℝ) * ‖compoundMatrix M k‖ ^ 2)⁻¹ *
          ((k + 1 : ℝ) * ((Nat.choose (m - (k + 1)) (r - (k + 1)) : ℝ) *
            ‖compoundMatrix M (k + 1)‖ ^ 2))
          = (k + 1 : ℝ) * (((Nat.choose (m - (k + 1)) (r - (k + 1)) : ℝ) /
              (Nat.choose (m - k) (r - k) : ℝ))) *
              (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
        field_simp [hchoose_pos.ne', hnorm_ne]
      _ = ((k + 1 : ℝ) * (r - k) / (m - k)) *
            (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
        rw [hdiv]
        ring

private lemma gramDet_mul_blockD_entry_sq_le {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {I : Finset (Fin m)} (hI : I.card = r) {J : Finset (Fin n)} (hJ : J.card = k)
    (i : (↑Iᶜ : Type _)) (j : (↑Jᶜ : Type _)) :
    gramDet (curBlockA M I J) *
        ((curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
          curBlockD M I J) i j) ^ 2 ≤
      gramDet (curBlockA M (insert i.1 I) (insert j.1 J)) -
        gramDet (curBlockA M I (insert j.1 J)) := by
  have hi : i.1 ∉ I := Finset.mem_compl.mp i.2
  have hj : j.1 ∉ J := Finset.mem_compl.mp j.2
  let eI : Fin r ≃ I := (I.orderIsoOfFin hI).toEquiv
  let eJ : Fin k ≃ J := (J.orderIsoOfFin hJ).toEquiv
  let A₀ : Matrix (Fin r) (Fin k) ℝ := (curBlockA M I J).submatrix eI eJ
  by_cases hA₀ : Function.Injective A₀.mulVecLin
  · let b : Fin r → ℝ := fun a ↦ M (eI a).1 j.1
    let c : Fin k → ℝ := fun a ↦ M i.1 (eJ a).1
    let d : ℝ := M i.1 j.1
    let u := (1 - A₀ * pseudoInverse A₀) *ᵥ b
    let γ := d - c ⬝ᵥ (pseudoInverse A₀ *ᵥ b)
    have hboth := gramDet_addRowCol A₀ b c d hA₀
    have hcol := gramDet_addCol A₀ b hA₀
    let eInsI := finInsertLastEquiv hI hi
    let eInsJ := finInsertLastEquiv hJ hj
    have hreKL : gramDet (curBlockA M (insert i.1 I) (insert j.1 J)) =
        gramDet (addRowCol A₀ b c d) := by
      have h := gramDet_submatrix_equiv (curBlockA M (insert i.1 I) (insert j.1 J)) eInsI eInsJ
      have hsub : (curBlockA M (insert i.1 I) (insert j.1 J)).submatrix eInsI eInsJ =
          addRowCol A₀ b c d := by
        ext x y
        refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y <;>
          simp [A₀, b, c, d, eJ, eI, curBlockA_apply, eInsI, eInsJ,
            finInsertLastEquiv_castSucc, finInsertLastEquiv_last]
      rw [hsub] at h
      exact h.symm
    have hreIL : gramDet (curBlockA M I (insert j.1 J)) = gramDet (addCol A₀ b) := by
      have h := gramDet_submatrix_equiv (curBlockA M I (insert j.1 J)) eI eInsJ
      have hsub : (curBlockA M I (insert j.1 J)).submatrix eI eInsJ = addCol A₀ b := by
        ext x y
        refine Fin.lastCases ?_ (fun y' ↦ ?_) y <;>
          simp [A₀, b, eJ, eI, curBlockA_apply, eInsJ,
            finInsertLastEquiv_castSucc, finInsertLastEquiv_last]
      rw [hsub] at h
      exact h.symm
    have hreIJ : gramDet (curBlockA M I J) = gramDet A₀ :=
      (gramDet_submatrix_equiv (curBlockA M I J) eI eJ).symm
    have hpA : pseudoInverse A₀ = (pseudoInverse (curBlockA M I J)).submatrix eJ eI :=
      pseudoInverse_submatrix_equiv (curBlockA M I J) eI eJ
    have hentry : (curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
        curBlockD M I J) i j = -γ := by
      rw [Matrix.mul_assoc]
      simp only [γ, d, c, b, curBlockC_apply, curBlockB_apply, curBlockD_apply, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.submatrix_apply, dotProduct, Matrix.mulVec, hpA]
      have hsumEq : (∑ x : J, M i.1 ↑x *
          ∑ y : I, pseudoInverse (curBlockA M I J) x y * M ↑y j.1) =
          ∑ x : Fin k, M i.1 (eJ x).1 *
            ∑ y : Fin r, pseudoInverse (curBlockA M I J) (eJ x) (eI y) * M (eI y).1 j.1 := by
        rw [← eJ.sum_comp]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← eI.sum_comp]
      linarith
    rw [hreKL, hreIL, hreIJ, hentry, neg_sq, hboth, hcol]
    have hleB := gramDet_le_det_add_vecMulVec A₀ c
    nlinarith [sq_nonneg ‖WithLp.toLp 2 u‖]
  · obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hA₀
    have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hAw : A₀ *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact huv
    have hA₀_det0 : gramDet A₀ = 0 := by
      rw [gramDet_def]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u - v, hw_ne, ?_⟩
      rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero]
    have hIJ_det0 : gramDet (curBlockA M I J) = 0 := by
      rw [← gramDet_submatrix_equiv (curBlockA M I J) eI eJ]
      exact hA₀_det0
    rw [hIJ_det0, zero_mul]
    have hLcard : (insert j.1 J).card = k + 1 := by simp [hj, hJ]
    rw [gramDet_curBlockA_eq_sum_subsets M (insert i.1 I) hLcard,
      gramDet_curBlockA_eq_sum_subsets M I hLcard, sub_nonneg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun H _ _ ↦ gramDet_nonneg _)
    intro H hH
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hH).1,
      (Finset.mem_filter.mp hH).2.trans (Finset.subset_insert i.1 I)⟩

/-- **Expected error of the `D` component** (`thm:error-D`): for `M : Matrix (Fin m) (Fin n) ℝ`
with `k ≤ r ≤ m`, `k < m`, and `k ≤ M.rank`, under volume sampling on `S_r(m) × S_k(n)`,
`𝔼[‖C * A⁺ * B - D‖_F^2] ≤ ((k + 1)^2 * (m - r) / (m - k)) * (‖C_{k+1}(M)‖_F^2 / ‖C_k(M)‖_F^2)`. -/
theorem expected_cur_blockD_error_le {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) (hrank : k ≤ M.rank) :
    volumeSamplingExpectation M r k
        (fun I J ↦
          ‖curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
            curBlockD M I J‖ ^ 2) ≤
      ((k + 1 : ℝ) ^ 2 * (m - r) / (m - k)) *
        (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
  have hζ_pos : 0 < volumeSamplingNorm M r k := (sum_volumeSamplingProb_eq_one M hkr hrm hrank).1
  have hcomp_pos : 0 < ‖compoundMatrix M k‖ ^ 2 :=
    (compoundMatrix_norm_sq_pos_iff_le_rank M).mpr hrank
  rcases eq_or_lt_of_le hrm with rfl | hrm_lt
  · have hzero : volumeSamplingExpectation M r k
        (fun I J ↦
          ‖curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
            curBlockD M I J‖ ^ 2) = 0 := by
      unfold volumeSamplingExpectation
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      have hIr : I = Finset.univ := by
        apply Finset.eq_univ_of_card
        simpa [Fintype.card_fin] using (Finset.mem_powersetCard.mp hI).2
      subst hIr
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      dsimp only
      rw [frobenius_norm_sq_eq_sum]
      have hempty : IsEmpty (↑((Finset.univ : Finset (Fin r))ᶜ) : Type _) :=
        ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
      simp
    rw [hzero]
    simp
  · unfold volumeSamplingExpectation volumeSamplingProb
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hlocal_sum :
        (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            gramDet (curBlockA M I J) *
              ‖curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
                curBlockD M I J‖ ^ 2) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ,
              (gramDet (curBlockA M (insert i I) (insert j J)) -
                gramDet (curBlockA M I (insert j J))) := by
      refine Finset.sum_le_sum fun I hI ↦ Finset.sum_le_sum fun J hJ ↦ ?_
      have hIr : I.card = r := (Finset.mem_powersetCard.mp hI).2
      have hJk : J.card = k := (Finset.mem_powersetCard.mp hJ).2
      calc
        gramDet (curBlockA M I J) *
            ‖curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
              curBlockD M I J‖ ^ 2
            = ∑ i ∈ Iᶜ.attach, ∑ j ∈ Jᶜ.attach,
                gramDet (curBlockA M I J) *
                  ((curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
                    curBlockD M I J) i j) ^ 2 := by
          rw [frobenius_norm_sq_eq_sum, Finset.mul_sum, Finset.univ_eq_attach]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.univ_eq_attach]
        _ ≤ ∑ i ∈ Iᶜ.attach, ∑ j ∈ Jᶜ.attach,
              (gramDet (curBlockA M (insert i.1 I) (insert j.1 J)) -
                gramDet (curBlockA M I (insert j.1 J))) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            gramDet_mul_blockD_entry_sq_le M hIr hJk i j
        _ = ∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ,
              (gramDet (curBlockA M (insert i I) (insert j J)) -
                gramDet (curBlockA M I (insert j J))) := by
          rw [Finset.sum_attach (Iᶜ) (fun i ↦ ∑ j ∈ Jᶜ.attach,
            (gramDet (curBlockA M (insert i I) (insert j.1 J)) -
              gramDet (curBlockA M I (insert j.1 J))))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_attach (Jᶜ) (fun j ↦
            gramDet (curBlockA M (insert i I) (insert j J)) -
              gramDet (curBlockA M I (insert j J)))
    have hstepJ : ∀ (I : Finset (Fin m)) (i : Fin m),
        (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ j ∈ Jᶜ,
            (gramDet (curBlockA M (insert i I) (insert j J)) -
              gramDet (curBlockA M I (insert j J)))) =
        (k + 1 : ℝ) *
          ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
            (gramDet (curBlockA M (insert i I) L) - gramDet (curBlockA M I L)) := by
      intro I i
      let PairsJ := ((Finset.univ : Finset (Fin n)).powersetCard k).sigma (fun J ↦ Jᶜ)
      let PairsL := ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).sigma (fun L ↦ L)
      rw [Finset.sum_sigma']
      have hbijJ : (∑ p ∈ PairsJ,
          (gramDet (curBlockA M (insert i I) (insert p.2 p.1)) -
            gramDet (curBlockA M I (insert p.2 p.1)))) =
          ∑ q ∈ PairsL, (gramDet (curBlockA M (insert i I) q.1) -
            gramDet (curBlockA M I q.1)) := by
        refine Finset.sum_bij
          (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
          (fun p hp ↦ by
            obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
            have hnot : p.2 ∉ p.1 := Finset.mem_compl.mp hp2
            have hcard : p.1.card = k := (Finset.mem_powersetCard.mp hp1).2
            refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.mem_insert_self _ _⟩
            simp [hnot, hcard])
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have hins_eq : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 :=
              (Sigma.mk.inj_iff.mp heq).1
            have hj_eq : p₁.2 = p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            have hnot₁ : p₁.2 ∉ p₁.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hp₁).2
            have hnot₂ : p₂.2 ∉ p₂.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hp₂).2
            have hJ_eq : p₁.1 = p₂.1 := by
              rw [← Finset.erase_insert hnot₁, ← Finset.erase_insert hnot₂, hins_eq, hj_eq]
            exact Sigma.ext hJ_eq (heq_of_eq hj_eq))
          (fun q hq ↦ by
            obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
            have hLcard : q.1.card = k + 1 := (Finset.mem_powersetCard.mp hq1).2
            let J0 := q.1.erase q.2
            have hJ0card : J0.card = k := by
              rw [Finset.card_erase_of_mem hq2, hLcard]
              omega
            refine ⟨⟨J0, q.2⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ0card⟩,
                Finset.mem_compl.mpr (Finset.notMem_erase q.2 q.1)⟩, ?_⟩
            exact Sigma.ext (Finset.insert_erase hq2) HEq.rfl)
          (fun _ _ ↦ rfl)
      rw [hbijJ, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      change (∑ _s ∈ L, (gramDet (curBlockA M (insert i I) L) - gramDet (curBlockA M I L))) = _
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hL).2, nsmul_eq_mul]
      push_cast
      rfl
    have hstepI : ∀ L ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ i ∈ Iᶜ, (gramDet (curBlockA M (insert i I) L) - gramDet (curBlockA M I L))) =
        (k + 1 : ℝ) * (Nat.choose (m - (k + 1)) (r - k) : ℝ) *
          ∑ H ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1),
            gramDet (curBlockA M H L) := by
      intro L hL
      have hLk : L.card = k + 1 := (Finset.mem_powersetCard.mp hL).2
      let PairsI := ((Finset.univ : Finset (Fin m)).powersetCard r).sigma (fun I ↦ Iᶜ)
      let PairsK := ((Finset.univ : Finset (Fin m)).powersetCard (r + 1)).sigma (fun K ↦ K)
      rw [Finset.sum_sigma']
      have hbijI : (∑ p ∈ PairsI,
          (gramDet (curBlockA M (insert p.2 p.1) L) - gramDet (curBlockA M p.1 L))) =
          ∑ q ∈ PairsK, (gramDet (curBlockA M q.1 L) -
            gramDet (curBlockA M (q.1.erase q.2) L)) := by
        refine Finset.sum_bij
          (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
          (fun p hp ↦ by
            obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
            have hnot : p.2 ∉ p.1 := Finset.mem_compl.mp hp2
            have hcard : p.1.card = r := (Finset.mem_powersetCard.mp hp1).2
            refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.mem_insert_self _ _⟩
            simp [hnot, hcard])
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have hins_eq : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 :=
              (Sigma.mk.inj_iff.mp heq).1
            have hi_eq : p₁.2 = p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            have hnot₁ : p₁.2 ∉ p₁.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hp₁).2
            have hnot₂ : p₂.2 ∉ p₂.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hp₂).2
            have hI_eq : p₁.1 = p₂.1 := by
              rw [← Finset.erase_insert hnot₁, ← Finset.erase_insert hnot₂, hins_eq, hi_eq]
            exact Sigma.ext hI_eq (heq_of_eq hi_eq))
          (fun q hq ↦ by
            obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
            have hKcard : q.1.card = r + 1 := (Finset.mem_powersetCard.mp hq1).2
            let I0 := q.1.erase q.2
            have hI0card : I0.card = r := by
              rw [Finset.card_erase_of_mem hq2, hKcard]
              omega
            refine ⟨⟨I0, q.2⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI0card⟩,
                Finset.mem_compl.mpr (Finset.notMem_erase q.2 q.1)⟩, ?_⟩
            exact Sigma.ext (Finset.insert_erase hq2) HEq.rfl)
          (fun p hp ↦ by
            have hnot : p.2 ∉ p.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hp).2
            dsimp only
            rw [Finset.erase_insert hnot])
      rw [hbijI, Finset.sum_sigma]
      dsimp only
      have hdiffK : ∀ K ∈ (Finset.univ : Finset (Fin m)).powersetCard (r + 1),
          (∑ i ∈ K, (gramDet (curBlockA M K L) - gramDet (curBlockA M (K.erase i) L))) =
          (k + 1 : ℝ) *
            ∑ H ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter (fun H ↦ H ⊆ K),
              gramDet (curBlockA M H L) := by
        intro K _
        have hdiff_i : ∀ i ∈ K,
            gramDet (curBlockA M K L) - gramDet (curBlockA M (K.erase i) L) =
            ∑ H ∈ ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter
                (fun H ↦ H ⊆ K ∧ i ∈ H),
              gramDet (curBlockA M H L) := by
          intro i _
          rw [gramDet_curBlockA_eq_sum_subsets M K hLk,
            gramDet_curBlockA_eq_sum_subsets M (K.erase i) hLk]
          let SK := ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter (fun H ↦ H ⊆ K)
          have hpart := (Finset.sum_filter_add_sum_filter_not SK (fun H ↦ i ∈ H)
            (fun H ↦ gramDet (curBlockA M H L))).symm
          have hsub_erase : SK.filter (fun H ↦ i ∉ H) =
              ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter
                (fun H ↦ H ⊆ K.erase i) := by
            ext H
            simp only [SK, Finset.mem_filter]
            refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun x hx ↦
              Finset.mem_erase.mpr ⟨fun hxi ↦ h3 (hxi ▸ hx), h2 hx⟩⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (Finset.erase_subset i K)⟩, fun hiH ↦
                (Finset.mem_erase.mp (h2 hiH)).1 rfl⟩⟩
          have hsub_mem : SK.filter (fun H ↦ i ∈ H) =
              ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter
                (fun H ↦ H ⊆ K ∧ i ∈ H) := by
            ext H
            simp [SK, and_assoc]
          rw [hsub_erase, hsub_mem] at hpart
          linarith
        rw [Finset.sum_congr rfl hdiff_i]
        let SK := ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter (fun H ↦ H ⊆ K)
        have hflt : ∀ i ∈ K,
            ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).filter
              (fun H ↦ H ⊆ K ∧ i ∈ H) = SK.filter (fun H ↦ i ∈ H) := by
          intro i _
          ext H
          simp [SK, and_assoc]
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [hflt i hi, Finset.sum_filter]]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H hH ↦ ?_
        have hHsubK : H ⊆ K := (Finset.mem_filter.mp hH).2
        have hHk : H.card = k + 1 :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
        rw [← Finset.sum_filter, Finset.sum_const]
        have hKH : K.filter (fun i ↦ i ∈ H) = H := by
          ext i
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hi ↦ hHsubK hi
        rw [hKH, hHk, nsmul_eq_mul]
        push_cast
        rfl
      rw [Finset.sum_congr rfl hdiffK, ← Finset.mul_sum]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const]
      have hcount := card_powersetCard_superset (Finset.mem_powersetCard.mp hH).2
        (by omega : k + 1 ≤ r + 1) (by omega : r + 1 ≤ m)
      have hsub_eq : r + 1 - (k + 1) = r - k := by omega
      rw [hsub_eq] at hcount
      rw [hcount, nsmul_eq_mul]
    have htotal :
        (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ,
              (gramDet (curBlockA M (insert i I) (insert j J)) -
                gramDet (curBlockA M I (insert j J)))) =
        (k + 1 : ℝ) ^ 2 * (Nat.choose (m - (k + 1)) (r - k) : ℝ) *
          ‖compoundMatrix M (k + 1)‖ ^ 2 := by
      have hswap : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ i ∈ Iᶜ, ∑ j ∈ Jᶜ,
              (gramDet (curBlockA M (insert i I) (insert j J)) -
                gramDet (curBlockA M I (insert j J)))) =
          (k + 1 : ℝ) * ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
            ∑ i ∈ Iᶜ,
              (gramDet (curBlockA M (insert i I) L) - gramDet (curBlockA M I L)) := by
        intro I _
        rw [Finset.sum_comm]
        simp_rw [hstepJ I]
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.sum_congr rfl hstepI, ← Finset.mul_sum, Finset.sum_comm,
        ← compoundMatrix_norm_sq_eq_sum_curBlockA M (k + 1)]
      ring
    have hmul_le := mul_le_mul_of_nonneg_left hlocal_sum (inv_nonneg.mpr hζ_pos.le)
    rw [htotal, volumeSamplingNorm_eq M hkr hrm] at hmul_le
    rw [volumeSamplingNorm_eq M hkr hrm]
    refine le_trans hmul_le (le_of_eq ?_)
    have hbin_nat : (m - r) * Nat.choose (m - k) (r - k) =
        (m - k) * Nat.choose (m - (k + 1)) (r - k) := by
      have h := succ_sub_mul_choose_eq (m - k - 1) (r - k) (by omega)
      have hm1 : m - k - 1 + 1 = m - k := by omega
      have hmr : m - k - (r - k) = m - r := by omega
      have hmk1 : m - (k + 1) = m - k - 1 := by omega
      rw [hm1, hmr] at h
      rw [hmk1, ← h]
    have hbin : ((m : ℝ) - r) * (Nat.choose (m - k) (r - k) : ℝ) =
        ((m : ℝ) - k) * (Nat.choose (m - (k + 1)) (r - k) : ℝ) := by
      have hcast : ((m - r : ℕ) : ℝ) * (Nat.choose (m - k) (r - k) : ℝ) =
          ((m - k : ℕ) : ℝ) * (Nat.choose (m - (k + 1)) (r - k) : ℝ) := by
        exact_mod_cast hbin_nat
      rw [Nat.cast_sub hrm_lt.le, Nat.cast_sub hkm.le] at hcast
      exact hcast
    have hmk_pos : (0 : ℝ) < (m : ℝ) - k := by
      have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
      linarith
    have hchoose_pos : (0 : ℝ) < (Nat.choose (m - k) (r - k) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r - k ≤ m - k)
    have hnorm_ne : ‖compoundMatrix M k‖ ≠ 0 := fun h ↦ by simp [h] at hcomp_pos
    have hdiv : ((Nat.choose (m - (k + 1)) (r - k) : ℝ) /
        (Nat.choose (m - k) (r - k) : ℝ)) = ((m : ℝ) - r) / ((m : ℝ) - k) := by
      rw [div_eq_div_iff hchoose_pos.ne' hmk_pos.ne']
      linear_combination -hbin
    calc
      ((Nat.choose (m - k) (r - k) : ℝ) * ‖compoundMatrix M k‖ ^ 2)⁻¹ *
          ((k + 1 : ℝ) ^ 2 * (Nat.choose (m - (k + 1)) (r - k) : ℝ) *
            ‖compoundMatrix M (k + 1)‖ ^ 2)
          = (k + 1 : ℝ) ^ 2 * (((Nat.choose (m - (k + 1)) (r - k) : ℝ) /
              (Nat.choose (m - k) (r - k) : ℝ))) *
              (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
        field_simp [hchoose_pos.ne', hnorm_ne]
      _ = ((k + 1 : ℝ) ^ 2 * (m - r) / (m - k)) *
            (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
        rw [hdiv]
        ring

/-- Linear oversampling interpolation factor
`((m - r) / (m - k)) * (k + 1)^2 + ((r - k) / (m - k)) * (k + 1)` transitioning from `(k + 1)^2`
at `r = k` to `k + 1` at `r = m`. -/
noncomputable def oversamplingFactor (m r k : ℕ) : ℝ :=
  (((m : ℝ) - r) / ((m : ℝ) - k)) * (k + 1 : ℝ) ^ 2 +
    (((r : ℝ) - k) / ((m : ℝ) - k)) * (k + 1 : ℝ)

theorem oversamplingFactor_def (m r k : ℕ) :
    oversamplingFactor m r k =
      (((m : ℝ) - r) / ((m : ℝ) - k)) * (k + 1 : ℝ) ^ 2 +
        (((r : ℝ) - k) / ((m : ℝ) - k)) * (k + 1 : ℝ) := by
  rfl

/-- At `r = k` (no oversampling) with `k < m`, `oversamplingFactor m k k = (k + 1)^2`. -/
theorem oversamplingFactor_at_no_oversampling {m k : ℕ} (hkm : k < m) :
    oversamplingFactor m k k = (k + 1 : ℝ) ^ 2 := by
  unfold oversamplingFactor
  have hmk : (m : ℝ) - k ≠ 0 := by
    have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
    linarith
  field_simp [hmk]
  ring

/-- At `r = m` (full row oversampling) with `k < m`, `oversamplingFactor m m k = k + 1`. -/
theorem oversamplingFactor_at_full_oversampling {m k : ℕ} (hkm : k < m) :
    oversamplingFactor m m k = (k + 1 : ℝ) := by
  unfold oversamplingFactor
  have hmk : (m : ℝ) - k ≠ 0 := by
    have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
    linarith
  field_simp [hmk]
  ring

/-- For `k ≤ r ≤ m` and `k < m`, `oversamplingFactor m r k ≥ k + 1`. -/
theorem one_add_le_oversamplingFactor {m r k : ℕ} (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) :
    (k + 1 : ℝ) ≤ oversamplingFactor m r k := by
  unfold oversamplingFactor
  have hmk_pos : (0 : ℝ) < (m : ℝ) - k := by
    have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
    linarith
  have hmr_nn : (0 : ℝ) ≤ (m : ℝ) - r := by
    have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
    linarith
  have hrk_nn : (0 : ℝ) ≤ (r : ℝ) - k := by
    have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr
    linarith
  rw [← sub_nonneg]
  have hdiff : (((m : ℝ) - r) / ((m : ℝ) - k)) * (k + 1 : ℝ) ^ 2 +
      (((r : ℝ) - k) / ((m : ℝ) - k)) * (k + 1 : ℝ) - (k + 1 : ℝ) =
      (((m : ℝ) - r) / ((m : ℝ) - k)) * ((k : ℝ) * (k + 1 : ℝ)) := by
    field_simp [hmk_pos.ne']
    ring
  rw [hdiff]
  positivity

/-- **Interpolation error bound for oversampling** (`thm:interpolation-bound`): for
`M : Matrix (Fin m) (Fin n) ℝ` with `k ≤ r ≤ m`, `k < m`, and `k ≤ M.rank`, the expected squared
Frobenius error of the volume-sampled CUR approximation satisfies
`𝔼[‖curApprox M I J - M‖_F^2] ≤
(((m - r) / (m - k)) * (k + 1)^2 + ((r - k) / (m - k)) * (k + 1)) *
(‖C_{k+1}(M)‖_F^2 / ‖C_k(M)‖_F^2)`. -/
theorem expected_cur_frobenius_error_le {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hkr : k ≤ r) (hrm : r ≤ m) (hkm : k < m) (hrank : k ≤ M.rank) :
    volumeSamplingExpectation M r k (fun I J ↦ ‖curApprox M I J - M‖ ^ 2) ≤
      oversamplingFactor m r k *
        (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
  have hdecomp : volumeSamplingExpectation M r k (fun I J ↦ ‖curApprox M I J - M‖ ^ 2) =
      volumeSamplingExpectation M r k
        (fun I J ↦
          ‖curBlockA M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
            curBlockB M I J‖ ^ 2) +
      volumeSamplingExpectation M r k
        (fun I J ↦
          ‖curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
            curBlockD M I J‖ ^ 2) := by
    unfold volumeSamplingExpectation
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    dsimp only
    by_cases hp : volumeSamplingProb M r k I J = 0
    · simp [hp]
    · have hdet_ne : gramDet (curBlockA M I J) ≠ 0 := by
        intro h0
        apply hp
        simp [volumeSamplingProb, h0]
      have hA_inj : Function.Injective (curBlockA M I J).mulVecLin := by
        refine (posDef_transpose_mul_self_iff (curBlockA M I J)).mp ?_
        have hHerm : ((curBlockA M I J)ᵀ * curBlockA M I J).IsHermitian :=
          Matrix.isHermitian_conjTranspose_mul_self (curBlockA M I J)
        refine hHerm.posDef_iff_eigenvalues_pos.mpr fun j ↦ ?_
        have hnn := Matrix.eigenvalues_conjTranspose_mul_self_nonneg (curBlockA M I J) j
        refine lt_of_le_of_ne hnn fun h0 ↦ hdet_ne ?_
        rw [gramDet_def, hHerm.det_eq_prod_eigenvalues]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0.symm])
      have herr := curApprox_frobenius_error_sq M I J hA_inj
      have hnegB : ‖(1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) *
          curBlockB M I J‖ ^ 2 =
          ‖curBlockA M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
            curBlockB M I J‖ ^ 2 := by
        have h : (1 - curBlockA M I J * pseudoInverse (curBlockA M I J)) * curBlockB M I J =
            -(curBlockA M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
              curBlockB M I J) := by
          rw [Matrix.sub_mul, Matrix.one_mul, neg_sub]
        rw [h, norm_neg]
      rw [herr, hnegB, mul_add]
  rw [hdecomp, expected_cur_blockB_error_eq M hkr hrm hkm hrank]
  have hD := expected_cur_blockD_error_le M hkr hrm hkm hrank
  have hfac : ((k + 1 : ℝ) * (r - k) / (m - k)) +
      ((k + 1 : ℝ) ^ 2 * (m - r) / (m - k)) = oversamplingFactor m r k := by
    unfold oversamplingFactor
    have hmk : (m : ℝ) - k ≠ 0 := by
      have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
      linarith
    field_simp [hmk]
    ring
  calc
    ((k + 1 : ℝ) * (r - k) / (m - k)) *
        (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) +
      volumeSamplingExpectation M r k
        (fun I J ↦
          ‖curBlockC M I J * pseudoInverse (curBlockA M I J) * curBlockB M I J -
            curBlockD M I J‖ ^ 2)
        ≤ ((k + 1 : ℝ) * (r - k) / (m - k)) *
            (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) +
          ((k + 1 : ℝ) ^ 2 * (m - r) / (m - k)) *
            (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
      linarith [hD]
    _ = oversamplingFactor m r k *
          (‖compoundMatrix M (k + 1)‖ ^ 2 / ‖compoundMatrix M k‖ ^ 2) := by
      rw [← add_mul, hfac]

end BlockErrorExpectations

end

end Papers.arxiv_2512_15102
