module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.RepTheorySpectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Eigenvalue Multiplicities and Rank of the Wreath Matrix

This module bridges the complex representation-theoretic eigenspaces `E_l` from
`RepTheorySpectrum` to the real symmetric spectrum `eigenvalues₀` of `wreathMatrix n k`, proving
`\label{pr:multiplicities}` (`main.tex:406-414`), the rank formula `C(n, k) - n + 1`
(`main.tex:643`), and the `k = 1` / `(3, 1)` boundary clarification.

## Main declarations

* `finrank_eigenspace_wreathOpℂ_eq_card_eigenvalues₀`,
  `wreathEigenvalue_mem_range_eigenvalues₀`, `wreathEigenvalue_le_zero`: spectral correspondence
  between `wreathOpℂ n k` and `(wreathMatrix_isSymm n k).isHermitian.eigenvalues₀`.
* `eigenspace_wreathOpℂ_of_ne_zero`, `card_eigenvalues₀_eq_zero`,
  `card_eigenvalues₀_eq_of_ne_zero`: exact multiplicity counts for `0` and nonzero eigenvalues.
* `choose_le_card_wreath`, `choose_sub_add_one_lt_card_wreath`, `wreathMatrix_rank_eq`:
  strictly positive zero-eigenvalue multiplicity and `rank (wreathMatrix n k) = C(n, k) - n + 1`.
* `wreathMatrix_multiplicities`: **Proposition `pr:multiplicities`** for `2 ≤ k`, `2 * k < n`.
* `wreathMatrix_k_one_eq`, `pr_multiplicities_counterexample_three_one`: `k = 1` boundary erratum.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 3
(lines 406–414) and Section 5 (line 643).

## Formalization Notes

For `k = 1` (e.g. `(3, 1)`), `1 ≤ k` and `2 * k < n` hold, yet `M(n, 1) = [[n]]` is `1 × 1` and
`0` is not an eigenvalue. Thus `\label{pr:multiplicities}` requires `2 ≤ k` in addition to
`2 * k < n`.
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2501_07269

private lemma le_choose_of_one_le {N k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ N - 1) : N ≤ N.choose k := by
  induction N generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      by_cases h0 : k' = 0
      · subst h0; simp
      · by_cases htop : k' + 1 = m
        · rw [htop, Nat.choose_succ_self_right]
        · rw [Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one]
          have h1 := ih (k := k') (by omega) (by omega)
          have h2 := Nat.choose_pos (by omega : k' + 1 ≤ m)
          omega

private noncomputable def realToComplexAlg (n k : ℕ) [NeZero n] :
    (Wreath n k → ℝ) →ₗ[ℝ] MonoidAlgebra ℂ (Wreath n k) where
  toFun x := ∑ ℱ : Wreath n k, (x ℱ : ℂ) • MonoidAlgebra.single ℱ 1
  map_add' x y := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext ℱ
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
      Complex.real_smul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma realToComplexAlg_coeff (n k : ℕ) [NeZero n] (x : Wreath n k → ℝ) (ℱ : Wreath n k) :
    (realToComplexAlg n k x).coeff ℱ = (x ℱ : ℂ) := by
  simp only [realToComplexAlg, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ℱ (fun _ _ h ↦ by simp [h]) (by simp)]
  simp

private lemma realToComplexAlg_mulVec (n k : ℕ) [NeZero n] (x : Wreath n k → ℝ) :
    wreathOpℂ n k (realToComplexAlg n k x) = realToComplexAlg n k (wreathMatrix n k *ᵥ x) := by
  ext ℱ
  rw [wreathOpℂ_coeff, realToComplexAlg_coeff, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ℱ' _ ↦ ?_
  rw [realToComplexAlg_coeff, Complex.ofReal_mul]

private noncomputable def eigBasisVec (n k : ℕ) [NeZero n] (j : Wreath n k) :
    MonoidAlgebra ℂ (Wreath n k) :=
  realToComplexAlg n k ((wreathMatrix_isSymm n k).isHermitian.eigenvectorBasis j).ofLp

private lemma eigBasisVec_linearIndependent (n k : ℕ) [NeZero n] :
    LinearIndependent ℂ (eigBasisVec n k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hc_re : ∑ i : Wreath n k, (c i).re •
      ((wreathMatrix_isSymm n k).isHermitian.eigenvectorBasis i) = 0 := by
    ext ℱ
    have hcoeff := congrArg (fun v : MonoidAlgebra ℂ (Wreath n k) ↦ (v.coeff ℱ).re) hc
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, eigBasisVec, realToComplexAlg_coeff, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, Complex.zero_re] at hcoeff
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hcoeff
  have hc_im : ∑ i : Wreath n k, (c i).im •
      ((wreathMatrix_isSymm n k).isHermitian.eigenvectorBasis i) = 0 := by
    ext ℱ
    have hcoeff := congrArg (fun v : MonoidAlgebra ℂ (Wreath n k) ↦ (v.coeff ℱ).im) hc
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, eigBasisVec, realToComplexAlg_coeff, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, Complex.zero_im] at hcoeff
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hcoeff
  have hlin := (wreathMatrix_isSymm n k).isHermitian.eigenvectorBasis.orthonormal.linearIndependent
  rw [Fintype.linearIndependent_iff] at hlin
  exact Complex.ext (hlin (fun i ↦ (c i).re) hc_re j) (hlin (fun i ↦ (c i).im) hc_im j)

private noncomputable def eigBasis (n k : ℕ) [NeZero n] :
    Module.Basis (Wreath n k) ℂ (MonoidAlgebra ℂ (Wreath n k)) :=
  basisOfLinearIndependentOfCardEqFinrank' (eigBasisVec n k) (eigBasisVec_linearIndependent n k)
    (by rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Wreath n k) ℂ)])

private lemma wreathOpℂ_eigBasis (n k : ℕ) [NeZero n] (j : Wreath n k) :
    wreathOpℂ n k (eigBasis n k j) =
      ((wreathMatrix_isSymm n k).isHermitian.eigenvalues j : ℂ) • eigBasis n k j := by
  have he : eigBasis n k j = eigBasisVec n k j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (eigBasisVec n k)
      (eigBasisVec_linearIndependent n k) _) j
  rw [he, eigBasisVec, realToComplexAlg_mulVec,
    (wreathMatrix_isSymm n k).isHermitian.mulVec_eigenvectorBasis j, map_smul,
    Complex.coe_smul]

theorem finrank_eigenspace_wreathOpℂ_eq_card_eigenvalues₀ (n k : ℕ) [NeZero n] (μ : ℝ) :
    Module.finrank ℂ ((wreathOpℂ n k).eigenspace (μ : ℂ)) =
      #{i : Fin (Fintype.card (Wreath n k)) |
        (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = μ} := by
  classical
  let hH := (wreathMatrix_isSymm n k).isHermitian
  let b := eigBasis n k
  let S : Finset (Wreath n k) := Finset.univ.filter fun j ↦ hH.eigenvalues j = μ
  have heig : (wreathOpℂ n k).eigenspace (μ : ℂ) =
      Submodule.span ℂ (b '' (S : Set (Wreath n k))) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      have hrep : v = ∑ j : Wreath n k, b.repr v j • b j := (b.sum_repr v).symm
      have hsub : ∀ j : Wreath n k, hH.eigenvalues j ≠ μ → b.repr v j = 0 := by
        intro j hj
        have hLHS : wreathOpℂ n k v =
            ∑ i : Wreath n k, ((hH.eigenvalues i : ℂ) * b.repr v i) • b i := by
          conv_lhs => rw [hrep]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, wreathOpℂ_eigBasis, smul_smul, mul_comm]
        have hRHS : (μ : ℂ) • v = ∑ i : Wreath n k, ((μ : ℂ) * b.repr v i) • b i := by
          conv_lhs => rw [hrep]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
        have hcoeff := congrArg (fun w ↦ b.repr w j) (hLHS.symm.trans (hv.trans hRHS))
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
          Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
        have hdiff : ((hH.eigenvalues j : ℂ) - (μ : ℂ)) * b.repr v j = 0 := by
          linear_combination hcoeff
        exact (mul_eq_zero.mp hdiff).resolve_left
          (sub_ne_zero.mpr (fun h ↦ hj (Complex.ofReal_inj.mp h)))
      rw [hrep]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : hH.eigenvalues j = μ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      · rw [hsub j hj, zero_smul]; exact Submodule.zero_mem _
    · rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, wreathOpℂ_eigBasis,
        (Finset.mem_filter.mp hj).2]
  rw [heig, Set.image_eq_range, finrank_span_set_eq_card]
  · rw [Set.toFinset_range]
    have hcard_img : #(Finset.univ.image fun j : ↥(S : Set (Wreath n k)) ↦ b j.1) = #S := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (b.injective h)),
        Finset.card_univ, Fintype.card_subtype]
      simp
    rw [hcard_img]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Wreath n k)))
    refine Finset.card_bij (fun j _ ↦ e.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) fun i hi ↦ ?_
    · rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm j), Equiv.apply_symm_apply]
      exact hj.2
    · rw [Finset.mem_filter] at hi
      exact ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hH.eigenvalues_apply_equivOfCardEq i).trans hi.2⟩, Equiv.symm_apply_apply e i⟩
  · exact (b.linearIndependent.comp Subtype.val Subtype.coe_injective).linearIndepOn_id

theorem wreathEigenvalue_mem_range_eigenvalues₀ {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) (hik : i ≤ k) (hi1 : i ≠ 1) :
    wreathEigenvalue n i k ∈ Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ := by
  have hne : wreathEigenspace n i k hik h2k.le ≠ ⊥ := by
    have hpos : 0 < Module.finrank ℂ (wreathEigenspace n i k hik h2k.le) := by
      by_cases hi0 : i = 0
      · subst hi0; rw [finrank_wreathEigenspace_zero hk1 h2k]; decide
      · rw [finrank_wreathEigenspace hk1 h2k (by omega) hik hi1]
        have hmul : n.choose i * i = n.choose (i - 1) * (n - (i - 1)) := by
          have h := Nat.choose_succ_right_eq n (i - 1)
          rwa [show i - 1 + 1 = i by omega] at h
        have hpos_ch : 0 < n.choose (i - 1) := Nat.choose_pos (by omega)
        have hgt : i < n - (i - 1) := by omega
        have hlt : n.choose (i - 1) < n.choose i := by nlinarith
        omega
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨v, hvE, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have heig : v ∈ (wreathOpℂ n k).eigenspace (wreathEigenvalue n i k : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    exact wreathOpℂ_eq_smul_wreathEigenvalue hk1 h2k hik hi1 hvE
  have hpos :
      0 < Module.finrank ℂ ((wreathOpℂ n k).eigenspace (wreathEigenvalue n i k : ℂ)) :=
    Module.finrank_pos_iff.mpr
      { exists_pair_ne := ⟨⟨v, heig⟩, 0, fun h ↦ hv0 (Subtype.ext_iff.mp h)⟩ }
  rw [finrank_eigenspace_wreathOpℂ_eq_card_eigenvalues₀, Finset.card_pos] at hpos
  obtain ⟨j, hj⟩ := hpos
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

theorem wreathEigenvalue_le_zero {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n)
    (hik : i ≤ k) (hi1 : i ≠ 1) :
    wreathEigenvalue n i k ≤ wreathEigenvalue n 0 k := by
  rw [wreathEigenvalue_zero_eq_eigenvalues₀ hk1 h2k]
  obtain ⟨j, hj⟩ := wreathEigenvalue_mem_range_eigenvalues₀ hk1 h2k hik hi1
  rw [← hj]
  exact (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀_antitone (Nat.zero_le j.1)

private lemma wreathEigenspace_eq_bot_of_eq_one {n i k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k < n) (hik : i ≤ k) (hi1 : i = 1) :
    wreathEigenspace n i k hik h2k.le = ⊥ := by
  subst hi1
  exact wreathEigenspace_one_eq_bot hk1 h2k

theorem eigenspace_wreathOpℂ_of_ne_zero {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n)
    {μ : ℝ} (hμ : μ ≠ 0) :
    (wreathOpℂ n k).eigenspace (μ : ℂ) =
      ⨆ (i : Fin (k + 1)) (_ : i.1 ≠ 1) (_ : wreathEigenvalue n i.1 k = μ),
        wreathEigenspace n i.1 k (Nat.le_of_lt_succ i.2) h2k.le := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  refine le_antisymm ?_ (iSup_le fun i ↦ iSup_le fun hi1 ↦ iSup_le fun hiμ ↦ fun v hv ↦ ?_)
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have hvW : v ∈ wreathSubmoduleW n k := by
      have hmem : (μ : ℂ) • v ∈ wreathSubmoduleW n k := by
        rw [← hv]
        exact wreathOpℂ_mem_W (by omega) v
      have h1 := (wreathSubmoduleW n k).smul_mem (μ : ℂ)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hμc, one_smul] at h1
    rw [← wreathSubmoduleWl_self, wreathSubmoduleWl_eq_iSup_wreathEigenspace le_rfl h2k,
      Submodule.mem_iSup_iff_exists_finsupp] at hvW
    obtain ⟨c, hc_mem, hc_sum⟩ := hvW
    have hc_eig : ∑ i : Fin (k + 1), ((wreathEigenvalue n i.1 k : ℂ) - (μ : ℂ)) •
        (c i : MonoidAlgebra ℂ (Wreath n k)) = 0 := by
      have hv1 : wreathOpℂ n k v = ∑ i : Fin (k + 1),
          (wreathEigenvalue n i.1 k : ℂ) • (c i : MonoidAlgebra ℂ (Wreath n k)) := by
        rw [← hc_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi1 : i.1 = 1
        · have hbot := wreathEigenspace_eq_bot_of_eq_one hk1 h2k (Nat.le_of_lt_succ i.2) hi1
          have h0 : c i = 0 := by
            have hc_i := hc_mem i
            rw [hbot] at hc_i
            exact (Submodule.mem_bot ℂ).mp hc_i
          simp [h0]
        · exact wreathOpℂ_eq_smul_wreathEigenvalue hk1 h2k (Nat.le_of_lt_succ i.2) hi1 (hc_mem i)
      have hv2 : (μ : ℂ) • v =
          ∑ i : Fin (k + 1), (μ : ℂ) • (c i : MonoidAlgebra ℂ (Wreath n k)) := by
        rw [← hc_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.smul_sum]
      calc
        ∑ i : Fin (k + 1), ((wreathEigenvalue n i.1 k : ℂ) - (μ : ℂ)) •
            (c i : MonoidAlgebra ℂ (Wreath n k))
            = ∑ i : Fin (k + 1), ((wreathEigenvalue n i.1 k : ℂ) • c i - (μ : ℂ) • c i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sub_smul]
        _ = wreathOpℂ n k v - (μ : ℂ) • v := by rw [Finset.sum_sub_distrib, hv1, hv2]
        _ = 0 := sub_eq_zero.mpr hv
    have hcoeff0 : ∀ i : Fin (k + 1), c i ≠ 0 → i.1 ≠ 1 ∧ wreathEigenvalue n i.1 k = μ := by
      intro i hci
      have hi1 : i.1 ≠ 1 := by
        intro h1
        have hbot := wreathEigenspace_eq_bot_of_eq_one hk1 h2k (Nat.le_of_lt_succ i.2) h1
        have hc_i := hc_mem i
        rw [hbot] at hc_i
        exact hci ((Submodule.mem_bot ℂ).mp hc_i)
      refine ⟨hi1, ?_⟩
      have hind := iSupIndep_wreathEigenspace (n := n) (k := k) h2k.le
      let y : Fin (k + 1) → MonoidAlgebra ℂ (Wreath n k) := fun j ↦
        ((wreathEigenvalue n j.1 k : ℂ) - (μ : ℂ)) • c j
      have hy_mem : ∀ j, y j ∈ wreathEigenspace n j.1 k (Nat.le_of_lt_succ j.2) h2k.le :=
        fun j ↦ Submodule.smul_mem _ _ (hc_mem j)
      have hy_sum : y i = - ∑ j ∈ Finset.univ.erase i, y j := by
        have hs := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
        rw [hc_eig] at hs
        exact eq_neg_of_add_eq_zero_left hs
      have hy_other : y i ∈ ⨆ (j : Fin (k + 1)) (_ : j ≠ i),
          wreathEigenspace n j.1 k (Nat.le_of_lt_succ j.2) h2k.le := by
        rw [hy_sum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjne (hy_mem j))
      have hy0 : y i = 0 := Submodule.disjoint_def.mp (hind i) (y i) (hy_mem i) hy_other
      have hs0 : (wreathEigenvalue n i.1 k : ℂ) - (μ : ℂ) = 0 :=
        (smul_eq_zero.mp hy0).resolve_right hci
      exact Complex.ofReal_inj.mp (sub_eq_zero.mp hs0)
    rw [← hc_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hci : c i = 0
    · rw [hci]; exact Submodule.zero_mem _
    · obtain ⟨hi1, hiμ⟩ := hcoeff0 i hci
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi1
        (Submodule.mem_iSup_of_mem hiμ (hc_mem i)))
  · rw [Module.End.mem_eigenspace_iff, wreathOpℂ_eq_smul_wreathEigenvalue hk1 h2k _ hi1 hv, hiμ]

private lemma finrank_biSup_eq_sum_of_iSupIndep {ι M : Type*}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] {F : ι → Submodule ℂ M}
    (hind : iSupIndep F) (S : Finset ι) :
    Module.finrank ℂ (⨆ i ∈ S, F i : Submodule ℂ M) = ∑ i ∈ S, Module.finrank ℂ (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hem : (⨆ i ∈ (∅ : Finset ι), F i : Submodule ℂ M) = ⊥ := by simp
    rw [hem, finrank_bot, Finset.sum_empty]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have hdisj : Disjoint (F a) (⨆ i ∈ S, F i : Submodule ℂ M) := by
      refine (hind a).mono_right (iSup_le fun i ↦ iSup_le fun hiS ↦ ?_)
      have hne : i ≠ a := fun h ↦ ha (h ▸ hiS)
      exact le_iSup₂ (f := fun j (_ : j ≠ a) ↦ F j) i hne
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ i ∈ S, F i : Submodule ℂ M)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
    linarith

theorem card_eigenvalues₀_eq_zero {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    #{i : Fin (Fintype.card (Wreath n k)) |
      (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = 0} =
      Fintype.card (Wreath n k) - (n.choose k - n + 1) := by
  rw [← finrank_eigenspace_wreathOpℂ_eq_card_eigenvalues₀, Complex.ofReal_zero,
    Module.End.eigenspace_zero]
  have hdisj := disjoint_ker_wreathOpℂ_W (n := n) (k := k) (by omega)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (wreathOpℂ n k)) (wreathSubmoduleW n k)
  rw [hdisj.eq_bot, finrank_bot, add_zero, sup_ker_wreathOpℂ_W (by omega), finrank_top,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Wreath n k) ℂ),
    finrank_wreathSubmoduleW hk1 h2k] at hsum
  omega

theorem card_eigenvalues₀_eq_of_ne_zero {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n)
    {μ : ℝ} (hμ : μ ≠ 0) :
    #{i : Fin (Fintype.card (Wreath n k)) |
      (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = μ} =
      (if μ = wreathEigenvalue n 0 k then 1 else 0) +
        ∑ l ∈ Finset.Icc 2 k,
          if μ = wreathEigenvalue n l k then n.choose l - n.choose (l - 1) else 0 := by
  have _ : FiniteDimensional ℂ (MonoidAlgebra ℂ (Wreath n k)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Wreath n k) ℂ)
  rw [← finrank_eigenspace_wreathOpℂ_eq_card_eigenvalues₀,
    eigenspace_wreathOpℂ_of_ne_zero hk1 h2k hμ]
  let E' : Fin (k + 1) → Submodule ℂ (MonoidAlgebra ℂ (Wreath n k)) := fun i ↦
    wreathEigenspace n i.1 k (Nat.le_of_lt_succ i.2) h2k.le
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i ↦ i.1 ≠ 1 ∧ wreathEigenvalue n i.1 k = μ
  have hsup : (⨆ (i : Fin (k + 1)) (_ : i.1 ≠ 1) (_ : wreathEigenvalue n i.1 k = μ),
      E' i) = ⨆ i ∈ S, E' i := by
    refine le_antisymm (iSup_le fun i ↦ iSup_le fun hi1 ↦ iSup_le fun hiμ ↦ ?_)
      (iSup_le fun i ↦ iSup_le fun hiS ↦ ?_)
    · exact le_iSup₂ (f := fun j (_ : j ∈ S) ↦ E' j) i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hiμ⟩)
    · obtain ⟨hi1, hiμ⟩ := (Finset.mem_filter.mp hiS).2
      exact le_trans (le_iSup (fun (_ : wreathEigenvalue n i.1 k = μ) ↦ E' i) hiμ)
        (le_iSup₂ (f := fun j (_ : j.1 ≠ 1) ↦
          ⨆ (_ : wreathEigenvalue n j.1 k = μ), E' j) i hi1)
  change Module.finrank ℂ (⨆ (i : Fin (k + 1)) (_ : i.1 ≠ 1)
    (_ : wreathEigenvalue n i.1 k = μ), E' i : Submodule ℂ (MonoidAlgebra ℂ (Wreath n k))) = _
  rw [hsup, finrank_biSup_eq_sum_of_iSupIndep (iSupIndep_wreathEigenspace h2k.le) S]
  have hsum_all : ∑ i ∈ S, Module.finrank ℂ (E' i) =
      ∑ i : Fin (k + 1), if i.1 ≠ 1 ∧ wreathEigenvalue n i.1 k = μ then
        Module.finrank ℂ (wreathEigenspace n i.1 k (Nat.le_of_lt_succ i.2) h2k.le) else 0 := by
    simp [S, E', Finset.sum_filter]
  rw [hsum_all, Fin.sum_univ_succ]
  have h1 : (Finset.univ : Finset (Fin k)).sum (fun j : Fin k ↦
      if j.succ.1 ≠ 1 ∧ wreathEigenvalue n j.succ.1 k = μ then
        Module.finrank ℂ (wreathEigenspace n j.succ.1 k (Nat.le_of_lt_succ j.succ.2) h2k.le)
      else 0) =
      ∑ l ∈ Finset.Icc 2 k,
        if μ = wreathEigenvalue n l k then n.choose l - n.choose (l - 1) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k))]
    have hfirst : (if (⟨0, hk1⟩ : Fin k).succ.1 ≠ 1 ∧
        wreathEigenvalue n (⟨0, hk1⟩ : Fin k).succ.1 k = μ then
        Module.finrank ℂ (wreathEigenspace n (⟨0, hk1⟩ : Fin k).succ.1 k
          (Nat.le_of_lt_succ (⟨0, hk1⟩ : Fin k).succ.2) h2k.le) else 0) = 0 := by
      simp
    rw [hfirst, zero_add]
    refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by
        have hne : j ≠ ⟨0, hk1⟩ := (Finset.mem_erase.mp hj).1
        have hne0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun l hl ↦ ⟨⟨l - 1, by have := Finset.mem_Icc.mp hl; omega⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ by
          have h' := Fin.ext_iff.mp h
          dsimp only at h'
          have := Finset.mem_Icc.mp hl
          omega,
          Finset.mem_univ _⟩, by dsimp only; have := Finset.mem_Icc.mp hl; omega⟩)
      fun j hj ↦ ?_
    have hne : j ≠ ⟨0, hk1⟩ := (Finset.mem_erase.mp hj).1
    have hj1 : j.succ.1 = j.1 + 1 := Fin.val_succ j
    have hj_ne1 : j.succ.1 ≠ 1 := by
      have : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    have hsub_eq : ∀ {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k), a = b →
        wreathEigenspace n a k ha h2k.le = wreathEigenspace n b k hb h2k.le := by
      rintro a b ha hb rfl; rfl
    by_cases heq : μ = wreathEigenvalue n (j.1 + 1) k
    · rw [ite_eq_left ⟨hj_ne1, hj1 ▸ heq.symm⟩, ite_eq_left heq,
        hsub_eq (Nat.le_of_lt_succ j.succ.2) (by omega) hj1]
      exact finrank_wreathEigenspace hk1 h2k (by omega) (by omega) (by omega)
    · rw [ite_eq_right (fun h ↦ heq (hj1 ▸ h.2.symm)), ite_eq_right heq]
  rw [h1]
  congr 1
  have hz0 : (0 : Fin (k + 1)).1 = 0 := rfl
  have hsub0 : wreathEigenspace n (0 : Fin (k + 1)).1 k
      (Nat.le_of_lt_succ (0 : Fin (k + 1)).2) h2k.le =
      wreathEigenspace n 0 k (Nat.zero_le k) h2k.le := by
    have : ∀ {a : ℕ} (ha : a ≤ k), a = 0 →
        wreathEigenspace n a k ha h2k.le = wreathEigenspace n 0 k (Nat.zero_le k) h2k.le := by
      rintro a ha rfl; rfl
    exact this _ hz0
  by_cases h0 : μ = wreathEigenvalue n 0 k
  · rw [ite_eq_left ⟨by rw [hz0]; exact Nat.zero_ne_one, by rw [hz0]; exact h0.symm⟩,
      ite_eq_left h0, hsub0, finrank_wreathEigenspace_zero hk1 h2k]
  · rw [ite_eq_right (fun h ↦ h0 (by rw [hz0] at h; exact h.2.symm)), ite_eq_right h0]

private lemma double_count_wreath (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ T : Johnson.Slice (ZMod n) k, #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
      Fintype.card (Wreath n k) * (n / Nat.gcd n k) := by
  have h1 : ∀ T : Johnson.Slice (ZMod n) k,
      #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) =
        ∑ ℱ : Wreath n k, if T.1 ∈ ℱ.val then 1 else 0 := fun T ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ ℱ : Wreath n k,
      (∑ T : Johnson.Slice (ZMod n) k, if T.1 ∈ ℱ.val then 1 else 0) = n / Nat.gcd n k := by
    intro ℱ
    rw [Finset.sum_boole, Nat.cast_id, ← card_wreath_val hk1 hkn ℱ]
    exact Finset.card_bij (fun T _ ↦ T.1) (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun S hS ↦ ⟨⟨S, card_mem_wreath_val hkn hS⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
  rw [Finset.sum_congr rfl fun ℱ _ ↦ h2 ℱ, Finset.sum_const, smul_eq_mul, Finset.card_univ]

private lemma six_le_two_mul_choose {k : ℕ} (hk : 2 ≤ k) : 6 ≤ (2 * k).choose k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 1
    · subst hm2; decide
    · have ih' := ih (by omega)
      have h1 : (2 * (m + 1)).choose (m + 1) =
          (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ]
      have h2 : (2 * m + 1).choose m = (2 * m).choose (m - 1) + (2 * m).choose m := by
        have hm_eq : (m - 1) + 1 = m := by omega
        nth_rw 2 [← hm_eq]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, hm_eq]
      have h3 : (2 * m + 1).choose (m + 1) = (2 * m).choose m + (2 * m).choose (m + 1) :=
        Nat.choose_succ_succ (2 * m) m
      omega

private lemma dvd_factorial_bound {a k : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    (a + 1) * k.factorial ^ a * a.factorial ≤ (a * k).factorial := by
  induction a with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 1
    · subst hm2
      have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega] at hch
      have h6 := six_le_two_mul_choose hk
      have hmul := Nat.mul_le_mul_right (k.factorial * k.factorial) h6
      calc
        (1 + 1 + 1) * k.factorial ^ (1 + 1) * (1 + 1).factorial
            = 6 * (k.factorial * k.factorial) := by norm_num [Nat.factorial]; ring
        _ ≤ (2 * k).choose k * k.factorial * k.factorial := by nlinarith
        _ = ((1 + 1) * k).factorial := by simpa using hch
    · have ih' := ih (by omega)
      have hle : (m + 1) * k ≤ ((m + 1) * k).choose k :=
        le_choose_of_one_le (by omega) (by
          have : 2 * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega)
          omega)
      have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ (m + 1) * k by
        exact Nat.le_mul_of_pos_left k (by omega))
      rw [show (m + 1) * k - k = m * k by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]] at hch
      have hge : m + 2 ≤ (m + 1) * k := by nlinarith
      calc
        (m + 1 + 1) * k.factorial ^ (m + 1) * (m + 1).factorial
            = (m + 2) * k.factorial * ((m + 1) * k.factorial ^ m * m.factorial) := by
              rw [Nat.factorial_succ, pow_succ]; ring
        _ ≤ ((m + 1) * k).choose k * k.factorial * (m * k).factorial := by
              exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (hge.trans hle)) ih'
        _ = ((m + 1) * k).factorial := hch

private lemma factorial_pow_mul_le {g m : ℕ} (hm : 1 ≤ m) :
    g.factorial ^ m ≤ (m * g).factorial := by
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hch := Nat.choose_mul_factorial_mul_factorial (show g ≤ (r + 1) * g by
        exact Nat.le_mul_of_pos_left g (by omega))
      rw [show (r + 1) * g - g = r * g by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]] at hch
      have hpos : 1 ≤ ((r + 1) * g).choose g :=
        Nat.choose_pos (Nat.le_mul_of_pos_left g (by omega))
      calc
        g.factorial ^ (r + 1) = 1 * g.factorial * g.factorial ^ r := by rw [pow_succ]; ring
        _ ≤ ((r + 1) * g).choose g * g.factorial * (r * g).factorial :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hpos) (ih (by omega))
        _ = ((r + 1) * g).factorial := hch

private lemma factorial_pow_two_mul_le {g m : ℕ} (hg : 1 ≤ g) (hm : 2 ≤ m) :
    m * g.factorial ^ m ≤ (m * g).factorial := by
  have hch := Nat.choose_mul_factorial_mul_factorial (show g ≤ m * g by
    exact Nat.le_mul_of_pos_left g (by omega))
  have h1 : m * g ≤ (m * g).choose g :=
    le_choose_of_one_le hg (by
      have : 2 * g ≤ m * g := Nat.mul_le_mul_right g hm
      omega)
  have hm_le : m ≤ m * g := Nat.le_mul_of_pos_right m hg
  calc
    m * g.factorial ^ m = m * g.factorial * g.factorial ^ (m - 1) := by
        conv_lhs => arg 2; rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
    _ ≤ (m * g).choose g * g.factorial * ((m - 1) * g).factorial := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (hm_le.trans h1))
          (factorial_pow_mul_le (by omega))
    _ = (m * g).factorial := by
        have hsub : m * g - g = (m - 1) * g := by
          rw [Nat.sub_mul, one_mul]
        rwa [hsub] at hch

private lemma factorial_pow_three_mul_le {g m : ℕ} (hg : 1 ≤ g) (hm : 3 ≤ m) :
    2 * m * g.factorial ^ m ≤ (m * g).factorial := by
  have hch := Nat.choose_mul_factorial_mul_factorial (show g ≤ m * g by
    exact Nat.le_mul_of_pos_left g (by omega))
  have h1 : m * g ≤ (m * g).choose g :=
    le_choose_of_one_le hg (by
      have : 2 * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
      omega)
  have hmg : m ≤ m * g := Nat.le_mul_of_pos_right m hg
  have hm_le : 2 * m ≤ m * g * (m - 1) := by
    calc
      2 * m ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
      _ ≤ (m - 1) * (m * g) := Nat.mul_le_mul_left (m - 1) hmg
      _ = m * g * (m - 1) := by ring
  have hprev := factorial_pow_two_mul_le hg (show 2 ≤ m - 1 by omega)
  calc
    2 * m * g.factorial ^ m = (2 * m) * g.factorial * g.factorial ^ (m - 1) := by
        conv_lhs => arg 2; rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
    _ ≤ (m * g * (m - 1)) * g.factorial * g.factorial ^ (m - 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_le)
    _ = (m * g) * g.factorial * ((m - 1) * g.factorial ^ (m - 1)) := by ring
    _ ≤ (m * g).choose g * g.factorial * ((m - 1) * g).factorial := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) hprev
    _ = (m * g).factorial := by
        have hsub : m * g - g = (m - 1) * g := by rw [Nat.sub_mul, one_mul]
        rwa [hsub] at hch

theorem choose_le_card_wreath {n k : ℕ} [NeZero n] (hk2 : 2 ≤ k) (h2k : 2 * k < n) :
    n.choose k ≤ Fintype.card (Wreath n k) := by
  have hkn : k ≤ n := by omega
  have hdc := double_count_wreath n k (by omega) hkn
  by_cases hdvd : k ∣ n
  · have hsum : ∑ _T : Johnson.Slice (ZMod n) k, (n - k).factorial =
        Fintype.card (Wreath n k) * (n / k) *
          (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) := by
      have hterm : ∀ T : Johnson.Slice (ZMod n) k,
          #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
              (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) = (n - k).factorial :=
        fun T ↦ card_wreath_containing_mul_of_dvd' (by omega) hkn hdvd T
      rw [← Finset.sum_congr rfl fun T _ ↦ hterm T, ← Finset.sum_mul, hdc,
        Nat.gcd_eq_right hdvd, mul_assoc]
    have hcard_slice : #(Finset.univ : Finset (Johnson.Slice (ZMod n) k)) = n.choose k := by
      rw [Finset.card_univ, Johnson.card_slice, ZMod.card]
    rw [Finset.sum_const, hcard_slice, smul_eq_mul] at hsum
    have hq3 : 3 ≤ n / k := by
      by_contra hlt
      have : n / k ≤ 2 := by omega
      have := Nat.div_mul_cancel hdvd
      have : n ≤ 2 * k := by nlinarith
      omega
    have hnk_eq : (n / k - 1) * k = n - k := by
      rw [Nat.sub_mul, one_mul, Nat.div_mul_cancel hdvd]
    have hbd := dvd_factorial_bound (show 2 ≤ n / k - 1 by omega) hk2
    rw [hnk_eq, show n / k - 1 + 1 = n / k by omega] at hbd
    have hle_mul :
        n.choose k * ((n / k) * (k.factorial ^ (n / k - 1) * (n / k - 1).factorial)) ≤
          Fintype.card (Wreath n k) *
            ((n / k) * (k.factorial ^ (n / k - 1) * (n / k - 1).factorial)) := by
      calc
        n.choose k * ((n / k) * (k.factorial ^ (n / k - 1) * (n / k - 1).factorial))
            = n.choose k * ((n / k) * k.factorial ^ (n / k - 1) * (n / k - 1).factorial) := by ring
        _ ≤ n.choose k * (n - k).factorial := Nat.mul_le_mul_left _ hbd
        _ = Fintype.card (Wreath n k) * ((n / k) *
              (k.factorial ^ (n / k - 1) * (n / k - 1).factorial)) := by
              rw [hsum]; ring
    have hpos : 0 < (n / k) * (k.factorial ^ (n / k - 1) * (n / k - 1).factorial) :=
      mul_pos (by omega) (mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _))
    exact Nat.le_of_mul_le_mul_right hle_mul hpos
  · let g := Nat.gcd n k
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero (NeZero.ne n))
    have hgn : g ∣ n := Nat.gcd_dvd_left n k
    have hgk : g ∣ k := Nat.gcd_dvd_right n k
    have hsum : ∑ _T : Johnson.Slice (ZMod n) k, (n - k).factorial * k.factorial =
        Fintype.card (Wreath n k) * (n / g) * (2 * g.factorial ^ (n / g)) := by
      have hterm : ∀ T : Johnson.Slice (ZMod n) k,
          #(Finset.univ.filter fun ℱ : Wreath n k ↦ T.1 ∈ ℱ.val) *
              (2 * g.factorial ^ (n / g)) = (n - k).factorial * k.factorial :=
        fun T ↦ card_wreath_containing_mul_of_not_dvd (by omega) (by omega) hdvd T
      rw [← Finset.sum_congr rfl fun T _ ↦ hterm T, ← Finset.sum_mul, hdc]
    have hcard_slice : #(Finset.univ : Finset (Johnson.Slice (ZMod n) k)) = n.choose k := by
      rw [Finset.card_univ, Johnson.card_slice, ZMod.card]
    rw [Finset.sum_const, hcard_slice, smul_eq_mul] at hsum
    have hr2 : 2 ≤ k / g := by
      have hr1 : 1 ≤ k / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgk) hg1
      by_contra hlt
      have hr_eq : k / g = 1 := by omega
      have hkg : k = g := by simpa [hr_eq] using (Nat.div_mul_cancel hgk).symm
      exact hdvd (hkg ▸ hgn)
    have hqr : 2 * (k / g) < n / g := by
      by_contra hle
      have : n / g * g ≤ 2 * (k / g) * g := Nat.mul_le_mul_right g (by omega)
      rw [Nat.div_mul_cancel hgn, mul_assoc, Nat.div_mul_cancel hgk] at this
      omega
    have ha3 : 3 ≤ n / g - k / g := by omega
    have ha_mul : (n / g - k / g) * g = n - k := by
      rw [Nat.sub_mul, Nat.div_mul_cancel hgn, Nat.div_mul_cancel hgk]
    have hr_mul : (k / g) * g = k := Nat.div_mul_cancel hgk
    have hbd1 := factorial_pow_three_mul_le hg1 ha3
    have hbd2 := factorial_pow_two_mul_le hg1 hr2
    rw [ha_mul] at hbd1
    rw [hr_mul] at hbd2
    have hpow_add : g.factorial ^ (n / g - k / g) * g.factorial ^ (k / g) =
        g.factorial ^ (n / g) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hbd : 2 * (n / g) * g.factorial ^ (n / g) ≤ (n - k).factorial * k.factorial := by
      have hdiff : n / g ≤ 2 * (n / g - k / g) := by omega
      have h4 : 2 * (n / g) ≤ 2 * (n / g - k / g) * (k / g) :=
        calc
          2 * (n / g) ≤ 2 * (n / g - k / g) * 2 := by omega
          _ ≤ 2 * (n / g - k / g) * (k / g) := Nat.mul_le_mul_left _ hr2
      calc
        2 * (n / g) * g.factorial ^ (n / g)
            = (2 * (n / g)) * (g.factorial ^ (n / g - k / g) * g.factorial ^ (k / g)) := by
              rw [hpow_add]
        _ ≤ (2 * (n / g - k / g) * (k / g)) *
              (g.factorial ^ (n / g - k / g) * g.factorial ^ (k / g)) :=
              Nat.mul_le_mul_right _ h4
        _ = (2 * (n / g - k / g) * g.factorial ^ (n / g - k / g)) *
              ((k / g) * g.factorial ^ (k / g)) := by ring
        _ ≤ (n - k).factorial * k.factorial := Nat.mul_le_mul hbd1 hbd2
    have hle_mul : n.choose k * ((n / g) * (2 * g.factorial ^ (n / g))) ≤
        Fintype.card (Wreath n k) * ((n / g) * (2 * g.factorial ^ (n / g))) := by
      calc
        n.choose k * ((n / g) * (2 * g.factorial ^ (n / g)))
            = n.choose k * (2 * (n / g) * g.factorial ^ (n / g)) := by ring
        _ ≤ n.choose k * ((n - k).factorial * k.factorial) := Nat.mul_le_mul_left _ hbd
        _ = Fintype.card (Wreath n k) * ((n / g) * (2 * g.factorial ^ (n / g))) := by
              rw [hsum]; ring
    have hpos : 0 < (n / g) * (2 * g.factorial ^ (n / g)) :=
      mul_pos (div_pos_of_dvd hgn) (mul_pos (by decide) (pow_pos (Nat.factorial_pos _) _))
    exact Nat.le_of_mul_le_mul_right hle_mul hpos

theorem choose_sub_add_one_lt_card_wreath {n k : ℕ} [NeZero n] (hk2 : 2 ≤ k) (h2k : 2 * k < n) :
    n.choose k - n + 1 < Fintype.card (Wreath n k) := by
  have hle1 : n ≤ n.choose k := le_choose_of_one_le (by omega) (by omega)
  have hle2 : n.choose k ≤ Fintype.card (Wreath n k) := choose_le_card_wreath hk2 h2k
  omega

theorem wreathMatrix_rank_eq {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k < n) :
    (wreathMatrix n k).rank = n.choose k - n + 1 := by
  classical
  let hH := (wreathMatrix_isSymm n k).isHermitian
  rw [hH.rank_eq_card_non_zero_eigenvalues₀]
  have hpart :
      Fintype.card {i : Fin (Fintype.card (Wreath n k)) // hH.eigenvalues₀ i ≠ 0} +
        #{i : Fin (Fintype.card (Wreath n k)) | hH.eigenvalues₀ i = 0} =
        Fintype.card (Wreath n k) := by
    have hsub := Fintype.card_subtype_compl
      (fun i : Fin (Fintype.card (Wreath n k)) ↦ hH.eigenvalues₀ i ≠ 0)
    have hcompl : Fintype.card {i : Fin (Fintype.card (Wreath n k)) //
        ¬ (hH.eigenvalues₀ i ≠ 0)} =
        #{i : Fin (Fintype.card (Wreath n k)) | hH.eigenvalues₀ i = 0} := by
      rw [Fintype.card_subtype]
      congr 1; ext i; simp
    have hle_card := Fintype.card_subtype_le
      (fun i : Fin (Fintype.card (Wreath n k)) ↦ hH.eigenvalues₀ i ≠ 0)
    rw [hcompl, Fintype.card_fin] at hsub
    rw [Fintype.card_fin] at hle_card
    omega
  rw [card_eigenvalues₀_eq_zero hk1 h2k] at hpart
  have hle : n.choose k - n + 1 ≤ Fintype.card (Wreath n k) := by
    by_cases hk2 : 2 ≤ k
    · exact (choose_sub_add_one_lt_card_wreath hk2 h2k).le
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [Nat.choose_one_right, Nat.sub_self, zero_add, card_wreath_of_dvd hk1 (by omega)
        (one_dvd n), Nat.div_one, Nat.factorial_one, one_pow, one_mul,
        Nat.div_self (Nat.factorial_pos n)]
  omega

/-- **Proposition `pr:multiplicities`** (`main.tex:408-414`, repaired with `2 ≤ k` alongside
`2 * k < n`): `M(n, k)` has positive eigenvalues `λ_0 = wreathEigenvalue n 0 k` (multiplicity at
least `1`) and `λ_l = wreathEigenvalue n l k` (`2 ≤ l ≤ k`, multiplicity `C(n, l) - C(n, l - 1)`
counted with possible coincidences among `λ_i`), together with `0` of positive multiplicity
`#(Wreath n k) - (C(n, k) - n + 1)`, and every `λ_l` is an integer. -/
theorem wreathMatrix_multiplicities {n k : ℕ} [NeZero n] (hk2 : 2 ≤ k) (h2k : 2 * k < n) :
    (∀ l ≤ k, l ≠ 1 → 0 < wreathEigenvalue n l k ∧
        wreathEigenvalue n l k ≤ wreathEigenvalue n 0 k ∧
        wreathEigenvalue n l k ∈
          Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀) ∧
      (0 : ℝ) ∈ Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ∧
      #{i : Fin (Fintype.card (Wreath n k)) |
        (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = 0} =
        Fintype.card (Wreath n k) - (n.choose k - n + 1) ∧
      0 < #{i : Fin (Fintype.card (Wreath n k)) |
        (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = 0} ∧
      (∀ μ ∈ Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀,
        μ = 0 ∨ μ = wreathEigenvalue n 0 k ∨
          ∃ l ∈ Finset.Icc 2 k, μ = wreathEigenvalue n l k) ∧
      (∀ μ : ℝ, μ ≠ 0 →
        #{i : Fin (Fintype.card (Wreath n k)) |
          (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = μ} =
          (if μ = wreathEigenvalue n 0 k then 1 else 0) +
            ∑ l ∈ Finset.Icc 2 k,
              if μ = wreathEigenvalue n l k then n.choose l - n.choose (l - 1) else 0) := by
  have hk1 : 1 ≤ k := by omega
  have hmult0 := card_eigenvalues₀_eq_zero hk1 h2k
  have hpos0 : 0 < #{i : Fin (Fintype.card (Wreath n k)) |
      (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = 0} := by
    rw [hmult0]
    have := choose_sub_add_one_lt_card_wreath hk2 h2k
    omega
  have h0_mem :
      (0 : ℝ) ∈ Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos0
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  refine ⟨fun l hlk hl1 ↦ ⟨wreathEigenvalue_pos hk1 h2k hlk hl1,
      wreathEigenvalue_le_zero hk1 h2k hlk hl1,
      wreathEigenvalue_mem_range_eigenvalues₀ hk1 h2k hlk hl1⟩,
    h0_mem, hmult0, hpos0, ?_, fun μ hμ ↦ card_eigenvalues₀_eq_of_ne_zero hk1 h2k hμ⟩
  rintro μ ⟨i, hi⟩
  by_cases hμ0 : μ = 0
  · exact Or.inl hμ0
  · right
    have hcard_pos : 0 < #{j : Fin (Fintype.card (Wreath n k)) |
        (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ j = μ} :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    rw [card_eigenvalues₀_eq_of_ne_zero hk1 h2k hμ0] at hcard_pos
    by_cases h0 : μ = wreathEigenvalue n 0 k
    · exact Or.inl h0
    · right
      rw [ite_eq_right h0, zero_add] at hcard_pos
      by_contra hnone
      push Not at hnone
      have hsum0 : (∑ l ∈ Finset.Icc 2 k,
          if μ = wreathEigenvalue n l k then n.choose l - n.choose (l - 1) else 0) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ ite_eq_right (hnone l hl)
      omega

/-- When `k = 1` and `1 ≤ n`, `M(n, 1)` is the `1 × 1` matrix `[[n]]`, so `0` is not an
eigenvalue (`M(n, 1)` has only `1` eigenvalue, not `k + 1 = 2`). -/
theorem wreathMatrix_k_one_eq {n : ℕ} [NeZero n] :
    Fintype.card (Wreath n 1) = 1 ∧
      wreathMatrix n 1 = Matrix.of (fun _ _ ↦ (n : ℝ)) ∧
      (0 : ℝ) ∉ Set.range (wreathMatrix_isSymm n 1).isHermitian.eigenvalues₀ := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcard : Fintype.card (Wreath n 1) = 1 := by
    rw [card_wreath_of_dvd le_rfl hn1 (one_dvd n), Nat.div_one, Nat.factorial_one, one_pow,
      one_mul, Nat.div_self (Nat.factorial_pos n)]
  let _ : Subsingleton (Wreath n 1) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hmat : wreathMatrix n 1 = Matrix.of (fun _ _ ↦ (n : ℝ)) := by
    ext ℱ₁ ℱ₂
    rw [Subsingleton.elim ℱ₁ ℱ₂, Matrix.of_apply, wreathMatrix_diag le_rfl hn1 ℱ₂]
    simp [Nat.gcd_one_right]
  have heig0 : (wreathMatrix_isSymm n 1).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = n := by
    refine eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm n 1)
      (wreathMatrix_nonneg n 1) fun ℱ ↦ ?_
    rw [hmat]
    simp [hcard]
  refine ⟨hcard, hmat, ?_⟩
  rintro ⟨i, hi⟩
  have hi0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext (by
    have := i.isLt
    omega)
  rw [hi0, heig0] at hi
  exact (Nat.cast_pos.mpr hn1).ne' hi

/-- **Case-1 erratum witness (`(n, k) = (3, 1)`)**: `1 ≤ k` and `2 * k < n` hold at `(3, 1)`,
yet `M(3, 1) = [[3]]` has only `1` eigenvalue and `0` is not in its spectrum. -/
theorem pr_multiplicities_counterexample_three_one :
    1 ≤ 1 ∧ 2 * 1 < 3 ∧
      Fintype.card (Wreath 3 1) = 1 ∧
      wreathMatrix 3 1 = Matrix.of (fun _ _ ↦ (3 : ℝ)) ∧
      (wreathMatrix_isSymm 3 1).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 3 ∧
      (0 : ℝ) ∉ Set.range (wreathMatrix_isSymm 3 1).isHermitian.eigenvalues₀ := by
  obtain ⟨hcard, hmat, hnot⟩ := wreathMatrix_k_one_eq (n := 3)
  have heig : (wreathMatrix_isSymm 3 1).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 3 := by
    refine eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm 3 1)
      (wreathMatrix_nonneg 3 1) fun ℱ ↦ ?_
    rw [hmat]; simp [hcard]
  exact ⟨le_rfl, by decide, hcard, hmat, heig, hnot⟩

end Papers.arxiv_2501_07269
