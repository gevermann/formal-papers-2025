module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.Hypotheses

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Uniform Trajectory Boundedness and Guardedness of Superior Limits

Automatic derivation of `(H1)`, guardedness helpers for `Filter.limsup`, and uniform trajectory
boundedness for non-autonomous discrete-time Hopfield networks corresponding to Lemma 3.2 of
`arXiv:2502.11016v1`:

1. Automatic verification of `(H1)` from `(H6*)` and a singular permutation-irreducible worst-case
   comparison matrix `mPlus` (`SatisfiesH6Star.satisfiesH1_of_isSingularMMatrix_mPlus`).
2. `Bornology.IsBounded` norm bounds and `Filter.IsBoundedUnder` / `Filter.IsCoboundedUnder`
   guardedness helpers for `|sys.solution σ ψ (m : ℤ) i|`.
3. Uniform boundedness of solutions under `(H1), (H3), (H4), (H5)` and either `SatisfiesH6` or
   `SatisfiesBoundedH6Star` (without requiring `(H2)`).
4. Uniform boundedness of solutions under `(H3), (H4), (H5)`, `SatisfiesH6Star`, and singular
   permutation-irreducible `mPlus` (without requiring `(H1)` or `(H2)`).

## Main declarations

* `DiscreteHopfieldSystem.diag_sub_of_mulVec_apply`
* `DiscreteHopfieldSystem.SatisfiesH6Star.satisfiesH1_of_isSingularMMatrix_mPlus`
* `DiscreteHopfieldSystem.exists_norm_solution_le_of_isBounded_range`
* `DiscreteHopfieldSystem.isBoundedUnder_abs_solution_of_isBounded_range`
* `DiscreteHopfieldSystem.isCoboundedUnder_abs_solution`
* `DiscreteHopfieldSystem.isBounded_range_solution_of_boundedH6Star`
* `DiscreteHopfieldSystem.exists_norm_solution_le_of_boundedH6Star`
* `DiscreteHopfieldSystem.isBounded_range_solution_of_h6`
* `DiscreteHopfieldSystem.exists_norm_solution_le_of_h6`
* `DiscreteHopfieldSystem.isBounded_range_solution_of_h6Star_singular_irreducible`
* `DiscreteHopfieldSystem.exists_norm_solution_le_of_h6Star_singular_irreducible`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 3, Lemma 3.2 (`\label{lem-solucoes-limitadas}`,
lines 290–416).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Matrix

namespace DiscreteHopfieldSystem

section Boundedness

variable {n P : ℕ}

/-- Entrywise expansion of `(Matrix.diagonal (fun k ↦ 1 - α k) - Matrix.of W) *ᵥ v` at index `i`. -/
theorem diag_sub_of_mulVec_apply (α : Fin n → ℝ) (W : Fin n → Fin n → ℝ)
    (v : Fin n → ℝ) (i : Fin n) :
    ((Matrix.diagonal (fun k ↦ 1 - α k) - Matrix.of W) *ᵥ v) i =
      (1 - α i) * v i - ∑ j : Fin n, W i j * v j := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]

/-- Whenever `(H6*)` holds and `sys.mPlus F G` is a singular permutation-irreducible M-matrix, the
leakage condition `(H1)` (`∀ i, sys.aSup i < 1`) holds automatically. -/
theorem SatisfiesH6Star.satisfiesH1_of_isSingularMMatrix_mPlus
    {sys : DiscreteHopfieldSystem n P} {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h6s : sys.SatisfiesH6Star F G) (hsing : (sys.mPlus F G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (sys.mPlus F G)) :
    sys.SatisfiesH1 := by
  obtain ⟨hf_h6s, hg_h6s⟩ := satisfiesH6Star_iff.mp h6s
  rw [satisfiesH1_iff]
  intro i
  obtain ⟨d, hd_pos, hd_ker⟩ := exists_pos_mulVec_eq_zero_of_isPermIrreducible hsing hirr
  have hrow : ((sys.mPlus F G) *ᵥ d) i = 0 := congrFun hd_ker i
  have hexpand : ((sys.mPlus F G) *ᵥ d) i =
      (1 - sys.aSup i) * d i -
        ∑ j : Fin n, (sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) * d j := by
    rw [mPlus_def, dPlus_def]
    exact diag_sub_of_mulVec_apply _ _ d i
  have hn2 : 2 ≤ n := hirr.two_le_of_det_eq_zero hsing.det_eq_zero
  have hbirr : (sys.mPlus F G).IsBlockIrreducible :=
    (isPermIrreducible_iff_isBlockIrreducible_of_two_le hn2).mp hirr
  have hs_ne : ({i} : Finset (Fin n))ᶜ ≠ Finset.univ := fun huniv ↦ by
    have hi_mem : i ∈ ({i} : Finset (Fin n))ᶜ := huniv ▸ Finset.mem_univ i
    simp at hi_mem
  have hs_nonempty : ({i} : Finset (Fin n))ᶜ.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
    have hcard : (Finset.univ : Finset (Fin n)).card = 1 := by rw [← hempty]; simp
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨k, hk_not, j, hj_mem, hne_zero⟩ :=
    hbirr.exists_apply_ne_zero_of_nonempty_of_ne_univ hs_nonempty hs_ne
  have hki : k = i := by simpa using hk_not
  subst hki
  have hji : k ≠ j := fun h ↦ by subst h; exact hk_not hj_mem
  have hw_pos : 0 < (sys.cSup k j * G k j + ∑ p : Fin P, sys.bSup k j p * F k j p) * d j := by
    have hw_ne : sys.cSup k j * G k j + ∑ p : Fin P, sys.bSup k j p * F k j p ≠ 0 := by
      intro hz
      apply hne_zero
      rw [mPlus_apply, sys.dPlus_apply_of_ne hji, hz, sub_zero]
    have hw_nonneg : 0 ≤ sys.cSup k j * G k j + ∑ p : Fin P, sys.bSup k j p * F k j p :=
      add_nonneg (mul_nonneg (sys.cSup_nonneg k j) (hg_h6s k j).pos.le)
        (Finset.sum_nonneg fun p _ ↦ mul_nonneg (sys.bSup_nonneg k j p) (hf_h6s k j p).pos.le)
    exact mul_pos (lt_of_le_of_ne hw_nonneg hw_ne.symm) (hd_pos j)
  have hsum_pos :
      0 < ∑ j' : Fin n,
        (sys.cSup k j' * G k j' + ∑ p : Fin P, sys.bSup k j' p * F k j' p) * d j' := by
    refine lt_of_lt_of_le hw_pos
      (Finset.single_le_sum
        (f := fun j' : Fin n ↦
          (sys.cSup k j' * G k j' + ∑ p : Fin P, sys.bSup k j' p * F k j' p) * d j')
        (fun j' _ ↦ ?_) (Finset.mem_univ j))
    refine mul_nonneg ?_ (hd_pos j').le
    exact add_nonneg (mul_nonneg (sys.cSup_nonneg k j') (hg_h6s k j').pos.le)
      (Finset.sum_nonneg fun p _ ↦ mul_nonneg (sys.bSup_nonneg k j' p) (hf_h6s k j' p).pos.le)
  have hprod_pos : 0 < (1 - sys.aSup k) * d k := by linarith [hrow, hexpand, hsum_pos]
  have h1_sub_pos : 0 < 1 - sys.aSup k := pos_of_mul_pos_left hprod_pos (hd_pos k).le
  linarith

/-- Extract a nonnegative global norm bound `∀ m : ℤ, ‖sys.solution σ ψ m‖ ≤ M` from boundedness
of the trajectory range. -/
theorem exists_norm_solution_le_of_isBounded_range {sys : DiscreteHopfieldSystem n P} {σ : ℕ}
    {ψ : PastHistory n} (hbdd : Bornology.IsBounded (Set.range (sys.solution σ ψ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖sys.solution σ ψ m‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (sys.solution σ ψ 0)).trans (hM _ ⟨0, rfl⟩)
  exact ⟨M, hM0, fun m ↦ hM _ ⟨m, rfl⟩⟩

/-- Guardedness above (`Filter.IsBoundedUnder`) of `m ↦ |sys.solution σ ψ (m : ℤ) i|` along
`Filter.atTop` whenever `sys.solution σ ψ` has bounded range. -/
theorem isBoundedUnder_abs_solution_of_isBounded_range {sys : DiscreteHopfieldSystem n P} {σ : ℕ}
    {ψ : PastHistory n} (hbdd : Bornology.IsBounded (Set.range (sys.solution σ ψ))) (i : Fin n) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) := by
  obtain ⟨M, _, hM⟩ := exists_norm_solution_le_of_isBounded_range hbdd
  refine ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦ ?_)⟩
  exact (Real.norm_eq_abs (sys.solution σ ψ (m : ℤ) i) ▸
    norm_le_pi_norm (sys.solution σ ψ (m : ℤ)) i).trans (hM (m : ℤ))

/-- Guardedness of coboundedness (`Filter.IsCoboundedUnder`) of `m ↦ |sys.solution σ ψ (m : ℤ) i|`
along `Filter.atTop` from nonnegativity of absolute values. -/
theorem isCoboundedUnder_abs_solution (sys : DiscreteHopfieldSystem n P) (σ : ℕ)
    (ψ : PastHistory n) (i : Fin n) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall fun m ↦ abs_nonneg (sys.solution σ ψ (m : ℤ) i))

private lemma exists_nonneg_lt_one_le {v : Fin n → ℝ} (hv : ∀ i : Fin n, v i < 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ i : Fin n, v i ≤ α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  · have _ : NeZero n := ⟨hn.ne'⟩
    let α : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty v)
    refine ⟨α, le_max_left _ _, max_lt zero_lt_one ?_, fun i ↦ ?_⟩
    · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i
    · exact (Finset.le_sup' v (Finset.mem_univ i)).trans (le_max_right _ _)

private lemma isBounded_range_of_slice_bound {x : ℤ → Fin n → ℝ} (hx : IsBoundedOnNonpos x)
    (σ : ℕ) {M : ℝ} (hM : ∀ q : ℕ, ‖historySlice x hx ((σ + q : ℕ) : ℤ)‖ ≤ M) :
    Bornology.IsBounded (Set.range x) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  rcases le_or_gt t (σ : ℤ) with ht | ht
  · exact (norm_apply_le_norm_historySlice x hx ht).trans (by simpa using hM 0)
  · let q : ℕ := (t - (σ : ℤ)).toNat
    have ht_le : t ≤ ((σ + q : ℕ) : ℤ) := by push_cast [q]; omega
    exact (norm_apply_le_norm_historySlice x hx ht_le).trans (hM q)

/-- Under hypotheses `(H1)`, `(H3)`, `(H4)`, `(H5)`, and `SatisfiesBoundedH6Star sys F G`, every
forward trajectory `sys.solution σ ψ` has bounded range in `Fin n → ℝ` (hypothesis `(H2)` is not
needed for trajectory boundedness). -/
theorem isBounded_range_solution_of_boundedH6Star {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4) (h5 : sys.SatisfiesH5)
    (hb6 : sys.SatisfiesBoundedH6Star F G) (σ : ℕ) (ψ : PastHistory n) :
    Bornology.IsBounded (Set.range (sys.solution σ ψ)) := by
  rw [satisfiesH1_iff] at h1
  rw [satisfiesBoundedH6Star_iff] at hb6
  obtain ⟨_, hBf_ex, hBg_ex⟩ := hb6
  obtain ⟨α, hα0, hα1, ha_le⟩ := exists_nonneg_lt_one_le h1
  let Bf : Fin n → Fin n → Fin P → ℝ := fun i j p ↦ max 0 (hBf_ex i j p).choose
  let Bg : Fin n → Fin n → ℝ := fun i j ↦ max 0 (hBg_ex i j).choose
  have hBf0 (i j : Fin n) (p : Fin P) : 0 ≤ Bf i j p := le_max_left _ _
  have hBg0 (i j : Fin n) : 0 ≤ Bg i j := le_max_left _ _
  have hBf (i j : Fin n) (p : Fin P) (u : ℝ) : |sys.f i j p u| ≤ Bf i j p :=
    ((hBf_ex i j p).choose_spec u).trans (le_max_right _ _)
  have hBg (i j : Fin n) (u : ℝ) : |sys.g i j u| ≤ Bg i j :=
    ((hBg_ex i j).choose_spec u).trans (le_max_right _ _)
  let Ci : Fin n → ℝ := fun i ↦
    (∑ j : Fin n, ((∑ p : Fin P, sys.bSup i j p * Bf i j p) + sys.cSup i j * Bg i j)) +
      ∑' l : ℕ, |sys.extInput i l|
  have hCi0 (i : Fin n) : 0 ≤ Ci i := by
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg ?_ ?_)
      (tsum_nonneg fun l ↦ abs_nonneg (sys.extInput i l))
    · exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (sys.bSup_nonneg i j p) (hBf0 i j p)
    · exact mul_nonneg (sys.cSup_nonneg i j) (hBg0 i j)
  let C : ℝ := ∑ i : Fin n, Ci i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hCi0 i
  have hCi_le (i : Fin n) : Ci i ≤ C := Finset.single_le_sum (fun k _ ↦ hCi0 k) (Finset.mem_univ i)
  let x := sys.solution σ ψ
  let hx := sys.isBoundedOnNonpos_solution σ ψ
  have hstep_bound : ∀ {m : ℕ}, σ ≤ m →
      ‖x ((m : ℤ) + 1)‖ ≤ α * ‖historySlice x hx (m : ℤ)‖ + C := by
    intro m hm
    have hrhs0 : 0 ≤ α * ‖historySlice x hx (m : ℤ)‖ + C :=
      add_nonneg (mul_nonneg hα0 (norm_nonneg _)) hC0
    refine (pi_norm_le_iff_of_nonneg hrhs0).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hleak : |sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i| ≤
        α * ‖historySlice x hx (m : ℤ)‖ := by
      rw [abs_mul]
      exact mul_le_mul ((sys.abs_a_le_aSup i m).trans (ha_le i))
        (abs_apply_le_norm_historySlice x hx (by omega) i) (abs_nonneg _) hα0
    have hdisc : |∑ j : Fin n, ∑ p : Fin P,
          sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| ≤
        ∑ j : Fin n, ∑ p : Fin P, sys.bSup i j p * Bf i j p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (h3.abs_b_le_bSup i j p m) (hBf i j p _) (abs_nonneg _)
        (sys.bSup_nonneg i j p)
    have hdist : |∑ j : Fin n, sys.c i j m *
          ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| ≤
        ∑ j : Fin n, sys.cSup i j * Bg i j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul (h3.abs_c_le_cSup i j m) ?_ (abs_nonneg _) (sys.cSup_nonneg i j)
      have hsum_dom : Summable fun l : ℕ ↦ |sys.ζ i j l| * Bg i j :=
        (h4.summable i j).mul_right (Bg i j)
      have hsum_norm : Summable fun l : ℕ ↦
          ‖sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hsum_dom
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hBg i j _) (abs_nonneg _)
      have htsum1 : ‖∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)‖ ≤
          ∑' l : ℕ, |sys.ζ i j l| * Bg i j :=
        (norm_tsum_le_tsum_norm hsum_norm).trans <|
          hsum_norm.tsum_le_tsum (fun l ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hBg i j _) (abs_nonneg _)) hsum_dom
      rw [← Real.norm_eq_abs]
      exact htsum1.trans_eq (by rw [tsum_mul_right, h4.tsum_eq_one i j, one_mul])
    have hext : |sys.extInput i m| ≤ ∑' l : ℕ, |sys.extInput i l| :=
      ((satisfiesH5_iff.mp h5) i).le_tsum m fun k _ ↦ abs_nonneg (sys.extInput i k)
    have htri : |x ((m : ℤ) + 1) i| ≤
        |sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i| +
          |∑ j : Fin n, ∑ p : Fin P,
            sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| +
          |∑ j : Fin n, sys.c i j m *
            ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| +
          |sys.extInput i m| :=
      sys.abs_solution_step_le σ ψ hm i
    have hsum_eq : (∑ j : Fin n, ∑ p : Fin P, sys.bSup i j p * Bf i j p) +
        (∑ j : Fin n, sys.cSup i j * Bg i j) + ∑' l : ℕ, |sys.extInput i l| = Ci i := by
      simp only [Ci, Finset.sum_add_distrib]
    linarith [hCi_le i]
  let M : ℝ := max ‖ψ‖ (C / (1 - α))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hαM : α * M + C ≤ M := by
    have hdiv : C / (1 - α) ≤ M := le_max_right _ _
    have hC_le : C ≤ (1 - α) * M := by
      rwa [div_le_iff₀ h1α, mul_comm] at hdiv
    linarith
  refine isBounded_range_of_slice_bound hx σ (M := M) fun q ↦ ?_
  induction q with
  | zero =>
    dsimp only [M]
    simp
  | succ q ih =>
    have hcast : ((σ + (q + 1) : ℕ) : ℤ) = ((σ + q : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hcast, norm_historySlice_add_one]
    refine max_le ih ?_
    have hstep := hstep_bound (Nat.le_add_right σ q)
    have hmul : α * ‖historySlice x hx ((σ + q : ℕ) : ℤ)‖ ≤ α * M :=
      mul_le_mul_of_nonneg_left ih hα0
    linarith

/-- Norm-bound form of uniform trajectory boundedness under `(H1)`, `(H3)`, `(H4)`, `(H5)`, and
`SatisfiesBoundedH6Star sys F G`. -/
theorem exists_norm_solution_le_of_boundedH6Star {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4) (h5 : sys.SatisfiesH5)
    (hb6 : sys.SatisfiesBoundedH6Star F G) (σ : ℕ) (ψ : PastHistory n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖sys.solution σ ψ m‖ ≤ M :=
  exists_norm_solution_le_of_isBounded_range
    (sys.isBounded_range_solution_of_boundedH6Star h1 h3 h4 h5 hb6 σ ψ)

/-- Under hypotheses `(H1)`, `(H3)`, `(H4)`, `(H5)`, and `(H6)`, every forward trajectory
`sys.solution σ ψ` has bounded range in `Fin n → ℝ` (hypothesis `(H2)` is not needed). -/
theorem isBounded_range_solution_of_h6 {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4) (h5 : sys.SatisfiesH5)
    (h6 : sys.SatisfiesH6 F G) (σ : ℕ) (ψ : PastHistory n) :
    Bornology.IsBounded (Set.range (sys.solution σ ψ)) :=
  sys.isBounded_range_solution_of_boundedH6Star h1 h3 h4 h5 h6.satisfiesBoundedH6Star σ ψ

/-- Norm-bound form of uniform trajectory boundedness under `(H1)`, `(H3)`, `(H4)`, `(H5)`, and
`(H6)`. -/
theorem exists_norm_solution_le_of_h6 {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4) (h5 : sys.SatisfiesH5)
    (h6 : sys.SatisfiesH6 F G) (σ : ℕ) (ψ : PastHistory n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖sys.solution σ ψ m‖ ≤ M :=
  exists_norm_solution_le_of_isBounded_range
    (sys.isBounded_range_solution_of_h6 h1 h3 h4 h5 h6 σ ψ)

/-- Under hypotheses `(H3)`, `(H4)`, `(H5)`, `(H6*)`, and singular permutation-irreducible M-matrix
structure of `sys.mPlus F G`, every forward trajectory `sys.solution σ ψ` has bounded range in
`Fin n → ℝ` (neither `(H1)` nor `(H2)` is required; `(H1)` follows automatically via
`SatisfiesH6Star.satisfiesH1_of_isSingularMMatrix_mPlus`). -/
theorem isBounded_range_solution_of_h6Star_singular_irreducible {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4) (h5 : sys.SatisfiesH5)
    (h6s : sys.SatisfiesH6Star F G) (hsing : (sys.mPlus F G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (sys.mPlus F G)) (σ : ℕ) (ψ : PastHistory n) :
    Bornology.IsBounded (Set.range (sys.solution σ ψ)) := by
  obtain ⟨hf_h6s, hg_h6s⟩ := satisfiesH6Star_iff.mp h6s
  obtain ⟨d, hd_pos, hd_ker⟩ := exists_pos_mulVec_eq_zero_of_isPermIrreducible hsing hirr
  have hd_eq (i : Fin n) :
      sys.aSup i * d i +
        ∑ j : Fin n, (sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) * d j =
        d i := by
    have hrow : ((sys.mPlus F G) *ᵥ d) i = 0 := congrFun hd_ker i
    rw [mPlus_def, dPlus_def, diag_sub_of_mulVec_apply] at hrow
    linarith
  let x := sys.solution σ ψ
  let y : ℤ → Fin n → ℝ := fun t i ↦ (d i)⁻¹ * x t i
  let dInvSum : ℝ := ∑ i : Fin n, (d i)⁻¹
  let dSum : ℝ := ∑ i : Fin n, d i
  have hdInv_nonneg : 0 ≤ dInvSum := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hd_pos i).le
  have hdSum_nonneg : 0 ≤ dSum := Finset.sum_nonneg fun i _ ↦ (hd_pos i).le
  have hdInv_le (i : Fin n) : (d i)⁻¹ ≤ dInvSum :=
    Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hd_pos k).le) (Finset.mem_univ i)
  have hd_le (i : Fin n) : d i ≤ dSum :=
    Finset.single_le_sum (fun k _ ↦ (hd_pos k).le) (Finset.mem_univ i)
  have hy : IsBoundedOnNonpos y := by
    rw [isBoundedOnNonpos_iff]
    refine ⟨dInvSum * ‖ψ‖, fun s hs ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hdInv_nonneg (norm_nonneg ψ))).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [y]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hd_pos i))]
    have hxs : |x s i| ≤ ‖ψ‖ := by
      dsimp only [x]
      rw [sys.solution_of_le σ ψ (hs.trans (Nat.cast_nonneg σ))]
      exact ψ.abs_apply_le_norm _ i
    exact mul_le_mul (hdInv_le i) hxs (abs_nonneg _) hdInv_nonneg
  have hx_eq_dy (t : ℤ) (j : Fin n) : x t j = d j * y t j := by
    dsimp only [y]
    rw [← mul_assoc, mul_inv_cancel₀ (hd_pos j).ne', one_mul]
  have hy_step : ∀ {m : ℕ}, σ ≤ m →
      ‖y ((m : ℤ) + 1)‖ ≤
        ‖historySlice y hy (m : ℤ)‖ + dInvSum * ‖fun k : Fin n ↦ sys.extInput k m‖ := by
    intro m hm
    let Ym : ℝ := ‖historySlice y hy (m : ℤ)‖
    have hYm0 : 0 ≤ Ym := norm_nonneg _
    have hrhs0 : 0 ≤ Ym + dInvSum * ‖fun k : Fin n ↦ sys.extInput k m‖ :=
      add_nonneg hYm0 (mul_nonneg hdInv_nonneg (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg hrhs0).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [y]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hd_pos i))]
    have hx_bound (t : ℤ) (ht : t ≤ (m : ℤ)) (j : Fin n) : |x t j| ≤ d j * Ym := by
      rw [hx_eq_dy t j, abs_mul, abs_of_pos (hd_pos j)]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_norm_historySlice y hy ht j) (hd_pos j).le
    have hleak : |sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i| ≤ sys.aSup i * d i * Ym := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (sys.abs_a_le_aSup i m) (hx_bound _ (by omega) i) (abs_nonneg _)
        (sys.aSup_nonneg i)
    have hdisc : |∑ j : Fin n, ∑ p : Fin P,
          sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| ≤
        ∑ j : Fin n, (∑ p : Fin P, sys.bSup i j p * F i j p) * d j * Ym := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hinner : |∑ p : Fin P,
            sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| ≤
          ∑ p : Fin P, sys.bSup i j p * (F i j p * (d j * Ym)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul]
        have hf_le : |sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| ≤ F i j p * (d j * Ym) :=
          ((hf_h6s i j p).abs_le_mul _).trans
            (mul_le_mul_of_nonneg_left (hx_bound _ (by omega) j) (hf_h6s i j p).pos.le)
        exact mul_le_mul (h3.abs_b_le_bSup i j p m) hf_le (abs_nonneg _) (sys.bSup_nonneg i j p)
      refine hinner.trans_eq ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hdist : |∑ j : Fin n, sys.c i j m *
          ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| ≤
        ∑ j : Fin n, sys.cSup i j * G i j * d j * Ym := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      have hsum_dom : Summable fun l : ℕ ↦ |sys.ζ i j l| * (G i j * (d j * Ym)) :=
        (h4.summable i j).mul_right _
      have hg_le (l : ℕ) : |sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| ≤ G i j * (d j * Ym) :=
        ((hg_h6s i j).abs_le_mul _).trans
          (mul_le_mul_of_nonneg_left (hx_bound _ (by omega) j) (hg_h6s i j).pos.le)
      have hsum_norm : Summable fun l : ℕ ↦
          ‖sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hsum_dom
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg_le l) (abs_nonneg _)
      have htsum_le : |∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| ≤
          G i j * (d j * Ym) := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
        refine (hsum_norm.tsum_le_tsum (fun l ↦ ?_) hsum_dom).trans_eq ?_
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hg_le l) (abs_nonneg _)
        · rw [tsum_mul_right, h4.tsum_eq_one i j, one_mul]
      have hc_le := mul_le_mul (h3.abs_c_le_cSup i j m) htsum_le (abs_nonneg _)
        (sys.cSup_nonneg i j)
      exact hc_le.trans_eq (by ring)
    have hx_step : |x ((m : ℤ) + 1) i| ≤ d i * Ym + |sys.extInput i m| := by
      have htri : |x ((m : ℤ) + 1) i| ≤
          |sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i| +
            |∑ j : Fin n, ∑ p : Fin P,
              sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| +
            |∑ j : Fin n, sys.c i j m *
              ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| +
            |sys.extInput i m| :=
        sys.abs_solution_step_le σ ψ hm i
      have hsum_eq : (∑ j : Fin n, (∑ p : Fin P, sys.bSup i j p * F i j p) * d j * Ym) +
          (∑ j : Fin n, sys.cSup i j * G i j * d j * Ym) =
          (∑ j : Fin n,
            (sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) * d j) * Ym := by
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hd_ym : (sys.aSup i * d i +
          ∑ j : Fin n,
            (sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) * d j) * Ym =
          d i * Ym := by rw [hd_eq i]
      linarith
    have hy_i : (d i)⁻¹ * |x ((m : ℤ) + 1) i| ≤ Ym + (d i)⁻¹ * |sys.extInput i m| := by
      have hmul := mul_le_mul_of_nonneg_left hx_step (inv_nonneg.mpr (hd_pos i).le)
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ (hd_pos i).ne', one_mul] at hmul
    have hext_i : (d i)⁻¹ * |sys.extInput i m| ≤
        dInvSum * ‖fun k : Fin n ↦ sys.extInput k m‖ := by
      refine mul_le_mul (hdInv_le i) ?_ (abs_nonneg _) hdInv_nonneg
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun k : Fin n ↦ sys.extInput k m) i
    linarith
  have hsum_shift : Summable fun k : ℕ ↦ ‖fun i : Fin n ↦ sys.extInput i (σ + k)‖ :=
    h5.summable_norm_extInput.comp_injective (add_right_injective σ)
  let My : ℝ := ‖historySlice y hy (σ : ℤ)‖ +
    dInvSum * ∑' k : ℕ, ‖fun i : Fin n ↦ sys.extInput i (σ + k)‖
  have hy_slice_partial : ∀ q : ℕ,
      ‖historySlice y hy ((σ + q : ℕ) : ℤ)‖ ≤
        ‖historySlice y hy (σ : ℤ)‖ +
          dInvSum * ∑ k ∈ Finset.range q, ‖fun i : Fin n ↦ sys.extInput i (σ + k)‖ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hcast : ((σ + (q + 1) : ℕ) : ℤ) = ((σ + q : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hcast, norm_historySlice_add_one, Finset.sum_range_succ, mul_add, ← add_assoc]
      refine max_le (ih.trans (le_add_of_nonneg_right (mul_nonneg hdInv_nonneg (norm_nonneg _)))) ?_
      have hstep := hy_step (Nat.le_add_right σ q)
      linarith
  have hy_bdd : Bornology.IsBounded (Set.range y) := by
    refine isBounded_range_of_slice_bound hy σ (M := My) fun q ↦ ?_
    have hpart := hy_slice_partial q
    have hle_tsum : (∑ k ∈ Finset.range q, ‖fun i : Fin n ↦ sys.extInput i (σ + k)‖) ≤
        ∑' k : ℕ, ‖fun i : Fin n ↦ sys.extInput i (σ + k)‖ :=
      hsum_shift.sum_le_tsum (Finset.range q) fun _ _ ↦ norm_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hle_tsum hdInv_nonneg
    dsimp only [My]
    linarith
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  have hCy0 : 0 ≤ Cy := (norm_nonneg (y 0)).trans (hCy _ ⟨0, rfl⟩)
  refine isBounded_iff_forall_norm_le.mpr ⟨dSum * Cy, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hdSum_nonneg hCy0)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs]
  change |x t j| ≤ dSum * Cy
  rw [hx_eq_dy t j, abs_mul, abs_of_pos (hd_pos j)]
  have hyj : |y t j| ≤ Cy :=
    (Real.norm_eq_abs (y t j) ▸ norm_le_pi_norm (y t) j).trans (hCy _ ⟨t, rfl⟩)
  exact mul_le_mul (hd_le j) hyj (abs_nonneg _) hdSum_nonneg

/-- Norm-bound form of uniform trajectory boundedness under `(H3)`, `(H4)`, `(H5)`, `(H6*)`, and
singular permutation-irreducible M-matrix structure of `sys.mPlus F G`. -/
theorem exists_norm_solution_le_of_h6Star_singular_irreducible {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4) (h5 : sys.SatisfiesH5)
    (h6s : sys.SatisfiesH6Star F G) (hsing : (sys.mPlus F G).IsSingularMMatrix)
    (hirr : IsPermIrreducible (sys.mPlus F G)) (σ : ℕ) (ψ : PastHistory n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖sys.solution σ ψ m‖ ≤ M :=
  exists_norm_solution_le_of_isBounded_range
    (sys.isBounded_range_solution_of_h6Star_singular_irreducible h3 h4 h5 h6s hsing hirr σ ψ)

end Boundedness

end DiscreteHopfieldSystem

end Papers.arxiv_2502_11016
