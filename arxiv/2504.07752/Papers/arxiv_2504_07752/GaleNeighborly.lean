module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrientedMatroid.Chirotope
public import Papers.arxiv_2504_07752.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Gale Duality, Farkas Duality, and Neighborly/Coneighborly Configurations

Formalization of Section 2 (`sec:Gale`, up to Example `ex:cyclic-cocyclic`) of Streltsova–Wagner
(`arXiv:2504.07752`): Gale duality for configurations in general position via
`OrientedMatroid.IsGaleTransform`, equality of dependency and dual dissection patterns
$\mathcal{F}^*(V) = \mathcal{F}(V^*)$, Farkas polarity between $\mathcal{F}(V)$ and
$\mathcal{F}^*(V)$, extremal subsets, $j$-neighborly and $k$-coneighborly configurations, and
cyclic and cocyclic configurations on the moment curve.

## Main declarations

- `IsGaleDualConfig`, `exists_isGaleDualConfig`, `IsGaleDualConfig.inGeneralPosition_right`,
  `IsGaleDualConfig.dependencyPatterns_eq_dissectionPatterns`,
  `IsGaleDualConfig.fStarCount_eq_fCount`, `IsGaleDualConfig.fStarPoly_eq_fPoly`: Gale duality
  (`def:Gale`, Section 1.2 & Section 2).
- `SignLe`, `not_mem_dependencyPatterns_iff_exists_dissection`,
  `not_mem_dissectionPatterns_iff_exists_dependency`: Farkas duality (`lem:Farkas`).
- `isPointed_iff_fCount_zero_zero`, `isPointed_iff_fStarCount_all_zero`: pointedness corollary.
- `IsExtremalSet`, `isExtremalSet_iff_no_dependency`: extremal subsets (`lem:char-extremal`).
- `IsJNeighborly`, `IsNeighborly`, `IsKConeighborly`, `IsConeighborly`,
  `isNeighborly_iff_fStarCount_eq_zero`, `IsGaleDualConfig.isNeighborly_iff_isConeighborly`:
  neighborly and coneighborly configurations (`cor:neighborly-alternative`).
- `cyclicConfig`, `cocyclicConfig`, `inGeneralPosition_cyclicConfig`,
  `inGeneralPosition_cocyclicConfig`, `isNeighborly_cyclicConfig`,
  `isConeighborly_cocyclicConfig`: cyclic and cocyclic configurations (`ex:cyclic-cocyclic`).

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- `def:Gale` and L375–380, L421–430: `IsGaleDualConfig` and pattern/polynomial dualities.
- `lem:Farkas` and L443–445: `not_mem_dependencyPatterns_iff_exists_dissection`,
  `not_mem_dissectionPatterns_iff_exists_dependency`, `isPointed_iff_fCount_zero_zero`,
  `isPointed_iff_fStarCount_all_zero`.
- `lem:char-extremal`: `isExtremalSet_iff_no_dependency`.
- `cor:neighborly-alternative`: `isNeighborly_iff_fStarCount_eq_zero`,
  `IsGaleDualConfig.isNeighborly_iff_isConeighborly`.
- `ex:cyclic-cocyclic`: `cyclicConfig`, `cocyclicConfig`, `isNeighborly_cyclicConfig`,
  `isConeighborly_cocyclicConfig`.

## Formalization notes

- In the second equivalence of `lem:Farkas` (L437: `$F \notin \mathcal{F}(V)$ iff $F \leq G$ for
  some $G \in \mathcal{F}^*(V)$`), when $n = r$ we have $\mathcal{F}^*(V) = \emptyset$ by general
  position, whereas the zero sign vector $F = 0$ satisfies $0 \notin \mathcal{F}(V)$ with no
  $G \in \mathcal{F}^*(V)$. Thus $r < n$ (non-trivial Gale dual space $\mathbb{R}^{n - r}$,
  $n - r \ge 1$) is required for $F = 0$ in the second equivalence (while for every $F \neq 0$ the
  second equivalence holds for all $n \ge r \ge 1$). See `README.md` (`## Formalization Notes`)
  and `Errata.lean`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Gale Duality (`def:Gale`) -/

section GaleDuality

/-- Two configurations `V : Fin n → Fin r → ℝ` and `Vstar : Fin n → Fin m → ℝ` are
**Gale duals** if `r + m = n` and their column matrices satisfy `OrientedMatroid.IsGaleTransform`
(so their row spaces are orthogonal complements in `ℝ^n`). -/
def IsGaleDualConfig {n r m : ℕ} (V : Fin n → Fin r → ℝ) (Vstar : Fin n → Fin m → ℝ) : Prop :=
  r + m = n ∧ OrientedMatroid.IsGaleTransform (configMatrix V) (configMatrix Vstar)

lemma isGaleDualConfig_def {n r m : ℕ} (V : Fin n → Fin r → ℝ) (Vstar : Fin n → Fin m → ℝ) :
    IsGaleDualConfig V Vstar ↔
      r + m = n ∧ OrientedMatroid.IsGaleTransform (configMatrix V) (configMatrix Vstar) := by
  rfl

lemma IsGaleDualConfig.dim_eq {n r m : ℕ} {V : Fin n → Fin r → ℝ} {Vstar : Fin n → Fin m → ℝ}
    (h : IsGaleDualConfig V Vstar) : r + m = n :=
  h.1

/-- Symmetry `(V^*)^* = V` of Gale duality. -/
theorem IsGaleDualConfig.symm {n r m : ℕ} {V : Fin n → Fin r → ℝ} {Vstar : Fin n → Fin m → ℝ}
    (h : IsGaleDualConfig V Vstar) : IsGaleDualConfig Vstar V :=
  ⟨(Nat.add_comm m r).trans h.1, OrientedMatroid.IsGaleTransform.symm h.2⟩

/-- Existence of a Gale dual configuration `Vstar : Fin n → Fin (n - r) → ℝ` for any configuration
`V` of rank `r ≤ n` in general position. -/
theorem exists_isGaleDualConfig {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    ∃ Vstar : Fin n → Fin (n - r) → ℝ, IsGaleDualConfig V Vstar := by
  have hm : r + (n - r) = n := Nat.add_sub_of_le hrn
  obtain ⟨B, hB⟩ := OrientedMatroid.exists_isGaleTransform hm (configMatrix V)
    (rank_configMatrix hrn hV)
  refine ⟨fun i j ↦ B j i, ?_⟩
  have hBeq : configMatrix (fun i j ↦ B j i) = B := by ext j i; simp
  rw [isGaleDualConfig_def, hBeq]
  exact ⟨hm, hB⟩

/-- General position transfers across Gale duality: if `V` is in general position and
`IsGaleDualConfig V Vstar` (`r + m = n`), then `Vstar` is also in general position. -/
theorem IsGaleDualConfig.inGeneralPosition_right {n r m : ℕ} (hm : r + m = n)
    {V : Fin n → Fin r → ℝ} {Vstar : Fin n → Fin m → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hG : IsGaleDualConfig V Vstar) :
    TauCeti.InGeneralPosition Vstar := by
  classical
  rw [TauCeti.inGeneralPosition_iff_det_ne_zero]
  intro e he
  let J : Finset (Fin n) := Finset.univ.image e
  have hJ : J.card = m := by
    rw [Finset.card_image_of_injective _ he, Finset.card_fin]
  have hJc : Jᶜ.card = r := by
    have htot := Finset.card_add_card_compl J
    rw [Fintype.card_fin] at htot; omega
  have hdetA : (OrientedMatroid.orderedSubmatrix (configMatrix V) Jᶜ hJc).det ≠ 0 := by
    have htr : (OrientedMatroid.orderedSubmatrix (configMatrix V) Jᶜ hJc)ᵀ =
        Matrix.of fun a b ↦ V (Jᶜ.orderEmbOfFin hJc a) b := by
      ext a b; simp [OrientedMatroid.orderedSubmatrix_apply]
    rw [← Matrix.det_transpose, htr]
    exact (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) (Jᶜ.orderEmbOfFin hJc)
      (Jᶜ.orderEmbOfFin hJc).injective
  have hdetB : (OrientedMatroid.orderedSubmatrix (configMatrix Vstar) J hJ).det ≠ 0 := by
    have hJcc : Jᶜᶜ = J := compl_compl J
    have hdetB' :=
      (hG.2.det_orderedSubmatrix_ne_zero_iff_compl hm Jᶜ hJc (by simpa [hJcc])).mp hdetA
    convert hdetB' using 2
    ext a b
    simp [OrientedMatroid.orderedSubmatrix_apply, hJcc]
  have himg : ∀ k : Fin m, e k ∈ J := fun k ↦ Finset.mem_image_of_mem e (Finset.mem_univ k)
  let σ : Fin m ≃ Fin m :=
    (Equiv.ofBijective (fun k : Fin m ↦ (⟨e k, himg k⟩ : J))
      ⟨fun a b h ↦ he (congrArg (fun x : J ↦ x.1) h), fun y ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp y.2
        exact ⟨k, Subtype.ext hk⟩⟩).trans (J.orderIsoOfFin hJ).toEquiv.symm
  have hsub : (Matrix.of fun k j ↦ Vstar (e k) j) =
      ((OrientedMatroid.orderedSubmatrix (configMatrix Vstar) J hJ)ᵀ).submatrix σ id := by
    ext k j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
      OrientedMatroid.orderedSubmatrix_apply, configMatrix_apply]
    have happ : (J.orderIsoOfFin hJ) (σ k) = ⟨e k, himg k⟩ :=
      (J.orderIsoOfFin hJ).toEquiv.apply_symm_apply ⟨e k, himg k⟩
    exact congrArg (fun idx : Fin n ↦ Vstar idx j) (congrArg (fun x : J ↦ x.1) happ).symm
  rw [hsub, Matrix.det_permute]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
    (by rwa [Matrix.det_transpose])

private lemma mem_span_row_iff_exists_transpose_mulVec {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ∈ Submodule.span ℝ (Set.range B.row) ↔ ∃ u : Fin m → ℝ, Bᵀ *ᵥ u = v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun u ↦ ?_
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]

/-- Gale dual pattern identity: `ℱ^*(V) = ℱ(V^*)`. -/
theorem IsGaleDualConfig.dependencyPatterns_eq_dissectionPatterns {n r m : ℕ} (hm : r + m = n)
    {V : Fin n → Fin r → ℝ} {Vstar : Fin n → Fin m → ℝ} (hG : IsGaleDualConfig V Vstar) :
    dependencyPatterns V = dissectionPatterns Vstar := by
  obtain ⟨_, hGT⟩ := (isGaleDualConfig_def V Vstar).mp hG
  obtain ⟨hliB, hspanB⟩ :=
    (OrientedMatroid.isGaleTransform_iff_span_row_eq_ker hm hGT.1 (configMatrix Vstar)).mp hGT
  ext F
  simp only [mem_dependencyPatterns_iff, mem_dissectionPatterns_iff]
  constructor
  · rintro ⟨c, hc0, hsum, hF⟩
    have hker : c ∈ LinearMap.ker (configMatrix V).mulVecLin :=
      (sum_smul_eq_zero_iff_configMatrix_mulVec V c).mp hsum
    rw [← hspanB, mem_span_row_iff_exists_transpose_mulVec] at hker
    obtain ⟨u, rfl⟩ := hker
    refine ⟨u, fun hu ↦ hc0 (by simp [hu]), fun i ↦ ?_⟩
    have hci : ((configMatrix Vstar)ᵀ *ᵥ u) i = u ⬝ᵥ Vstar i := by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [← hci]
    exact hF i
  · rintro ⟨u, hu, hF⟩
    let c : Fin n → ℝ := (configMatrix Vstar)ᵀ *ᵥ u
    have hc_mem : c ∈ LinearMap.ker (configMatrix V).mulVecLin := by
      rw [← hspanB, mem_span_row_iff_exists_transpose_mulVec]
      exact ⟨u, rfl⟩
    have hc0 : c ≠ 0 := by
      intro hc
      have hrow : ∑ j : Fin m, u j • (configMatrix Vstar).row j = 0 := by
        ext i
        simpa [c, Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using
          congrFun hc i
      have hu0 := Fintype.linearIndependent_iff.mp hliB u hrow
      exact hu (funext hu0)
    refine ⟨c, hc0, (sum_smul_eq_zero_iff_configMatrix_mulVec V c).mpr hc_mem, fun i ↦ ?_⟩
    have hci : c i = u ⬝ᵥ Vstar i := by
      simp [c, Matrix.mulVec, dotProduct, mul_comm]
    rw [hci]
    exact hF i

/-- Gale dual count identity: `f^*_{s,t}(V) = f_{n - s, t}(V^*)` for `s ≤ n`. -/
theorem IsGaleDualConfig.fStarCount_eq_fCount {n r m : ℕ} (hm : r + m = n)
    {V : Fin n → Fin r → ℝ} {Vstar : Fin n → Fin m → ℝ}
    (hG : IsGaleDualConfig V Vstar) {s t : ℕ} (hs : s ≤ n) :
    fStarCount V s t = fCount Vstar (n - s) t := by
  classical
  have hpat := hG.dependencyPatterns_eq_dissectionPatterns hm
  have hfin : dependencyFinset V = dissectionFinset Vstar := by
    ext F; simp [hpat]
  rw [fStarCount_def, fCount_def, hfin]
  congr 1; ext F
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have hsum := zeroCount_add_negCount_add_posCount F
  omega

/-- Gale dual polynomial identity: `f^*_V(x, y) = f_{V^*}(x, y)`. -/
theorem IsGaleDualConfig.fStarPoly_eq_fPoly {n r m : ℕ} (hm : r + m = n)
    {V : Fin n → Fin r → ℝ} {Vstar : Fin n → Fin m → ℝ} (hG : IsGaleDualConfig V Vstar) :
    fStarPoly V = fPoly Vstar := by
  classical
  have hpat := hG.dependencyPatterns_eq_dissectionPatterns hm
  have hfin : dependencyFinset V = dissectionFinset Vstar := by
    ext F; simp [hpat]
  rw [fStarPoly_def, fPoly_def, hfin]

end GaleDuality

/-! ### 2. Sign Order, Farkas Polarity, and Extremal Sets -/

section FarkasAndExtremal

/-- Partial order `F ≤ G` on sign vectors: `F_+ ⊆ G_+` and `F_- ⊆ G_-`
(equivalently `∀ i, F i ≠ 0 → G i = F i`). -/
def SignLe {n : ℕ} (F G : Fin n → SignType) : Prop :=
  ∀ i : Fin n, F i ≠ 0 → G i = F i

lemma signLe_def {n : ℕ} (F G : Fin n → SignType) :
    SignLe F G ↔ ∀ i : Fin n, F i ≠ 0 → G i = F i := by rfl

@[simp]
lemma signLe_refl {n : ℕ} (F : Fin n → SignType) : SignLe F F :=
  fun _ _ ↦ rfl

lemma SignLe.trans {n : ℕ} {F G H : Fin n → SignType} (hFG : SignLe F G) (hGH : SignLe G H) :
    SignLe F H :=
  fun i hi ↦ (hGH i (by rw [hFG i hi]; exact hi)).trans (hFG i hi)

/-- Equivalence of `SignLe` with positive and negative coordinate subset inclusions. -/
lemma signLe_iff_subsets {n : ℕ} (F G : Fin n → SignType) :
    SignLe F G ↔
      (∀ i, F i = 1 → G i = 1) ∧ (∀ i, F i = -1 → G i = -1) := by
  rw [signLe_def]
  constructor
  · intro h
    exact ⟨fun i hi ↦ (h i (by rw [hi]; decide)).trans hi,
      fun i hi ↦ (h i (by rw [hi]; decide)).trans hi⟩
  · rintro ⟨hp, hn⟩ i hne
    cases hFi : F i with
    | zero => exact (hne hFi).elim
    | pos => exact hp i hFi
    | neg => exact hn i hFi

private lemma orth_of_dissection_and_dependency {n r : ℕ} {V : Fin n → Fin r → ℝ}
    {F G : Fin n → SignType} (hG : G ∈ dissectionPatterns V) (hF : F ∈ dependencyPatterns V) :
    ¬ ((∀ i, F i ≠ 0 → G i ≠ 0 → F i = G i) ∧ ∃ i₀, F i₀ ≠ 0 ∧ G i₀ ≠ 0) := by
  rintro ⟨hsame, i₀, hFi₀, hGi₀⟩
  rw [mem_dissectionPatterns_iff] at hG
  rw [mem_dependencyPatterns_iff] at hF
  obtain ⟨u, _, hGu⟩ := hG
  obtain ⟨c, _, hsum, hFc⟩ := hF
  have hzero : ∑ i : Fin n, c i * (u ⬝ᵥ V i) = 0 := by
    have hdot := congrArg (u ⬝ᵥ ·) hsum
    simpa [dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_comm] using hdot
  have hnonneg : ∀ i : Fin n, 0 ≤ c i * (u ⬝ᵥ V i) := fun i ↦ by
    by_cases hci : c i = 0
    · simp [hci]
    · by_cases hui : u ⬝ᵥ V i = 0
      · simp [hui]
      · have hFne : F i ≠ 0 := by rw [hFc i]; exact sign_ne_zero.mpr hci
        have hGne : G i ≠ 0 := by rw [hGu i]; exact sign_ne_zero.mpr hui
        have heq : SignType.sign (c i) = SignType.sign (u ⬝ᵥ V i) := by
          rw [← hFc i, ← hGu i]; exact hsame i hFne hGne
        rcases lt_or_gt_of_ne hci with hcn | hcp
        · rw [sign_neg hcn] at heq
          have hun : u ⬝ᵥ V i < 0 := sign_eq_neg_one_iff.mp heq.symm
          exact le_of_lt (mul_pos_of_neg_of_neg hcn hun)
        · rw [sign_pos hcp] at heq
          have hup : 0 < u ⬝ᵥ V i := sign_eq_one_iff.mp heq.symm
          exact le_of_lt (mul_pos hcp hup)
  have hpos₀ : 0 < c i₀ * (u ⬝ᵥ V i₀) := by
    have heq : SignType.sign (c i₀) = SignType.sign (u ⬝ᵥ V i₀) := by
      rw [← hFc i₀, ← hGu i₀]; exact hsame i₀ hFi₀ hGi₀
    have hci₀ : c i₀ ≠ 0 := fun h ↦ hFi₀ (by simp [hFc i₀, h])
    rcases lt_or_gt_of_ne hci₀ with hcn | hcp
    · rw [sign_neg hcn] at heq
      exact mul_pos_of_neg_of_neg hcn (sign_eq_neg_one_iff.mp heq.symm)
    · rw [sign_pos hcp] at heq
      exact mul_pos hcp (sign_eq_one_iff.mp heq.symm)
  have hsum_pos : 0 < ∑ i : Fin n, c i * (u ⬝ᵥ V i) :=
    Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hpos₀⟩
  linarith

/-- Farkas polarity (first equivalence): for any configuration `V : Fin n → Fin r → ℝ` in
general position (`1 ≤ r ≤ n`) and any `F : Fin n → SignType`, `F ∉ ℱ^*(V)` iff `SignLe F G` for
some `G ∈ ℱ(V)`. -/
theorem not_mem_dependencyPatterns_iff_exists_dissection {n r : ℕ}
    {V : Fin n → Fin r → ℝ} (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    (F : Fin n → SignType) :
    F ∉ dependencyPatterns V ↔ ∃ G ∈ dissectionPatterns V, SignLe F G := by
  classical
  by_cases hF0 : F = 0
  · subst hF0
    constructor
    · intro _
      let u : Fin r → ℝ := Pi.single ⟨0, hr⟩ 1
      have hu : u ≠ 0 := fun h ↦ by
        have := congrFun h ⟨0, hr⟩; simp [u] at this
      exact ⟨fun i ↦ SignType.sign (u ⬝ᵥ V i),
        (mem_dissectionPatterns_iff V _).mpr ⟨u, hu, fun _ ↦ rfl⟩,
        fun i hi ↦ (hi rfl).elim⟩
    · intro _ h0_mem
      obtain ⟨c, hc0, _, h0⟩ := (mem_dependencyPatterns_iff V 0).mp h0_mem
      apply hc0
      ext i
      exact sign_eq_zero_iff.mp (h0 i).symm
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, F i₀ ≠ 0 := Function.ne_iff.mp hF0
    constructor
    · intro hnot
      let sg : Fin n → ℝ := fun i ↦ match F i with
        | 1 => 1
        | -1 => -1
        | 0 => 0
      have hsg_sign : ∀ i, F i ≠ 0 → SignType.sign (sg i) = F i := fun i hne ↦ by
        cases hFi : F i with
        | zero => exact (hne hFi).elim
        | pos => dsimp only [sg]; rw [hFi]; simp
        | neg => dsimp only [sg]; rw [hFi]; simp
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ F i ≠ 0
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
      let D : Matrix S (Fin r) ℝ := Matrix.of fun t j ↦ -(sg t.1 * V t.1 j)
      let d : S → ℝ := fun _ ↦ -1
      by_cases hsol : ∃ u : Fin r → ℝ, D *ᵥ u ≤ d
      · obtain ⟨u, hu_le⟩ := hsol
        have hu_ne : u ≠ 0 := by
          intro hu0
          have hi := hu_le ⟨i₀, hi₀S⟩
          simp [hu0, d] at hi
          linarith
        refine ⟨fun i ↦ SignType.sign (u ⬝ᵥ V i),
          (mem_dissectionPatterns_iff V _).mpr ⟨u, hu_ne, fun _ ↦ rfl⟩, fun i hne ↦ ?_⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hineq := hu_le ⟨i, hiS⟩
        have hdot_le : -(sg i * (u ⬝ᵥ V i)) ≤ -1 := by
          have h1 : (D *ᵥ u) ⟨i, hiS⟩ = -(sg i * (u ⬝ᵥ V i)) := by
            simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
              Finset.sum_neg_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [← h1]
          exact hineq
        have hpos_prod : 0 < sg i * (u ⬝ᵥ V i) := by linarith
        cases hFi : F i with
        | zero => exact (hne hFi).elim
        | pos =>
          have hsgi : sg i = 1 := by simp [sg, hFi]
          rw [hsgi, one_mul] at hpos_prod
          exact sign_pos hpos_prod
        | neg =>
          have hsgi : sg i = -1 := by simp [sg, hFi]
          rw [hsgi, neg_one_mul] at hpos_prod
          have huneg : u ⬝ᵥ V i < 0 := by linarith
          exact sign_neg huneg
      · exfalso
        rw [Matrix.exists_mulVec_le_iff_not_exists_dual, not_not] at hsol
        obtain ⟨w, hw_nn, hDw, hwd⟩ := hsol
        let Wpos : Finset (Fin n) := S.filter fun i ↦ ∃ hi : i ∈ S, 0 < w ⟨i, hi⟩
        have hW_ne : Wpos.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
          have hw0 : w = 0 := by
            ext t
            have hnotpos : ¬ 0 < w t := fun hp ↦ hemp t.2 ⟨t.2, hp⟩
            exact le_antisymm (not_lt.mp hnotpos) (hw_nn t)
          simp [hw0] at hwd
        let c₀ : Fin n → ℝ := fun i ↦ if hi : i ∈ S then w ⟨i, hi⟩ * sg i else 0
        have hc₀_sum : ∑ i : Fin n, c₀ i • V i = 0 := by
          ext j
          have hDwj := congrFun hDw j
          simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
            Pi.zero_apply] at hDwj
          have hcsum : ∑ i : Fin n, c₀ i * V i j =
              ∑ t : S, w t * (sg t.1 * V t.1 j) := by
            have hsub : ∑ i : Fin n, c₀ i * V i j = ∑ i ∈ S, c₀ i * V i j := by
              symm
              refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
              simp [c₀, hi]
            rw [hsub, ← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp [c₀, t.2, mul_assoc]
          have hneg : ∑ t : S, -(sg t.1 * V t.1 j) * w t =
              -(∑ t : S, w t * (sg t.1 * V t.1 j)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linarith
        have hW_gt_r : r < Wpos.card := by
          by_contra hle_r
          push Not at hle_r
          have hli := linearIndependent_of_inGeneralPosition hrn hV hle_r
          have hsumW : (∑ x : Wpos, c₀ x.1 • V x.1) = 0 := by
            rw [Finset.sum_coe_sort Wpos (fun i ↦ c₀ i • V i)]
            have hsub : ∑ i ∈ Wpos, c₀ i • V i = ∑ i : Fin n, c₀ i • V i := by
              refine Finset.sum_subset (Finset.subset_univ Wpos) fun i _ hi ↦ ?_
              by_cases hiS : i ∈ S
              · have hnotp : ¬ 0 < w ⟨i, hiS⟩ := fun hp ↦
                  hi (Finset.mem_filter.mpr ⟨hiS, hiS, hp⟩)
                have hwz : w ⟨i, hiS⟩ = 0 := le_antisymm (not_lt.mp hnotp) (hw_nn ⟨i, hiS⟩)
                simp [c₀, hiS, hwz]
              · simp [c₀, hiS]
            rw [hsub, hc₀_sum]
          have hcz := Fintype.linearIndependent_iff.mp hli (fun x ↦ c₀ x.1) hsumW
          obtain ⟨k, hk⟩ := hW_ne
          obtain ⟨hkS, _, hwk⟩ := Finset.mem_filter.mp hk
          have hck : c₀ k = 0 := hcz ⟨k, hk⟩
          simp only [c₀, hkS, ↓reduceDIte] at hck
          have hsgk : sg k ≠ 0 := by
            have hne := (Finset.mem_filter.mp hkS).2
            cases hFk : F k <;> simp_all [sg]
          exact (mul_eq_zero.mp hck).elim (ne_of_gt hwk) hsgk
        have hB_ex := Finset.exists_subset_card_eq (Nat.le_of_lt hW_gt_r)
        obtain ⟨B, hBW, hBcard⟩ := hB_ex
        have hBfcard : Fintype.card B = r := by simpa using hBcard
        let eqvB : Fin r ≃ B := (Fintype.equivFinOfCardEq hBfcard).symm
        let eB : Fin r → Fin n := fun a ↦ (eqvB a).1
        have heB_inj : Function.Injective eB := fun a b h ↦ eqvB.injective (Subtype.ext h)
        let MB : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ V (eB b) a
        have hMB_det : MB.det ≠ 0 := by
          have htr : MBᵀ = Matrix.of fun b a ↦ V (eB b) a := by ext b a; rfl
          rw [← Matrix.det_transpose, htr]
          exact (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) eB heB_inj
        have hMB_unit : IsUnit MB.det := isUnit_iff_ne_zero.mpr hMB_det
        let rhs : Fin r → ℝ := - ∑ i ∈ S \ B, sg i • V i
        let bCoeff : Fin r → ℝ := MB⁻¹ *ᵥ rhs
        let z : Fin n → ℝ := fun i ↦
          if hiB : i ∈ B then bCoeff (eqvB.symm ⟨i, hiB⟩)
          else if i ∈ S then sg i
          else 0
        have hz_sum : ∑ i : Fin n, z i • V i = 0 := by
          have hBS : B ⊆ S := hBW.trans (Finset.filter_subset _ S)
          have hpartS : S = B ∪ (S \ B) := (Finset.union_sdiff_of_subset hBS).symm
          have hsum_out : ∑ i : Fin n, z i • V i = ∑ i ∈ S, z i • V i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
            have hiB : i ∉ B := fun hb ↦ hiS (hBS hb)
            simp [z, hiB, hiS]
          rw [hsum_out, hpartS, Finset.sum_union disjoint_sdiff_self_right]
          have hsumB : ∑ i ∈ B, z i • V i = ∑ a : Fin r, bCoeff a • V (eB a) := by
            rw [← Finset.sum_coe_sort B (fun i ↦ z i • V i)]
            refine Fintype.sum_equiv eqvB.symm (fun x : B ↦ z x.1 • V x.1)
              (fun a ↦ bCoeff a • V (eB a)) fun x ↦ ?_
            simp [z, x.2, eB]
          have hsumSB : ∑ i ∈ S \ B, z i • V i = ∑ i ∈ S \ B, sg i • V i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            obtain ⟨hiS, hiB⟩ := Finset.mem_sdiff.mp hi
            simp [z, hiB, hiS]
          rw [hsumB, hsumSB]
          ext j
          have hMB_mul : (MB *ᵥ bCoeff) j = rhs j := by
            have heq : MB *ᵥ bCoeff = rhs := by
              change MB *ᵥ (MB⁻¹ *ᵥ rhs) = rhs
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MB hMB_unit, Matrix.one_mulVec]
            exact congrFun heq j
          have hMB_lhs : (MB *ᵥ bCoeff) j = (∑ a : Fin r, bCoeff a • V (eB a)) j := by
            simp [MB, Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]
          rw [hMB_lhs] at hMB_mul
          simp only [Pi.add_apply, Pi.zero_apply, hMB_mul, rhs, Pi.neg_apply]
          linarith
        have hBS : B ⊆ S := hBW.trans (Finset.filter_subset _ S)
        let ratios : Finset ℝ := B.attach.image fun x ↦ |z x.1| / w ⟨x.1, hBS x.2⟩ + 1
        let M : ℝ := if hneB : ratios.Nonempty then ratios.max' hneB else 1
        have hM_pos : 0 < M := by
          dsimp only [M]
          split_ifs with hneB
          · obtain ⟨a, ha⟩ := hneB
            refine lt_of_lt_of_le ?_ (Finset.le_max' ratios a ha)
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨_, _, hwx⟩ := Finset.mem_filter.mp (hBW x.2)
            have hdiv : 0 ≤ |z x.1| / w ⟨x.1, hBS x.2⟩ := div_nonneg (abs_nonneg _) (le_of_lt hwx)
            linarith
          · exact zero_lt_one
        let c : Fin n → ℝ := fun i ↦ M * c₀ i + z i
        refine hnot ((mem_dependencyPatterns_iff V F).mpr ⟨c, ?_, ?_, ?_⟩)
        · intro hc
          have hci₀ := congrFun hc i₀
          by_cases hi₀B : i₀ ∈ B
          · obtain ⟨_, _, hwi₀⟩ := Finset.mem_filter.mp (hBW hi₀B)
            have hmem_rat : |z i₀| / w ⟨i₀, hi₀S⟩ + 1 ∈ ratios :=
              Finset.mem_image.mpr ⟨⟨i₀, hi₀B⟩, Finset.mem_attach _ _, rfl⟩
            have hneB : ratios.Nonempty := ⟨_, hmem_rat⟩
            have hleM : |z i₀| / w ⟨i₀, hi₀S⟩ + 1 ≤ M := by
              simpa [M, hneB] using Finset.le_max' ratios _ hmem_rat
            have hgt : |z i₀| < M * w ⟨i₀, hi₀S⟩ := by
              have := (div_lt_iff₀ hwi₀).mp (by linarith : |z i₀| / w ⟨i₀, hi₀S⟩ < M)
              linarith
            have habs_sg : |sg i₀| = 1 := by
              cases hFi₀ : F i₀ with
              | zero => exact (hi₀ hFi₀).elim
              | pos => simp [sg, hFi₀]
              | neg => simp [sg, hFi₀]
            have habs_mc : |M * c₀ i₀| = M * w ⟨i₀, hi₀S⟩ := by
              simp only [c₀, hi₀S, ↓reduceDIte, abs_mul, abs_of_pos hM_pos, abs_of_pos hwi₀,
                habs_sg, mul_one]
            have hci₀_eq : M * c₀ i₀ + z i₀ = 0 := hci₀
            have : |M * c₀ i₀| = |z i₀| := by
              have h1 : M * c₀ i₀ = -z i₀ := by linarith
              rw [h1, abs_neg]
            linarith
          · have hzi₀ : z i₀ = sg i₀ := by simp [z, hi₀B, hi₀S]
            have hc₀i₀ : c₀ i₀ = w ⟨i₀, hi₀S⟩ * sg i₀ := by simp [c₀, hi₀S]
            have hci₀_eq : M * (w ⟨i₀, hi₀S⟩ * sg i₀) + sg i₀ = 0 := by
              simpa [c, hc₀i₀, hzi₀] using hci₀
            have hfac : (M * w ⟨i₀, hi₀S⟩ + 1) * sg i₀ = 0 := by linarith
            have hpos_fac : 0 < M * w ⟨i₀, hi₀S⟩ + 1 := by
              have := mul_nonneg (le_of_lt hM_pos) (hw_nn ⟨i₀, hi₀S⟩)
              linarith
            have hsgi₀ : sg i₀ ≠ 0 := by
              cases hFi₀ : F i₀ <;> simp_all [sg]
            exact (mul_eq_zero.mp hfac).elim (ne_of_gt hpos_fac) hsgi₀
        · calc ∑ i : Fin n, c i • V i
              = M • (∑ i : Fin n, c₀ i • V i) + ∑ i : Fin n, z i • V i := by
                rw [Finset.smul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ by simp [c, add_smul, smul_smul]
            _ = 0 := by simp [hc₀_sum, hz_sum]
        · intro i
          by_cases hiS : i ∈ S
          · have hne : F i ≠ 0 := (Finset.mem_filter.mp hiS).2
            by_cases hiB : i ∈ B
            · obtain ⟨_, _, hwi⟩ := Finset.mem_filter.mp (hBW hiB)
              have hmem_rat : |z i| / w ⟨i, hiS⟩ + 1 ∈ ratios :=
                Finset.mem_image.mpr ⟨⟨i, hiB⟩, Finset.mem_attach _ _, rfl⟩
              have hneB : ratios.Nonempty := ⟨_, hmem_rat⟩
              have hleM : |z i| / w ⟨i, hiS⟩ + 1 ≤ M := by
                simpa [M, hneB] using Finset.le_max' ratios _ hmem_rat
              have hgt : |z i| < M * w ⟨i, hiS⟩ :=
                (div_lt_iff₀ hwi).mp (by linarith : |z i| / w ⟨i, hiS⟩ < M)
              have hprod_pos : 0 < sg i * c i := by
                have hsq : sg i * sg i = 1 := by
                  cases hFi : F i with
                  | zero => exact (hne hFi).elim
                  | pos => simp [sg, hFi]
                  | neg => simp [sg, hFi]
                have hexp : sg i * c i = M * w ⟨i, hiS⟩ + sg i * z i := by
                  simp only [c, c₀, hiS, ↓reduceDIte]
                  calc sg i * (M * (w ⟨i, hiS⟩ * sg i) + z i)
                      = M * w ⟨i, hiS⟩ * (sg i * sg i) + sg i * z i := by ring
                    _ = M * w ⟨i, hiS⟩ + sg i * z i := by rw [hsq, mul_one]
                have habs_sgz : |sg i * z i| = |z i| := by
                  rw [abs_mul]
                  have habs_sgi : |sg i| = 1 := by
                    cases hFi : F i with
                    | zero => exact (hne hFi).elim
                    | pos => simp [sg, hFi]
                    | neg => simp [sg, hFi]
                  rw [habs_sgi, one_mul]
                have hlow := neg_abs_le (sg i * z i)
                linarith
              cases hFi : F i with
              | zero => exact (hne hFi).elim
              | pos =>
                have hsgi : sg i = 1 := by simp [sg, hFi]
                rw [hsgi, one_mul] at hprod_pos
                exact (sign_pos hprod_pos).symm
              | neg =>
                have hsgi : sg i = -1 := by simp [sg, hFi]
                rw [hsgi, neg_one_mul] at hprod_pos
                exact (sign_neg (by linarith)).symm
            · have hzi : z i = sg i := by simp [z, hiB, hiS]
              have hc₀i : c₀ i = w ⟨i, hiS⟩ * sg i := by simp [c₀, hiS]
              have hci : c i = (M * w ⟨i, hiS⟩ + 1) * sg i := by
                simp only [c, hc₀i, hzi]; ring
              have hpos_fac : 0 < M * w ⟨i, hiS⟩ + 1 := by
                have := mul_nonneg (le_of_lt hM_pos) (hw_nn ⟨i, hiS⟩)
                linarith
              rw [hci, sign_mul, sign_pos hpos_fac, one_mul, hsg_sign i hne]
          · have hFi : F i = 0 := by simpa [S] using hiS
            have hiB : i ∉ B := fun hb ↦ hiS (hBS hb)
            have hci : c i = 0 := by simp [c, c₀, z, hiS, hiB]
            rw [hFi, hci, sign_zero]
    · rintro ⟨G, hG, hFG⟩ hF
      refine orth_of_dissection_and_dependency hG hF ⟨fun i hFi _ ↦ (hFG i hFi).symm, i₀, hi₀, ?_⟩
      rw [hFG i₀ hi₀]; exact hi₀

/-- Farkas polarity (second equivalence, proved via Gale duality): for `r < n`,
`F ∉ ℱ(V)` iff `SignLe F G` for some `G ∈ ℱ^*(V)` (and for `F ≠ 0`, this holds for all `r ≤ n`,
see `not_mem_dissectionPatterns_of_ne_zero_iff`). -/
theorem not_mem_dissectionPatterns_iff_exists_dependency {n r : ℕ}
    {V : Fin n → Fin r → ℝ} (hrn : r < n) (hV : TauCeti.InGeneralPosition V)
    (F : Fin n → SignType) :
    F ∉ dissectionPatterns V ↔ ∃ G ∈ dependencyPatterns V, SignLe F G := by
  have hm : r + (n - r) = n := Nat.add_sub_of_le (Nat.le_of_lt hrn)
  obtain ⟨Vstar, hGale⟩ := exists_isGaleDualConfig (Nat.le_of_lt hrn) hV
  have hVstar : TauCeti.InGeneralPosition Vstar := hGale.inGeneralPosition_right hm hV
  have hdual_dep : dependencyPatterns Vstar = dissectionPatterns V :=
    hGale.symm.dependencyPatterns_eq_dissectionPatterns (by omega)
  have hdual_diss : dissectionPatterns Vstar = dependencyPatterns V :=
    (hGale.dependencyPatterns_eq_dissectionPatterns hm).symm
  rw [← hdual_dep, ← hdual_diss]
  exact not_mem_dependencyPatterns_iff_exists_dissection (by omega) (by omega) hVstar F

/-- For any nonzero sign vector `F ≠ 0`, `F ∉ ℱ(V)` iff `SignLe F G` for some `G ∈ ℱ^*(V)` for all
`r ≤ n` (including `r = n`, where every `F ≠ 0` lies in `ℱ(V)` and `ℱ^*(V) = ∅`). -/
theorem not_mem_dissectionPatterns_of_ne_zero_iff {n r : ℕ}
    {V : Fin n → Fin r → ℝ} (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    {F : Fin n → SignType} (hF0 : F ≠ 0) :
    F ∉ dissectionPatterns V ↔ ∃ G ∈ dependencyPatterns V, SignLe F G := by
  rcases lt_or_eq_of_le hrn with hlt | rfl
  · exact not_mem_dissectionPatterns_iff_exists_dependency hlt hV F
  · have hdep_empty : ∀ G, G ∉ dependencyPatterns V := by
      intro G hG
      obtain ⟨c, hc0, hsum, _⟩ := (mem_dependencyPatterns_iff V G).mp hG
      have hli : LinearIndependent ℝ V :=
        (TauCeti.inGeneralPosition_iff_linearIndependent (Fintype.card_fin r)).mp hV
      exact hc0 (funext (Fintype.linearIndependent_iff.mp hli c hsum))
    have hF_mem : F ∈ dissectionPatterns V := by
      let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of V
      have hMdet : M.det ≠ 0 :=
        (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) id Function.injective_id
      have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
      let target : Fin r → ℝ := fun i ↦ match F i with
        | 1 => 1
        | -1 => -1
        | 0 => 0
      let u : Fin r → ℝ := M⁻¹ *ᵥ target
      have hMu : M *ᵥ u = target := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMunit, Matrix.one_mulVec]
      have hu0 : u ≠ 0 := by
        intro hu
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hF0
        have hti₀ : target i₀ = 0 := by
          have := congrFun hMu i₀
          simpa [hu] using this.symm
        cases hFi₀ : F i₀ <;> simp_all [target]
      rw [mem_dissectionPatterns_iff]
      refine ⟨u, hu0, fun i ↦ ?_⟩
      have hi : u ⬝ᵥ V i = target i := by
        have := congrFun hMu i
        simpa [M, Matrix.mulVec, dotProduct_comm] using this
      rw [hi]
      cases hFi : F i <;> simp [target, hFi]
    exact ⟨fun hnot ↦ (hnot hF_mem).elim, fun ⟨G, hG, _⟩ ↦ (hdep_empty G hG).elim⟩

/-- For `1 ≤ n`, a configuration `V` is pointed iff `f_{0,0}(V) = 1`. -/
theorem isPointed_iff_fCount_zero_zero {n r : ℕ} {V : Fin n → Fin r → ℝ} (hn : 1 ≤ n) :
    IsPointed V ↔ fCount V 0 0 = 1 := by
  classical
  let allOne : Fin n → SignType := fun _ ↦ 1
  have hfilter : ((dissectionFinset V).filter fun F ↦ zeroCount F = 0 ∧ negCount F = 0) =
      if allOne ∈ dissectionPatterns V then {allOne} else ∅ := by
    ext F
    simp only [Finset.mem_filter, mem_dissectionFinset_iff]
    have hF_iff : zeroCount F = 0 ∧ negCount F = 0 ↔ F = allOne := by
      constructor
      · rintro ⟨hz, hn'⟩
        rw [zeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
        rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn'
        ext i
        have h0 : F i ≠ 0 := hz (Finset.mem_univ i)
        have h1 : F i ≠ -1 := hn' (Finset.mem_univ i)
        cases hFi : F i with
        | zero => exact (h0 hFi).elim
        | neg => exact (h1 hFi).elim
        | pos => rfl
      · rintro rfl
        simp [zeroCount_def, negCount_def, allOne]
    split_ifs with hmem
    · simp only [Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ hF_iff.mp h, fun h ↦ ⟨h ▸ hmem, hF_iff.mpr h⟩⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hFM, h⟩
      exact hmem ((hF_iff.mp h) ▸ hFM)
  rw [fCount_def, hfilter]
  have hp_iff : IsPointed V ↔ allOne ∈ dissectionPatterns V := by
    rw [isPointed_def, mem_dissectionPatterns_iff]
    constructor
    · rintro ⟨u, hu⟩
      have hu0 : u ≠ 0 := by
        intro h0
        have hi : 0 < (0 : Fin r → ℝ) ⬝ᵥ V ⟨0, by omega⟩ := h0 ▸ hu ⟨0, by omega⟩
        simp at hi
      exact ⟨u, hu0, fun i ↦ (sign_pos (hu i)).symm⟩
    · rintro ⟨u, _, hFu⟩
      exact ⟨u, fun i ↦ sign_eq_one_iff.mp (hFu i).symm⟩
  rw [hp_iff]
  split_ifs with hmem <;> simp [hmem]

/-- For `1 ≤ r ≤ n` and `V` in general position, `V` is pointed iff `f^*_{n,0}(V) = 0`. -/
theorem isPointed_iff_fStarCount_all_zero {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    IsPointed V ↔ fStarCount V n 0 = 0 := by
  classical
  let allOne : Fin n → SignType := fun _ ↦ 1
  have hF_iff : ∀ F : Fin n → SignType,
      posCount F + negCount F = n ∧ negCount F = 0 ↔ F = allOne := fun F ↦ by
    constructor
    · rintro ⟨hpn, hn⟩
      have hz : zeroCount F = 0 := by
        have := zeroCount_add_negCount_add_posCount F; omega
      rw [zeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
      ext i
      have h0 : F i ≠ 0 := hz (Finset.mem_univ i)
      have h1 : F i ≠ -1 := hn (Finset.mem_univ i)
      cases hFi : F i with
      | zero => exact (h0 hFi).elim
      | neg => exact (h1 hFi).elim
      | pos => rfl
    · rintro rfl
      have hneg0 : negCount allOne = 0 := by simp [negCount_def, allOne]
      have hposn : posCount allOne = n := by simp [posCount_def, allOne]
      exact ⟨by omega, hneg0⟩
  have hfstar : fStarCount V n 0 = 0 ↔ allOne ∉ dependencyPatterns V := by
    rw [fStarCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h hall
      exact h ((mem_dependencyFinset_iff V allOne).mpr hall) ((hF_iff allOne).mpr rfl)
    · intro hnot F hFM hcond
      have hEq := (hF_iff F).mp hcond
      exact hnot (hEq ▸ (mem_dependencyFinset_iff V F).mp hFM)
  rw [hfstar, not_mem_dependencyPatterns_iff_exists_dissection hr hrn hV allOne, isPointed_def]
  constructor
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by
      intro h0
      have hi : 0 < (0 : Fin r → ℝ) ⬝ᵥ V ⟨0, by omega⟩ := h0 ▸ hu ⟨0, by omega⟩
      simp at hi
    refine ⟨allOne, (mem_dissectionPatterns_iff V allOne).mpr
      ⟨u, hu0, fun i ↦ (sign_pos (hu i)).symm⟩, signLe_refl allOne⟩
  · rintro ⟨G, hG, hle⟩
    obtain ⟨u, _, hGu⟩ := (mem_dissectionPatterns_iff V G).mp hG
    refine ⟨u, fun i ↦ ?_⟩
    have hGi : G i = 1 := hle i (by simp [allOne])
    exact sign_eq_one_iff.mp ((hGu i).symm.trans hGi)

/-- Extremal index subset: `W ⊆ Fin n` is **extremal** for `V` if the sign vector `G`
equal to `0` on `W` and `+1` on `Wᶜ` belongs to `ℱ(V)`. -/
def IsExtremalSet {n r : ℕ} (V : Fin n → Fin r → ℝ) (W : Finset (Fin n)) : Prop :=
  (fun i : Fin n ↦ if i ∈ W then (0 : SignType) else 1) ∈ dissectionPatterns V

lemma isExtremalSet_def {n r : ℕ} (V : Fin n → Fin r → ℝ) (W : Finset (Fin n)) :
    IsExtremalSet V W ↔
      (fun i : Fin n ↦ if i ∈ W then (0 : SignType) else 1) ∈ dissectionPatterns V := by rfl

/-- For `1 ≤ n`, `V` is pointed iff the empty subset `∅` is extremal. -/
lemma isPointed_iff_isExtremalSet_empty {n r : ℕ} {V : Fin n → Fin r → ℝ} (hn : 1 ≤ n) :
    IsPointed V ↔ IsExtremalSet V ∅ := by
  rw [isPointed_def, isExtremalSet_def, mem_dissectionPatterns_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by
      intro h0
      have := h0 ▸ hu ⟨0, by omega⟩; simp at this
    exact ⟨u, hu0, fun i ↦ by simp [(sign_pos (hu i)).symm]⟩
  · rintro ⟨u, _, hFu⟩
    refine ⟨u, fun i ↦ sign_eq_one_iff.mp ?_⟩
    simpa using (hFu i).symm

/-- For a proper subset `W ⊂ Fin n` (`W ≠ Finset.univ`) of a configuration `V` in general position
(`r ≤ n`), `W` is extremal iff there is no `F ∈ ℱ^*(V)` with `F_- ⊆ W`
(i.e. `∀ i, F i = -1 → i ∈ W`). -/
theorem isExtremalSet_iff_no_dependency {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    {W : Finset (Fin n)} (hW : W ≠ Finset.univ) :
    IsExtremalSet V W ↔ ¬ ∃ F ∈ dependencyPatterns V, ∀ i, F i = -1 → i ∈ W := by
  let G₀ : Fin n → SignType := fun i ↦ if i ∈ W then 0 else 1
  have hG₀_ne : G₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ W := by
      by_contra hall; push Not at hall
      exact hW (Finset.eq_univ_iff_forall.mpr hall)
    intro h0
    have := congrFun h0 i₀
    simp [G₀, hi₀] at this
  constructor
  · intro hext hex_dep
    rw [isExtremalSet_def, mem_dissectionPatterns_iff] at hext
    obtain ⟨u, _, hGu⟩ := hext
    obtain ⟨F, hF, hFsub⟩ := hex_dep
    obtain ⟨c, hc0, hsum, hFc⟩ := (mem_dependencyPatterns_iff V F).mp hF
    have hW_le : W.card < r := by
      have hzw : zeroCount G₀ = W.card := by
        rw [zeroCount_def]
        congr 1; ext i; simp [G₀]
      by_contra hge
      push Not at hge
      have hz := fCount_eq_zero_of_not_bounds hV (s := zeroCount G₀) (t := negCount G₀)
        (fun h ↦ not_lt_of_ge (hzw ▸ hge) h.1)
      rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      have hG₀_mem : G₀ ∈ dissectionPatterns V :=
        (mem_dissectionPatterns_iff V G₀).mpr ⟨u, fun hu0 ↦ by
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ W := by
            by_contra hall; push Not at hall; exact hW (Finset.eq_univ_iff_forall.mpr hall)
          have h1 := hGu i₀
          simp [hi₀, hu0] at h1, hGu⟩
      exact hz ((mem_dissectionFinset_iff V G₀).mpr hG₀_mem) ⟨rfl, rfl⟩
    have hex_out : ∃ i ∉ W, 0 < c i := by
      by_contra hno
      push Not at hno
      have hcout : ∀ i ∉ W, c i = 0 := fun i hiW ↦ by
        have hle := hno i hiW
        rcases lt_or_eq_of_le hle with hneg | hz
        · exfalso; exact hiW (hFsub i ((hFc i).trans (sign_neg hneg)))
        · exact hz
      have hliW := linearIndependent_of_inGeneralPosition hrn hV (Nat.le_of_lt hW_le)
      have hsumW : (∑ x : W, c x.1 • V x.1) = 0 := by
        rw [Finset.sum_coe_sort W (fun i ↦ c i • V i)]
        have hsub : ∑ i ∈ W, c i • V i = ∑ i : Fin n, c i • V i :=
          Finset.sum_subset (Finset.subset_univ W) fun i _ hiW ↦ by simp [hcout i hiW]
        rw [hsub, hsum]
      have hcW := Fintype.linearIndependent_iff.mp hliW (fun x ↦ c x.1) hsumW
      apply hc0; ext i
      by_cases hiW : i ∈ W
      · exact hcW ⟨i, hiW⟩
      · exact hcout i hiW
    obtain ⟨i₁, hi₁W, hci₁⟩ := hex_out
    have hdot0 : ∑ i : Fin n, c i * (u ⬝ᵥ V i) = 0 := by
      have := congrArg (u ⬝ᵥ ·) hsum
      simpa [dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_comm] using this
    have hnonneg : ∀ i : Fin n, 0 ≤ c i * (u ⬝ᵥ V i) := fun i ↦ by
      by_cases hiW : i ∈ W
      · have hu0 : u ⬝ᵥ V i = 0 := sign_eq_zero_iff.mp (by simpa [G₀, hiW] using (hGu i).symm)
        simp [hu0]
      · have hup : 0 < u ⬝ᵥ V i := sign_eq_one_iff.mp (by simpa [G₀, hiW] using (hGu i).symm)
        have hcnn : 0 ≤ c i := by
          by_contra hcn; push Not at hcn
          exact hiW (hFsub i ((hFc i).trans (sign_neg hcn)))
        exact mul_nonneg hcnn (le_of_lt hup)
    have hpos₁ : 0 < c i₁ * (u ⬝ᵥ V i₁) :=
      mul_pos hci₁ (sign_eq_one_iff.mp (by simpa [G₀, hi₁W] using (hGu i₁).symm))
    have hsum_pos := Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₁, Finset.mem_univ i₁, hpos₁⟩
    linarith
  · intro hno
    by_contra hnot_ext
    rw [isExtremalSet_def] at hnot_ext
    obtain ⟨F, hF, hle⟩ :=
      (not_mem_dissectionPatterns_of_ne_zero_iff hrn hV hG₀_ne).mp hnot_ext
    refine hno ⟨F, hF, fun i hFi ↦ ?_⟩
    by_contra hiW
    have hG₀i : G₀ i = 1 := by simp [G₀, hiW]
    have hFi' : F i = 1 := (hle i (by rw [hG₀i]; decide)).trans hG₀i
    rw [hFi] at hFi'; revert hFi'; decide

end FarkasAndExtremal

/-! ### 3. Neighborly and Coneighborly Configurations -/

section NeighborlyConeighborly

/-- A configuration `V : Fin n → Fin r → ℝ` is **$j$-neighborly** if every subset of
`Fin n` of cardinality `j` is extremal. -/
def IsJNeighborly {n r : ℕ} (V : Fin n → Fin r → ℝ) (j : ℕ) : Prop :=
  ∀ W : Finset (Fin n), W.card = j → IsExtremalSet V W

@[simp]
lemma isJNeighborly_def {n r : ℕ} (V : Fin n → Fin r → ℝ) (j : ℕ) :
    IsJNeighborly V j ↔ ∀ W : Finset (Fin n), W.card = j → IsExtremalSet V W := by
  rfl

/-- A configuration `V : Fin n → Fin r → ℝ` is **neighborly** if every subset of `Fin n`
of cardinality at most `(r - 1) / 2` is extremal. -/
def IsNeighborly {n r : ℕ} (V : Fin n → Fin r → ℝ) : Prop :=
  ∀ W : Finset (Fin n), W.card ≤ (r - 1) / 2 → IsExtremalSet V W

/-- A configuration `V : Fin n → Fin r → ℝ` is **$k$-coneighborly** if `f_{s,t}(V) = 0`
for all `s` and all `t ≤ k`. -/
def IsKConeighborly {n r : ℕ} (V : Fin n → Fin r → ℝ) (k : ℕ) : Prop :=
  ∀ s t : ℕ, t ≤ k → fCount V s t = 0

@[simp]
lemma isKConeighborly_def {n r : ℕ} (V : Fin n → Fin r → ℝ) (k : ℕ) :
    IsKConeighborly V k ↔ ∀ s t : ℕ, t ≤ k → fCount V s t = 0 := by
  rfl

/-- A configuration `V : Fin n → Fin r → ℝ` is **coneighborly** if `f_{s,t}(V) = 0` for
all `s` and all `t ≤ (n - r - 1) / 2` (written `t + 1 ≤ (n - r + 1) / 2` in `ℕ` so the bound is
correctly vacuous when `n = r`, matching `⌊(n - r - 1) / 2⌋ = -1` in `ℤ`). -/
def IsConeighborly {n r : ℕ} (V : Fin n → Fin r → ℝ) : Prop :=
  ∀ s t : ℕ, t + 1 ≤ (n - r + 1) / 2 → fCount V s t = 0

lemma isConeighborly_iff_isKConeighborly {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (hnr : r + 1 ≤ n) :
    IsConeighborly V ↔ IsKConeighborly V ((n - r - 1) / 2) := by
  simp only [IsConeighborly, IsKConeighborly]
  refine forall_congr' fun s ↦ forall_congr' fun t ↦ imp_congr_left ?_
  omega

/-- Every neighborly configuration is $j$-neighborly for all `j ≤ (r - 1) / 2`. -/
lemma IsNeighborly.isJNeighborly {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (h : IsNeighborly V) {j : ℕ} (hj : j ≤ (r - 1) / 2) :
    IsJNeighborly V j :=
  fun W hW ↦ h W (hW ▸ hj)

/-- Every neighborly configuration (`1 ≤ n`) is pointed (`0`-neighborly). -/
lemma IsNeighborly.isPointed {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hn : 1 ≤ n) (h : IsNeighborly V) : IsPointed V :=
  (isPointed_iff_isExtremalSet_empty hn).mpr (h ∅ (by simp))

/-- For `1 ≤ r ≤ n` and `V` in general position, `V` is neighborly iff `f^*_{s,t}(V) = 0` for all
`s` and all `t ≤ (r - 1) / 2`. -/
theorem isNeighborly_iff_fStarCount_eq_zero {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    IsNeighborly V ↔ ∀ s t : ℕ, t ≤ (r - 1) / 2 → fStarCount V s t = 0 := by
  classical
  constructor
  · intro hnb s t ht
    rw [fStarCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro F hFM ⟨_, hneg⟩
    let W : Finset (Fin n) := Finset.univ.filter fun i ↦ F i = -1
    have hWcard : W.card ≤ (r - 1) / 2 := by
      have : W.card = negCount F := (negCount_def F).symm
      omega
    have hW_ne : W ≠ Finset.univ := by
      intro huniv
      have hcard : W.card = n := by rw [huniv, Finset.card_fin]
      omega
    have hext : IsExtremalSet V W := hnb W hWcard
    exact (isExtremalSet_iff_no_dependency hrn hV hW_ne).mp hext
      ⟨F, (mem_dependencyFinset_iff V F).mp hFM, fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  · intro hzero W hW
    have hW_ne : W ≠ Finset.univ := by
      intro huniv
      have hcard : W.card = n := by rw [huniv, Finset.card_fin]
      omega
    rw [isExtremalSet_iff_no_dependency hrn hV hW_ne]
    rintro ⟨F, hF, hFsub⟩
    have hneg_le : negCount F ≤ (r - 1) / 2 := by
      have hsubW : (Finset.univ.filter fun i ↦ F i = -1) ⊆ W := fun i hi ↦
        hFsub i (Finset.mem_filter.mp hi).2
      rw [negCount_def]
      exact (Finset.card_le_card hsubW).trans hW
    have hz := hzero (posCount F + negCount F) (negCount F) hneg_le
    rw [fStarCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
    exact hz ((mem_dependencyFinset_iff V F).mpr hF) ⟨rfl, rfl⟩

/-- For `1 ≤ r` and `r + m = n`, `V` is neighborly iff its Gale dual `Vstar` is coneighborly. -/
theorem IsGaleDualConfig.isNeighborly_iff_isConeighborly {n r m : ℕ}
    (hr : 1 ≤ r) (hm : r + m = n) {V : Fin n → Fin r → ℝ} {Vstar : Fin n → Fin m → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hG : IsGaleDualConfig V Vstar) :
    IsNeighborly V ↔ IsConeighborly Vstar := by
  have hrn : r ≤ n := by omega
  have hVstar : TauCeti.InGeneralPosition Vstar := hG.inGeneralPosition_right hm hV
  rw [isNeighborly_iff_fStarCount_eq_zero hr hrn hV, IsConeighborly]
  have hbound : (n - m + 1) / 2 = (r + 1) / 2 := by congr 2; omega
  rw [hbound]
  constructor
  · intro h s t ht
    have ht' : t ≤ (r - 1) / 2 := by omega
    by_cases hsn : s ≤ n
    · have hdu := hG.fStarCount_eq_fCount hm (s := n - s) (t := t) (by omega)
      have hsub : n - (n - s) = s := by omega
      rw [hsub] at hdu
      rw [← hdu]
      exact h (n - s) t ht'
    · exact fCount_eq_zero_of_not_bounds hVstar (fun hlt ↦ by omega)
  · intro h s t ht
    have ht' : t + 1 ≤ (r + 1) / 2 := by omega
    by_cases hsn : s ≤ n
    · rw [hG.fStarCount_eq_fCount hm hsn]
      exact h (n - s) t ht'
    · exact fStarCount_eq_zero_of_not_bounds hrn hV (fun hb ↦ hsn hb.2.1)

end NeighborlyConeighborly

/-! ### 4. Cyclic and Cocyclic Configurations -/

section CyclicCocyclic

/-- Cyclic vector configuration `V_cyclic(t)` on the moment curve:
`v_i = (1, t_i, t_i^2, ..., t_i^{r-1}) ∈ ℝ^r`. -/
def cyclicConfig {n r : ℕ} (t : Fin n → ℝ) : Fin n → Fin r → ℝ :=
  fun i j ↦ t i ^ j.1

lemma cyclicConfig_apply {n r : ℕ} (t : Fin n → ℝ) (i : Fin n) (j : Fin r) :
    cyclicConfig t i j = t i ^ j.1 := by rfl

/-- Cocyclic vector configuration `V_cocyclic(t)`:
`v_i = (-1)^i (1, t_i, ..., t_i^{r-1}) ∈ ℝ^r`. -/
def cocyclicConfig {n r : ℕ} (t : Fin n → ℝ) : Fin n → Fin r → ℝ :=
  fun i j ↦ (-1 : ℝ) ^ i.1 * t i ^ j.1

lemma cocyclicConfig_apply {n r : ℕ} (t : Fin n → ℝ) (i : Fin n) (j : Fin r) :
    cocyclicConfig t i j = (-1 : ℝ) ^ i.1 * t i ^ j.1 := by rfl

/-- For injective `t : Fin n → ℝ`, `cyclicConfig t` is in general position (by Vandermonde). -/
theorem inGeneralPosition_cyclicConfig {n : ℕ} (r : ℕ) {t : Fin n → ℝ} (ht : Function.Injective t) :
    TauCeti.InGeneralPosition (cyclicConfig (r := r) t) := by
  rw [TauCeti.inGeneralPosition_iff_det_ne_zero]
  intro e he
  have hveq : (Matrix.of fun j k ↦ cyclicConfig (r := r) t (e j) k) =
      Matrix.vandermonde (t ∘ e) := by
    ext j k; rfl
  rw [hveq, Matrix.det_vandermonde_ne_zero_iff]
  exact ht.comp he

/-- For injective `t : Fin n → ℝ`, `cocyclicConfig t` is in general position. -/
theorem inGeneralPosition_cocyclicConfig {n : ℕ} (r : ℕ) {t : Fin n → ℝ}
    (ht : Function.Injective t) :
    TauCeti.InGeneralPosition (cocyclicConfig (r := r) t) := by
  have heq : cocyclicConfig (r := r) t =
      (fun i ↦ ((-1 : ℝ) ^ i.1) • cyclicConfig (r := r) t i) := by
    ext i j; simp [cocyclicConfig_apply, cyclicConfig_apply]
  rw [heq]
  exact (inGeneralPosition_cyclicConfig r ht).smul _ fun i ↦ pow_ne_zero _ (by norm_num)

/-- For strictly increasing `t : Fin n → ℝ` (`StrictMono t`) and `1 ≤ r`, `cyclicConfig t` is
neighborly. -/
theorem isNeighborly_cyclicConfig {n r : ℕ} (hr : 1 ≤ r) {t : Fin n → ℝ} (ht : StrictMono t) :
    IsNeighborly (cyclicConfig (r := r) t) := by
  intro W hW
  let P : Polynomial ℝ := ∏ i ∈ W, (Polynomial.X - Polynomial.C (t i)) ^ 2
  have hdeg : P.natDegree ≤ 2 * W.card := by
    calc P.natDegree
        ≤ ∑ i ∈ W, ((Polynomial.X - Polynomial.C (t i) : Polynomial ℝ) ^ 2).natDegree :=
            Polynomial.natDegree_prod_le W _
      _ ≤ ∑ _i ∈ W, 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc ((Polynomial.X - Polynomial.C (t i) : Polynomial ℝ) ^ 2).natDegree
                ≤ 2 * (Polynomial.X - Polynomial.C (t i)).natDegree := Polynomial.natDegree_pow_le
              _ ≤ 2 * 1 := by
                  gcongr
                  exact Polynomial.natDegree_X_sub_C_le (t i)
              _ = 2 := by norm_num
      _ = 2 * W.card := by simp [mul_comm]
  have hdeg_r : P.natDegree < r := by omega
  let u : Fin r → ℝ := fun j ↦ P.coeff j.1
  have hdot : ∀ i : Fin n, u ⬝ᵥ cyclicConfig t i = P.eval (t i) := fun i ↦ by
    rw [Polynomial.eval_eq_sum_range' hdeg_r, ← Fin.sum_univ_eq_sum_range]
    simp only [dotProduct, u, cyclicConfig_apply]
  have hP_ne_zero : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (t i))
  have hu0 : u ≠ 0 := by
    intro hu
    apply hP_ne_zero
    ext m
    by_cases hmr : m < r
    · simpa [u] using congrFun hu ⟨m, hmr⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_r (not_lt.mp hmr))
  rw [isExtremalSet_def, mem_dissectionPatterns_iff]
  refine ⟨u, hu0, fun i ↦ ?_⟩
  rw [hdot i]
  have heval : P.eval (t i) = ∏ k ∈ W, (t i - t k) ^ 2 := by
    simp [P, Polynomial.eval_prod]
  rw [heval]
  by_cases hiW : i ∈ W
  · have hz : (∏ k ∈ W, (t i - t k) ^ 2) = 0 :=
      Finset.prod_eq_zero hiW (by simp)
    simp [hiW, hz]
  · have hpos : 0 < ∏ k ∈ W, (t i - t k) ^ 2 := by
      refine Finset.prod_pos fun k hkW ↦ sq_pos_of_ne_zero ?_
      exact sub_ne_zero.mpr (ht.injective.ne fun hik ↦ hiW (hik ▸ hkW))
    simp [hiW, sign_pos hpos]

/-- Explicit Gale duality between `cyclicConfig (r := n - r) t` and a positive column rescaling of
`cocyclicConfig (r := r) t`, yielding coneighborliness of `cocyclicConfig t` for `r ≤ n` and
strictly increasing `t : Fin n → ℝ`. -/
theorem isConeighborly_cocyclicConfig {n r : ℕ} (hrn : r ≤ n)
    {t : Fin n → ℝ} (ht : StrictMono t) :
    IsConeighborly (cocyclicConfig (r := r) t) := by
  rcases eq_or_lt_of_le hrn with rfl | hlt
  · intro s k hk
    simp at hk
  -- Now `1 ≤ n - r`, so `cyclicConfig (r := n - r) t` is neighborly by `isNeighborly_cyclicConfig`.
  -- Define positive scalars `α i = (-1)^{n - 1 - i} / ∏_{k ≠ i} (t_i - t_k) > 0`, so that
  -- `W_i = α_i • (-1)^{n - 1} • cocyclicConfig t i` is Gale dual to `cyclicConfig (r := n - r) t`
  -- by Lagrange interpolation of `X^{a + b}` (`a + b ≤ n - 2 < n - 1`).
  let m : ℕ := n - r
  have hm_pos : 1 ≤ m := by omega
  have hmr : m + r = n := by omega
  let prodDiff : Fin n → ℝ := fun i ↦ ∏ k ∈ Finset.univ.erase i, (t i - t k)
  let α : Fin n → ℝ := fun i ↦ (-1 : ℝ) ^ (n - 1 - i.1) * (prodDiff i)⁻¹
  have hα_pos : ∀ i : Fin n, 0 < α i := fun i ↦ by
    -- Split `Finset.univ.erase i` into `{k | k < i}` (where `t i - t k > 0`) and
    -- `{k | i < k}` (of cardinality `n - 1 - i.1`, where `t i - t k < 0`)!
    let ltSet : Finset (Fin n) := Finset.univ.filter fun k ↦ k < i
    let gtSet : Finset (Fin n) := Finset.univ.filter fun k ↦ i < k
    have hdisj : Disjoint ltSet gtSet :=
      Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ lt_asymm h1 h2
    have herase : Finset.univ.erase i = ltSet ∪ gtSet := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, ltSet, gtSet,
        Finset.mem_filter, true_and]
      exact @ne_iff_lt_or_gt (Fin n) _ k i
    have hgt_card : gtSet.card = n - 1 - i.1 := by
      have hbij : gtSet.card = (Finset.Ioo i.1 n).card := by
        refine Finset.card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_)
          (fun a _ b _ h ↦ Fin.ext h) (fun b hb ↦ ?_)
        · have hik : i < k := (Finset.mem_filter.mp hk).2
          exact Finset.mem_Ioo.mpr ⟨hik, k.2⟩
        · obtain ⟨hib, hbn⟩ := Finset.mem_Ioo.mp hb
          exact ⟨⟨b, hbn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]
      omega
    have hlt_pos : 0 < ∏ k ∈ ltSet, (t i - t k) :=
      Finset.prod_pos fun k hk ↦ sub_pos.mpr (ht (Finset.mem_filter.mp hk).2)
    have hgt_sign : (-1 : ℝ) ^ gtSet.card * (∏ k ∈ gtSet, (t i - t k)) > 0 := by
      rw [← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun k hk ↦ ?_
      have hik : t i < t k := ht (Finset.mem_filter.mp hk).2
      linarith
    have hprod_pos : 0 < (-1 : ℝ) ^ (n - 1 - i.1) * prodDiff i := by
      dsimp only [prodDiff]
      rw [herase, Finset.prod_union hdisj, ← hgt_card]
      have heq : (-1 : ℝ) ^ gtSet.card * ((∏ k ∈ ltSet, (t i - t k)) * ∏ k ∈ gtSet, (t i - t k)) =
          (∏ k ∈ ltSet, (t i - t k)) * ((-1 : ℝ) ^ gtSet.card * ∏ k ∈ gtSet, (t i - t k)) := by
        ring
      rw [heq]
      exact mul_pos hlt_pos hgt_sign
    have hpd_ne : prodDiff i ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hinv : α i = ((-1 : ℝ) ^ (n - 1 - i.1) * prodDiff i) / (prodDiff i ^ 2) := by
      dsimp only [α]
      field_simp [hpd_ne]
    rw [hinv]
    exact div_pos hprod_pos (sq_pos_of_ne_zero hpd_ne)
  let W : Fin n → Fin r → ℝ :=
    fun i ↦ α i • ((-1 : ℝ) ^ (n - 1) • cocyclicConfig (r := r) t i)
  have hW_apply : ∀ (i : Fin n) (b : Fin r), W i b = (prodDiff i)⁻¹ * t i ^ b.1 := fun i b ↦ by
    dsimp only [W, α]
    simp only [Pi.smul_apply, smul_eq_mul, cocyclicConfig_apply]
    have hsigns : (-1 : ℝ) ^ (n - 1 - i.1) * (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ i.1 = 1 := by
      have hexp : (n - 1 - i.1) + (n - 1) + i.1 = 2 * (n - 1) := by omega
      calc (-1 : ℝ) ^ (n - 1 - i.1) * (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ i.1
          = (-1 : ℝ) ^ ((n - 1 - i.1) + (n - 1) + i.1) := by rw [← pow_add, ← pow_add]
        _ = ((-1 : ℝ) ^ 2) ^ (n - 1) := by rw [hexp, pow_mul]
        _ = 1 := by norm_num
    linear_combination (prodDiff i)⁻¹ * t i ^ b.1 * hsigns
  have hW_gp : TauCeti.InGeneralPosition W := by
    have h1 : TauCeti.InGeneralPosition
        (fun i ↦ ((-1 : ℝ) ^ (n - 1)) • cocyclicConfig (r := r) t i) :=
      (inGeneralPosition_cocyclicConfig r ht.injective).smul _
        fun _ ↦ pow_ne_zero _ (by norm_num)
    exact h1.smul α fun i ↦ ne_of_gt (hα_pos i)
  have hcyc_gp : TauCeti.InGeneralPosition (cyclicConfig (r := m) t) :=
    inGeneralPosition_cyclicConfig m ht.injective
  have hGale : IsGaleDualConfig (cyclicConfig (r := m) t) W := by
    rw [isGaleDualConfig_def]
    refine ⟨hmr, rank_configMatrix (by omega) hcyc_gp, rank_configMatrix hrn hW_gp, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, configMatrix_apply, cyclicConfig_apply,
      hW_apply, Matrix.zero_apply]
    let Q : Polynomial ℝ := Polynomial.X ^ (a.1 + b.1)
    have ha_lt : a.1 < m := a.2
    have hb_lt : b.1 < r := b.2
    have hab_lt : a.1 + b.1 < n - 1 := by omega
    have hab_lt_n : a.1 + b.1 < n := by omega
    have hinjOn : Set.InjOn t (Finset.univ : Finset (Fin n)) := ht.injective.injOn
    have hdegQ : Q.degree < ↑(Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_fin, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hab_lt_n
    have hinterp : Q = Lagrange.interpolate Finset.univ t (fun i ↦ Q.eval (t i)) :=
      Lagrange.eq_interpolate hinjOn hdegQ
    have hcoeff0 : (Polynomial.lcoeff ℝ (n - 1)) Q = 0 := by
      simp only [Polynomial.lcoeff_apply, Q, Polynomial.coeff_X_pow, ite_eq_right_iff]
      intro h; omega
    rw [hinterp, Lagrange.interpolate_eq_sum, map_sum] at hcoeff0
    simp only [Polynomial.lcoeff_apply] at hcoeff0
    have hterm : ∀ i : Fin n,
        (Polynomial.C (Q.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j)) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (t j))).coeff (n - 1) =
        t i ^ a.1 * ((prodDiff i)⁻¹ * t i ^ b.1) := fun i ↦ by
      rw [Polynomial.coeff_C_mul]
      have hmonic : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (t j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (t j)
      have hdeg_prod :
          (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (t j))).natDegree = n - 1 := by
        rw [Polynomial.natDegree_prod _ _ fun j _ ↦ Polynomial.X_sub_C_ne_zero (t j)]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            (Polynomial.X - Polynomial.C (t j)).natDegree = 1 :=
          fun j _ ↦ Polynomial.natDegree_X_sub_C (t j)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have hlc : (∏ j ∈ Finset.univ.erase i,
          (Polynomial.X - Polynomial.C (t j))).coeff (n - 1) = 1 := by
        rw [← hdeg_prod]; exact hmonic.leadingCoeff
      rw [hlc, mul_one]
      have hQeval : Q.eval (t i) = t i ^ a.1 * t i ^ b.1 := by
        simp [Q, pow_add]
      rw [hQeval]
      dsimp only [prodDiff]
      ring
    simpa [hterm] using hcoeff0
  have hW_conb : IsConeighborly W :=
    (hGale.isNeighborly_iff_isConeighborly hm_pos hmr hcyc_gp).mp
      (isNeighborly_cyclicConfig hm_pos ht)
  have hpat : dissectionPatterns W = dissectionPatterns (cocyclicConfig (r := r) t) := by
    dsimp only [W]
    rw [dissectionPatterns_smul_pos _ α hα_pos]
    let A : Matrix (Fin r) (Fin r) ℝ := ((-1 : ℝ) ^ (n - 1)) • (1 : Matrix (Fin r) (Fin r) ℝ)
    have hA_det : A.det ≠ 0 := by
      simp only [A, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (pow_ne_zero _ (by norm_num))
    have heqA : (fun i ↦ ((-1 : ℝ) ^ (n - 1)) • cocyclicConfig (r := r) t i) =
        fun i ↦ A *ᵥ cocyclicConfig (r := r) t i := by
      ext i j
      simp [A, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [heqA, dissectionPatterns_mulVec _ A hA_det]
  have hfcount : ∀ s k, fCount W s k = fCount (cocyclicConfig (r := r) t) s k := fun s k ↦ by
    classical
    have hfin : dissectionFinset W = dissectionFinset (cocyclicConfig (r := r) t) := by
      ext F; simp [hpat]
    rw [fCount_def, fCount_def, hfin]
  intro s k hk
  rw [← hfcount s k]
  exact hW_conb s k hk

end CyclicCocyclic

end Papers.arxiv_2504_07752
