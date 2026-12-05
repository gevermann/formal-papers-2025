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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2504_07752.GaleNeighborly

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Motion, Chirotope Stability, and Path Invariance

Formalization of maximal minor determinants, chirotope sign equivalence, and continuous-path
combinatorial stability from Streltsova–Wagner (`arXiv:2504.07752`), proved under standard Lean
axioms.

## Main declarations

- `minorDet`, `inGeneralPosition_iff_minorDet_ne_zero`, `SameMinorSign`: ordered $r \times r$
  minor determinants and chirotope sign equivalence.
- `cramerDep`, `exists_circuit_signLe_of_mem_dependencyPatterns`,
  `mem_dependencyPatterns_of_forall_signLe`, `circuit_mem_of_minorSign_agree_on_subsets`:
  Cramer dependencies and conformal circuit lemmas.
- `dependencyPatterns_eq_of_same_minorSign`, `dissectionPatterns_eq_of_same_minorSign`,
  `fCount_eq_of_same_minorSign`, `fPoly_eq_of_same_minorSign`, `isPointed_iff_of_same_minorSign`:
  combinatorial and face-polynomial invariance under identical minor signs.
- `sameMinorSign_of_path_inGeneralPosition`, `dissectionPatterns_eq_of_path_inGeneralPosition`,
  `fPoly_eq_of_path_inGeneralPosition`: combinatorial invariance along continuous paths in general
  position.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 4.1 (`sec:g-pair`, L558–562): chirotope invariance of $\mathcal{F}(V)$,
  $\mathcal{F}^*(V)$, $f(V)$, and pointedness along continuous motions in general position.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Minor Determinants, Chirotope Invariance, and Path Stability -/

section ChirotopeStability

/-- Determinant of the `r × r` submatrix formed by the vectors `V i` for `i ∈ R` (`hR : R.card = r`)
listed in increasing index order (`R.orderEmbOfFin hR`). -/
def minorDet {n r : ℕ} (V : Fin n → Fin r → ℝ) (R : Finset (Fin n)) (hR : R.card = r) : ℝ :=
  (Matrix.of fun a b ↦ V (R.orderEmbOfFin hR a) b).det

lemma minorDet_def {n r : ℕ} (V : Fin n → Fin r → ℝ) (R : Finset (Fin n)) (hR : R.card = r) :
    minorDet V R hR = (Matrix.of fun a b ↦ V (R.orderEmbOfFin hR a) b).det := by rfl

lemma det_orderedSubmatrix_configMatrix {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) :
    (OrientedMatroid.orderedSubmatrix (configMatrix V) R hR).det = minorDet V R hR := by
  have htr : (OrientedMatroid.orderedSubmatrix (configMatrix V) R hR)ᵀ =
      Matrix.of fun a b ↦ V (R.orderEmbOfFin hR a) b := by
    ext a b; simp [OrientedMatroid.orderedSubmatrix_apply]
  rw [minorDet_def, ← htr, Matrix.det_transpose]

lemma exists_perm_det_submatrix_eq_minorDet {n r : ℕ} {f : Fin r → Fin n}
    (hf : Function.Injective f) :
    ∃ (hR : (Finset.univ.image f).card = r) (σ : Equiv.Perm (Fin r)),
      (∀ a, (Finset.univ.image f).orderEmbOfFin hR (σ a) = f a) ∧
      ∀ V : Fin n → Fin r → ℝ,
        ((configMatrix V).submatrix id f).det =
          (Equiv.Perm.sign σ : ℤ) * minorDet V (Finset.univ.image f) hR := by
  classical
  let R : Finset (Fin n) := Finset.univ.image f
  have hR : R.card = r := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have himg : ∀ a : Fin r, f a ∈ R := fun a ↦ Finset.mem_image_of_mem f (Finset.mem_univ a)
  let σ : Equiv.Perm (Fin r) :=
    (Equiv.ofBijective (fun a : Fin r ↦ (⟨f a, himg a⟩ : R))
      ⟨fun a b h ↦ hf (congrArg Subtype.val h), fun y ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp y.2
        exact ⟨a, Subtype.ext ha⟩⟩).trans (R.orderIsoOfFin hR).toEquiv.symm
  have happ : ∀ a : Fin r, R.orderEmbOfFin hR (σ a) = f a := fun a ↦ by
    have h1 : (R.orderIsoOfFin hR) (σ a) = ⟨f a, himg a⟩ :=
      (R.orderIsoOfFin hR).toEquiv.apply_symm_apply ⟨f a, himg a⟩
    exact congrArg Subtype.val h1
  refine ⟨hR, σ, happ, fun V ↦ ?_⟩
  have htr : ((configMatrix V).submatrix id f)ᵀ =
      (Matrix.of fun a b ↦ V (R.orderEmbOfFin hR a) b).submatrix σ id := by
    ext a b
    simp [happ a]
  rw [← Matrix.det_transpose, htr, Matrix.det_permute, minorDet_def]

/-- Characterization of general position by nonvanishing of all ordered `r × r` minor determinants.
-/
theorem inGeneralPosition_iff_minorDet_ne_zero {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    TauCeti.InGeneralPosition V ↔
      ∀ (R : Finset (Fin n)) (hR : R.card = r), minorDet V R hR ≠ 0 := by
  rw [TauCeti.inGeneralPosition_iff_det_ne_zero]
  constructor
  · intro hV R hR
    exact hV (R.orderEmbOfFin hR) (R.orderEmbOfFin hR).injective
  · intro hminor f hf
    obtain ⟨hR, σ, _, hdet⟩ := exists_perm_det_submatrix_eq_minorDet hf
    have htr : ((configMatrix V).submatrix id f)ᵀ = Matrix.of fun a b ↦ V (f a) b := by
      ext a b; simp
    rw [← htr, Matrix.det_transpose, hdet V]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) (hminor _ hR)

/-- Two configurations `V, W : Fin n → Fin r → ℝ` have the **same minor signs** (same realized
chirotope) if both are in general position and every `r`-subset `R` has the same determinant sign
in `V` and `W`. -/
def SameMinorSign {n r : ℕ} (V W : Fin n → Fin r → ℝ) : Prop :=
  TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W ∧
    ∀ (R : Finset (Fin n)) (hR : R.card = r),
      SignType.sign (minorDet V R hR) = SignType.sign (minorDet W R hR)

lemma sameMinorSign_def {n r : ℕ} (V W : Fin n → Fin r → ℝ) :
    SameMinorSign V W ↔
      TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W ∧
        ∀ (R : Finset (Fin n)) (hR : R.card = r),
          SignType.sign (minorDet V R hR) = SignType.sign (minorDet W R hR) := by rfl

theorem SameMinorSign.refl {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) : SameMinorSign V V :=
  ⟨hV, hV, fun _ _ ↦ rfl⟩

theorem SameMinorSign.symm {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (h : SameMinorSign V W) : SameMinorSign W V :=
  ⟨h.2.1, h.1, fun R hR ↦ (h.2.2 R hR).symm⟩

theorem SameMinorSign.trans {n r : ℕ} {V U W : Fin n → Fin r → ℝ}
    (hVU : SameMinorSign V U) (hUW : SameMinorSign U W) : SameMinorSign V W :=
  ⟨hVU.1, hUW.2.1, fun R hR ↦ (hVU.2.2 R hR).trans (hUW.2.2 R hR)⟩

lemma sign_neg_real (x : ℝ) : SignType.sign (-x) = -SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg hx, sign_pos (neg_pos.mpr hx)]; rfl
  · simp
  · rw [sign_pos hx, sign_neg (neg_lt_zero.mpr hx)]

lemma sign_sq_eq_one {s : SignType} (hs : s ≠ 0) : s * s = 1 := by
  cases s
  · exact (hs rfl).elim
  · decide
  · decide

lemma sign_det_submatrix_eq_of_minorSign_eq {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {f : Fin r → Fin n} (hf : Function.Injective f)
    (hsign : ∀ hR : (Finset.univ.image f).card = r,
      SignType.sign (minorDet W (Finset.univ.image f) hR) =
        SignType.sign (minorDet V (Finset.univ.image f) hR)) :
    SignType.sign ((configMatrix W).submatrix id f).det =
      SignType.sign ((configMatrix V).submatrix id f).det := by
  obtain ⟨hR, σ, _, hdet⟩ := exists_perm_det_submatrix_eq_minorDet hf
  rw [hdet W, hdet V, sign_mul, sign_mul, hsign hR]

lemma sign_det_submatrix_neg_of_minorSign_neg {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {f : Fin r → Fin n} (hf : Function.Injective f)
    (hsign : ∀ hR : (Finset.univ.image f).card = r,
      SignType.sign (minorDet W (Finset.univ.image f) hR) =
        -SignType.sign (minorDet V (Finset.univ.image f) hR)) :
    SignType.sign ((configMatrix W).submatrix id f).det =
      -SignType.sign ((configMatrix V).submatrix id f).det := by
  obtain ⟨hR, σ, _, hdet⟩ := exists_perm_det_submatrix_eq_minorDet hf
  rw [hdet W, hdet V, sign_mul, sign_mul, hsign hR, mul_neg]

lemma injective_update_orderEmbOfFin {n r : ℕ} {R : Finset (Fin n)} (hR : R.card = r)
    (a : Fin r) {k : Fin n} (hk : k ∉ R) :
    Function.Injective (Function.update (R.orderEmbOfFin hR) a k) := by
  intro p q hpq
  by_cases hp : p = a
  · subst hp
    by_cases hq : q = p
    · exact hq.symm
    · simp only [Function.update_self, Function.update_of_ne hq] at hpq
      exact (hk (hpq ▸ Finset.orderEmbOfFin_mem R hR q)).elim
  · by_cases hq : q = a
    · subst hq
      simp only [Function.update_self, Function.update_of_ne hp] at hpq
      exact (hk (hpq.symm ▸ Finset.orderEmbOfFin_mem R hR p)).elim
    · simp only [Function.update_of_ne hp, Function.update_of_ne hq] at hpq
      exact (R.orderEmbOfFin hR).injective hpq

lemma image_update_orderEmbOfFin_ne {n r : ℕ} {R : Finset (Fin n)} (hR : R.card = r)
    (a : Fin r) {k : Fin n} (hk : k ∉ R) :
    Finset.univ.image (Function.update (R.orderEmbOfFin hR) a k) ≠ R := by
  intro heq
  have hmem : k ∈ Finset.univ.image (Function.update (R.orderEmbOfFin hR) a k) :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Function.update_self a k (R.orderEmbOfFin hR)⟩
  exact hk (heq ▸ hmem)

lemma updateCol_orderedSubmatrix_eq_submatrix {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) (a : Fin r) (k : Fin n) :
    (OrientedMatroid.orderedSubmatrix (configMatrix V) R hR).updateCol a (V k) =
      (configMatrix V).submatrix id (Function.update (R.orderEmbOfFin hR) a k) := by
  ext p q
  by_cases hq : q = a
  · subst hq; simp
  · simp [Matrix.updateCol_ne hq, Function.update_of_ne hq, OrientedMatroid.orderedSubmatrix_apply]

/-- Fundamental Cramer linear dependency supported on `insert k R` (`hR : R.card = r`, `k ∉ R`). -/
noncomputable def cramerDep {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) (k : Fin n) (i : Fin n) : ℝ :=
  if i = k then minorDet V R hR
  else if hi : i ∈ R then
    -((OrientedMatroid.orderedSubmatrix (configMatrix V) R hR).updateCol
      ((R.orderIsoOfFin hR).symm ⟨i, hi⟩) (V k)).det
  else 0

lemma cramerDep_def {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) (k i : Fin n) :
    cramerDep V R hR k i =
      if i = k then minorDet V R hR
      else if hi : i ∈ R then
        -((OrientedMatroid.orderedSubmatrix (configMatrix V) R hR).updateCol
          ((R.orderIsoOfFin hR).symm ⟨i, hi⟩) (V k)).det
      else 0 := by rfl

@[simp]
lemma cramerDep_self {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) (k : Fin n) :
    cramerDep V R hR k k = minorDet V R hR := by
  simp [cramerDep]

@[simp]
lemma cramerDep_of_mem {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) {k i : Fin n} (hne : i ≠ k) (hi : i ∈ R) :
    cramerDep V R hR k i =
      -((OrientedMatroid.orderedSubmatrix (configMatrix V) R hR).updateCol
        ((R.orderIsoOfFin hR).symm ⟨i, hi⟩) (V k)).det := by
  simp [cramerDep, hne, hi]

@[simp]
lemma cramerDep_of_notMem {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) {k i : Fin n} (hne : i ≠ k) (hi : i ∉ R) :
    cramerDep V R hR k i = 0 := by
  simp [cramerDep, hne, hi]

lemma cramerDep_sum_smul_eq_zero {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) {k : Fin n} (hk : k ∉ R) :
    ∑ i : Fin n, cramerDep V R hR k i • V i = 0 := by
  classical
  let N := OrientedMatroid.orderedSubmatrix (configMatrix V) R hR
  have hsupp : ∑ i : Fin n, cramerDep V R hR k i • V i =
      ∑ i ∈ insert k R, cramerDep V R hR k i • V i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self k R)
    have hiR : i ∉ R := fun h ↦ hi (Finset.mem_insert_of_mem h)
    simp [cramerDep, hik, hiR]
  rw [hsupp, Finset.sum_insert hk]
  have hk_term : cramerDep V R hR k k = N.det := by
    simp [cramerDep, N, det_orderedSubmatrix_configMatrix]
  have hR_sum : ∑ i ∈ R, cramerDep V R hR k i • V i =
      -(∑ a : Fin r, (N.updateCol a (V k)).det • V (R.orderEmbOfFin hR a)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_coe_sort R]
    refine Fintype.sum_equiv (R.orderIsoOfFin hR).toEquiv.symm
      (fun x : R ↦ cramerDep V R hR k x.1 • V x.1)
      (fun a : Fin r ↦ -((N.updateCol a (V k)).det • V (R.orderEmbOfFin hR a))) fun x ↦ ?_
    have hx_ne : x.1 ≠ k := fun h ↦ hk (h ▸ x.2)
    have hx_emb : R.orderEmbOfFin hR ((R.orderIsoOfFin hR).symm x) = x.1 :=
      congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply x)
    simp [cramerDep, hx_ne, x.2, N, hx_emb, neg_smul]
  have hcramer : ∑ a : Fin r, (N.updateCol a (V k)).det • V (R.orderEmbOfFin hR a) =
      N.det • V k := by
    ext j
    have hmul := congrFun (Matrix.mulVec_cramer N (V k)) j
    simpa [N, Matrix.mulVec, dotProduct, Matrix.cramer_apply,
      OrientedMatroid.orderedSubmatrix_apply, Finset.sum_apply, smul_eq_mul, mul_comm] using hmul
  rw [hk_term, hR_sum, hcramer, add_neg_cancel]

lemma cramerDep_ne_zero_iff {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) {R : Finset (Fin n)} (hR : R.card = r)
    {k : Fin n} (hk : k ∉ R) (i : Fin n) :
    cramerDep V R hR k i ≠ 0 ↔ i ∈ insert k R := by
  by_cases hik : i = k
  · subst hik
    simp [cramerDep, (inGeneralPosition_iff_minorDet_ne_zero V).mp hV R hR]
  · by_cases hiR : i ∈ R
    · simp only [cramerDep, hik, ↓reduceIte, hiR, ↓reduceDIte, neg_ne_zero,
        Finset.mem_insert, or_true, iff_true]
      rw [updateCol_orderedSubmatrix_eq_submatrix]
      have hinj := injective_update_orderEmbOfFin hR ((R.orderIsoOfFin hR).symm ⟨i, hiR⟩) hk
      obtain ⟨hR', σ, _, hdet⟩ := exists_perm_det_submatrix_eq_minorDet hinj
      rw [hdet V]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
        ((inGeneralPosition_iff_minorDet_ne_zero V).mp hV _ hR')
    · simp [cramerDep, hik, hiR]

lemma cramerDep_unique {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) {R : Finset (Fin n)} (hR : R.card = r)
    {k : Fin n} (hk : k ∉ R) {c : Fin n → ℝ}
    (hsum : ∑ i : Fin n, c i • V i = 0) (hsupp : ∀ i ∉ insert k R, c i = 0) (i : Fin n) :
    minorDet V R hR * c i = c k * cramerDep V R hR k i := by
  let d : Fin n → ℝ := fun j ↦ minorDet V R hR * c j - c k * cramerDep V R hR k j
  suffices hd : d i = 0 by
    dsimp only [d] at hd; linarith
  have hdk : d k = 0 := by simp [d, cramerDep, mul_comm]
  have hd_out : ∀ j ∉ R, d j = 0 := fun j hjR ↦ by
    by_cases hjk : j = k
    · exact hjk ▸ hdk
    · have hj_ins : j ∉ insert k R := by simp [hjk, hjR]
      simp [d, hsupp j hj_ins, cramerDep, hjk, hjR]
  have hd_sum : ∑ x : R, d x.1 • V x.1 = 0 := by
    rw [Finset.sum_coe_sort R (fun j ↦ d j • V j)]
    have hsub : ∑ j ∈ R, d j • V j = ∑ j : Fin n, d j • V j :=
      Finset.sum_subset (Finset.subset_univ R) fun j _ hjR ↦ by simp [hd_out j hjR]
    rw [hsub]
    calc ∑ j : Fin n, d j • V j
        = minorDet V R hR • (∑ j : Fin n, c j • V j) -
            c k • (∑ j : Fin n, cramerDep V R hR k j • V j) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [d, sub_smul, mul_smul]
      _ = 0 := by simp [hsum, cramerDep_sum_smul_eq_zero V R hR hk]
  have hli := hV.linearIndependent R hR
  have hd_R := Fintype.linearIndependent_iff.mp hli (fun x : R ↦ d x.1) hd_sum
  by_cases hiR : i ∈ R
  · exact hd_R ⟨i, hiR⟩
  · exact hd_out i hiR

/-- Support size `|{i | F i ≠ 0}|` of a sign vector `F : Fin n → SignType`. -/
def suppCard {n : ℕ} (F : Fin n → SignType) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ F i ≠ 0).card

lemma suppCard_def {n : ℕ} (F : Fin n → SignType) :
    suppCard F = (Finset.univ.filter fun i : Fin n ↦ F i ≠ 0).card := by rfl

private lemma suppCard_ge_of_mem_dependencyPatterns {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) {F : Fin n → SignType}
    (hF : F ∈ dependencyPatterns V) : r + 1 ≤ suppCard F := by
  have hne : fStarCount V (posCount F + negCount F) (negCount F) ≠ 0 := by
    rw [fStarCount_def]
    exact Finset.card_ne_zero.mpr ⟨F, Finset.mem_filter.mpr
      ⟨(mem_dependencyFinset_iff V F).mpr hF, rfl, rfl⟩⟩
  have hbounds : r + 1 ≤ posCount F + negCount F := by
    by_contra hlt
    exact hne (fStarCount_eq_zero_of_not_bounds hrn hV fun h ↦ hlt h.1)
  have heq : suppCard F = posCount F + negCount F := by
    rw [suppCard, posCount_def, negCount_def]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ F i = 1)
        (Finset.univ.filter fun i : Fin n ↦ F i = -1) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; revert h2; decide
    have hu : (Finset.univ.filter fun i : Fin n ↦ F i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ F i = 1) ∪
          (Finset.univ.filter fun i : Fin n ↦ F i = -1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      generalize F i = s; cases s <;> decide
    rw [hu, Finset.card_union_of_disjoint hdisj]
  omega

/-- Conformal circuit lemma: every dependency pattern `F ∈ ℱ^*(V)` and every index `j` in its
support is covered by a circuit `C ∈ ℱ^*(V)` (`suppCard C = r + 1`) with `SignLe C F` and
`C j ≠ 0`. -/
lemma exists_circuit_signLe_of_mem_dependencyPatterns {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) {F : Fin n → SignType}
    (hF : F ∈ dependencyPatterns V) {j : Fin n} (hj : F j ≠ 0) :
    ∃ C ∈ dependencyPatterns V, suppCard C = r + 1 ∧ SignLe C F ∧ C j ≠ 0 := by
  classical
  have hmain : ∀ m : ℕ, ∀ G : Fin n → SignType, suppCard G = m →
      G ∈ dependencyPatterns V → G j ≠ 0 →
      ∃ C ∈ dependencyPatterns V, suppCard C = r + 1 ∧ SignLe C G ∧ C j ≠ 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro G hm hG hGj
      have hge : r + 1 ≤ m := hm ▸ suppCard_ge_of_mem_dependencyPatterns hrn hV hG
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact ⟨G, hG, hm, signLe_refl G, hGj⟩
      · obtain ⟨c, hc0, hcsum, hGc⟩ := (mem_dependencyPatterns_iff V G).mp hG
        let S : Finset (Fin n) := Finset.univ.filter fun i ↦ G i ≠ 0
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hGj⟩
        have hScard : S.card = m := hm
        have hEr : r ≤ (S.erase j).card := by
          rw [Finset.card_erase_of_mem hjS, hScard]; omega
        obtain ⟨R, hRS, hR⟩ := Finset.exists_subset_card_eq hEr
        have hjR : j ∉ R := fun h ↦ (Finset.mem_erase.mp (hRS h)).1 rfl
        have hins_sub : insert j R ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨hjS, hRS.trans (Finset.erase_subset j S)⟩
        have hcj_ne : c j ≠ 0 := fun h ↦ hGj (by simp [hGc j, h])
        have hdj_ne : cramerDep V R hR j j ≠ 0 :=
          (cramerDep_ne_zero_iff hV hR hjR j).mpr (Finset.mem_insert_self j R)
        let sgn : ℝ := if 0 < c j * cramerDep V R hR j j then 1 else -1
        have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
        let d : Fin n → ℝ := fun i ↦ sgn * cramerDep V R hR j i
        have hd_sum : ∑ i : Fin n, d i • V i = 0 := by
          simp only [d, mul_smul, ← Finset.smul_sum, cramerDep_sum_smul_eq_zero V R hR hjR,
            smul_zero]
        have hd_supp : ∀ i, d i ≠ 0 ↔ i ∈ insert j R := fun i ↦ by
          simp [d, hsgn_ne, cramerDep_ne_zero_iff hV hR hjR i]
        have hcd_j : 0 < c j * d j := by
          dsimp only [d, sgn]
          split_ifs with hp
          · linarith
          · have hne_prod : c j * cramerDep V R hR j j ≠ 0 := mul_ne_zero hcj_ne hdj_ne
            have hneg_prod : c j * cramerDep V R hR j j < 0 :=
              lt_of_le_of_ne (not_lt.mp hp) hne_prod
            linarith
        by_cases hall : ∀ i ∈ insert j R, 0 < c i * d i
        · let C : Fin n → SignType := fun i ↦ SignType.sign (d i)
          have hd0 : d ≠ 0 := fun h ↦ ((hd_supp j).mpr (Finset.mem_insert_self j R)) (congrFun h j)
          have hC_dep : C ∈ dependencyPatterns V :=
            (mem_dependencyPatterns_iff V C).mpr ⟨d, hd0, hd_sum, fun _ ↦ rfl⟩
          have hC_supp : suppCard C = r + 1 := by
            have hfilt : (Finset.univ.filter fun i ↦ C i ≠ 0) = insert j R := by
              ext i; simp [C, hd_supp i]
            rw [suppCard, hfilt, Finset.card_insert_of_notMem hjR, hR]
          have hC_le : SignLe C G := (signLe_def C G).mpr fun i hCi ↦ by
            have hi_ins : i ∈ insert j R := (hd_supp i).mp (sign_ne_zero.mp hCi)
            have hpos := hall i hi_ins
            rw [hGc i]
            dsimp only [C]
            rcases lt_or_gt_of_ne (show d i ≠ 0 from sign_ne_zero.mp hCi) with hdn | hdp
            · have hcn : c i < 0 := by nlinarith
              rw [sign_neg hcn, sign_neg hdn]
            · have hcp : 0 < c i := by nlinarith
              rw [sign_pos hcp, sign_pos hdp]
          refine ⟨C, hC_dep, hC_supp, hC_le, ?_⟩
          simp [C, (hd_supp j).mpr (Finset.mem_insert_self j R)]
        · push Not at hall
          obtain ⟨k₁, hk₁_ins, hk₁_le⟩ := hall
          let Bad : Finset (Fin n) := (insert j R).filter fun i ↦ c i * d i < 0
          have hk₁_bad : k₁ ∈ Bad := by
            refine Finset.mem_filter.mpr ⟨hk₁_ins, lt_of_le_of_ne hk₁_le ?_⟩
            have hk₁S : k₁ ∈ S := hins_sub hk₁_ins
            have hck₁ : c k₁ ≠ 0 := fun h ↦ (Finset.mem_filter.mp hk₁S).2 (by simp [hGc k₁, h])
            exact mul_ne_zero hck₁ ((hd_supp k₁).mpr hk₁_ins)
          have hBad_ne : Bad.Nonempty := ⟨k₁, hk₁_bad⟩
          let ratios : Finset ℝ := Bad.image fun i ↦ -c i / d i
          let μ : ℝ := ratios.min' (hBad_ne.image _)
          have hμ_mem : μ ∈ ratios := Finset.min'_mem ratios (hBad_ne.image _)
          obtain ⟨k₀, hk₀_bad, hk₀_eq⟩ := Finset.mem_image.mp hμ_mem
          have hk₀_neg : c k₀ * d k₀ < 0 := (Finset.mem_filter.mp hk₀_bad).2
          have hμ_pos : 0 < μ := by
            rw [← hk₀_eq]
            rcases lt_or_gt_of_ne (show d k₀ ≠ 0 from fun h ↦ by simp [h] at hk₀_neg) with hdn | hdp
            · have hcp : 0 < c k₀ := by nlinarith
              exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hcp) hdn
            · have hcn : c k₀ < 0 := by nlinarith
              exact div_pos (neg_pos.mpr hcn) hdp
          let c' : Fin n → ℝ := fun i ↦ c i + μ * d i
          let G' : Fin n → SignType := fun i ↦ SignType.sign (c' i)
          have hc'j_same : 0 < c j * c' j := by
            dsimp only [c']
            have : c j * (c j + μ * d j) = c j * c j + μ * (c j * d j) := by ring
            have hsq : 0 < c j * c j := mul_self_pos.mpr hcj_ne
            nlinarith
          have hc'0 : c' ≠ 0 := fun h ↦ by
            have := congrFun h j; simp [this] at hc'j_same
          have hc'_sum : ∑ i : Fin n, c' i • V i = 0 := by
            calc ∑ i : Fin n, c' i • V i
                = (∑ i : Fin n, c i • V i) + μ • (∑ i : Fin n, d i • V i) := by
                  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun i _ ↦ by simp [c', add_smul, mul_smul]
              _ = 0 := by simp [hcsum, hd_sum]
          have hG'_dep : G' ∈ dependencyPatterns V :=
            (mem_dependencyPatterns_iff V G').mpr ⟨c', hc'0, hc'_sum, fun _ ↦ rfl⟩
          have hG'_le : SignLe G' G := (signLe_def G' G).mpr fun i hG'i ↦ by
            have hc'i_ne : c' i ≠ 0 := sign_ne_zero.mp hG'i
            by_cases hi_ins : i ∈ insert j R
            · by_cases hpos_cd : 0 < c i * d i
              · have hci_ne : c i ≠ 0 := fun h ↦ by simp [h] at hpos_cd
                have hsame : 0 < c i * c' i := by
                  dsimp only [c']
                  have : c i * (c i + μ * d i) = c i * c i + μ * (c i * d i) := by ring
                  have hsq : 0 < c i * c i := mul_self_pos.mpr hci_ne
                  nlinarith
                rw [hGc i]
                dsimp only [G']
                rcases lt_or_gt_of_ne hci_ne with hcn | hcp
                · have hc'n : c' i < 0 := by nlinarith
                  rw [sign_neg hcn, sign_neg hc'n]
                · have hc'p : 0 < c' i := by nlinarith
                  rw [sign_pos hcp, sign_pos hc'p]
              · have hiS : i ∈ S := hins_sub hi_ins
                have hci_ne : c i ≠ 0 :=
                  fun h ↦ (Finset.mem_filter.mp hiS).2 (by simp [hGc i, h])
                have hdi_ne : d i ≠ 0 := (hd_supp i).mpr hi_ins
                have hneg_cd : c i * d i < 0 :=
                  lt_of_le_of_ne (not_lt.mp hpos_cd) (mul_ne_zero hci_ne hdi_ne)
                have hi_bad : i ∈ Bad := Finset.mem_filter.mpr ⟨hi_ins, hneg_cd⟩
                have hμ_le : μ ≤ -c i / d i :=
                  Finset.min'_le ratios _ (Finset.mem_image_of_mem _ hi_bad)
                rw [hGc i]
                dsimp only [G']
                rcases lt_or_gt_of_ne hdi_ne with hdn | hdp
                · have hcp : 0 < c i := by nlinarith
                  have hle : μ * (-d i) ≤ c i := by
                    have h1 := (le_div_iff₀' (neg_pos.mpr hdn)).mp
                      (by simpa [div_neg, neg_div] using hμ_le : μ ≤ c i / (-d i))
                    linarith
                  have hc'p : 0 < c' i := lt_of_le_of_ne (by dsimp [c']; linarith) hc'i_ne.symm
                  rw [sign_pos hcp, sign_pos hc'p]
                · have hcn : c i < 0 := by nlinarith
                  have hle : μ * d i ≤ -c i := (le_div_iff₀ hdp).mp hμ_le
                  have hc'n : c' i < 0 := lt_of_le_of_ne (by dsimp [c']; linarith) hc'i_ne
                  rw [sign_neg hcn, sign_neg hc'n]
            · have hdi0 : d i = 0 := not_imp_comm.mp (hd_supp i).mp hi_ins
              have hc'i : c' i = c i := by simp [c', hdi0]
              rw [hGc i, ← hc'i]
          have hc'k₀ : c' k₀ = 0 := by
            have hdk₀ : d k₀ ≠ 0 := (hd_supp k₀).mpr (Finset.mem_filter.mp hk₀_bad).1
            dsimp only [c']
            rw [← hk₀_eq, div_mul_cancel₀ _ hdk₀]
            ring
          have hsupp_lt : suppCard G' < m := by
            rw [← hScard, suppCard]
            refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
            · have hne := (Finset.mem_filter.mp hi).2
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, ((signLe_def G' G).mp hG'_le i hne) ▸ hne⟩
            · have hk₀S : k₀ ∈ S := hins_sub (Finset.mem_filter.mp hk₀_bad).1
              have hk₀G' := (Finset.mem_filter.mp (hsub hk₀S)).2
              exact hk₀G' (by simp [G', hc'k₀])
          have hG'j : G' j ≠ 0 := by
            have : c' j ≠ 0 := fun h ↦ by simp [h] at hc'j_same
            exact sign_ne_zero.mpr this
          obtain ⟨C, hC_dep, hC_card, hC_le, hCj⟩ := ih (suppCard G') hsupp_lt G' rfl hG'_dep hG'j
          exact ⟨C, hC_dep, hC_card, hC_le.trans hG'_le, hCj⟩
  exact hmain (suppCard F) F rfl hF hj

/-- Conformal sum lemma: if `F ≠ 0` and every `j` with `F j ≠ 0` is covered by some
`C_j ∈ ℱ^*(W)` satisfying `SignLe C_j F` and `C_j j ≠ 0`, then `F ∈ ℱ^*(W)`. -/
lemma mem_dependencyPatterns_of_forall_signLe {n r : ℕ} {W : Fin n → Fin r → ℝ}
    {F : Fin n → SignType} (hF0 : F ≠ 0)
    (hcov : ∀ j : Fin n, F j ≠ 0 → ∃ C ∈ dependencyPatterns W, SignLe C F ∧ C j ≠ 0) :
    F ∈ dependencyPatterns W := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ F j ≠ 0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hF0
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  choose C hC_mem hC_le hC_j using fun x : S ↦ hcov x.1 (Finset.mem_filter.mp x.2).2
  choose c hc0 hc_sum hc_sign using fun x : S ↦ (mem_dependencyPatterns_iff W (C x)).mp (hC_mem x)
  let ctot : Fin n → ℝ := fun i ↦ ∑ x : S, c x i
  have hctot_sum : ∑ i : Fin n, ctot i • W i = 0 := by
    simp only [ctot, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [hc_sum]
  have hctot_sign : ∀ i : Fin n, F i = SignType.sign (ctot i) := fun i ↦ by
    cases hFi : F i with
    | zero =>
      have hall0 : ∀ x : S, c x i = 0 := fun x ↦ by
        by_contra hne
        have hCx_ne : C x i ≠ 0 := by rw [hc_sign x i]; exact sign_ne_zero.mpr hne
        have hFi' := (signLe_def (C x) F).mp (hC_le x) i hCx_ne
        rw [hFi] at hFi'
        exact hCx_ne hFi'.symm
      simp [ctot, hall0]
    | pos =>
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hFi]⟩
      have hpos : 0 < ctot i := by
        refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨⟨i, hiS⟩, Finset.mem_univ _, ?_⟩
        · by_cases hne : c x i = 0
          · simp [hne]
          · have hCx_ne : C x i ≠ 0 := by rw [hc_sign x i]; exact sign_ne_zero.mpr hne
            have h1 : SignType.sign (c x i) = 1 := by
              rw [← hc_sign x i, ← SignType.pos_eq_one, ← hFi]
              exact ((signLe_def (C x) F).mp (hC_le x) i hCx_ne).symm
            exact le_of_lt (sign_eq_one_iff.mp h1)
        · have h1 : SignType.sign (c ⟨i, hiS⟩ i) = 1 := by
            rw [← hc_sign ⟨i, hiS⟩ i, ← SignType.pos_eq_one, ← hFi]
            exact ((signLe_def (C ⟨i, hiS⟩) F).mp (hC_le ⟨i, hiS⟩) i (hC_j ⟨i, hiS⟩)).symm
          exact sign_eq_one_iff.mp h1
      exact (sign_pos hpos).symm
    | neg =>
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hFi]⟩
      have hneg : ctot i < 0 := by
        have hpos_neg : 0 < ∑ x : S, -c x i := by
          refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨⟨i, hiS⟩, Finset.mem_univ _, ?_⟩
          · by_cases hne : c x i = 0
            · simp [hne]
            · have hCx_ne : C x i ≠ 0 := by rw [hc_sign x i]; exact sign_ne_zero.mpr hne
              have h1 : SignType.sign (c x i) = -1 := by
                rw [← hc_sign x i, ← SignType.neg_eq_neg_one, ← hFi]
                exact ((signLe_def (C x) F).mp (hC_le x) i hCx_ne).symm
              have hlt := sign_eq_neg_one_iff.mp h1
              linarith
          · have h1 : SignType.sign (c ⟨i, hiS⟩ i) = -1 := by
              rw [← hc_sign ⟨i, hiS⟩ i, ← SignType.neg_eq_neg_one, ← hFi]
              exact ((signLe_def (C ⟨i, hiS⟩) F).mp (hC_le ⟨i, hiS⟩) i (hC_j ⟨i, hiS⟩)).symm
            have hlt := sign_eq_neg_one_iff.mp h1
            linarith
        simp only [Finset.sum_neg_distrib] at hpos_neg
        dsimp only [ctot]; linarith
      exact (sign_neg hneg).symm
  have hctot0 : ctot ≠ 0 := fun h ↦ by
    have hz : F j₀ = 0 := by
      rw [hctot_sign j₀, congrFun h j₀, Pi.zero_apply, sign_zero]
    exact hj₀ hz
  exact (mem_dependencyPatterns_iff W F).mpr ⟨ctot, hctot0, hctot_sum, hctot_sign⟩

lemma circuit_mem_of_minorSign_agree_on_subsets {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V)
    {C : Fin n → SignType} (hC : C ∈ dependencyPatterns V) (hcard : suppCard C = r + 1)
    (hagree : ∀ (R : Finset (Fin n)) (hR : R.card = r),
      (∀ i ∈ R, C i ≠ 0) → SignType.sign (minorDet W R hR) = SignType.sign (minorDet V R hR)) :
    C ∈ dependencyPatterns W := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter fun i ↦ C i ≠ 0
  have hTcard : T.card = r + 1 := hcard
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k, hkT⟩ := hTne
  let R : Finset (Fin n) := T.erase k
  have hkR : k ∉ R := Finset.notMem_erase k T
  have hR : R.card = r := by rw [Finset.card_erase_of_mem hkT, hTcard]; omega
  have hins : insert k R = T := Finset.insert_erase hkT
  obtain ⟨c, hc0, hcsum, hCc⟩ := (mem_dependencyPatterns_iff V C).mp hC
  have hsupp : ∀ i ∉ insert k R, c i = 0 := fun i hi ↦ by
    rw [hins] at hi
    have hCi : C i = 0 := by simpa [T] using hi
    exact sign_eq_zero_iff.mp ((hCc i).symm.trans hCi)
  have hck_ne : c k ≠ 0 := fun h ↦ (Finset.mem_filter.mp hkT).2 (by simp [hCc k, h])
  have hdetV_ne : minorDet V R hR ≠ 0 := (inGeneralPosition_iff_minorDet_ne_zero V).mp hV R hR
  have hcramer_sign_eq : ∀ i : Fin n,
      SignType.sign (cramerDep W R hR k i) = SignType.sign (cramerDep V R hR k i) := fun i ↦ by
    by_cases hik : i = k
    · subst hik
      simp only [cramerDep, ↓reduceIte]
      exact hagree R hR fun j hj ↦ (Finset.mem_filter.mp (Finset.erase_subset i T hj)).2
    · by_cases hiR : i ∈ R
      · simp only [cramerDep, hik, ↓reduceIte, hiR, ↓reduceDIte, sign_neg_real, neg_inj]
        rw [updateCol_orderedSubmatrix_eq_submatrix, updateCol_orderedSubmatrix_eq_submatrix]
        let a := (R.orderIsoOfFin hR).symm ⟨i, hiR⟩
        have hinj := injective_update_orderEmbOfFin hR a hkR
        refine sign_det_submatrix_eq_of_minorSign_eq hinj fun hR' ↦ hagree _ hR' fun j hj ↦ ?_
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hj
        by_cases hqa : q = a
        · rw [hqa, Function.update_self]
          exact (Finset.mem_filter.mp hkT).2
        · rw [Function.update_of_ne hqa]
          exact (Finset.mem_filter.mp (Finset.erase_subset k T
            (Finset.orderEmbOfFin_mem R hR q))).2
      · simp [cramerDep, hik, hiR]
  let s : SignType := SignType.sign (minorDet V R hR) * SignType.sign (c k)
  have hs_ne : s ≠ 0 := mul_ne_zero (sign_ne_zero.mpr hdetV_ne) (sign_ne_zero.mpr hck_ne)
  let sReal : ℝ := if s = 1 then 1 else -1
  have hsReal_sign : SignType.sign sReal = s := by
    cases hs_val : s with
    | zero => exact (hs_ne hs_val).elim
    | pos => dsimp only [sReal]; rw [hs_val, SignType.pos_eq_one]; simp
    | neg => dsimp only [sReal]; rw [hs_val, SignType.neg_eq_neg_one]; simp
  let cW : Fin n → ℝ := fun i ↦ sReal * cramerDep W R hR k i
  have hcW_sum : ∑ i : Fin n, cW i • W i = 0 := by
    simp only [cW, mul_smul, ← Finset.smul_sum, cramerDep_sum_smul_eq_zero W R hR hkR, smul_zero]
  have hcW_sign : ∀ i : Fin n, C i = SignType.sign (cW i) := fun i ↦ by
    have huniq := cramerDep_unique hV hR hkR hcsum hsupp i
    have h1 : SignType.sign (minorDet V R hR) * SignType.sign (c i) =
        SignType.sign (c k) * SignType.sign (cramerDep V R hR k i) := by
      rw [← sign_mul, ← sign_mul, huniq]
    have h2 : SignType.sign (c i) = s * SignType.sign (cramerDep V R hR k i) := by
      calc SignType.sign (c i)
          = (SignType.sign (minorDet V R hR) * SignType.sign (minorDet V R hR)) *
              SignType.sign (c i) := by
            rw [sign_sq_eq_one (sign_ne_zero.mpr hdetV_ne), one_mul]
        _ = SignType.sign (minorDet V R hR) *
              (SignType.sign (c k) * SignType.sign (cramerDep V R hR k i)) := by
            rw [mul_assoc, h1]
        _ = s * SignType.sign (cramerDep V R hR k i) := (mul_assoc _ _ _).symm
    rw [hCc i, h2, ← hcramer_sign_eq i]
    simp [cW, sign_mul, hsReal_sign]
  have hcW0 : cW ≠ 0 := fun h ↦ by
    have hz : C k = 0 := by
      rw [hcW_sign k, congrFun h k, Pi.zero_apply, sign_zero]
    exact (Finset.mem_filter.mp hkT).2 hz
  exact (mem_dependencyPatterns_iff W C).mpr ⟨cW, hcW0, hcW_sum, hcW_sign⟩

/-- Configurations with identical minor signs (`SameMinorSign V W`) have identical dependency
patterns $\mathcal{F}^*(V) = \mathcal{F}^*(W)$. -/
theorem dependencyPatterns_eq_of_same_minorSign {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (h : SameMinorSign V W) :
    dependencyPatterns V = dependencyPatterns W := by
  suffices hsub : ∀ {A B : Fin n → Fin r → ℝ}, SameMinorSign A B →
      dependencyPatterns A ⊆ dependencyPatterns B from
    Set.Subset.antisymm (hsub h) (hsub h.symm)
  intro A B hAB F hF
  have hF0 : F ≠ 0 := by
    obtain ⟨c, hc0, _, hFc⟩ := (mem_dependencyPatterns_iff A F).mp hF
    intro hz
    apply hc0; ext i
    exact sign_eq_zero_iff.mp ((hFc i).symm.trans (congrFun hz i))
  refine mem_dependencyPatterns_of_forall_signLe hF0 fun j hj ↦ ?_
  obtain ⟨C, hC, hcard, hle, hCj⟩ :=
    exists_circuit_signLe_of_mem_dependencyPatterns hrn hAB.1 hF hj
  exact ⟨C, circuit_mem_of_minorSign_agree_on_subsets hAB.1 hC hcard
    (fun R hR _ ↦ (hAB.2.2 R hR).symm), hle, hCj⟩

lemma zero_notMem_dissectionPatterns {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    (0 : Fin n → SignType) ∉ dissectionPatterns V := by
  rw [mem_dissectionPatterns_iff]
  rintro ⟨u, hu, h0⟩
  exact hu (eq_zero_of_forall_dotProduct_eq_zero hrn hV fun i ↦ sign_eq_zero_iff.mp (h0 i).symm)

/-- Configurations with identical minor signs (`SameMinorSign V W`) have identical dissection
patterns $\mathcal{F}(V) = \mathcal{F}(W)$. -/
theorem dissectionPatterns_eq_of_same_minorSign {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (h : SameMinorSign V W) :
    dissectionPatterns V = dissectionPatterns W := by
  have hdep := dependencyPatterns_eq_of_same_minorSign hrn h
  ext F
  by_cases hF0 : F = 0
  · subst hF0
    simp [zero_notMem_dissectionPatterns hrn h.1, zero_notMem_dissectionPatterns hrn h.2.1]
  · rw [← not_iff_not, not_mem_dissectionPatterns_of_ne_zero_iff hrn h.1 hF0,
      not_mem_dissectionPatterns_of_ne_zero_iff hrn h.2.1 hF0, hdep]

/-- Configurations with identical minor signs have identical face counts `fCount`. -/
theorem fCount_eq_of_same_minorSign {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (h : SameMinorSign V W) (s t : ℕ) :
    fCount V s t = fCount W s t := by
  classical
  have hpat := dissectionPatterns_eq_of_same_minorSign hrn h
  have hfin : dissectionFinset V = dissectionFinset W := by ext F; simp [hpat]
  rw [fCount_def, fCount_def, hfin]

/-- Configurations with identical minor signs have identical `f`-polynomials. -/
theorem fPoly_eq_of_same_minorSign {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (h : SameMinorSign V W) :
    fPoly V = fPoly W := by
  classical
  have hpat := dissectionPatterns_eq_of_same_minorSign hrn h
  have hfin : dissectionFinset V = dissectionFinset W := by ext F; simp [hpat]
  rw [fPoly_def, fPoly_def, hfin]

/-- Pointedness is preserved under `SameMinorSign`. -/
theorem isPointed_iff_of_same_minorSign {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (h : SameMinorSign V W) :
    IsPointed V ↔ IsPointed W := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isPointed_def, isPointed_def]
    exact ⟨fun _ ↦ ⟨0, fun i ↦ i.elim0⟩, fun _ ↦ ⟨0, fun i ↦ i.elim0⟩⟩
  · rw [isPointed_iff_fCount_zero_zero hn, isPointed_iff_fCount_zero_zero hn,
      fCount_eq_of_same_minorSign hrn h]

/-- Along any continuous path `γ : ℝ → Fin n → Fin r → ℝ` on `[a, b]` (`a ≤ b`) staying in general
position at every `t ∈ [a, b]`, the endpoints `γ a` and `γ b` have the same minor signs. -/
theorem sameMinorSign_of_path_inGeneralPosition {n r : ℕ}
    {γ : ℝ → Fin n → Fin r → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hgp : ∀ t ∈ Set.Icc a b, TauCeti.InGeneralPosition (γ t)) :
    SameMinorSign (γ a) (γ b) := by
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  refine ⟨hgp a ha_mem, hgp b hb_mem, fun R hR ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ minorDet (γ t) R hR
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
    have hM_cont : ContinuousOn
        (fun t : ℝ ↦ (Matrix.of fun p q ↦ γ t (R.orderEmbOfFin hR p) q : Matrix (Fin r) (Fin r) ℝ))
        (Set.Icc a b) := by
      change ContinuousOn (fun t : ℝ ↦ fun p q ↦ γ t (R.orderEmbOfFin hR p) q) (Set.Icc a b)
      rw [continuousOn_pi]
      intro p
      rw [continuousOn_pi]
      intro q
      exact ((continuous_apply q).comp (continuous_apply (R.orderEmbOfFin hR p))).comp_continuousOn
        hcont
    exact (continuous_id.matrix_det (n := Fin r) (R := ℝ)).comp_continuousOn hM_cont
  have hφ_ne : ∀ t ∈ Set.Icc a b, φ t ≠ 0 := fun t ht ↦
    (inGeneralPosition_iff_minorDet_ne_zero (γ t)).mp (hgp t ht) R hR
  rcases lt_or_gt_of_ne (hφ_ne a ha_mem) with han | hap
  · rcases lt_or_gt_of_ne (hφ_ne b hb_mem) with hbn | hbp
    · change SignType.sign (φ a) = SignType.sign (φ b)
      rw [sign_neg han, sign_neg hbn]
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (φ a) (φ b) := ⟨le_of_lt han, le_of_lt hbp⟩
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hab hφ_cont h0
      exact hφ_ne t ht hφt
  · rcases lt_or_gt_of_ne (hφ_ne b hb_mem) with hbn | hbp
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (φ b) (φ a) := ⟨le_of_lt hbn, le_of_lt hap⟩
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' hab hφ_cont h0
      exact hφ_ne t ht hφt
    · change SignType.sign (φ a) = SignType.sign (φ b)
      rw [sign_pos hap, sign_pos hbp]

/-- Combinatorial stability along a continuous path in general position: `ℱ(γ a) = ℱ(γ b)`. -/
theorem dissectionPatterns_eq_of_path_inGeneralPosition {n r : ℕ} (hrn : r ≤ n)
    {γ : ℝ → Fin n → Fin r → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hgp : ∀ t ∈ Set.Icc a b, TauCeti.InGeneralPosition (γ t)) :
    dissectionPatterns (γ a) = dissectionPatterns (γ b) :=
  dissectionPatterns_eq_of_same_minorSign hrn
    (sameMinorSign_of_path_inGeneralPosition hab hcont hgp)

/-- Invariance of `fPoly` along a continuous path in general position. -/
theorem fPoly_eq_of_path_inGeneralPosition {n r : ℕ} (hrn : r ≤ n)
    {γ : ℝ → Fin n → Fin r → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hgp : ∀ t ∈ Set.Icc a b, TauCeti.InGeneralPosition (γ t)) :
    fPoly (γ a) = fPoly (γ b) :=
  fPoly_eq_of_same_minorSign hrn (sameMinorSign_of_path_inGeneralPosition hab hcont hgp)

end ChirotopeStability

end Papers.arxiv_2504_07752
end
