module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Raza, Obaid Ullah Ahmad, Mudassir
   Shabbir, Xenofon Koutsoukos, Waseem Abbas, "An upper bound on generalized cospectral mates of
   oriented graphs using skew-walk matrices", arXiv:2504.17278,
   https://arxiv.org/abs/2504.17278, DOI: https://doi.org/10.1016/j.laa.2026.06.009. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17278.Defs
public import PaperLib.LinearAlgebra.Matrix.SNFInterlacing.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Walk Parity, Smith Normal Form Structure, and Level-2 Exclusion

2-adic walk parity, SNF structure, and odd-level exclusion of Qiu, Ji, and Wang (2021) for
oriented graphs and `ℱ_n`
(`arXiv:2504.17278`, `root.tex:454-465`).

## Main declarations

* `allOnesVec_dotProduct_skewAdj_pow_odd`, `two_dvd_allOnesVec_dotProduct_skewAdj_pow`
* `rank_skewWalkMatrix_zmod_two_le`, `rank_skewWalkMatrix_zmod_two_le_fintype`,
  `two_pow_half_dvd_det_skewWalkMatrix`
* `rank_finSkewWalkMatrix_zmod_two_eq`, `rank_skewWalkMatrix_zmod_two_eq`,
  `invFactor_finSkewWalkMatrix_eq`, `invFactor_transpose_finSkewWalkMatrix_eq`,
  `lemma_snf_structure`, `lemma_snf_structure_of_two_le`,
  `invFactor_last_eq_two_mul_natAbs`, `invFactor_last_odd_squarefree`
* `lemma_2_out`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2504.17278`), lines 454-465:
* `\label{lemma:snf-structure}` -> `lemma_snf_structure`, `lemma_snf_structure_of_two_le`
* `\label{lemma:2-out}` -> `lemma_2_out`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for sign and `n = 1` conventions on
`\label{lemma:snf-structure}`.
-/

public section

namespace Papers.arxiv_2504_17278

open Matrix

/-! ### 1. Walk-Parity Identities for Oriented Graphs -/

section WalkParity

private lemma neg_pow_matrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (k : ℕ) : (-A) ^ k = ((-1 : R) ^ k) • (A ^ k) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ (-A), pow_succ (-1 : R), pow_succ A, ih, Matrix.smul_mul, Matrix.mul_neg,
      smul_neg, ← neg_smul, mul_neg_one]

/-- For an oriented graph `D`, `(S(D)^k)ᵀ = (-1)^k • S(D)^k`. -/
lemma transpose_skewAdjMatrix_pow {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsOriented) (k : ℕ) :
    (skewAdjMatrix R D ^ k)ᵀ = ((-1 : R) ^ k) • (skewAdjMatrix R D ^ k) := by
  rw [Matrix.transpose_pow, transpose_skewAdjMatrix R hD, neg_pow_matrix]

/-- Moving `S(D)^k` across a dot product introduces `(-1)^k`. -/
lemma dotProduct_skewAdj_pow_mulVec_comm {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsOriented) (v w : V → R) (k : ℕ) :
    (skewAdjMatrix R D ^ k *ᵥ v) ⬝ᵥ w = (-1 : R) ^ k * (v ⬝ᵥ (skewAdjMatrix R D ^ k *ᵥ w)) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_skewAdjMatrix_pow hD k, dotProduct_comm, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- Inner product of two columns `S(D)^i v` and `S(D)^j v` of the skew-walk matrix. -/
lemma skewAdj_pow_mulVec_dotProduct_skewAdj_pow_mulVec {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {D : Digraph V} (hD : D.IsOriented) (v : V → R) (i j : ℕ) :
    (skewAdjMatrix R D ^ i *ᵥ v) ⬝ᵥ (skewAdjMatrix R D ^ j *ᵥ v) =
      (-1 : R) ^ i * (v ⬝ᵥ (skewAdjMatrix R D ^ (i + j) *ᵥ v)) := by
  rw [dotProduct_skewAdj_pow_mulVec_comm hD, Matrix.mulVec_mulVec, ← pow_add]

/-- Every odd-length skew-walk sum `eᵀ S(D)^k e` vanishes over `ℤ` for any oriented graph `D`. -/
theorem allOnesVec_dotProduct_skewAdj_pow_odd {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {k : ℕ} (hk : Odd k) :
    allOnesVec V ℤ ⬝ᵥ ((skewAdjMatrix ℤ D ^ k) *ᵥ allOnesVec V ℤ) = 0 := by
  have hx := (dotProduct_comm _ _).trans
    (dotProduct_skewAdj_pow_mulVec_comm hD (allOnesVec V ℤ) (allOnesVec V ℤ) k)
  rw [hk.neg_one_pow, neg_one_mul] at hx; omega

/-- For every oriented graph `D` and every `1 ≤ k`, `2` divides `eᵀ S(D)^k e`. -/
theorem two_dvd_allOnesVec_dotProduct_skewAdj_pow {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) ∣ allOnesVec V ℤ ⬝ᵥ ((skewAdjMatrix ℤ D ^ k) *ᵥ allOnesVec V ℤ) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    by_cases hodd : Odd k
    · rw [allOnesVec_dotProduct_skewAdj_pow_odd hD hodd]; exact dvd_zero _
    · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
      let e : V → ℤ := allOnesVec V ℤ; let v : V → ℤ := skewAdjMatrix ℤ D ^ m *ᵥ e
      have he_eq : e ⬝ᵥ (skewAdjMatrix ℤ D ^ (m + m) *ᵥ e) = (-1 : ℤ) ^ m * (v ⬝ᵥ v) := by
        rw [skewAdj_pow_mulVec_dotProduct_skewAdj_pow_mulVec hD e m m, ← mul_assoc, ← sq,
          ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      have hdiff : (2 : ℤ) ∣ v ⬝ᵥ v - e ⬝ᵥ v := by
        rw [show v ⬝ᵥ v - e ⬝ᵥ v = ∑ i : V, (v i * v i - v i) by
          simp [e, dotProduct, Finset.sum_sub_distrib]]
        exact Finset.dvd_sum fun i _ ↦ (Int.even_or_odd (v i)).elim
          (fun ⟨t, ht⟩ ↦ ⟨t * (2 * t - 1), by rw [ht]; ring⟩)
          (fun ⟨t, ht⟩ ↦ ⟨t * (2 * t + 1), by rw [ht]; ring⟩)
      rw [he_eq]; exact dvd_mul_of_dvd_right (by
        simpa [e, v, sub_add_cancel] using dvd_add hdiff (ih m (by omega) (by omega))) _

end WalkParity

/-! ### 2. Rank Modulo 2 and 2-Adic Divisibility of `det W(D)` -/

section ModularRankTwo

private lemma finSkewWalkMatrix_transpose_mul_apply {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsOriented) (j k : Fin n) :
    ((finSkewWalkMatrix ℤ D)ᵀ * finSkewWalkMatrix ℤ D) j k = (-1 : ℤ) ^ (j : ℕ) *
      (allOnesVec (Fin n) ℤ ⬝ᵥ
        (skewAdjMatrix ℤ D ^ ((j : ℕ) + (k : ℕ)) *ᵥ allOnesVec (Fin n) ℤ)) := by
  rw [Matrix.mul_apply, ← skewAdj_pow_mulVec_dotProduct_skewAdj_pow_mulVec hD _ j k, dotProduct]
  simp [finSkewWalkMatrix_apply]

private lemma two_dvd_finSkewWalkMatrix_transpose_mul {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsOriented) {j k : Fin n} (hjk : 1 ≤ (j : ℕ) + (k : ℕ)) :
    (2 : ℤ) ∣ ((finSkewWalkMatrix ℤ D)ᵀ * finSkewWalkMatrix ℤ D) j k := by
  rw [finSkewWalkMatrix_transpose_mul_apply hD j k]
  exact dvd_mul_of_dvd_right (two_dvd_allOnesVec_dotProduct_skewAdj_pow hD hjk) _

private lemma rank_skewWalkMatrix_zmod_two_eq_fin {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (e : V ≃ Fin (Fintype.card V)) :
    let D' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
    ((finSkewWalkMatrix ℤ D').map (Int.castRingHom (ZMod 2))).rank =
      ((skewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank ∧
    (D'.IsOriented ↔ D.IsOriented) ∧ (InFamilyF D' ↔ InFamilyF D) := by
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
  let φ : D.Iso D' := ⟨e, fun {_ _} ↦ by simp [D', e.symm_apply_apply]⟩
  refine ⟨?_, φ.isOriented_iff.symm, (Iso.inFamilyF_iff φ).symm⟩
  rw [finSkewWalkMatrix_map, skewWalkMatrix_map, finSkewWalkMatrix_eq_reindex,
    Matrix.rank_reindex (Equiv.refl _) (finCongr (Fintype.card_fin _)),
    ← skewWalkMatrix_iso (ZMod 2) φ]
  exact Matrix.rank_reindex e (finCongr (Fintype.card_congr φ.toEquiv)) _

/-- For every oriented graph `D` of order `n`, `rank₂(W(D)) ≤ (n + 1) / 2`. -/
theorem rank_skewWalkMatrix_zmod_two_le {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsOriented) :
    ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank ≤ (n + 1) / 2 := by
  let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let W₂ : Matrix (Fin n) (Fin n) (ZMod 2) := (finSkewWalkMatrix ℤ D).map φ2
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range W₂.mulVecLin
  let ψ : U →ₗ[ZMod 2] (ZMod 2) :=
    { toFun := fun x ↦ allOnesVec (Fin n) (ZMod 2) ⬝ᵥ x.1
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul, smul_eq_mul] }
  have hker_sub : Submodule.map U.subtype (LinearMap.ker ψ) ≤
      LinearMap.ker (W₂ᵀ).mulVecLin := by
    rintro y ⟨⟨y', v, hv⟩, hψ, rfl⟩
    change W₂ *ᵥ v = y' at hv; change W₂ᵀ *ᵥ y' = 0; ext j; rw [Pi.zero_apply]
    by_cases hj : (j : ℕ) = 0
    · rw [Matrix.mulVec, show (W₂ᵀ) j = allOnesVec (Fin n) (ZMod 2) by
        ext i; simp [W₂, finSkewWalkMatrix_apply, hj]]; exact hψ
    · rw [← hv, Matrix.mulVec_mulVec, show W₂ᵀ * W₂ =
          ((finSkewWalkMatrix ℤ D)ᵀ * finSkewWalkMatrix ℤ D).map φ2 by
        rw [Matrix.map_mul, Matrix.transpose_map], Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
        (two_dvd_finSkewWalkMatrix_transpose_mul hD (j := j) (k := k) (by omega))]
  have hfin_mono := Submodule.finrank_mono hker_sub
  rw [(Submodule.equivMapOfInjective U.subtype
    Subtype.val_injective (LinearMap.ker ψ)).finrank_eq.symm] at hfin_mono
  have hψ_rn := ψ.finrank_range_add_finrank_ker
  have hrange_le := (Submodule.finrank_le (LinearMap.range ψ)).trans_eq (Module.finrank_self _)
  have hWT_rn := (W₂ᵀ).mulVecLin.finrank_range_add_finrank_ker
  change W₂ᵀ.rank + _ = Module.finrank (ZMod 2) (Fin n → ZMod 2) at hWT_rn
  rw [Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hWT_rn
  change _ + _ = W₂.rank at hψ_rn; change W₂.rank ≤ (n + 1) / 2; omega

/-- Arbitrary-vertex-type `ZMod 2` rank bound `rank₂(skewWalkMatrix ℤ D) ≤ (|V| + 1) / 2`. -/
theorem rank_skewWalkMatrix_zmod_two_le_fintype {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) :
    ((skewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank ≤ (Fintype.card V + 1) / 2 := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  obtain ⟨hrank, hOri, _⟩ := rank_skewWalkMatrix_zmod_two_eq_fin D e
  rw [← hrank]; exact rank_skewWalkMatrix_zmod_two_le (hOri.mpr hD)

private lemma two_pow_sub_rank_dvd_det {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    (2 : ℤ) ^ (n - (W.map (Int.castRingHom (ZMod 2))).rank) ∣ W.det := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := (W.map (Int.castRingHom (ZMod 2))).rank
  have hrn : r ≤ n :=
    (W.map (Int.castRingHom (ZMod 2))).rank_le_card_width.trans_eq (Fintype.card_fin n)
  let s : Finset (Fin n) := Finset.univ.image fun j : Fin (n - r) ↦ ⟨r + j, by omega⟩
  have hs : s.card = n - r := (Finset.card_image_of_injective _ fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).trans (Finset.card_fin _)
  have h1 : (2 : ℤ) ^ (n - r) ∣ ∏ i ∈ s, W.invFactor i := by
    rw [← hs, ← Finset.prod_const]; refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (Matrix.prime_dvd_invFactor_iff_rank_zmod_le W 2 (r + j)).mpr (Nat.le_add_right _ _)
  have h2 : (∏ i ∈ s, W.invFactor i) ∣ W.minorGcdK n := by
    rw [← Matrix.prod_invFactor_eq_minorGcdK W n, ← Finset.prod_sdiff (Finset.subset_univ s)]
    exact dvd_mul_left _ _
  exact dvd_trans h1 (dvd_trans h2
    (Matrix.minorGcdK_dvd W (Equiv.refl _).toEmbedding (Equiv.refl _).toEmbedding))

/-- For every oriented graph `D` of order `n`, `2 ^ (n / 2)` divides
`det (finSkewWalkMatrix ℤ D)`. -/
theorem two_pow_half_dvd_det_skewWalkMatrix {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsOriented) :
    (2 : ℤ) ^ (n / 2) ∣ (finSkewWalkMatrix ℤ D).det :=
  dvd_trans (pow_dvd_pow 2 (by have := rank_skewWalkMatrix_zmod_two_le hD; omega))
    (two_pow_sub_rank_dvd_det (finSkewWalkMatrix ℤ D))

end ModularRankTwo

/-! ### 3. Smith Normal Form Structure for `ℱ_n` (`lemma:snf-structure`) -/

section SNFStructure

private lemma minorGcdK_eq_natAbs_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.minorGcdK n = (A.det.natAbs : ℤ) := by
  refine Int.dvd_antisymm (Matrix.minorGcdK_nonneg A n) (Int.natCast_nonneg _)
    (dvd_trans (Matrix.minorGcdK_dvd A (Equiv.refl _).toEmbedding (Equiv.refl _).toEmbedding)
      (Int.dvd_natAbs.mpr dvd_rfl)) ?_
  rw [Matrix.dvd_minorGcdK_iff]; intro r c
  let σr := Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
  let σc := Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
  conv_rhs => rw [show A.submatrix r c = (A.submatrix σr id).submatrix id σc from rfl,
    ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, Matrix.det_permute]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl) _) _

private lemma inFamilyF_fin_unpack {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D) {b : ℤ}
    (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) :
    D.IsOriented ∧ Odd b ∧ Squarefree b := by
  rcases (inFamilyF_fin_iff D).mp hD with ⟨hOri, b', hdet', hodd', hsq'⟩
  have hbb' : b = b' := mul_left_cancel₀ (by positivity) (hdet.symm.trans hdet')
  subst hbb'; exact ⟨hOri, hodd', hsq'⟩

/-- For `D ∈ ℱ_n`, `rank₂(W(D)) = (n + 1) / 2`. -/
theorem rank_finSkewWalkMatrix_zmod_two_eq {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D) :
    ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank = (n + 1) / 2 := by
  rcases (inFamilyF_fin_iff D).mp hD with ⟨hOri, b, hdet, ⟨t, ht⟩, _⟩
  set r : ℕ := ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank
  have hle : r ≤ (n + 1) / 2 := rank_skewWalkMatrix_zmod_two_le hOri
  have hsub_le : n - r ≤ n / 2 := by
    by_contra hlt
    have hdvd := dvd_trans (pow_dvd_pow 2 (Nat.lt_of_not_ge hlt))
      (two_pow_sub_rank_dvd_det (finSkewWalkMatrix ℤ D))
    rw [hdet, pow_succ] at hdvd
    have h2 : (2 : ℤ) ∣ b := (Int.mul_dvd_mul_iff_left (by positivity)).mp hdvd; omega
  omega

/-- Arbitrary-vertex-type version of `rank_finSkewWalkMatrix_zmod_two_eq`. -/
theorem rank_skewWalkMatrix_zmod_two_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : InFamilyF D) :
    ((skewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank = (Fintype.card V + 1) / 2 := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  obtain ⟨hrank, _, hFam⟩ := rank_skewWalkMatrix_zmod_two_eq_fin D e
  rw [← hrank]; exact rank_finSkewWalkMatrix_zmod_two_eq (hFam.mpr hD)

/-- Exact formula for all invariant factors `(finSkewWalkMatrix ℤ D).invFactor i` (`i : ℕ`) when
`D ∈ ℱ_n` and `det W(D) = 2^(n/2) * b`. -/
theorem invFactor_finSkewWalkMatrix_eq {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D) {b : ℤ}
    (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) (i : ℕ) :
    (finSkewWalkMatrix ℤ D).invFactor i =
      if n ≤ i then 0 else if i < (n + 1) / 2 then 1 else if i + 1 < n then 2
      else 2 * (b.natAbs : ℤ) := by
  obtain ⟨_, _, hsq⟩ := inFamilyF_fin_unpack hD hdet
  let W : Matrix (Fin n) (Fin n) ℤ := finSkewWalkMatrix ℤ D
  have hsq_abs : Squarefree (b.natAbs : ℤ) := fun x hx ↦ hsq x ((Int.natAbs_eq b).elim
    (· ▸ hx) fun h ↦ by rwa [show (b.natAbs : ℤ) = -b by omega, dvd_neg] at hx)
  have hWdet_ne : W.det ≠ 0 := by rw [hdet]; exact mul_ne_zero (by positivity) hsq.ne_zero
  have hsnfRank : W.snfRank = n := by
    have hqdet : (W.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hWdet_ne
    simpa [Matrix.snfRank_def] using Matrix.rank_of_det_ne_zero hqdet
  by_cases hi_ge : n ≤ i
  · simp only [hi_ge, ↓reduceIte]; rw [← hsnfRank] at hi_ge; exact Matrix.invFactor_of_ge W hi_ge
  · simp only [hi_ge, ↓reduceIte]; have hi_lt : i < n := Nat.lt_of_not_ge hi_ge
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain ⟨rfl, rfl⟩ : n = 1 ∧ i = 0 := by omega
      have hW : W = 1 := by ext a b'; fin_cases a; fin_cases b'; simp [W, finSkewWalkMatrix_apply]
      have hp := Matrix.prod_invFactor_eq_minorGcdK W 1; rw [Fin.prod_univ_one] at hp
      change W.invFactor 0 = 1
      rw [show W.invFactor 0 = W.minorGcdK 1 from hp, minorGcdK_eq_natAbs_det, hW,
        Matrix.det_one]; rfl
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hrank := rank_finSkewWalkMatrix_zmod_two_eq hD; set r : ℕ := (n + 1) / 2
      let c : Fin n → ℤ := fun j ↦ if (j : ℕ) < r then W.invFactor j else W.invFactor j / 2
      have hpos (j : Fin n) : 0 < W.invFactor j :=
        Matrix.invFactor_pos W (by rw [hsnfRank]; exact j.isLt)
      have hc_eq (j : Fin n) : W.invFactor j = (if r ≤ (j : ℕ) then (2 : ℤ) else 1) * c j := by
        by_cases hj : (j : ℕ) < r
        · simp [c, hj, not_le.mpr hj]
        · have hjge : r ≤ (j : ℕ) := Nat.le_of_not_lt hj
          have h2 := (Matrix.prime_dvd_invFactor_iff_rank_zmod_le W 2 j).mpr (hrank.symm ▸ hjge)
          simp only [c, hj, ↓reduceIte, hjge]; exact (Int.mul_ediv_cancel' h2).symm
      have hc_pos (j : Fin n) : 0 < c j := by
        have h := hc_eq j; have hp := hpos j
        by_cases hj : r ≤ (j : ℕ) <;> simp [hj] at h <;> omega
      have htail_card : (Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)).card = n / 2 := by
        symm; rw [← Finset.card_fin (n / 2)]
        refine Finset.card_bij (fun j _ ↦ ⟨r + j.1, by omega⟩) (fun _ _ ↦ by simp)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          fun b hb ↦ ⟨⟨b.1 - r, by simp at hb; omega⟩, Finset.mem_univ _,
            Fin.ext (by simp at hb; dsimp; omega)⟩
      have hprod_c : ∏ j : Fin n, c j = (b.natAbs : ℤ) := by
        have hprodW : ∏ j : Fin n, W.invFactor j = (2 : ℤ) ^ (n / 2) * (b.natAbs : ℤ) := by
          rw [Matrix.prod_invFactor_eq_minorGcdK, minorGcdK_eq_natAbs_det, hdet, Int.natAbs_mul,
            Int.natCast_mul, Int.natAbs_pow, Int.natCast_pow]; norm_num
        have hfact : ∏ j : Fin n, W.invFactor j = (2 : ℤ) ^ (n / 2) * ∏ j : Fin n, c j := by
          rw [Finset.prod_congr rfl fun j _ ↦ hc_eq j, Finset.prod_mul_distrib, Finset.prod_ite,
            Finset.prod_const, Finset.prod_const_one, mul_one, htail_card]
        exact mul_left_cancel₀ (by positivity) (hfact.symm.trans hprodW)
      let j_last : Fin n := ⟨n - 1, by omega⟩
      have hj_last_dvd (j : Fin n) : c j ∣ c j_last := by
        have hchain := W.invFactor_dvd_invFactor (show (j : ℕ) ≤ j_last by dsimp [j_last]; omega)
        have hlast : W.invFactor j_last = 2 * c j_last := by
          simpa [j_last, show r ≤ n - 1 by omega] using hc_eq j_last
        by_cases hj : (j : ℕ) < r
        · have hndvd : ¬ (2 : ℤ) ∣ W.invFactor j :=
            (Matrix.not_prime_dvd_invFactor_iff_lt_rank_zmod W 2 j).mpr (hrank ▸ hj)
          have hcop : IsCoprime (W.invFactor j) 2 := ⟨1, -(W.invFactor j / 2), by omega⟩
          rw [show c j = W.invFactor j by simp [c, hj]]
          exact hcop.dvd_of_dvd_mul_left (by simpa [hlast] using hchain)
        · rw [show W.invFactor j = 2 * c j by
            simpa [Nat.le_of_not_lt hj] using hc_eq j, hlast] at hchain
          exact (Int.mul_dvd_mul_iff_left (by norm_num)).mp hchain
      have hc_eq_one (j : Fin n) (hjne : j ≠ j_last) : c j = 1 := by
        have hpair : c j * c j_last ∣ ∏ t : Fin n, c t := by
          rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ c (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩),
            ← mul_assoc]; exact dvd_mul_right _ _
        rcases Int.isUnit_iff.mp (hsq_abs (c j)
          (dvd_trans (mul_dvd_mul_left _ (hj_last_dvd j)) (hprod_c ▸ hpair))) with h | h
        · exact h
        · exact absurd (hc_pos j) (by omega)
      have hc_last : c j_last = (b.natAbs : ℤ) := by
        rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j_last), Finset.prod_eq_one
          fun t ht ↦ hc_eq_one t (Finset.mem_erase.mp ht).1, mul_one] at hprod_c; exact hprod_c
      by_cases hi_r : i < r
      · simpa [hi_r, not_le.mpr hi_r, hc_eq_one ⟨i, hi_lt⟩
          (Fin.ne_of_val_ne (by dsimp [j_last]; omega))] using hc_eq ⟨i, hi_lt⟩
      · have hi_le : r ≤ i := Nat.le_of_not_lt hi_r
        by_cases hi_last : i + 1 < n
        · simpa [hi_r, hi_last, hi_le, hc_eq_one ⟨i, hi_lt⟩
            (Fin.ne_of_val_ne (by dsimp [j_last]; omega))] using hc_eq ⟨i, hi_lt⟩
        · simpa [hi_r, hi_last, hi_le, show (⟨i, hi_lt⟩ : Fin n) = j_last from
            Fin.ext (by dsimp [j_last]; omega), hc_last] using hc_eq ⟨i, hi_lt⟩

/-- Exact formula for `(finSkewWalkMatrix ℤ D)ᵀ.invFactor i`. -/
theorem invFactor_transpose_finSkewWalkMatrix_eq {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D)
    {b : ℤ} (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) (i : ℕ) :
    (finSkewWalkMatrix ℤ D)ᵀ.invFactor i =
      if n ≤ i then 0 else if i < (n + 1) / 2 then 1 else if i + 1 < n then 2
      else 2 * (b.natAbs : ℤ) := by
  rw [Matrix.invFactor_transpose]; exact invFactor_finSkewWalkMatrix_eq hD hdet i

/-- **Smith normal form structure (`lemma:snf-structure`, `root.tex:456-460`)**: for `D ∈ ℱ_n`
with `det W(D) = 2^(n/2) * b`, `rank₂(W(D)) = ⌈n/2⌉` and `W(D)ᵀ` has Smith normal form
`diag(1, ..., 1, 2, ..., 2, 2 |b|)` (with the trailing `2 |b|` entry present for `2 ≤ n`). -/
theorem lemma_snf_structure {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D) {b : ℤ}
    (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) :
    ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank = (n + 1) / 2 ∧
      ∃ U V : GeneralLinearGroup (Fin n) ℤ,
        (U : Matrix (Fin n) (Fin n) ℤ) * (finSkewWalkMatrix ℤ D)ᵀ *
          (V : Matrix (Fin n) (Fin n) ℤ) = diagonal (fun i : Fin n ↦
            if (i : ℕ) < (n + 1) / 2 then (1 : ℤ)
            else if (i : ℕ) + 1 < n then 2 else 2 * (b.natAbs : ℤ)) := by
  refine ⟨rank_finSkewWalkMatrix_zmod_two_eq hD, ?_⟩
  obtain ⟨_, _, hsq⟩ := inFamilyF_fin_unpack hD hdet
  have hdetT : (finSkewWalkMatrix ℤ D)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, hdet]; exact mul_ne_zero (by positivity) hsq.ne_zero
  obtain ⟨U, V, d', hd'_pos, hd'_dvd, hSNF⟩ :=
    Matrix.exists_smith_normal_form_of_det_ne_zero ((finSkewWalkMatrix ℤ D)ᵀ) hdetT
  refine ⟨U, V, ?_⟩
  have hSNF_rect : (U : Matrix (Fin n) (Fin n) ℤ) * (finSkewWalkMatrix ℤ D)ᵀ *
      (V : Matrix (Fin n) (Fin n) ℤ) = Matrix.rectDiagonal n n d' := by
    simpa [Matrix.rectDiagonal_eq_diagonal] using hSNF
  rw [hSNF]; congr 1; ext i
  rw [← Matrix.invFactor_eq_of_rect_smith_normal_form le_rfl le_rfl hd'_pos
    (fun _ _ h ↦ hd'_dvd h) hSNF_rect i, invFactor_transpose_finSkewWalkMatrix_eq hD hdet i]
  simp [not_le.mpr i.isLt]

/-- Two-or-more vertex version of `lemma_snf_structure`, splitting out index `n - 1`. -/
theorem lemma_snf_structure_of_two_le {n : ℕ} (hn : 2 ≤ n) {D : Digraph (Fin n)}
    (hD : InFamilyF D) {b : ℤ} (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) :
    ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod 2))).rank = (n + 1) / 2 ∧
      ∃ U V : GeneralLinearGroup (Fin n) ℤ,
        (U : Matrix (Fin n) (Fin n) ℤ) * (finSkewWalkMatrix ℤ D)ᵀ *
          (V : Matrix (Fin n) (Fin n) ℤ) = diagonal (fun i : Fin n ↦
            if (i : ℕ) < (n + 1) / 2 then (1 : ℤ)
            else if (i : ℕ) < n - 1 then 2 else 2 * (b.natAbs : ℤ)) := by
  obtain ⟨hrank, U, V, hSNF⟩ := lemma_snf_structure hD hdet
  refine ⟨hrank, U, V, ?_⟩; rw [hSNF]; congr 1; ext i
  simp_rw [show (i : ℕ) + 1 < n ↔ (i : ℕ) < n - 1 by omega]

/-- For `2 ≤ n` and `D ∈ ℱ_n` with `det W(D) = 2^(n/2) * b`, `d_n(W(D)) = 2 * |b|`. -/
theorem invFactor_last_eq_two_mul_natAbs {n : ℕ} (hn : 2 ≤ n) {D : Digraph (Fin n)}
    (hD : InFamilyF D) {b : ℤ} (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) :
    (finSkewWalkMatrix ℤ D).invFactor (n - 1) = 2 * (b.natAbs : ℤ) := by
  rw [invFactor_finSkewWalkMatrix_eq hD hdet (n - 1)]
  simp [show ¬ n ≤ n - 1 by omega, show ¬ n - 1 < (n + 1) / 2 by omega,
    show ¬ (n - 1) + 1 < n by omega]

/-- For `2 ≤ n` and `D ∈ ℱ_n`, there exists an odd square-free integer `b` with
`det W(D) = 2^(n/2) * b` and `d_n(W(D)) = 2 * |b|`. -/
theorem invFactor_last_odd_squarefree {n : ℕ} (hn : 2 ≤ n) {D : Digraph (Fin n)}
    (hD : InFamilyF D) :
    ∃ b : ℤ, Odd b ∧ Squarefree b ∧ (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b ∧
      (finSkewWalkMatrix ℤ D).invFactor (n - 1) = 2 * (b.natAbs : ℤ) := by
  rcases (inFamilyF_fin_iff D).mp hD with ⟨_, b, hdet, hodd, hsq⟩
  exact ⟨b, hodd, hsq, hdet, invFactor_last_eq_two_mul_natAbs hn hD hdet⟩

end SNFStructure

/-! ### 4. Oddness of Rational Orthogonal Matrix Levels (`lemma:2-out`) -/

section TwoOut

private lemma zmod2_skewAdj_pow_mulVec {n : ℕ} (D : Digraph (Fin n)) (k : ℕ) (t : Fin n) :
    (skewAdjMatrix (ZMod 2) D ^ k *ᵥ allOnesVec (Fin n) (ZMod 2)) t =
      (Int.castRingHom (ZMod 2)) ((skewAdjMatrix ℤ D ^ k *ᵥ allOnesVec (Fin n) ℤ) t) := by
  have hpow : skewAdjMatrix (ZMod 2) D ^ k =
      (skewAdjMatrix ℤ D ^ k).map (Int.castRingHom (ZMod 2)) := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, skewAdjMatrix_map]
  rw [hpow, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp

private lemma krylov_linearIndependent {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (e : Fin n → K) :
    ∀ k : ℕ, k ≤ (Matrix.of fun i (j : Fin n) ↦ (A ^ (j : ℕ) *ᵥ e) i).rank →
      LinearIndependent K (fun j : Fin k ↦ A ^ (j : ℕ) *ᵥ e)
  | 0, _ => linearIndependent_empty_type
  | k + 1, hk => by
    classical
    let W : Matrix (Fin n) (Fin n) K := Matrix.of fun i (j : Fin n) ↦ (A ^ (j : ℕ) *ᵥ e) i
    have ih := krylov_linearIndependent A e k (Nat.le_of_succ_le hk)
    let f : Fin k → (Fin n → K) := fun j ↦ A ^ (j : ℕ) *ᵥ e
    let V : Submodule K (Fin n → K) := Submodule.span K (Set.range f)
    have hnotmem : A ^ k *ᵥ e ∉ V := by
      intro hmem
      have hmap : Submodule.map A.mulVecLin V ≤ V := by
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]; rintro _ ⟨j, rfl⟩
        change A *ᵥ (A ^ (j : ℕ) *ᵥ e) ∈ V; rw [Matrix.mulVec_mulVec, ← pow_succ']
        by_cases hj : (j : ℕ) + 1 < k
        · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hj⟩, rfl⟩
        · simpa [show (j : ℕ) + 1 = k by omega] using hmem
      have hpow_mem (m : ℕ) : A ^ m *ᵥ e ∈ V := by
        induction m with
        | zero => exact if hk0 : k = 0 then by simpa [hk0] using hmem
            else Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, rfl⟩
        | succ m ihm =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hmap (Submodule.mem_map_of_mem ihm)
      have hrange : LinearMap.range W.mulVecLin ≤ V := by
        rintro _ ⟨x, rfl⟩
        rw [Matrix.mulVecLin_apply, show W *ᵥ x = ∑ j : Fin n, x j • (A ^ (j : ℕ) *ᵥ e) by
          ext i; simp [W, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hpow_mem j)
      have hfin_le : W.rank ≤ k := (Submodule.finrank_mono hrange).trans
        ((finrank_span_le_card (Set.range f)).trans
          (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)))
      change k + 1 ≤ W.rank at hk; omega
    rw [Fintype.linearIndependent_iff]; intro g hg j
    have hg' : (∑ t : Fin k, g t.castSucc • f t) + g (Fin.last k) • (A ^ k *ᵥ e) = 0 := by
      simpa [f, Fin.sum_univ_castSucc] using hg
    have hlast : g (Fin.last k) = 0 := by_contra fun hne ↦ hnotmem (by
      rw [← inv_smul_smul₀ hne (A ^ k *ᵥ e), eq_neg_of_add_eq_zero_right hg', smul_neg]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))))
    have hcast := (Fintype.linearIndependent_iff.mp ih) _ (by simpa [hlast] using hg')
    induction j using Fin.lastCases with | last => exact hlast | cast t => exact hcast t

private lemma four_dvd_dotProduct_sum_of_two_dvd_cross {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → (Fin n → ℤ))
    (hcross : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (2 : ℤ) ∣ f a ⬝ᵥ f b) :
    (4 : ℤ) ∣ ((∑ i ∈ s, f i) ⬝ᵥ (∑ i ∈ s, f i) - ∑ i ∈ s, f i ⬝ᵥ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ihs := ih fun x hx y hy ↦ hcross x (by simp [hx]) y (by simp [hy])
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ f a ⬝ᵥ ∑ i ∈ s, f i := by
      rw [dotProduct_sum]; exact Finset.dvd_sum fun i hi ↦ hcross a
        (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm (∑ i ∈ s, f i) (f a)]
    exact (congrArg ((4 : ℤ) ∣ ·) (by ring)).mpr
      (dvd_add (⟨t, by rw [ht]; ring⟩ : (4 : ℤ) ∣ 2 * (f a ⬝ᵥ ∑ i ∈ s, f i)) ihs)

private def evenParityEquiv (n : ℕ) : Fin (n - n / 2) ⊕ Fin (n / 2) ≃ Fin n where
  toFun | Sum.inl a => ⟨2 * a.1, by omega⟩ | Sum.inr b => ⟨2 * b.1 + 1, by omega⟩
  invFun k :=
    if h : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv
    | Sum.inl a => by simp
    | Sum.inr b => by simp [Fin.ext_iff]; omega
  right_inv k := Fin.ext (by by_cases h : k.1 % 2 = 0 <;> simp [h] <;> omega)

private lemma odd_det_evenParity_block {n : ℕ} {D : Digraph (Fin n)} (hOri : D.IsOriented)
    {b : ℤ} (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) (hodd_b : Odd b) :
    let m := n / 2; let δ := n % 2
    let M := (finSkewWalkMatrix ℤ D)ᵀ * finSkewWalkMatrix ℤ D
    (∀ a i : Fin m, (2 : ℤ) ∣ M ⟨2 * a.1 + δ, by omega⟩ ⟨2 * i.1 + δ, by omega⟩) ∧
      Odd (Matrix.of fun a i : Fin m ↦
        (M ⟨2 * a.1 + δ, by omega⟩ ⟨2 * i.1 + δ, by omega⟩) / 2).det := by
  intro m δ M
  let E : Matrix (Fin (n - m)) (Fin (n - m)) ℤ :=
    Matrix.of fun a i ↦ M (evenParityEquiv n (Sum.inl a)) (evenParityEquiv n (Sum.inl i))
  let O : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun a i ↦ M (evenParityEquiv n (Sum.inr a)) (evenParityEquiv n (Sum.inr i))
  have hO_dvd (a i : Fin m) : (2 : ℤ) ∣ O a i :=
    two_dvd_finSkewWalkMatrix_transpose_mul hOri (by simp [evenParityEquiv]; omega)
  have hE_dvd (a i : Fin (n - m)) (hc : δ = 0 ∨ (a : ℕ) ≠ 0) : (2 : ℤ) ∣ E a i := by
    by_cases hai : (a : ℕ) = 0 ∧ (i : ℕ) = 0
    · have hδ0 : δ = 0 := hc.resolve_right fun h ↦ h hai.1
      change (2 : ℤ) ∣ ((finSkewWalkMatrix ℤ D)ᵀ * finSkewWalkMatrix ℤ D)
        (evenParityEquiv n (Sum.inl a)) (evenParityEquiv n (Sum.inl i))
      rw [finSkewWalkMatrix_transpose_mul_apply hOri]
      have hn : (2 : ℤ) ∣ n := by exact_mod_cast (by omega : 2 ∣ n)
      simpa [evenParityEquiv, hai.1, hai.2, dotProduct] using hn
    · exact two_dvd_finSkewWalkMatrix_transpose_mul hOri (by simp [evenParityEquiv]; omega)
  refine ⟨fun a i ↦ ?_, ?_⟩
  · by_cases hδ0 : δ = 0
    · simpa [M, E, evenParityEquiv, hδ0] using hE_dvd ⟨a.1, by omega⟩ ⟨i.1, by omega⟩ (Or.inl hδ0)
    · simpa [M, O, evenParityEquiv, show δ = 1 by omega] using hO_dvd a i
  · have hG_eq : M.submatrix (evenParityEquiv n) (evenParityEquiv n) =
        Matrix.fromBlocks E 0 0 O := by
      ext (a | a) (i | i) <;> try rfl
      all_goals
        dsimp only [M, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [finSkewWalkMatrix_transpose_mul_apply hOri, allOnesVec_dotProduct_skewAdj_pow_odd hOri
          ⟨a.1 + i.1, by simp [evenParityEquiv]; omega⟩, mul_zero]
    have hEO_det : E.det * O.det = (2 : ℤ) ^ (2 * m) * b ^ 2 := by
      rw [← Matrix.det_fromBlocks_zero₁₂ E 0 O, ← hG_eq,
        show (M.submatrix (evenParityEquiv n) (evenParityEquiv n)).det = M.det from
          Matrix.det_reindex_self (evenParityEquiv n).symm M,
        show M = (finSkewWalkMatrix ℤ D)ᵀ * finSkewWalkMatrix ℤ D from rfl,
        Matrix.det_mul, Matrix.det_transpose, hdet, show 2 * m = m + m by omega, pow_add]; ring
    let O₀ : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a i ↦ O a i / 2
    have hO_det : O.det = (2 : ℤ) ^ m * O₀.det := by
      rw [show O = (2 : ℤ) • O₀ from
          Matrix.ext fun a i ↦ (Int.mul_ediv_cancel' (hO_dvd a i)).symm,
        Matrix.det_smul, Fintype.card_fin]
    have hcancel (A B : ℤ) (h : ((2 : ℤ) ^ m * A) * ((2 : ℤ) ^ m * B) =
        (2 : ℤ) ^ (2 * m) * b ^ 2) : Odd A := by
      have hAB : A * B = b ^ 2 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (2 * m) ≠ 0) (by
        rw [show (2 : ℤ) ^ (2 * m) * (A * B) = ((2 : ℤ) ^ m * A) * ((2 : ℤ) ^ m * B) by
          rw [show 2 * m = m + m by omega, pow_add]; ring, h])
      exact (Int.odd_mul.mp (hAB ▸ hodd_b.pow)).1
    by_cases hδ0 : δ = 0
    · let E₀ : Matrix (Fin (n - m)) (Fin (n - m)) ℤ := Matrix.of fun a i ↦ E a i / 2
      have hnm : n - m = m := by omega
      have hE_det : E.det = (2 : ℤ) ^ m * E₀.det := by
        rw [show E = (2 : ℤ) • E₀ from Matrix.ext fun a i ↦
            (Int.mul_ediv_cancel' (hE_dvd a i (Or.inl hδ0))).symm,
          Matrix.det_smul, Fintype.card_fin, congrArg ((2 : ℤ) ^ ·) hnm]
      rw [show (Matrix.of fun a i : Fin m ↦ (M ⟨2 * a.1 + δ, by omega⟩
          ⟨2 * i.1 + δ, by omega⟩) / 2) = Matrix.reindex (finCongr hnm) (finCongr hnm) E₀ by
          ext a i; simp [E₀, E, evenParityEquiv, hδ0], Matrix.det_reindex_self]
      exact hcancel E₀.det O₀.det (by rw [← hE_det, ← hO_det, hEO_det])
    · obtain ⟨hδ1, hnm⟩ : δ = 1 ∧ n - m = m + 1 := by omega
      let r : Fin (n - m) → ℤ := fun a ↦ if (a : ℕ) = 0 then 1 else 2
      let E₁ : Matrix (Fin (n - m)) (Fin (n - m)) ℤ :=
        Matrix.of fun a i ↦ if (a : ℕ) = 0 then E a i else E a i / 2
      have hE_det : E.det = (2 : ℤ) ^ m * E₁.det := by
        have hE_fac : E = Matrix.diagonal r * E₁ := by
          ext a i; rw [Matrix.diagonal_mul]; by_cases ha0 : (a : ℕ) = 0
          · simp [r, E₁, ha0]
          · simpa [r, E₁, ha0] using (Int.mul_ediv_cancel' (hE_dvd a i (Or.inr ha0))).symm
        rw [hE_fac, Matrix.det_mul, Matrix.det_diagonal, ← (finCongr hnm.symm).prod_comp r,
          Fin.prod_univ_succ]; simp [r]
      rw [show (Matrix.of fun a i : Fin m ↦ (M ⟨2 * a.1 + δ, by omega⟩
          ⟨2 * i.1 + δ, by omega⟩) / 2) = O₀ by ext a i; simp [O₀, O, evenParityEquiv, hδ1]]
      exact hcancel O₀.det E₁.det (by rw [← hO_det, ← hE_det, mul_comm O.det, hEO_det])

private lemma lemma_2_out_fin {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D) : Odd (level Q) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · rw [(level_eq_one_iff_isIntegralMatrix Q).mpr
        ((isIntegralMatrix_def Q).mpr fun i ↦ i.elim0)]; exact odd_one
    · have hQ1 : Q = 1 := by
        have he := mulVec_allOnes_of_mem_gammaSet hQ; ext i j; fin_cases i; fin_cases j
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using congrFun he 0
      rw [hQ1, level_one]; exact odd_one
  · by_contra hnot_odd
    obtain ⟨ℓ₁, hℓ_eq⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
    have hℓ_pos := level_pos Q; have hℓ₁_pos : 0 < ℓ₁ := by omega
    rcases (inFamilyF_fin_iff D).mp hD with ⟨hOri, b, hdet, hodd_b, _⟩
    rcases (mem_gammaSet_iff).mp hQ with ⟨hO, heQ, C, _, hS⟩
    obtain ⟨Mℤ, hMℤ⟩ :=
      (isIntegralMatrix_iff_exists_matrix ((level Q : ℚ) • Q)).mp (isIntegralMatrix_level_smul Q)
    have hnot_all_even : ∃ i₀ j₀ : Fin n, ¬ (2 : ℤ) ∣ Mℤ i₀ j₀ := by
      by_contra hall; push Not at hall
      refine absurd (Nat.le_of_dvd hℓ₁_pos ((level_dvd_iff Q ℓ₁).mpr ?_)) (by omega)
      refine (isIntegralMatrix_def _).mpr fun i j ↦ ⟨Mℤ i j / 2, ?_⟩
      have hE := congrFun (congrFun hMℤ i) j
      rw [Matrix.smul_apply, smul_eq_mul, hℓ_eq, Matrix.map_apply,
        ← Int.mul_ediv_cancel' (hall i j)] at hE
      simp only [Int.coe_castRingHom, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul,
        Int.cast_ofNat] at hE
      rw [Matrix.smul_apply, smul_eq_mul]; linarith
    obtain ⟨i₀, j₀, hi₀j₀⟩ := hnot_all_even
    let Sℤ := skewAdjMatrix ℤ D; let eℤ := allOnesVec (Fin n) ℤ
    let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    let u : Fin n → ℤ := fun i ↦ Mℤ i j₀; let u₂ : Fin n → ZMod 2 := fun i ↦ φ2 (u i)
    have hu₂_ne : u₂ ≠ 0 := fun h0 ↦
      hi₀j₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd (u i₀) 2).mp (congrFun h0 i₀))
    have hSM1 : Sℤ * Mℤ = Mℤ * skewAdjMatrix ℤ C := by
      refine Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) ?_
      have hSQ : skewAdjMatrix ℚ D * Q = Q * skewAdjMatrix ℚ C := by
        rw [← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO, Matrix.one_mul]
      dsimp only; rw [Matrix.map_mul, Matrix.map_mul, skewAdjMatrix_map, skewAdjMatrix_map, ← hMℤ,
        Matrix.mul_smul, Matrix.smul_mul, hSQ]
    have hSM_pow (a : ℕ) : Sℤ ^ a * Mℤ = Mℤ * skewAdjMatrix ℤ C ^ a := by
      induction a with | zero => simp | succ a ih =>
        rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hSM1,
          Matrix.mul_assoc]
    have hMM : Mℤᵀ * Mℤ = ((level Q : ℤ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      refine Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) ?_
      dsimp only; rw [Matrix.map_mul, Matrix.transpose_map, ← hMℤ, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, (Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hO,
        smul_smul]
      ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, sq]
    have hfour_dvd (a : ℕ) : (4 : ℤ) ∣ (Sℤ ^ a *ᵥ u) ⬝ᵥ (Sℤ ^ a *ᵥ u) := by
      have hprod : (Sℤ ^ a * Mℤ)ᵀ * (Sℤ ^ a * Mℤ) =
          ((level Q : ℤ) ^ 2) • ((skewAdjMatrix ℤ C ^ a)ᵀ * skewAdjMatrix ℤ C ^ a) := by
        rw [hSM_pow a, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mℤᵀ, hMM,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
      have hentry := congrFun (congrFun hprod j₀) j₀
      rw [show ((Sℤ ^ a * Mℤ)ᵀ * (Sℤ ^ a * Mℤ)) j₀ j₀ = (Sℤ ^ a *ᵥ u) ⬝ᵥ (Sℤ ^ a *ᵥ u) by
        rw [Matrix.mul_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, u], Matrix.smul_apply, smul_eq_mul]
        at hentry
      exact hentry ▸ dvd_mul_of_dvd_left ⟨(ℓ₁ : ℤ) ^ 2, by
        rw [show (level Q : ℤ) = 2 * (ℓ₁ : ℤ) by exact_mod_cast hℓ_eq]; ring⟩ _
    let W := finSkewWalkMatrix ℤ D; let W₂ := W.map φ2
    have hW_rel : Wᵀ * Mℤ = (level Q : ℤ) • (finSkewWalkMatrix ℤ C)ᵀ := by
      refine Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) ?_
      have hWQ := congrArg Matrix.transpose (finSkewWalkMatrix_eq_transpose_mul hO hS heQ)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hWQ
      dsimp only; rw [Matrix.map_mul, Matrix.transpose_map, finSkewWalkMatrix_map, ← hMℤ,
        Matrix.mul_smul, ← hWQ, ← finSkewWalkMatrix_map (Int.castRingHom ℚ) C]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Matrix.transpose_apply, map_mul, map_natCast]
    have hu₂_ker : u₂ ∈ LinearMap.ker (W₂ᵀ).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext j; rw [Pi.zero_apply, Matrix.mulVec]
      have hℓ0 : φ2 (level Q : ℤ) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨(ℓ₁ : ℤ), by exact_mod_cast hℓ_eq⟩
      rw [show ((W₂ᵀ) j ⬝ᵥ u₂) = φ2 ((Wᵀ * Mℤ) j j₀) by
        simp [dotProduct, Matrix.mul_apply, W₂, u₂, u],
        hW_rel, Matrix.smul_apply, smul_eq_mul, map_mul, hℓ0, zero_mul]
    let m := n / 2; let δ := n % 2
    let S₂ := skewAdjMatrix (ZMod 2) D; let e₂ := allOnesVec (Fin n) (ZMod 2)
    let f₂ : Fin m → (Fin n → ZMod 2) := fun i ↦ S₂ ^ ((i : ℕ) + δ) *ᵥ e₂
    have hW₂_eq : W₂ = Matrix.of fun i (j : Fin n) ↦ ((S₂ ^ (j : ℕ)) *ᵥ e₂) i := by
      ext i j; simp [W₂, W, S₂, e₂, finSkewWalkMatrix_map, finSkewWalkMatrix_apply]
    have hf₂_lin : LinearIndependent (ZMod 2) f₂ :=
      (krylov_linearIndependent S₂ e₂ (m + δ) (by
        rw [← hW₂_eq, rank_finSkewWalkMatrix_zmod_two_eq hD]; omega)).comp
        (fun i : Fin m ↦ ⟨(i : ℕ) + δ, by omega⟩)
        (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    let V₂ : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range f₂)
    have hV₂_le : V₂ ≤ LinearMap.ker (W₂ᵀ).mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext j; rw [Pi.zero_apply, Matrix.mulVec]
      have hdot_eq : ((W₂ᵀ) j ⬝ᵥ f₂ i) =
          φ2 ((Sℤ ^ (j : ℕ) *ᵥ eℤ) ⬝ᵥ (Sℤ ^ ((i : ℕ) + δ) *ᵥ eℤ)) := by
        rw [dotProduct, dotProduct, map_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [W₂, W, Matrix.transpose_apply, Matrix.map_apply, finSkewWalkMatrix_apply,
          map_mul]
        rw [show f₂ i t = φ2 ((Sℤ ^ ((i : ℕ) + δ) *ᵥ eℤ) t) from
          zmod2_skewAdj_pow_mulVec D ((i : ℕ) + δ) t]
      have hk_even : (2 : ℤ) ∣ eℤ ⬝ᵥ (Sℤ ^ ((j : ℕ) + ((i : ℕ) + δ)) *ᵥ eℤ) := by
        by_cases hzero : (j : ℕ) + ((i : ℕ) + δ) = 0
        · rw [hzero, pow_zero, Matrix.one_mulVec,
            show eℤ ⬝ᵥ eℤ = (n : ℤ) by simp [eℤ, dotProduct]]
          exact_mod_cast (by omega : 2 ∣ n)
        · exact two_dvd_allOnesVec_dotProduct_skewAdj_pow hOri (Nat.pos_of_ne_zero hzero)
      rw [hdot_eq, skewAdj_pow_mulVec_dotProduct_skewAdj_pow_mulVec hOri]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_mul_of_dvd_right hk_even _)
    have hV₂_eq : V₂ = LinearMap.ker (W₂ᵀ).mulVecLin := by
      have hker := (W₂ᵀ).mulVecLin.finrank_range_add_finrank_ker
      change W₂ᵀ.rank + _ = Module.finrank (ZMod 2) (Fin n → ZMod 2) at hker
      rw [Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        rank_finSkewWalkMatrix_zmod_two_eq hD] at hker
      exact Submodule.eq_of_le_of_finrank_eq hV₂_le
        (by rw [finrank_span_eq_card hf₂_lin, Fintype.card_fin]; omega)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp (hV₂_eq ▸ hu₂_ker)
    have hc_ne : c ≠ 0 := fun h0 ↦ hu₂_ne (by simpa [h0] using hc.symm)
    let cℤ : Fin m → ℤ := fun i ↦ ((c i).val : ℤ)
    let v : Fin n → ℤ := ∑ i : Fin m, cℤ i • (Sℤ ^ ((i : ℕ) + δ) *ᵥ eℤ)
    have huv_dvd (t : Fin n) : (2 : ℤ) ∣ u t - v t := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd (u t - v t) 2).mp ?_
      change φ2 (u t - v t) = 0
      rw [map_sub, show φ2 (u t) = u₂ t from rfl, ← congrFun hc t, sub_eq_zero]
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show φ2 ((Sℤ ^ ((i : ℕ) + δ) *ᵥ eℤ) t) = f₂ i t from
        (zmod2_skewAdj_pow_mulVec D ((i : ℕ) + δ) t).symm,
        show φ2 (cℤ i) = c i by simp [φ2, cℤ], mul_comm]
    obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, u = v + (2 : ℤ) • w := ⟨fun t ↦ (u t - v t) / 2,
      funext fun t ↦ by have := Int.mul_ediv_cancel' (huv_dvd t); simp; omega⟩
    have hfour_v (a : ℕ) : (4 : ℤ) ∣ (Sℤ ^ a *ᵥ v) ⬝ᵥ (Sℤ ^ a *ᵥ v) := by
      have hdot_exp : (Sℤ ^ a *ᵥ u) ⬝ᵥ (Sℤ ^ a *ᵥ u) = (Sℤ ^ a *ᵥ v) ⬝ᵥ (Sℤ ^ a *ᵥ v) +
          4 * ((Sℤ ^ a *ᵥ v) ⬝ᵥ (Sℤ ^ a *ᵥ w) + (Sℤ ^ a *ᵥ w) ⬝ᵥ (Sℤ ^ a *ᵥ w)) := by
        rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm (Sℤ ^ a *ᵥ w) (Sℤ ^ a *ᵥ v)]; ring
      exact (Int.dvd_add_left ⟨_, rfl⟩).mp (hdot_exp ▸ hfour_dvd a)
    obtain ⟨hM_even, hB₀_odd⟩ := odd_det_evenParity_block hOri hdet hodd_b
    let M := Wᵀ * W
    let B₀ : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun a i ↦ (M ⟨2 * a.1 + δ, by omega⟩ ⟨2 * i.1 + δ, by omega⟩) / 2
    have hB₀_mulVec : (B₀.map φ2) *ᵥ c = 0 := by
      ext a; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
      let fa : Fin m → (Fin n → ℤ) := fun i ↦ cℤ i • (Sℤ ^ ((a : ℕ) + (i : ℕ) + δ) *ᵥ eℤ)
      have hSv : Sℤ ^ (a : ℕ) *ᵥ v = ∑ i : Fin m, fa i := by simp only [v, fa,
        Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add, add_assoc]
      have hcross : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → (2 : ℤ) ∣ fa i ⬝ᵥ fa j := by
        intro i _ j _ hij; simp only [fa, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [skewAdj_pow_mulVec_dotProduct_skewAdj_pow_mulVec hOri]
        iterate 3 apply dvd_mul_of_dvd_right
        exact two_dvd_allOnesVec_dotProduct_skewAdj_pow hOri (by simp [Fin.ext_iff] at hij; omega)
      have h4_diag : (4 : ℤ) ∣ ∑ i : Fin m, fa i ⬝ᵥ fa i := by
        have h1 := four_dvd_dotProduct_sum_of_two_dvd_cross Finset.univ fa hcross
        have h2 : (4 : ℤ) ∣ (∑ i : Fin m, fa i) ⬝ᵥ (∑ i : Fin m, fa i) := by
          rw [← hSv]; exact hfour_v a
        simpa [sub_sub_cancel] using dvd_sub h2 h1
      have hdiag_eq (i : Fin m) :
          fa i ⬝ᵥ fa i = 2 * (cℤ i * (-1 : ℤ) ^ ((a : ℕ) + (i : ℕ)) * B₀ a i) := by
        have hc2 : cℤ i * cℤ i = cℤ i := by
          have := ZMod.val_lt (c i); change ((c i).val : ℤ) * ((c i).val : ℤ) = ((c i).val : ℤ)
          rcases (by omega : (c i).val = 0 ∨ (c i).val = 1) with h | h <;> simp [h]
        have hM_e : (-1 : ℤ) ^ δ * (eℤ ⬝ᵥ (Sℤ ^ (((a : ℕ) + (i : ℕ) + δ) +
            ((a : ℕ) + (i : ℕ) + δ)) *ᵥ eℤ)) = 2 * B₀ a i := by
          rw [show 2 * B₀ a i = M ⟨2 * a.1 + δ, by omega⟩ ⟨2 * i.1 + δ, by omega⟩ from
              Int.mul_ediv_cancel' (hM_even a i), show M = Wᵀ * W from rfl,
            finSkewWalkMatrix_transpose_mul_apply hOri, show (-1 : ℤ) ^ (2 * a.1 + δ) =
              (-1 : ℤ) ^ δ by rw [pow_add, pow_mul]; norm_num,
            show (2 * a.1 + δ) + (2 * i.1 + δ) = ((a : ℕ) + (i : ℕ) + δ) +
              ((a : ℕ) + (i : ℕ) + δ) by omega]
        simp only [fa, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← mul_assoc, hc2, skewAdj_pow_mulVec_dotProduct_skewAdj_pow_mulVec hOri,
          pow_add _ ((a : ℕ) + (i : ℕ)) δ, mul_assoc (cℤ i),
          mul_assoc ((-1 : ℤ) ^ ((a : ℕ) + _)), hM_e]; ring
      obtain ⟨t, ht⟩ : (4 : ℤ) ∣ 2 * ∑ i : Fin m,
          cℤ i * (-1 : ℤ) ^ ((a : ℕ) + (i : ℕ)) * B₀ a i := by
        rw [Finset.mul_sum]; simpa [hdiag_eq] using h4_diag
      have hz : φ2 (∑ i : Fin m, cℤ i * (-1 : ℤ) ^ ((a : ℕ) + (i : ℕ)) * B₀ a i) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨t, by omega⟩
      rw [map_sum] at hz; rw [← hz]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.map_apply, map_mul, map_mul, show φ2 (cℤ i) = c i by simp [φ2, cℤ], map_pow,
        show φ2 (-1 : ℤ) = 1 from by decide, one_pow, mul_one, mul_comm]
    refine (?_ : (B₀.map φ2).det ≠ 0) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hB₀_mulVec⟩)
    have hodd' : Odd B₀.det := hB₀_odd
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; intro h0
    obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    obtain ⟨t, ht⟩ := hodd'; omega

/-- **Odd-level exclusion (`lemma:2-out`, `root.tex:462-465`)**: for any oriented graph `D ∈ ℱ_n`
on an arbitrary finite vertex type `V`, every `Q ∈ Γ(D)` has odd level `ℓ(Q)`. -/
theorem lemma_2_out {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hD : InFamilyF D)
    {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) : Odd (level Q) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V; let n : ℕ := Fintype.card V
  let D' : Digraph (Fin n) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
  let φ : D.Iso D' := ⟨e, fun {_ _} ↦ by simp [D', e.symm_apply_apply]⟩
  let Q' : Matrix (Fin n) (Fin n) ℚ := Matrix.reindex e e Q
  have hrmul (A B : Matrix V V ℚ) :
      Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)).symm
  have hQ'_mem : Q' ∈ gammaSet D' := by
    rcases (mem_gammaSet_iff).mp hQ with ⟨hO, heQ, C, hC, hS⟩
    refine (mem_gammaSet_iff).mpr ⟨?_, ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff, show Q'ᵀ = Matrix.reindex e e Qᵀ from rfl, ← hrmul,
        (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO]
      ext i j; simp [Matrix.one_apply, e.symm.apply_eq_iff_eq]
    · ext i; rw [show allOnesVec (Fin n) ℚ i = allOnesVec V ℚ (e.symm i) by
        simp [allOnesVec_apply], ← congrFun heQ (e.symm i)]
      simpa [Q', Matrix.mulVec, dotProduct, allOnesVec_apply] using
        e.symm.sum_comp fun k ↦ Q (e.symm i) k * 1
    · let C' : Digraph (Fin n) := ⟨fun i j ↦ C.Adj (e.symm i) (e.symm j)⟩
      let ψ : C.Iso C' := ⟨e, fun {_ _} ↦ by simp [C', e.symm_apply_apply]⟩
      refine ⟨C', ψ.isOriented_iff.mp hC, ?_⟩
      rw [← skewAdjMatrix_reindex ℚ φ, ← skewAdjMatrix_reindex ℚ ψ, ← hS, hrmul, hrmul]; rfl
  have hlev : level Q' = level Q := by
    have heqv (m : ℕ) : IsIntegralMatrix ((m : ℚ) • Q') ↔ IsIntegralMatrix ((m : ℚ) • Q) := by
      simp only [isIntegralMatrix_def, Matrix.smul_apply, Q', Matrix.reindex_apply,
        Matrix.submatrix_apply]
      exact ⟨fun h i j ↦ by simpa using h (e i) (e j), fun h i j ↦ h (e.symm i) (e.symm j)⟩
    exact Nat.dvd_antisymm
      ((level_dvd_iff Q' _).mpr ((heqv _).mpr (isIntegralMatrix_level_smul Q)))
      ((level_dvd_iff Q _).mpr ((heqv _).mp (isIntegralMatrix_level_smul Q')))
  rw [← hlev]; exact lemma_2_out_fin ((Iso.inFamilyF_iff φ).mp hD) hQ'_mem

end TwoOut

end Papers.arxiv_2504_17278
