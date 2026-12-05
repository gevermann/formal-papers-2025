module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Robert Weismantel, "A
   Threshold Number for the Shortest Vector Problem in the Infinity Norm", arXiv:2508.02249
   (v4), https://arxiv.org/abs/2508.02249v4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2508_02249.Defs
public import Papers.arxiv_2508_02249.SubdeterminantsAndGroup

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Camion Bases, Bland–Cho Extreme Points, and $\Delta$-Modular Camion Basis Existence

Formalization of Proposition `\label{prop_bland_cho}`, Camion basis existence
(`exists_camionBasis_of_fullColRank`), and Lemma `\label{lemma_camion_property}` from
`shortest_vector.tex` (`arXiv:2508.02249v4`, lines 134–166 and
278–348), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Row-order embeddings and determinant invariance under row bijections -/

private lemma injective_orderIsoOfFin_val {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) :
    Function.Injective (fun t : Fin n ↦ (I.orderIsoOfFin hI t).1) :=
  fun _ _ h ↦ (I.orderIsoOfFin hI).injective (Subtype.ext h)

private lemma image_univ_orderIsoOfFin {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) :
    Finset.univ.image (fun t : Fin n ↦ (I.orderIsoOfFin hI t).1) = I := by
  ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (I.orderIsoOfFin hI t).2, fun hi ↦
    ⟨(I.orderIsoOfFin hI).symm ⟨i, hi⟩,
      congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)⟩⟩

private lemma injective_of_det_submatrix_ne_zero {m n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin m) (Fin n) R} {r : Fin n → Fin m}
    (hdet : (A.submatrix r id).det ≠ 0) : Function.Injective r := fun _ _ hab ↦
  by_contra fun hne ↦ hdet (Matrix.det_zero_of_row_eq hne (by ext j; simp [hab]))

private lemma abs_det_submatrix_eq_of_bijOn {m n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix (Fin m) (Fin n) R) (r₁ r₂ : Fin n → Fin m)
    (hr₁ : Function.Injective r₁) (hr₂ : Function.Injective r₂)
    (him : Finset.univ.image r₁ = Finset.univ.image r₂) :
    |(A.submatrix r₁ id).det| = |(A.submatrix r₂ id).det| := by
  let e₁ : Fin n ≃ (Finset.univ.image r₁) := Equiv.ofBijective
    (fun i ↦ ⟨r₁ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hr₁ (Subtype.ext_iff.mp h), fun ⟨_, hx⟩ ↦
      let ⟨a, _, ha⟩ := Finset.mem_image.mp hx; ⟨a, Subtype.ext ha⟩⟩
  let e₂ : Fin n ≃ (Finset.univ.image r₁) := Equiv.ofBijective
    (fun i ↦ ⟨r₂ i, him ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hr₂ (Subtype.ext_iff.mp h), fun ⟨_, hx⟩ ↦
      let ⟨a, _, ha⟩ := Finset.mem_image.mp (him.symm ▸ hx); ⟨a, Subtype.ext ha⟩⟩
  rw [show A.submatrix r₁ id =
      (A.submatrix r₂ id).submatrix (e₁.trans e₂.symm) (Equiv.refl (Fin n)) from by
    ext i j; exact congrArg (A · j) (congrArg Subtype.val (e₂.apply_symm_apply (e₁ i))).symm]
  exact Matrix.abs_det_submatrix_equiv_equiv (e₁.trans e₂.symm) (Equiv.refl (Fin n)) _

private lemma natAbs_det_submatrix_eq_of_bijOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r₁ r₂ : Fin n → Fin m) (hr₁ : Function.Injective r₁) (hr₂ : Function.Injective r₂)
    (him : Finset.univ.image r₁ = Finset.univ.image r₂) :
    (A.submatrix r₁ id).det.natAbs = (A.submatrix r₂ id).det.natAbs :=
  Int.ofNat.inj (by simpa [Int.natCast_natAbs] using
    abs_det_submatrix_eq_of_bijOn A r₁ r₂ hr₁ hr₂ him)

private lemma card_erase_insert_eq {m n : ℕ} {I : Finset (Fin m)} (hI : I.card = n)
    (p : Fin n) {k : Fin m} (hk : k ∉ I) :
    (insert k (I.erase (I.orderIsoOfFin hI p).1)).card = n := by
  rw [Finset.card_insert_of_notMem fun h ↦ hk (Finset.mem_of_mem_erase h),
    Finset.card_erase_of_mem (I.orderIsoOfFin hI p).2, hI]
  have := p.isLt; omega

private lemma injective_update_orderIsoOfFin {m n : ℕ} {I : Finset (Fin m)} (hI : I.card = n)
    (p : Fin n) {k : Fin m} (hk : k ∉ I) :
    Function.Injective (Function.update (fun t ↦ (I.orderIsoOfFin hI t).1) p k) := by
  intro a b hab; by_cases ha : a = p <;> by_cases hb : b = p
  · exact ha.trans hb.symm
  · subst ha; simp only [Function.update_self, Function.update_of_ne hb] at hab
    exact absurd (hab ▸ (I.orderIsoOfFin hI b).2) hk
  · subst hb; simp only [Function.update_of_ne ha, Function.update_self] at hab
    exact absurd (hab.symm ▸ (I.orderIsoOfFin hI a).2) hk
  · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact injective_orderIsoOfFin_val I hI hab

private lemma image_update_orderIsoOfFin {m n : ℕ} {I : Finset (Fin m)} (hI : I.card = n)
    (p : Fin n) (k : Fin m) :
    Finset.univ.image (Function.update (fun t ↦ (I.orderIsoOfFin hI t).1) p k) =
      insert k (I.erase (I.orderIsoOfFin hI p).1) := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_erase]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, ?_⟩
  · by_cases htp : t = p
    · subst htp; exact Or.inl (by simpa using ht.symm)
    · rw [Function.update_of_ne htp] at ht
      exact Or.inr ⟨fun heq ↦ htp (injective_orderIsoOfFin_val I hI (ht.trans heq)),
        ht ▸ (I.orderIsoOfFin hI t).2⟩
  · rintro (rfl | ⟨hne, hxI⟩)
    · exact ⟨p, Function.update_self p _ _⟩
    · have hval : (I.orderIsoOfFin hI ((I.orderIsoOfFin hI).symm ⟨x, hxI⟩)).1 = x :=
        congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨x, hxI⟩)
      exact ⟨(I.orderIsoOfFin hI).symm ⟨x, hxI⟩,
        by rw [Function.update_of_ne (fun heq ↦ hne (by rw [← hval, heq])), hval]⟩

private lemma abs_det_erase_insert_eq {m n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix (Fin m) (Fin n) R) {I : Finset (Fin m)} (hI : I.card = n)
    (j : Fin n) {k : Fin m} (hk : k ∉ I) :
    |(A.submatrix (fun t ↦ ((insert k (I.erase (I.orderIsoOfFin hI j).1)).orderIsoOfFin
        (card_erase_insert_eq hI j hk) t).1) id).det| =
      |(A.submatrix (Function.update (fun t ↦ (I.orderIsoOfFin hI t).1) j k) id).det| :=
  abs_det_submatrix_eq_of_bijOn A _ _
    (injective_orderIsoOfFin_val _ (card_erase_insert_eq hI j hk))
    (injective_update_orderIsoOfFin hI j hk)
    ((image_univ_orderIsoOfFin _ _).trans (image_update_orderIsoOfFin hI j k).symm)

private lemma notMem_of_mul_inv_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {I : Finset (Fin m)} (hI : I.card = n)
    (hdet : (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det ≠ 0)
    {k : Fin m} {p q : Fin n} (hpq : p ≠ q)
    (hp : (A * (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)⁻¹) k p ≠ 0)
    (hq : (A * (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)⁻¹) k q ≠ 0) : k ∉ I := by
  intro hkI; let rI : Fin n → Fin m := fun t ↦ (I.orderIsoOfFin hI t).1
  let B := A.submatrix rI id; let r := (I.orderIsoOfFin hI).symm ⟨k, hkI⟩
  have hr_eq : rI r = k := congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨k, hkI⟩)
  have hentry : ∀ c : Fin n, (A * B⁻¹) k c = if r = c then 1 else 0 := fun c ↦ by
    rw [← hr_eq, show (A * B⁻¹) (rI r) c = (B * B⁻¹) r c by simp [B, Matrix.mul_apply],
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
  have hrow : ∀ c : Fin n, (A * B⁻¹) k c ≠ 0 → r = c := fun c hc ↦
    by_contra fun hne ↦ hc (by rw [hentry c, ite_eq_right_iff.mpr fun h ↦ absurd h hne])
  exact hpq ((hrow p hp).symm.trans (hrow q hq))

/-! ### Basis families $\mathcal{B}$ and $\mathcal{B}_\Delta$ -/

/-- The finite family $\mathcal{B} = \{I \subseteq [m] : |I| = n \land \det A_I \ne 0\}$ of
full-rank $n$-row basis index sets of `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def fullRankBasisSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Finset (Finset (Fin m)) :=
  @Finset.filter (Finset (Fin m))
    (fun I ↦ ∃ hI : I.card = n, (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det ≠ 0)
    (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard n)

/-- Definitional unfolding of `fullRankBasisSet`. -/
lemma fullRankBasisSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fullRankBasisSet A = @Finset.filter (Finset (Fin m)) (fun I ↦
      ∃ hI : I.card = n, (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det ≠ 0)
      (Classical.decPred _) ((Finset.univ : Finset (Fin m)).powersetCard n) := by rfl

/-- Membership characterization for `fullRankBasisSet`. -/
@[simp]
lemma mem_fullRankBasisSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin m)} :
    I ∈ fullRankBasisSet A ↔
      ∃ hI : I.card = n, (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det ≠ 0 := by
  simp only [fullRankBasisSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩

/-- If `A : Matrix (Fin m) (Fin n) ℝ` has full column rank `A.rank = n`, then
`fullRankBasisSet A` is nonempty. -/
theorem fullRankBasisSet_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = n) :
    (fullRankBasisSet A).Nonempty := by
  have hinj_mv : Function.Injective A.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]; exact hA
  have hli_col : LinearIndependent ℝ A.col := Fintype.linearIndependent_iff.mpr fun g hg i ↦
    congrFun (hinj_mv ((by
      ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg r :
      A *ᵥ g = 0).trans (Matrix.mulVec_zero A).symm)) i
  obtain ⟨e, he⟩ :=
    (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero (A := Aᵀ)).mp hli_col
  have hdet : (A.submatrix e id).det ≠ 0 := by
    rwa [show (A.submatrix e id).det = (Aᵀ.submatrix id e).det from
      by rw [← Matrix.det_transpose]; rfl]
  have hr_inj : Function.Injective e := injective_of_det_submatrix_ne_zero hdet
  have hI : (Finset.univ.image e).card = n := by
    rw [Finset.card_image_of_injective Finset.univ hr_inj, Finset.card_fin]
  refine ⟨Finset.univ.image e, mem_fullRankBasisSet_iff.mpr ⟨hI, fun h0 ↦ ?_⟩⟩
  have habs := abs_det_submatrix_eq_of_bijOn A _ e (injective_orderIsoOfFin_val _ hI) hr_inj
    (image_univ_orderIsoOfFin _ hI)
  rw [h0, abs_zero] at habs; exact hdet (abs_eq_zero.mp habs.symm)

/-- The finite family $\mathcal{B}_\Delta = \{I \subseteq [m] : |I| = n \land |\det A_I| = \Delta\}$
of $n$-row subsets attaining determinant $\Delta$ in absolute value. -/
def deltaBasisSet {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard n).filter fun I ↦
    if hI : I.card = n then
      (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det.natAbs = Δ
    else False

/-- Definitional unfolding of `deltaBasisSet`. -/
lemma deltaBasisSet_def {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    deltaBasisSet Δ A = ((Finset.univ : Finset (Fin m)).powersetCard n).filter fun I ↦
      if hI : I.card = n then
        (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det.natAbs = Δ else False := by
  rfl

/-- Membership characterization for `deltaBasisSet`. -/
@[simp]
lemma mem_deltaBasisSet_iff {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {I : Finset (Fin m)} :
    I ∈ deltaBasisSet Δ A ↔
      ∃ hI : I.card = n, (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det.natAbs = Δ := by
  simp only [deltaBasisSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  exact ⟨fun ⟨hI, h⟩ ↦ ⟨hI, by simpa [hI] using h⟩, fun ⟨hI, h⟩ ↦ ⟨hI, by simpa [hI] using h⟩⟩

/-- If `A` is `Δ`-modular, then `deltaBasisSet Δ A` is nonempty. -/
theorem deltaBasisSet_nonempty {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) : (deltaBasisSet Δ A).Nonempty := by
  obtain ⟨r, hr⟩ := (isDeltaModular_iff.mp hA).2.2
  have hr_inj : Function.Injective r := injective_of_det_submatrix_ne_zero fun h0 ↦
    Nat.ne_of_lt hA.one_le (by rwa [h0, Int.natAbs_zero] at hr)
  have hI : (Finset.univ.image r).card = n := by
    rw [Finset.card_image_of_injective Finset.univ hr_inj, Finset.card_fin]
  refine ⟨Finset.univ.image r, mem_deltaBasisSet_iff.mpr ⟨hI, ?_⟩⟩
  rw [natAbs_det_submatrix_eq_of_bijOn A _ r (injective_orderIsoOfFin_val _ hI) hr_inj
    (image_univ_orderIsoOfFin _ hI), hr]

/-- Whenever `1 ≤ Δ`, every basis in `deltaBasisSet Δ A` belongs to `fullRankBasisSet` of `A` cast
to `ℝ`. -/
theorem deltaBasisSet_subset_fullRankBasisSet {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hΔ : 1 ≤ Δ) :
    deltaBasisSet Δ A ⊆ fullRankBasisSet (A.map (Int.cast : ℤ → ℝ)) := by
  intro I hI_mem; obtain ⟨hI, hdet_abs⟩ := mem_deltaBasisSet_iff.mp hI_mem
  refine mem_fullRankBasisSet_iff.mpr ⟨hI, ?_⟩
  have hsub : (A.map (Int.cast : ℤ → ℝ)).submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id =
      (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).map (Int.castRingHom ℝ) := rfl
  rw [hsub, show ((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).map
    (Int.castRingHom ℝ)).det = ((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id).det : ℝ)
    from ((Int.castRingHom ℝ).map_det _).symm]
  exact Int.cast_ne_zero.mpr fun h0 ↦ by rw [h0, Int.natAbs_zero] at hdet_abs; omega

/-! ### General position and dual basis vectors $y^I$ -/

/-- A vector `v : Fin n → ℝ` is in general position for `A` and a basis family `ℱ` if every
coordinate of `((A_I)ᵀ)⁻¹ *ᵥ v` is nonzero for every `I ∈ ℱ`. -/
def InGeneralPosition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ℱ : Finset (Finset (Fin m))) (v : Fin n → ℝ) : Prop :=
  ∀ (I : Finset (Fin m)) (hI : I.card = n), I ∈ ℱ →
    ∀ j : Fin n, (((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)ᵀ)⁻¹ *ᵥ v) j ≠ 0

/-- Definitional unfolding of `InGeneralPosition`. -/
lemma inGeneralPosition_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ℱ : Finset (Finset (Fin m))) (v : Fin n → ℝ) :
    InGeneralPosition A ℱ v =
      (∀ (I : Finset (Fin m)) (hI : I.card = n), I ∈ ℱ →
        ∀ j : Fin n, (((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)ᵀ)⁻¹ *ᵥ v) j ≠ 0) := by
  rfl

/-- Unfolding equivalence for `InGeneralPosition`. -/
@[simp]
lemma inGeneralPosition_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ℱ : Finset (Finset (Fin m))} {v : Fin n → ℝ} :
    InGeneralPosition A ℱ v ↔
      ∀ (I : Finset (Fin m)) (hI : I.card = n), I ∈ ℱ →
        ∀ j : Fin n, (((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)ᵀ)⁻¹ *ᵥ v) j ≠ 0 :=
  Iff.rfl

/-- The dual basic vector $y^I \in \mathbb{R}^m$ satisfying $y^I_{i_j} = (A_I^{-\top} v)_j$ for
$i_j \in I$ and $y^I_i = 0$ for $i \notin I$ (or if $|I| \ne n$). -/
noncomputable def dualBasisVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (I : Finset (Fin m)) : Fin m → ℝ := fun i ↦
  if h : I.card = n ∧ i ∈ I then
    (((A.submatrix (fun t ↦ (I.orderIsoOfFin h.1 t).1) id)ᵀ)⁻¹ *ᵥ v)
      ((I.orderIsoOfFin h.1).symm ⟨i, h.2⟩)
  else 0

/-- Definitional unfolding of `dualBasisVec`. -/
lemma dualBasisVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (I : Finset (Fin m)) : dualBasisVec A v I = fun i ↦ if h : I.card = n ∧ i ∈ I then
      (((A.submatrix (fun t ↦ (I.orderIsoOfFin h.1 t).1) id)ᵀ)⁻¹ *ᵥ v)
        ((I.orderIsoOfFin h.1).symm ⟨i, h.2⟩) else 0 := by rfl

/-- Evaluation of `dualBasisVec A v I` at a row index `i ∈ I` when `I.card = n`. -/
@[simp]
lemma dualBasisVec_apply_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    {I : Finset (Fin m)} (hI : I.card = n) {i : Fin m} (hi : i ∈ I) :
    dualBasisVec A v I i =
      (((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)ᵀ)⁻¹ *ᵥ v)
        ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) := by
  simp [dualBasisVec, hI, hi]

/-- Evaluation of `dualBasisVec A v I` outside `I` is `0`. -/
@[simp]
lemma dualBasisVec_apply_notMem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I) :
    dualBasisVec A v I i = 0 := by simp [dualBasisVec, hi]

private lemma dualBasisVec_apply_orderIso {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    {I : Finset (Fin m)} (hI : I.card = n) (j : Fin n) :
    dualBasisVec A v I (I.orderIsoOfFin hI j).1 =
      (((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)ᵀ)⁻¹ *ᵥ v) j := by
  rw [dualBasisVec_apply_mem A v hI (I.orderIsoOfFin hI j).2]
  exact congrArg _ ((I.orderIsoOfFin hI).symm_apply_apply j)

private lemma sum_finset_eq_sum_orderIso {m n : ℕ} {I : Finset (Fin m)} (hI : I.card = n)
    (f : Fin m → ℝ) : ∑ i ∈ I, f i = ∑ t : Fin n, f (I.orderIsoOfFin hI t).1 :=
  Finset.sum_bij (fun (i : Fin m) (hi : i ∈ I) ↦ (I.orderIsoOfFin hI).symm ⟨i, hi⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp ((I.orderIsoOfFin hI).symm.injective h))
    (fun t _ ↦ ⟨(I.orderIsoOfFin hI t).1, (I.orderIsoOfFin hI t).2,
      (I.orderIsoOfFin hI).symm_apply_apply t⟩)
    (fun i hi ↦ by rw [congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)])

private lemma transpose_mulVec_eq_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {I : Finset (Fin m)} (hI : I.card = n) {y : Fin m → ℝ} (hzero : ∀ i : Fin m, i ∉ I → y i = 0) :
    Aᵀ *ᵥ y = (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)ᵀ *ᵥ
      fun t ↦ y (I.orderIsoOfFin hI t).1 := by
  ext j; simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Matrix.submatrix_apply,
    id_eq]
  rw [(Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hzero i hi]).symm]
  exact sum_finset_eq_sum_orderIso hI (fun i ↦ A i j * y i)

/-- If `I ∈ fullRankBasisSet A`, then `dualBasisVec A v I` solves `Aᵀ *ᵥ y = v`. -/
theorem transpose_mulVec_dualBasisVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (v : Fin n → ℝ) {I : Finset (Fin m)} (hI : I ∈ fullRankBasisSet A) :
    Aᵀ *ᵥ dualBasisVec A v I = v := by
  obtain ⟨hIn, hdet⟩ := mem_fullRankBasisSet_iff.mp hI
  rw [transpose_mulVec_eq_submatrix A hIn (fun i hi ↦ dualBasisVec_apply_notMem A v hi),
    show (fun t ↦ dualBasisVec A v I (I.orderIsoOfFin hIn t).1) =
      ((A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id)ᵀ)⁻¹ *ᵥ v from
      funext (dualBasisVec_apply_orderIso A v hIn), Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

/-- Uniqueness of `dualBasisVec`: if `I ∈ fullRankBasisSet A`, `Aᵀ *ᵥ y = v`, and `y` vanishes
outside `I`, then `y = dualBasisVec A v I`. -/
theorem eq_dualBasisVec_of_transpose_mulVec_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : Fin n → ℝ} {I : Finset (Fin m)} (hI : I ∈ fullRankBasisSet A)
    {y : Fin m → ℝ} (hAy : Aᵀ *ᵥ y = v) (hzero : ∀ i : Fin m, i ∉ I → y i = 0) :
    y = dualBasisVec A v I := by
  obtain ⟨hIn, hdet⟩ := mem_fullRankBasisSet_iff.mp hI
  let B := A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id
  have hBy : Bᵀ *ᵥ (fun t ↦ y (I.orderIsoOfFin hIn t).1) = v :=
    (transpose_mulVec_eq_submatrix A hIn hzero).symm.trans hAy
  have hunit : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
  have hcoord : (fun t ↦ y (I.orderIsoOfFin hIn t).1) = Bᵀ⁻¹ *ᵥ v := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using congrArg (Bᵀ⁻¹ *ᵥ ·) hBy
  ext i; by_cases hi : i ∈ I
  · have h1 := congrFun hcoord ((I.orderIsoOfFin hIn).symm ⟨i, hi⟩)
    rw [congrArg Subtype.val ((I.orderIsoOfFin hIn).apply_symm_apply ⟨i, hi⟩)] at h1
    rw [dualBasisVec_apply_mem A v hIn hi, h1]
  · rw [hzero i hi, dualBasisVec_apply_notMem A v hi]

/-! ### Hyperplane avoidance, general position, and extreme points of finite hulls -/

private lemma exists_dotProduct_ne_zero_of_finset {d : ℕ} (S : Finset (Fin d → ℝ))
    (hS : ∀ c ∈ S, c ≠ 0) : ∃ v : Fin d → ℝ, ∀ c ∈ S, v ⬝ᵥ c ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun c hc ↦ absurd hc (Finset.notMem_empty c)⟩
  | @insert c₀ S' _ ih =>
    obtain ⟨v', hv'⟩ := ih (fun c hc ↦ hS c (Finset.mem_insert_of_mem hc))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert c₀ S').image fun c ↦ -(v' ⬝ᵥ c) / (c₀ ⬝ᵥ c))
    refine ⟨v' + t • c₀, fun c hc hdot ↦ ht ?_⟩
    have hlin : v' ⬝ᵥ c + t * (c₀ ⬝ᵥ c) = 0 := by
      simpa [add_dotProduct, smul_dotProduct, smul_eq_mul] using hdot
    have hc0_dot_ne : c₀ ⬝ᵥ c ≠ 0 := by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact mt dotProduct_self_eq_zero.mp (hS c (Finset.mem_insert_self c S'))
      · exact fun h0 ↦ hv' c hc' (by rwa [h0, mul_zero, add_zero] at hlin)
    rw [eq_div_of_mul_eq hc0_dot_ne (by linarith : t * (c₀ ⬝ᵥ c) = -(v' ⬝ᵥ c))]
    exact Finset.mem_image_of_mem _ hc

/-- For any basis family `ℱ ⊆ fullRankBasisSet A`, there exists a vector `v : Fin n → ℝ` in
general position for `A` and `ℱ`. -/
theorem exists_inGeneralPosition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ ⊆ fullRankBasisSet A) :
    ∃ v : Fin n → ℝ, InGeneralPosition A ℱ v := by
  classical
  let S : Finset (Fin n → ℝ) :=
    ℱ.biUnion fun I ↦ if hI : I.card = n then
      Finset.univ.image fun j : Fin n ↦
        ((A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)ᵀ)⁻¹ j
    else ∅
  have hS : ∀ c ∈ S, c ≠ 0 := fun c hc ↦ by
    obtain ⟨I, hI_mem, hcI⟩ := Finset.mem_biUnion.mp hc
    split_ifs at hcI with hIn
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hcI
      obtain ⟨_, hdet⟩ := mem_fullRankBasisSet_iff.mp (hℱ hI_mem)
      intro h0
      have hmul : (((A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id)ᵀ)⁻¹ *
          (A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id)ᵀ) j j = 1 := by
        rw [Matrix.nonsing_inv_mul _ (by
          rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply_eq]
      simp only [Matrix.mul_apply, congrFun h0, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero] at hmul
      linarith
    · exact absurd hcI (Finset.notMem_empty c)
  obtain ⟨v, hv⟩ := exists_dotProduct_ne_zero_of_finset S hS
  refine ⟨v, fun I hIn hI_mem j h0 ↦ hv _ (Finset.mem_biUnion.mpr ⟨I, hI_mem, by
    split_ifs; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    (by rw [dotProduct_comm]; simpa [Matrix.mulVec] using h0)⟩

/-- Every nonempty finite set `P : Finset (Fin m → ℝ)` admits at least one extreme point of its
convex hull. -/
theorem exists_extremePoint_convexHull_finset {m : ℕ} {P : Finset (Fin m → ℝ)}
    (hP : P.Nonempty) :
    (Set.extremePoints ℝ (convexHull ℝ (P : Set (Fin m → ℝ)))).Nonempty := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_dotProduct_ne_zero_of_finset
    (P.offDiag.image fun pq ↦ pq.1 - pq.2) fun c hc ↦ by
      obtain ⟨⟨_, _⟩, hpq, rfl⟩ := Finset.mem_image.mp hc
      exact sub_ne_zero.mpr (Finset.mem_offDiag.mp hpq).2.2
  have hℓ_inj : ∀ p ∈ P, ∀ q ∈ P, ℓ ⬝ᵥ p = ℓ ⬝ᵥ q → p = q := fun p hp q hq heq ↦
    by_contra fun hne ↦ hℓ _ (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, rfl⟩) (by rw [dotProduct_sub, heq, sub_self])
  obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image P (fun x ↦ ℓ ⬝ᵥ x) hP
  have hhull_le : ∀ y ∈ convexHull ℝ (P : Set (Fin m → ℝ)), ℓ ⬝ᵥ y ≤ ℓ ⬝ᵥ x₀ := fun y hy ↦ by
    obtain ⟨ι, _, w, z, hw0, hw1, hzP, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    calc ℓ ⬝ᵥ (∑ i : ι, w i • z i) = ∑ i : ι, w i * (ℓ ⬝ᵥ z i) := by
          simp [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      _ ≤ ∑ i : ι, w i * (ℓ ⬝ᵥ x₀) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx₀_max (z i) (hzP i)) (hw0 i)
      _ = ℓ ⬝ᵥ x₀ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hhull_eq : ∀ y ∈ convexHull ℝ (P : Set (Fin m → ℝ)), ℓ ⬝ᵥ y = ℓ ⬝ᵥ x₀ → y = x₀ := by
    intro y hy hy_eq
    obtain ⟨ι, _, w, z, hw0, hw1, hzP, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), w i * (ℓ ⬝ᵥ x₀ - ℓ ⬝ᵥ z i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hw0 i) (sub_nonneg.mpr (hx₀_max (z i) (hzP i)))).mp (by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        have hdot : ∑ i : ι, w i * (ℓ ⬝ᵥ z i) = ℓ ⬝ᵥ x₀ := by
          simpa [dotProduct_sum, dotProduct_smul, smul_eq_mul] using hy_eq
        linarith)
    calc ∑ i : ι, w i • z i = ∑ i : ι, w i • x₀ := Finset.sum_congr rfl fun i _ ↦
          (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).elim (fun hwi ↦ by simp [hwi])
            fun hdiff ↦ by rw [hℓ_inj (z i) (hzP i) x₀ hx₀ (by linarith)]
      _ = x₀ := by rw [← Finset.sum_smul, hw1, one_smul]
  refine ⟨x₀, mem_extremePoints.mpr ⟨subset_convexHull ℝ (P : Set (Fin m → ℝ)) hx₀, ?_⟩⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hx_eq⟩
  have h1 := hhull_le x₁ hx₁; have h2 := hhull_le x₂ hx₂
  have hcomb : a * (ℓ ⬝ᵥ x₁) + b * (ℓ ⬝ᵥ x₂) = ℓ ⬝ᵥ x₀ := by
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using congrArg (ℓ ⬝ᵥ ·) hx_eq
  have heq1 : ℓ ⬝ᵥ x₁ = ℓ ⬝ᵥ x₀ := by_contra fun hne ↦ by
    have := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hne) ha)
      (mul_le_mul_of_nonneg_left h2 hb.le)
    rw [← add_mul, hab, one_mul, hcomb] at this; exact lt_irrefl _ this
  have heq2 : ℓ ⬝ᵥ x₂ = ℓ ⬝ᵥ x₀ := by
    have : (a + b) * (ℓ ⬝ᵥ x₀) = a * (ℓ ⬝ᵥ x₁) + b * (ℓ ⬝ᵥ x₂) := by rw [hab, one_mul, hcomb]
    rw [heq1] at this; exact mul_left_cancel₀ (ne_of_gt hb) (by linarith)
  exact ⟨hhull_eq x₁ hx₁ heq1, hhull_eq x₂ hx₂ heq2⟩

/-! ### Shared Bland–Cho crossing pivot contradiction -/

private lemma camion_crossing_contradiction {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ℱ : Finset (Finset (Fin m))} (hℱ : ℱ ⊆ fullRankBasisSet A) {v : Fin n → ℝ}
    (hv : InGeneralPosition A ℱ v) {I : Finset (Fin m)} (hI_mem : I ∈ ℱ) (hI : I.card = n)
    (hVert : dualBasisVec A v I ∈
      Set.extremePoints ℝ (convexHull ℝ
        (((ℱ.image (dualBasisVec A v) : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)))))
    {k : Fin m} {p q : Fin n} (hk_not_I : k ∉ I)
    (hpos : 0 < (A * (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)⁻¹) k p *
      (if 0 < dualBasisVec A v I (I.orderIsoOfFin hI p).1 then (1 : ℝ) else -1))
    (hneg : (A * (A.submatrix (fun t ↦ (I.orderIsoOfFin hI t).1) id)⁻¹) k q *
      (if 0 < dualBasisVec A v I (I.orderIsoOfFin hI q).1 then (1 : ℝ) else -1) < 0)
    (hIp : insert k (I.erase (I.orderIsoOfFin hI p).1) ∈ ℱ)
    (hIq : insert k (I.erase (I.orderIsoOfFin hI q).1) ∈ ℱ) : False := by
  let rI : Fin n → Fin m := fun t ↦ (I.orderIsoOfFin hI t).1
  let B := A.submatrix rI id; let yI := dualBasisVec A v I
  obtain ⟨_, hdetB⟩ := mem_fullRankBasisSet_iff.mp (hℱ hI_mem)
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdetB)
  let d : Fin m → ℝ := fun i ↦ if i = k then 1
    else if hi : i ∈ I then - (A * B⁻¹) k ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) else 0
  have hd_k : d k = 1 := by simp [d]
  have hd_rI : ∀ t : Fin n, d (rI t) = - (A * B⁻¹) k t := fun t ↦ by
    dsimp only [d]; split_ifs with h1 h2
    · exact absurd h1 (fun h ↦ hk_not_I (h ▸ (I.orderIsoOfFin hI t).2))
    · rw [show (⟨rI t, h2⟩ : I) = I.orderIsoOfFin hI t from Subtype.ext rfl,
        OrderIso.symm_apply_apply]
    · exact absurd (I.orderIsoOfFin hI t).2 h2
  have hd_notMem : ∀ i : Fin m, i ≠ k → i ∉ I → d i = 0 := fun i hik hiI ↦ by simp [d, hik, hiI]
  have hAd : Aᵀ *ᵥ d = 0 := by
    ext c; simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply]
    rw [(Finset.sum_subset (Finset.subset_univ (insert k I)) fun i _ hi ↦ by
      simp [hd_notMem i (fun h ↦ hi (h ▸ Finset.mem_insert_self k I))
        (fun h ↦ hi (Finset.mem_insert_of_mem h))]).symm, Finset.sum_insert hk_not_I,
      hd_k, mul_one, sum_finset_eq_sum_orderIso hI (fun i ↦ A i c * d i)]
    have hsum : ∑ t : Fin n, A (rI t) c * d (rI t) = -A k c := by
      rw [show (∑ t : Fin n, A (rI t) c * d (rI t)) = -∑ t : Fin n, (A * B⁻¹) k t * B t c from by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [hd_rI t]; simp [B, mul_comm]]
      simpa [Matrix.mul_apply] using congrArg Neg.neg
        (by rw [Matrix.mul_assoc, hBinvB, Matrix.mul_one] : ((A * B⁻¹) * B) k c = A k c)
    change A k c + ∑ t : Fin n, A (rI t) c * d (rI t) = 0; linarith
  have hyI_Ay : Aᵀ *ᵥ yI = v := transpose_mulVec_dualBasisVec v (hℱ hI_mem)
  have hyI_ne : ∀ j : Fin n, yI (rI j) ≠ 0 := fun j ↦ by
    dsimp only [yI, rI]; rw [dualBasisVec_apply_orderIso]; exact hv I hI hI_mem j
  let lp := yI (rI p) / (A * B⁻¹) k p; let lq := yI (rI q) / (A * B⁻¹) k q
  have hlp_pos : 0 < lp := by
    by_cases hgt : 0 < yI (rI p)
    · have h' := hpos; rw [ite_eq_left_iff.mpr (absurd hgt), mul_one] at h'; exact div_pos hgt h'
    · have h' := hpos; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt] at h'
      exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hgt) (hyI_ne p)) (by linarith)
  have hlq_neg : lq < 0 := by
    by_cases hgt : 0 < yI (rI q)
    · have h' := hneg; rw [ite_eq_left_iff.mpr (absurd hgt), mul_one] at h'
      exact div_neg_of_pos_of_neg hgt h'
    · have h' := hneg; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt] at h'
      exact div_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hgt) (hyI_ne q)) (by linarith)
  have hkp_ne : (A * B⁻¹) k p ≠ 0 := fun h0 ↦ by simp [lp, h0] at hlp_pos
  have hkq_ne : (A * B⁻¹) k q ≠ 0 := fun h0 ↦ by simp [lq, h0] at hlq_neg
  have hupd_eq : ∀ (j : Fin n) (lam : ℝ), lam = yI (rI j) / (A * B⁻¹) k j →
      (A * B⁻¹) k j ≠ 0 → insert k (I.erase (rI j)) ∈ ℱ →
      yI + lam • d = dualBasisVec A v (insert k (I.erase (rI j))) := fun j lam hlam hkj hIj ↦ by
    refine eq_dualBasisVec_of_transpose_mulVec_eq (hℱ hIj)
      (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hyI_Ay, hAd, smul_zero, add_zero]) ?_
    intro i hi; simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hi
    by_cases hiI : i ∈ I
    · have hir : i = rI j := by_contra fun hne ↦ hi.2 hne hiI
      subst hir; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd_rI j, hlam]
      field_simp [hkj]; ring
    · simp [yI, dualBasisVec_apply_notMem A v hiI, hd_notMem i hi.1 hiI]
  have hden : 0 < lp - lq := by linarith
  have hpk := congrFun ((mem_extremePoints.mp hVert).2 (yI + lp • d) (by
      rw [hupd_eq p lp rfl hkp_ne hIp]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hIp)))
    (yI + lq • d) (by
      rw [hupd_eq q lq rfl hkq_ne hIq]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hIq)))
    ⟨(-lq) / (lp - lq), lp / (lp - lq), div_pos (by linarith) hden, div_pos hlp_pos hden,
      by field_simp [ne_of_gt hden]; ring, by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hden]; ring⟩).1 k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd_k, mul_one] at hpk; linarith

/-! ### Bland–Cho Proposition and $\Delta$-modular Camion property -/

/-- **Proposition `\label{prop_bland_cho}`** (Bland–Cho 1987, `arXiv:2508.02249v4`, lines 160–166):
If `A : Matrix (Fin m) (Fin n) ℝ` has full column rank, `v` is in general position for `A` and
`fullRankBasisSet A`, and `dualBasisVec A v I` is an extreme point of
`convexHull ℝ ((fullRankBasisSet A).image (dualBasisVec A v))`, then `A_I` is a Camion basis of
`A`. -/
theorem prop_bland_cho {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (_hA : A.rank = n)
    {v : Fin n → ℝ} (hv : InGeneralPosition A (fullRankBasisSet A) v)
    {I : Finset (Fin m)} (hI : I ∈ fullRankBasisSet A)
    (hVert : dualBasisVec A v I ∈
      Set.extremePoints ℝ (convexHull ℝ
        (((fullRankBasisSet A).image (dualBasisVec A v) : Finset (Fin m → ℝ)) :
          Set (Fin m → ℝ)))) :
    ∃ hIn : I.card = n, IsCamionBasis A (fun t ↦ (I.orderIsoOfFin hIn t).1) := by
  obtain ⟨hIn, hdet⟩ := mem_fullRankBasisSet_iff.mp hI
  let rI : Fin n → Fin m := fun t ↦ (I.orderIsoOfFin hIn t).1; let B := A.submatrix rI id
  let σ : Fin n → ℝ := fun j ↦ if 0 < dualBasisVec A v I (rI j) then 1 else -1
  refine ⟨hIn, isCamionBasis_iff.mpr ⟨hdet, σ, fun j ↦ by dsimp only [σ]; split_ifs <;> simp,
    fun k ↦ by_contra fun hbad ↦ ?_⟩⟩
  rw [not_or] at hbad; push Not at hbad; obtain ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ := hbad
  have hp' : 0 < (A * B⁻¹ * Matrix.diagonal σ) k p := hp
  have hq' : (A * B⁻¹ * Matrix.diagonal σ) k q < 0 := hq
  rw [Matrix.mul_diagonal] at hp' hq'
  have hp_ne_q : p ≠ q := fun hpq ↦ by subst hpq; dsimp only [σ] at hp' hq'; linarith
  have hkp_ne : (A * B⁻¹) k p ≠ 0 := fun h0 ↦ by simp [h0] at hp'
  have hkq_ne : (A * B⁻¹) k q ≠ 0 := fun h0 ↦ by simp [h0] at hq'
  have hk_not_I : k ∉ I := notMem_of_mul_inv_ne_zero A hIn hdet hp_ne_q hkp_ne hkq_ne
  have hbasis_upd : ∀ j : Fin n, (A * B⁻¹) k j ≠ 0 →
      insert k (I.erase (rI j)) ∈ fullRankBasisSet A := fun j hkj ↦ by
    have hupd_ne : (A.submatrix (Function.update rI j k) id).det ≠ 0 := fun h0 ↦ by
      have hent := entry_mul_inv_eq_field A rI hdet k j
      rw [show B.updateRow j (A k) = A.submatrix (Function.update rI j k) id from by
        ext r c; by_cases hr : r = j <;> simp [B, hr, Matrix.updateRow_self],
        h0, zero_div] at hent
      exact hkj hent
    refine mem_fullRankBasisSet_iff.mpr ⟨card_erase_insert_eq hIn j hk_not_I, fun h0 ↦ ?_⟩
    have habs := abs_det_erase_insert_eq A hIn j hk_not_I
    rw [h0, abs_zero] at habs; exact hupd_ne (abs_eq_zero.mp habs.symm)
  exact camion_crossing_contradiction (subset_refl _) hv hI hIn hVert hk_not_I
    hp' hq' (hbasis_upd p hkp_ne) (hbasis_upd q hkq_ne)

/-- **Existence of a Camion basis** (Camion 1968, `arXiv:2508.02249v4`, Section 1):
Every full-column-rank real matrix `A : Matrix (Fin m) (Fin n) ℝ` admits a Camion basis. This
also establishes joint non-vacuity of all hypotheses of `prop_bland_cho`. -/
theorem exists_camionBasis_of_fullColRank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = n) :
    ∃ rB : Fin n → Fin m, IsCamionBasis A rB := by
  classical
  obtain ⟨v, hv⟩ := exists_inGeneralPosition A (subset_refl _)
  obtain ⟨y, hy_ext⟩ :=
    exists_extremePoint_convexHull_finset ((fullRankBasisSet_nonempty hA).image (dualBasisVec A v))
  obtain ⟨I, hI_mem, hy_eq⟩ :=
    Finset.mem_image.mp (Finset.mem_coe.mp (extremePoints_convexHull_subset hy_ext))
  rw [← hy_eq] at hy_ext
  obtain ⟨hIn, hcam⟩ := prop_bland_cho hA hv hI_mem hy_ext
  exact ⟨fun t ↦ (I.orderIsoOfFin hIn t).1, hcam⟩

/-- **Lemma `\label{lemma_camion_property}`** (`arXiv:2508.02249v4`, lines 284–348):
Let `A : Matrix (Fin m) (Fin n) ℤ` be `Δ`-modular, let `v` be in general position for `A` and
`deltaBasisSet Δ A`, and let `dualBasisVec (A.map Int.cast) v I` be an extreme point of
`convexHull ℝ ((deltaBasisSet Δ A).image (dualBasisVec (A.map Int.cast) v))`. Then there exist
signs `σ : Fin n → ℤ` in `{-1, 1}` such that no row of `A * A_I⁻¹ * diag(σ)` contains both `1`
and `-1`. -/
theorem lemma_camion_property {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A)
    {v : Fin n → ℝ} (hv : InGeneralPosition (A.map (Int.cast : ℤ → ℝ)) (deltaBasisSet Δ A) v)
    {I : Finset (Fin m)} (hI : I ∈ deltaBasisSet Δ A)
    (hVert : dualBasisVec (A.map (Int.cast : ℤ → ℝ)) v I ∈
      Set.extremePoints ℝ (convexHull ℝ
        (((deltaBasisSet Δ A).image (dualBasisVec (A.map (Int.cast : ℤ → ℝ)) v) :
          Finset (Fin m → ℝ)) : Set (Fin m → ℝ)))) :
    ∃ (hIn : I.card = n) (σ : Fin n → ℤ),
      (∀ j : Fin n, σ j = 1 ∨ σ j = -1) ∧
        let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
        let Bq : Matrix (Fin n) (Fin n) ℚ :=
          (A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id).map (Int.cast : ℤ → ℚ)
        let C : Matrix (Fin m) (Fin n) ℚ :=
          Aq * Bq⁻¹ * Matrix.diagonal (fun j ↦ (σ j : ℚ))
        ∀ k : Fin m, ¬ ((∃ p : Fin n, C k p = 1) ∧ (∃ q : Fin n, C k q = -1)) := by
  obtain ⟨hIn, hB_abs⟩ := mem_deltaBasisSet_iff.mp hI
  let rI : Fin n → Fin m := fun t ↦ (I.orderIsoOfFin hIn t).1
  let B := A.submatrix rI id; let Ar := A.map (Int.cast : ℤ → ℝ); let Br := Ar.submatrix rI id
  let σ : Fin n → ℤ := fun j ↦ if 0 < dualBasisVec Ar v I (rI j) then 1 else -1
  have hB_ne : B.det ≠ 0 := fun h0 ↦ by
    have h0' : (A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id).det = 0 := h0
    rw [h0', Int.natAbs_zero] at hB_abs; exact Nat.ne_of_lt hA.one_le hB_abs
  refine ⟨hIn, σ, fun j ↦ by dsimp only [σ]; split_ifs <;> simp, fun k ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_⟩
  let Aq := A.map (Int.cast : ℤ → ℚ); let Bq := B.map (Int.cast : ℤ → ℚ)
  have hBq_det : Bq.det ≠ 0 := by
    rw [show Bq.det = (B.det : ℚ) from ((Int.castRingHom ℚ).map_det B).symm]
    exact Int.cast_ne_zero.mpr hB_ne
  have hBr_det : Br.det ≠ 0 := by
    rw [show Br.det = (B.det : ℝ) from ((Int.castRingHom ℝ).map_det B).symm]
    exact Int.cast_ne_zero.mpr hB_ne
  have hBq_inv_map : Bq⁻¹.map (Rat.castHom ℝ) = Br⁻¹ := by
    have hprod : Bq⁻¹.map (Rat.castHom ℝ) * Br = 1 := by
      rw [← show Bq.map (Rat.castHom ℝ) = Br from by ext _ _; simp [Bq, Br, B, Ar],
        ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBq_det)]
      ext a b; simp [Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    rw [← Matrix.mul_one (Bq⁻¹.map (Rat.castHom ℝ)),
      ← Matrix.mul_nonsing_inv Br (isUnit_iff_ne_zero.mpr hBr_det), ← Matrix.mul_assoc, hprod,
      Matrix.one_mul]
  have hQR_entry : ∀ j : Fin n, (((Aq * Bq⁻¹) k j : ℚ) : ℝ) = (Ar * Br⁻¹) k j := fun j ↦
    congrFun (congrFun (by rw [Matrix.map_mul, show Aq.map (Rat.castHom ℝ) = Ar from
      by ext _ _; simp [Aq, Ar], hBq_inv_map] : (Aq * Bq⁻¹).map (Rat.castHom ℝ) = Ar * Br⁻¹) k) j
  have hp_mul : (Aq * Bq⁻¹) k p * (σ p : ℚ) = 1 := by simpa [Aq, Bq, B, rI, mul_diagonal] using hp
  have hq_mul : (Aq * Bq⁻¹) k q * (σ q : ℚ) = -1 := by simpa [Aq, Bq, B, rI, mul_diagonal] using hq
  have hσ_cast : ∀ j : Fin n, ((σ j : ℤ) : ℝ) =
      if 0 < dualBasisVec Ar v I (rI j) then (1 : ℝ) else -1 := fun j ↦ by
    dsimp only [σ]; split_ifs <;> simp
  have hpos : 0 < (Ar * Br⁻¹) k p * (if 0 < dualBasisVec Ar v I (rI p) then (1 : ℝ) else -1) := by
    rw [← hσ_cast p, ← hQR_entry p]; have := congrArg (Rat.cast : ℚ → ℝ) hp_mul
    simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_one] at this; linarith
  have hneg : (Ar * Br⁻¹) k q * (if 0 < dualBasisVec Ar v I (rI q) then (1 : ℝ) else -1) < 0 := by
    rw [← hσ_cast q, ← hQR_entry q]; have := congrArg (Rat.cast : ℚ → ℝ) hq_mul
    simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_neg, Rat.cast_one] at this; linarith
  have hp_ne_q : p ≠ q := fun hpq ↦ by subst hpq; split_ifs at hpos hneg <;> linarith
  have hkp_ne : (Ar * Br⁻¹) k p ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hkq_ne : (Ar * Br⁻¹) k q ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg
  have hk_not_I : k ∉ I := notMem_of_mul_inv_ne_zero Ar hIn hBr_det hp_ne_q hkp_ne hkq_ne
  have hdelta_upd : ∀ j : Fin n, |(Aq * Bq⁻¹) k j| = 1 →
      insert k (I.erase (rI j)) ∈ deltaBasisSet Δ A := fun j hj_abs ↦ by
    have heq := (lemma_submatrix_determinants (isDeltaModular_iff.mp hA).1 hIn hB_ne).1 k j
    rw [hj_abs] at heq
    have h1 : |(A.submatrix (Function.update rI j k) id).det| = (Δ : ℤ) := by
      have hden : (0 : ℚ) < |(B.det : ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB_ne)
      exact_mod_cast (by rw [(div_eq_one_iff_eq (ne_of_gt hden)).mp heq.symm, ← Int.cast_abs,
        ← Int.natCast_natAbs, Int.cast_natCast, hB_abs] :
        |((A.submatrix (Function.update rI j k) id).det : ℚ)| = (Δ : ℚ))
    have habs := (abs_det_erase_insert_eq A hIn j hk_not_I).trans h1
    rw [← Int.natCast_natAbs] at habs
    exact mem_deltaBasisSet_iff.mpr ⟨card_erase_insert_eq hIn j hk_not_I, Int.ofNat.inj habs⟩
  have hσ_abs : ∀ j : Fin n, |(σ j : ℚ)| = 1 := fun j ↦ by dsimp only [σ]; split_ifs <;> norm_num
  have h_abs : ∀ {j : Fin n} {c : ℚ}, (Aq * Bq⁻¹) k j * (σ j : ℚ) = c → |c| = 1 →
      |(Aq * Bq⁻¹) k j| = 1 := fun h hc ↦ by
    have habs := congrArg abs h; rwa [abs_mul, hσ_abs _, mul_one, hc] at habs
  exact camion_crossing_contradiction (deltaBasisSet_subset_fullRankBasisSet hA.one_le)
    hv hI hIn hVert hk_not_I hpos hneg
    (hdelta_upd p (h_abs hp_mul abs_one)) (hdelta_upd q (h_abs hq_mul (by norm_num)))

/-- **Existence of a $\Delta$-modular Camion submatrix** (`arXiv:2508.02249v4`, Section 3):
Every $\Delta$-modular matrix `A : Matrix (Fin m) (Fin n) ℤ` admits a basis `I` with `|I| = n`,
`|(A_I).det| = Δ`, `A * A_I⁻¹ ∈ [-1, 1]^{m × n}`, and signs `σ : Fin n → ℤ` in `{-1, 1}` such
that no row of `A * A_I⁻¹ * diag(σ)` contains both `1` and `-1`. -/
theorem exists_camion_delta_submatrix {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) :
    ∃ (I : Finset (Fin m)) (hIn : I.card = n) (σ : Fin n → ℤ),
      (A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id).det.natAbs = Δ ∧
        (∀ j : Fin n, σ j = 1 ∨ σ j = -1) ∧
        let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
        let Bq : Matrix (Fin n) (Fin n) ℚ :=
          (A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id).map (Int.cast : ℤ → ℚ)
        let C : Matrix (Fin m) (Fin n) ℚ :=
          Aq * Bq⁻¹ * Matrix.diagonal (fun j ↦ (σ j : ℚ))
        (∀ (i : Fin m) (j : Fin n), -(1 : ℚ) ≤ (Aq * Bq⁻¹) i j ∧ (Aq * Bq⁻¹) i j ≤ 1) ∧
        ∀ k : Fin m, ¬ ((∃ p : Fin n, C k p = 1) ∧ (∃ q : Fin n, C k q = -1)) := by
  classical
  obtain ⟨v, hv⟩ := exists_inGeneralPosition (A.map (Int.cast : ℤ → ℝ))
    (deltaBasisSet_subset_fullRankBasisSet (A := A) hA.one_le)
  obtain ⟨y, hy_ext⟩ := exists_extremePoint_convexHull_finset ((deltaBasisSet_nonempty hA).image _)
  obtain ⟨I, hI_mem, hy_eq⟩ :=
    Finset.mem_image.mp (Finset.mem_coe.mp (extremePoints_convexHull_subset hy_ext))
  rw [← hy_eq] at hy_ext
  obtain ⟨hIn, σ, hσ, hno⟩ := lemma_camion_property hA hv hI_mem hy_ext
  obtain ⟨_, hB_abs⟩ := mem_deltaBasisSet_iff.mp hI_mem
  have hB_ne : (A.submatrix (fun t ↦ (I.orderIsoOfFin hIn t).1) id).det ≠ 0 := fun h0 ↦
    absurd (by rw [h0, Int.natAbs_zero] at hB_abs; exact hB_abs) (Nat.ne_of_lt hA.one_le)
  exact ⟨I, hIn, σ, hB_abs, hσ,
    (lemma_submatrix_determinants (isDeltaModular_iff.mp hA).1 hIn hB_ne).2 Δ hA hB_abs, hno⟩

end Papers.arxiv_2508_02249
