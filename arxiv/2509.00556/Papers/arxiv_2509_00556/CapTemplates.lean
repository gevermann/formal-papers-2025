module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kariane Calta, Sarah Covey, Timothy E.
   Goldberg, Lauren L. Rose, Daniel Rose-Levine, "Affine Equivalence of Subsets of
   $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets", arXiv:2509.00556 (v1),
   https://arxiv.org/abs/2509.00556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00556.CapUniqueness
public import Papers.arxiv_2509_00556.DiffThreeCaps

/-!
# 7-Dimensional 10-Cap, 11-Cap, and 12-Cap Templates and Venn Equivalence

Formalizes the standard 8-element affine basis $\{a_1, \dots, a_8\}$ of $\mathbb{F}_2^7$, the
zero-padded linear embedding $\mathbb{F}_2^7 \hookrightarrow \mathbb{F}_2^n$ ($n \ge 7$) and its
invariance properties for quad caps, cardinality, affine dimension, and affine equivalence, and all
concrete 7-dimensional 10-cap, 11-cap, and 12-cap extended-basis-type templates together with their
fundamental bases of $E(S)$, Venn region cardinality tables, Venn cardinality multisets, invertible
Venn coordinate permutation matrices, pairwise affine equivalences and non-equivalences, and full
classification of all 7-dimensional 10-caps, 11-caps, and 12-caps in $\mathbb{F}_2^n$ up to affine
equivalence.

## Main declarations
* `dim7BasisVec`, `dim7StdBasis`, `affineIndependent_dim7BasisVec`, `affineSpan_dim7StdBasis`,
  `embedFinSeven`, `injective_embedFinSeven`, `isSubspaceIso_embedFinSeven`,
  `isQuadCap_image_embedFinSeven_iff`, `ncard_image_embedFinSeven`, `affineDim_image_embedFinSeven`,
  `affinelyEquivalent_image_embedFinSeven_iff`, `dim7SupportVec`, `dim7SupportTemplate`,
  `dim7SupportBasis`.
* `cap10Template754`, `cap10Template552`, `cap10Template553`, `cap10Basis754`, `cap10Basis552`,
  `cap10Basis553`, `cap10_vennCoord_ncard_table`, `vennCardMultiset_cap10Template754`,
  `vennCardMultiset_cap10Template552`, `vennCardMultiset_cap10Template553`,
  `ncard_zero_vennRegion_cap10Template754`, `ncard_zero_vennRegion_cap10Template552`,
  `ncard_zero_vennRegion_cap10Template553`,
  `affinelyEquivalent_cap10Template754_cap10Template552`,
  `not_affinelyEquivalent_cap10Template754_cap10Template553`,
  `not_affinelyEquivalent_cap10Template552_cap10Template553`,
  `affinelyEquivalent_cap10Template_of_isQuadCap_ten_dim_seven`.
* `cap11Template755443`, `cap11Template555333`, `cap11Template555332`, `cap11Basis755443`,
  `cap11Basis555333`, `cap11Basis555332`, `cap11_vennCoord_ncard_table`,
  `vennCardMultiset_cap11Template755443`, `vennCardMultiset_cap11Template555333`,
  `vennCardMultiset_cap11Template555332`, `cap11MatrixA`, `cap11MatrixB`,
  `ncard_vennCoord_cap11Basis755443_eq_mulVec`, `ncard_vennCoord_cap11Basis555333_eq_mulVec`,
  `affinelyEquivalent_cap11Template755443_cap11Template555333`,
  `affinelyEquivalent_cap11Template555333_cap11Template555332`,
  `affinelyEquivalent_cap11Template755443_cap11Template555332`,
  `affinelyEquivalent_cap11Template_of_isQuadCap_eleven_dim_seven`.
* `cap12Template7555444333`, `cap12Template5555233333`, `cap12Template5555233332`,
  `cap12Basis7555444333`, `cap12Basis5555233333`, `cap12Basis5555233332`,
  `cap12_vennCoord_ncard_table`, `vennCardMultiset_cap12Template7555444333`,
  `vennCardMultiset_cap12Template5555233333`, `vennCardMultiset_cap12Template5555233332`,
  `cap12MatrixA`, `cap12MatrixB`, `ncard_vennCoord_cap12Basis7555444333_eq_mulVec`,
  `ncard_vennCoord_cap12Basis5555233333_eq_mulVec`,
  `affinelyEquivalent_cap12Template7555444333_cap12Template5555233333`,
  `affinelyEquivalent_cap12Template5555233333_cap12Template5555233332`,
  `affinelyEquivalent_cap12Template7555444333_cap12Template5555233332`,
  `affinelyEquivalent_cap12Template_of_isQuadCap_twelve_dim_seven`.

## Source correspondence
Section 7 of `arXiv:2509.00556v1`:
* Ambient basis and $\mathbb{F}_2^n$ embedding: `dim7BasisVec`, `dim7StdBasis`, `embedFinSeven`,
  `isQuadCap_image_embedFinSeven_iff`, `affinelyEquivalent_image_embedFinSeven_iff`.
* Subsection 7.1, `\label{dim7-10caps-Venn-counts}`:
  `cap10Template754`, `cap10Template552`, `cap10Template553`, `cap10_vennCoord_ncard_table`,
  `affinelyEquivalent_cap10Template754_cap10Template552`,
  `not_affinelyEquivalent_cap10Template754_cap10Template553`,
  `not_affinelyEquivalent_cap10Template552_cap10Template553`,
  `affinelyEquivalent_cap10Template_of_isQuadCap_ten_dim_seven`.
* Subsection 7.2,
  `\label{dim7-11caps-Venn-counts-table}`: `cap11Template755443`, `cap11Template555333`,
  `cap11Template555332`, `cap11_vennCoord_ncard_table`, `cap11MatrixA`, `cap11MatrixB`,
  `ncard_vennCoord_cap11Basis755443_eq_mulVec`, `ncard_vennCoord_cap11Basis555333_eq_mulVec`,
  `affinelyEquivalent_cap11Template755443_cap11Template555333`,
  `affinelyEquivalent_cap11Template555333_cap11Template555332`,
  `affinelyEquivalent_cap11Template755443_cap11Template555332`,
  `affinelyEquivalent_cap11Template_of_isQuadCap_eleven_dim_seven`.
* Subsection 7.3, `\label{dim7-12caps-Venn-counts-table}`:
  `cap12Template7555444333`, `cap12Template5555233333`, `cap12Template5555233332`,
  `cap12_vennCoord_ncard_table`, `cap12MatrixA`, `cap12MatrixB`,
  `ncard_vennCoord_cap12Basis7555444333_eq_mulVec`,
  `ncard_vennCoord_cap12Basis5555233333_eq_mulVec`,
  `affinelyEquivalent_cap12Template7555444333_cap12Template5555233333`,
  `affinelyEquivalent_cap12Template5555233333_cap12Template5555233332`,
  `affinelyEquivalent_cap12Template7555444333_cap12Template5555233332`,
  `affinelyEquivalent_cap12Template_of_isQuadCap_twelve_dim_seven`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2509_00556

open scoped BigOperators symmDiff Affine Papers.arxiv_2509_00556

/-! ### Standard 8-Element Affine Basis of $\mathbb{F}_2^7$ and Zero-Padded Ambient Embedding -/

section AmbientBasisAndEmbedding
/-- Standard 8-element affine basis family $a_1, \dots, a_8 \in \mathbb{F}_2^7$, equal to the
standard basis vectors at `0..6` and `0` at `7`. -/
def dim7BasisVec (i : Fin 8) (j : Fin 7) : ZMod 2 := if (i : ℕ) = (j : ℕ) then 1 else 0
/-- Definitional equality for `dim7BasisVec`. -/
theorem dim7BasisVec_def (i : Fin 8) (j : Fin 7) :
    dim7BasisVec i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl
/-- Coordinate evaluation of `dim7BasisVec`. -/
@[simp, grind =] theorem dim7BasisVec_apply (i : Fin 8) (j : Fin 7) :
    dim7BasisVec i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl
/-- At index `7` ($a_8$), `dim7BasisVec 7` is the zero vector in $\mathbb{F}_2^7$. -/
@[simp] theorem dim7BasisVec_seven : dim7BasisVec 7 = 0 := by ext j; simp [Nat.ne_of_gt j.isLt]
/-- Standard 8-element affine basis subset $B = \{a_1, \dots, a_8\} \subseteq \mathbb{F}_2^7$. -/
def dim7StdBasis : Set (Fin 7 → ZMod 2) := Set.range dim7BasisVec
/-- Definitional equality for `dim7StdBasis`. -/
theorem dim7StdBasis_def : dim7StdBasis = Set.range dim7BasisVec := by rfl
/-- `dim7BasisVec` is injective on `Fin 8`. -/
theorem injective_dim7BasisVec : Function.Injective dim7BasisVec := by
  intro i₁ i₂ h; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hj := congr_fun h ⟨i₁, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.isLt)⟩
    simp [Nat.ne_of_gt hlt] at hj
  · have hj := congr_fun h ⟨i₂, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₁.isLt)⟩
    simp [Nat.ne_of_gt hlt] at hj
/-- The 8 vectors `dim7BasisVec` are affinely independent over `ZMod 2`. -/
theorem affineIndependent_dim7BasisVec : AffineIndependent (ZMod 2) dim7BasisVec := by
  have heq_single : ∀ j : Fin 7, dim7BasisVec j.castSucc = Pi.single j 1 := by
    intro j; ext r; simp [Pi.single_apply, Fin.ext_iff, eq_comm]
  rw [affineIndependent_iff_linearIndependent_vsub (ZMod 2) dim7BasisVec 7]
  let e : Fin 7 ≃ {x : Fin 8 // x ≠ 7} :=
    ⟨fun j ↦ ⟨j.castSucc, Fin.ext_iff.not.mpr (Nat.ne_of_lt j.isLt)⟩,
      fun x ↦ ⟨x.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.1.isLt) (fun h ↦ x.2 (Fin.ext h))⟩,
      fun _ ↦ rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  rw [← linearIndependent_equiv e]
  have hcomp : ((fun i : {x : Fin 8 // x ≠ 7} ↦ dim7BasisVec i -ᵥ dim7BasisVec 7) ∘ e) =
      ⇑(Pi.basisFun (ZMod 2) (Fin 7)) := funext fun j ↦ by
    simp only [Function.comp_apply, dim7BasisVec_seven, vsub_eq_sub, sub_zero, Pi.basisFun_apply]
    exact heq_single j
  rw [hcomp]; exact (Pi.basisFun (ZMod 2) (Fin 7)).linearIndependent
/-- `dim7StdBasis` has cardinality `8`. -/
@[simp] theorem ncard_dim7StdBasis : dim7StdBasis.ncard = 8 := by
  rw [dim7StdBasis_def, Set.ncard_range_of_injective injective_dim7BasisVec, Nat.card_fin]
/-- The `ZMod 2`-affine span of `dim7StdBasis` is all of `Fin 7 → ZMod 2`. -/
@[simp] theorem affineSpan_dim7StdBasis : affineSpan (ZMod 2) dim7StdBasis = ⊤ := by
  rw [eq_top_iff]; intro v _; rw [mem_affineSpan_zmod_two_iff]
  let emb : Fin 7 ↪ Fin 8 := ⟨Fin.castSucc, Fin.castSucc_injective 7⟩
  let J₀ : Finset (Fin 8) := (Finset.univ.filter fun j : Fin 7 ↦ v j = 1).map emb
  have h7 : (7 : Fin 8) ∉ J₀ := by
    simp only [J₀, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, not_exists, not_and]
    intro j _; exact Fin.ext_iff.not.mpr (Nat.ne_of_lt j.isLt)
  have hsum₀ : ∑ i ∈ J₀, dim7BasisVec i = v := by
    ext r; rw [Finset.sum_map, Finset.sum_apply]
    have hterm : ∀ j : Fin 7, dim7BasisVec (emb j) r = if j = r then 1 else 0 := fun j ↦ by
      change (if (j : ℕ) = (r : ℕ) then (1 : ZMod 2) else 0) = if j = r then 1 else 0
      simp only [Fin.val_inj]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' _ r (fun _ ↦ (1 : ZMod 2))]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    match v r with | 0 => rfl | 1 => rfl
  let J : Finset (Fin 8) := if Odd J₀.card then J₀ else insert 7 J₀
  have hodd : Odd J.card := by
    dsimp only [J]; split_ifs with ho
    · exact ho
    · rw [Finset.card_insert_of_notMem h7]; exact (Nat.not_odd_iff_even.mp ho).add_odd odd_one
  have hsum : ∑ i ∈ J, dim7BasisVec i = v := by
    dsimp only [J]; split_ifs with ho
    · exact hsum₀
    · rw [Finset.sum_insert h7, dim7BasisVec_seven, zero_add, hsum₀]
  refine ⟨J.image dim7BasisVec, ?_, ?_, ?_⟩
  · rw [Finset.coe_image, dim7StdBasis_def]; exact Set.image_subset_range _ _
  · rwa [Finset.card_image_of_injective J injective_dim7BasisVec]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ injective_dim7BasisVec h), hsum]

/-- Zero-padded `ZMod 2`-linear embedding `(Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` for
`7 ≤ n`, sending coordinate `i : Fin 7` to `Fin.castLE hn i` and padding remaining coordinates with
`0`. -/
def embedFinSeven {n : ℕ} (hn : 7 ≤ n) : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v := ∑ i : Fin 7, v i • Pi.single (Fin.castLE hn i) 1
  map_add' u v := by ext j; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by ext j; simp [Finset.mul_sum, mul_assoc]
/-- Definitional equality for `embedFinSeven`. -/
theorem embedFinSeven_def {n : ℕ} (hn : 7 ≤ n) (v : Fin 7 → ZMod 2) :
    embedFinSeven hn v = ∑ i : Fin 7, v i • Pi.single (Fin.castLE hn i) 1 := by rfl
/-- Coordinate evaluation of `embedFinSeven`. -/
@[simp, grind =] theorem embedFinSeven_apply {n : ℕ} (hn : 7 ≤ n) (v : Fin 7 → ZMod 2)
    (j : Fin n) : embedFinSeven hn v j = if hj : (j : ℕ) < 7 then v ⟨j, hj⟩ else 0 := by
  simp only [embedFinSeven_def, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · split_ifs with h <;> first | rfl | exact False.elim (h (Fin.ext rfl))
    · intro i _ hne; split_ifs with h <;>
        first | rfl | exact False.elim (hne (Fin.ext (by simpa [Fin.ext_iff] using h.symm)))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h <;> first | rfl | exact False.elim (hj (by rw [h]; exact i.isLt))
/-- Evaluation of `embedFinSeven hn v` at an embedded coordinate `Fin.castLE hn i`. -/
theorem embedFinSeven_castLE {n : ℕ} (hn : 7 ≤ n) (v : Fin 7 → ZMod 2) (i : Fin 7) :
    embedFinSeven hn v (Fin.castLE hn i) = v i := by simp [i.isLt]
/-- The zero-padded linear embedding `embedFinSeven hn` is injective. -/
theorem injective_embedFinSeven {n : ℕ} (hn : 7 ≤ n) : Function.Injective (embedFinSeven hn) :=
  fun _ _ huv ↦ funext fun i ↦ by
    simpa only [embedFinSeven_castLE] using congr_fun huv (Fin.castLE hn i)
private lemma isEvenZeroSumSet_image_embedFinSeven_iff {n : ℕ} (hn : 7 ≤ n)
    {X : Set (Fin 7 → ZMod 2)} :
    IsEvenZeroSumSet (embedFinSeven hn '' X) ↔ IsEvenZeroSumSet X := by
  classical
  let F : Finset (Fin 7 → ZMod 2) := X.toFinite.toFinset
  have hFX : (↑F : Set (Fin 7 → ZMod 2)) = X := Set.Finite.coe_toFinset _
  have hFimg : (↑(F.image (embedFinSeven hn)) : Set (Fin n → ZMod 2)) = embedFinSeven hn '' X := by
    rw [Finset.coe_image, hFX]
  rw [isEvenZeroSumSet_iff_of_finite, isEvenZeroSumSet_iff_of_finite,
    Set.ncard_image_of_injective X (injective_embedFinSeven hn), ← hFimg, ← hFX,
    finsum_mem_coe_finset, finsum_mem_coe_finset,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_embedFinSeven hn h), ← map_sum,
    map_eq_zero_iff (embedFinSeven hn) (injective_embedFinSeven hn)]
/-- Restricting `embedFinSeven hn` to any `S ⊆ Fin 7 → ZMod 2` yields an
`(evenZeroSumSubmodule S, evenZeroSumSubmodule (embedFinSeven hn '' S))`-isomorphism. -/
theorem isSubspaceIso_embedFinSeven {n : ℕ} (hn : 7 ≤ n) (S : Set (Fin 7 → ZMod 2)) :
    IsSubspaceIso (evenZeroSumSubmodule S) (evenZeroSumSubmodule (embedFinSeven hn '' S))
      (Equiv.Set.image (embedFinSeven hn) S (injective_embedFinSeven hn)) := by
  let g := Equiv.Set.image (embedFinSeven hn) S (injective_embedFinSeven hn)
  have hval : ∀ A : Set ↥S, Subtype.val '' (g '' A) = embedFinSeven hn '' (Subtype.val '' A) :=
    fun _ ↦ by rw [Set.image_image, Set.image_image]; exact Set.image_congr fun x _ ↦ by simp [g]
  refine ⟨g.bijective, ?_⟩; ext B
  simp only [Set.mem_image, SetLike.mem_coe, mem_evenZeroSumSubmodule_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨toBoolRing (g '' ofBoolRing a), ?_, ofBoolRing_toBoolRing _⟩
    rw [ofBoolRing_toBoolRing, hval, isEvenZeroSumSet_image_embedFinSeven_iff hn]; exact ha
  · rintro ⟨b, hb, rfl⟩
    let A : Set ↥S := g.symm '' ofBoolRing b
    have hgA : g '' A = ofBoolRing b := Equiv.image_symm_image g (ofBoolRing b)
    refine ⟨A, ⟨toBoolRing A, ?_, ofBoolRing_toBoolRing A⟩, hgA⟩
    rw [ofBoolRing_toBoolRing, ← isEvenZeroSumSet_image_embedFinSeven_iff hn, ← hval, hgA]; exact hb
/-- `embedFinSeven hn` preserves and reflects `IsQuadCap` for subsets of `Fin 7 → ZMod 2`. -/
theorem isQuadCap_image_embedFinSeven_iff {n : ℕ} (hn : 7 ≤ n) (S : Set (Fin 7 → ZMod 2)) :
    IsQuadCap (embedFinSeven hn '' S) ↔ IsQuadCap S := by
  have hIso := isSubspaceIso_embedFinSeven hn S
  rw [isQuadCap_iff_forall_ne_zero_six_le_ncard, isQuadCap_iff_forall_ne_zero_six_le_ncard]
  refine ⟨fun hCap X hX ↦ ?_, fun hCap Y hY ↦ ?_⟩
  · rw [← hIso.ncard_ofBoolRing_subspaceLinearEquiv X]
    exact hCap _ fun h0 ↦ hX (hIso.subspaceLinearEquiv.injective (h0.trans (map_zero _).symm))
  · let X := hIso.subspaceLinearEquiv.symm Y
    have hXY : hIso.subspaceLinearEquiv X = Y := hIso.subspaceLinearEquiv.apply_symm_apply Y
    rw [← hXY, hIso.ncard_ofBoolRing_subspaceLinearEquiv X]
    exact hCap X fun h0 ↦ hY (by rw [← hXY, h0, map_zero])
/-- `embedFinSeven hn` preserves `Set.ncard` on subsets of `Fin 7 → ZMod 2`. -/
@[simp] theorem ncard_image_embedFinSeven {n : ℕ} (hn : 7 ≤ n) (S : Set (Fin 7 → ZMod 2)) :
    (embedFinSeven hn '' S).ncard = S.ncard :=
  Set.ncard_image_of_injective S (injective_embedFinSeven hn)
/-- `embedFinSeven hn` preserves `affineDim (ZMod 2)` on subsets of `Fin 7 → ZMod 2`. -/
@[simp] theorem affineDim_image_embedFinSeven {n : ℕ} (hn : 7 ≤ n) (S : Set (Fin 7 → ZMod 2)) :
    affineDim (ZMod 2) (embedFinSeven hn '' S) = affineDim (ZMod 2) S := by
  have himg : (embedFinSeven hn : (Fin 7 → ZMod 2) → _) '' S =
      ((embedFinSeven hn).toAffineMap : _ → _) '' S := rfl
  rw [affineDim_def, affineDim_def, himg, ← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective (embedFinSeven hn) (injective_embedFinSeven hn)
    (vectorSpan (ZMod 2) S)).finrank_eq.symm
/-- Subsets `S, T ⊆ Fin 7 → ZMod 2` have affinely equivalent images under `embedFinSeven hn` if
and only if `S` and `T` are affinely equivalent in `Fin 7 → ZMod 2`. -/
@[simp] theorem affinelyEquivalent_image_embedFinSeven_iff {n : ℕ} (hn : 7 ≤ n)
    (S T : Set (Fin 7 → ZMod 2)) :
    AffinelyEquivalent (ZMod 2) (embedFinSeven hn '' S) (embedFinSeven hn '' T) ↔
      AffinelyEquivalent (ZMod 2) S T := by
  rw [affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule,
    affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule]
  have hS := isSubspaceIso_embedFinSeven hn S; have hT := isSubspaceIso_embedFinSeven hn T
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨_, hS.trans (hg.trans hT.symm)⟩,
    fun ⟨g, hg⟩ ↦ ⟨_, hS.symm.trans (hg.trans hT)⟩⟩
end AmbientBasisAndEmbedding

section SupportInfrastructure
/-- Dependent vector family $w_k = \sum_{j \in I(k)} a_j \in \mathbb{F}_2^7$ associated to a
support template `I : Fin r → Finset (Fin 8)`. -/
def dim7SupportVec {r : ℕ} (I : Fin r → Finset (Fin 8)) (k : Fin r) : Fin 7 → ZMod 2 :=
  ∑ j ∈ I k, dim7BasisVec j
/-- Definitional equality for `dim7SupportVec`. -/
theorem dim7SupportVec_def {r : ℕ} (I : Fin r → Finset (Fin 8)) (k : Fin r) :
    dim7SupportVec I k = ∑ j ∈ I k, dim7BasisVec j := by rfl
/-- Coordinate evaluation of `dim7SupportVec`. -/
@[simp, grind =] theorem dim7SupportVec_apply {r : ℕ} (I : Fin r → Finset (Fin 8)) (k : Fin r)
    (j : Fin 7) : dim7SupportVec I k j = ∑ i ∈ I k, dim7BasisVec i j := Finset.sum_apply j _ _
/-- Subset $B \cup \{w_1, \dots, w_r\} \subseteq \mathbb{F}_2^7$ built from `I`. -/
def dim7SupportTemplate {r : ℕ} (I : Fin r → Finset (Fin 8)) : Set (Fin 7 → ZMod 2) :=
  dim7StdBasis ∪ Set.range (dim7SupportVec I)
/-- Definitional equality for `dim7SupportTemplate`. -/
theorem dim7SupportTemplate_def {r : ℕ} (I : Fin r → Finset (Fin 8)) :
    dim7SupportTemplate I = dim7StdBasis ∪ Set.range (dim7SupportVec I) := by rfl

/-- `dim7StdBasis` is an affine basis of `dim7SupportTemplate I` over `ZMod 2`. -/
theorem isAffineBasis_dim7SupportTemplate {r : ℕ} (I : Fin r → Finset (Fin 8)) :
    IsAffineBasis (ZMod 2) dim7StdBasis (dim7SupportTemplate I) :=
  ⟨Set.subset_union_left, affineIndependent_dim7BasisVec.range,
    le_antisymm (affineSpan_mono (ZMod 2) Set.subset_union_left)
      (by rw [affineSpan_dim7StdBasis]; exact le_top)⟩
private lemma injective_of_coord_eq {r : ℕ} {w : Fin r → (Fin 7 → ZMod 2)}
    (h : ∀ k₁ k₂ : Fin r, (∀ j : Fin 7, w k₁ j = w k₂ j) → k₁ = k₂) : Function.Injective w :=
  fun _ _ heq ↦ h _ _ (congr_fun heq)
private lemma disjoint_dim7StdBasis_range {r : ℕ} {w : Fin r → (Fin 7 → ZMod 2)}
    (h : ∀ k : Fin r, 2 ≤ (Finset.univ.filter fun j : Fin 7 ↦ w k j = 1).card) :
    Disjoint dim7StdBasis (Set.range w) := by
  rw [dim7StdBasis_def, Set.disjoint_iff]; rintro x ⟨⟨i, rfl⟩, ⟨k, hk⟩⟩
  have hle : (Finset.univ.filter fun j : Fin 7 ↦ dim7BasisVec i j = 1).card ≤ 1 := by
    fin_cases i <;> decide
  have hge := hk ▸ h k; omega
private lemma sumElim_dim7BasisVec_injective {r : ℕ} {w : Fin r → (Fin 7 → ZMod 2)}
    (hinj : Function.Injective w) (hdisj : Disjoint dim7StdBasis (Set.range w)) :
    Function.Injective (Sum.elim dim7BasisVec w) :=
  injective_dim7BasisVec.sumElim hinj fun j k hjk ↦
    Set.disjoint_left.mp hdisj (by rw [dim7StdBasis_def]; exact ⟨j, rfl⟩) ⟨k, hjk.symm⟩
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule (dim7SupportTemplate I)` from `I`. -/
noncomputable def dim7SupportBasis {r : ℕ} (I : Fin r → Finset (Fin 8))
    (hinj : Function.Injective (dim7SupportVec I))
    (hdisj : Disjoint dim7StdBasis (Set.range (dim7SupportVec I))) :
    Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule (dim7SupportTemplate I)) :=
  dependentZeroSumFinBasis (isAffineBasis_dim7SupportTemplate I)
    (Equiv.ofBijective
      (fun k ↦ ⟨dim7SupportVec I k, Set.mem_union_right _ (Set.mem_range_self k),
        fun hB ↦ Set.disjoint_left.mp hdisj hB (Set.mem_range_self k)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, hxS, hxB⟩ ↦
        hxS.elim (fun hB ↦ False.elim (hxB hB)) fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩)

private def dim7SupportVennCoord {r : ℕ} (I : Fin r → Finset (Fin 8)) :
    Fin 8 ⊕ Fin r → (Fin r → ZMod 2)
  | .inl j => fun i ↦ if j ∈ I i then 1 else 0
  | .inr k => fun i ↦ if i = k then 1 else 0
private lemma basisOddSupport_eq_image_dim7BasisVec {S : Set (Fin 7 → ZMod 2)}
    (hB : IsAffineBasis (ZMod 2) dim7StdBasis S)
    {u : ↥(S \ dim7StdBasis)} {J : Finset (Fin 8)} (hodd : Odd J.card)
    (hsum : ∑ j ∈ J, dim7BasisVec j = (u : Fin 7 → ZMod 2)) :
    basisOddSupport hB u = J.image dim7BasisVec := by
  apply basisOddSupport_eq_of_odd_sum hB u
  · rw [Finset.coe_image, dim7StdBasis_def]; exact Set.image_subset_range _ _
  · rwa [Finset.card_image_of_injective J injective_dim7BasisVec]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ injective_dim7BasisVec h), hsum]
private lemma ncard_dim7SupportTemplate {r : ℕ} (I : Fin r → Finset (Fin 8))
    (hinj : ∀ k₁ k₂ : Fin r,
      (∀ j : Fin 7, dim7SupportVec I k₁ j = dim7SupportVec I k₂ j) → k₁ = k₂)
    (hdisj : ∀ k : Fin r, 2 ≤ (Finset.univ.filter fun j : Fin 7 ↦ dim7SupportVec I k j = 1).card) :
    (dim7SupportTemplate I).ncard = 8 + r := by
  rw [dim7SupportTemplate_def, Set.ncard_union_eq (disjoint_dim7StdBasis_range hdisj),
    ncard_dim7StdBasis, Set.ncard_range_of_injective (injective_of_coord_eq hinj), Nat.card_fin]
private lemma affineDim_dim7SupportTemplate {r : ℕ} (I : Fin r → Finset (Fin 8)) :
    affineDim (ZMod 2) (dim7SupportTemplate I) = 7 := by
  have hcard := (isAffineBasis_dim7SupportTemplate I).ncard_eq_affineDim_zmod_two_add_one
    ⟨dim7BasisVec 0, Set.mem_union_left _ ⟨0, rfl⟩⟩
  rw [ncard_dim7StdBasis] at hcard; omega
private def dim7EnumPt {r : ℕ} (I : Fin r → Finset (Fin 8)) :
    Fin 8 ⊕ Fin r → ↥(dim7SupportTemplate I)
  | .inl j => ⟨dim7BasisVec j, Set.mem_union_left _ ⟨j, rfl⟩⟩
  | .inr k => ⟨dim7SupportVec I k, Set.mem_union_right _ ⟨k, rfl⟩⟩
private lemma coe_dim7EnumPt {r : ℕ} (I : Fin r → Finset (Fin 8)) (p : Fin 8 ⊕ Fin r) :
    ((dim7EnumPt I p : ↥(dim7SupportTemplate I)) : Fin 7 → ZMod 2) =
      Sum.elim dim7BasisVec (dim7SupportVec I) p := by cases p <;> rfl
private lemma dim7EnumPt_surjective {r : ℕ} (I : Fin r → Finset (Fin 8)) :
    Function.Surjective (dim7EnumPt I) := by
  rintro ⟨x, hxS⟩
  exact hxS.elim (fun ⟨j, hj⟩ ↦ ⟨.inl j, Subtype.ext hj⟩) fun ⟨k, hk⟩ ↦ ⟨.inr k, Subtype.ext hk⟩
private lemma vennRegionOf_dim7EnumPt_eq_vennCoord {r : ℕ} (I : Fin r → Finset (Fin 8))
    (hinj : Function.Injective (dim7SupportVec I))
    (hdisj : Disjoint dim7StdBasis (Set.range (dim7SupportVec I)))
    (hodd : ∀ k : Fin r, Odd (I k).card) (p : Fin 8 ⊕ Fin r) :
    vennRegionOf (evenZeroSumSubmodule (dim7SupportTemplate I)) (dim7EnumPt I p) =
      vennCoord (dim7SupportBasis I hinj hdisj) (dim7SupportVennCoord I p) := by
  let hB := isAffineBasis_dim7SupportTemplate I
  let e : Fin r ≃ ↥(dim7SupportTemplate I \ dim7StdBasis) := Equiv.ofBijective
    (fun k ↦ ⟨dim7SupportVec I k, Set.mem_union_right _ (Set.mem_range_self k),
      fun hB ↦ Set.disjoint_left.mp hdisj hB (Set.mem_range_self k)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, hxS, hxB⟩ ↦
      hxS.elim (fun hB ↦ False.elim (hxB hB)) fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
  have he : ∀ k : Fin r,
      ((e k : ↥(dim7SupportTemplate I \ dim7StdBasis)) : Fin 7 → ZMod 2) = dim7SupportVec I k :=
    fun k ↦ congrArg Subtype.val (Equiv.ofBijective_apply _ _ k)
  change vennRegionOf (evenZeroSumSubmodule (dim7SupportTemplate I)) (dim7EnumPt I p) =
    vennCoord (dependentZeroSumFinBasis hB e) (dim7SupportVennCoord I p)
  apply (vennCoord (dependentZeroSumFinBasis hB e)).symm.injective
  rw [LinearEquiv.symm_apply_apply]; cases p with
  | inl j =>
    have hjB : dim7BasisVec j ∈ dim7StdBasis := ⟨j, rfl⟩
    rw [show dim7EnumPt I (.inl j) = ⟨dim7BasisVec j, hB.subset hjB⟩ from rfl]
    ext i; classical
    rw [vennCoord_symm_vennRegionOf_basis_apply hB e hjB i,
      basisOddSupport_eq_image_dim7BasisVec hB (hodd i) (he i).symm]
    simp only [injective_dim7BasisVec.mem_finset_image, dim7SupportVennCoord]
  | inr k =>
    rw [show dim7EnumPt I (.inr k) = ⟨(e k).1, (e k).2.1⟩ from Subtype.ext (he k).symm,
      vennCoord_symm_vennRegionOf_dependent]
    ext i; simp [dim7SupportVennCoord, Pi.single_apply, eq_comm]
private lemma ncard_vennCoord_dim7SupportBasis {r : ℕ} (I : Fin r → Finset (Fin 8))
    {hinj : Function.Injective (dim7SupportVec I)}
    {hdisj : Disjoint dim7StdBasis (Set.range (dim7SupportVec I))}
    (hodd : ∀ k : Fin r, Odd (I k).card) (c : Fin r → ZMod 2) :
    (vennCoord (dim7SupportBasis I hinj hdisj) c).ncard =
      (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦ dim7SupportVennCoord I p = c).card := by
  let b := dim7SupportBasis I hinj hdisj
  have himg : Subtype.val '' (vennCoord b c).carrier =
      Sum.elim dim7BasisVec (dim7SupportVec I) ''
        (↑(Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦ dim7SupportVennCoord I p = c) : Set _) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      VennRegion.mem_carrier_iff]
    refine ⟨fun ⟨x, hx, hv⟩ ↦ ?_,
      fun ⟨p, hp, hv⟩ ↦ ⟨dim7EnumPt I p, ?_, (coe_dim7EnumPt I p).trans hv⟩⟩
    · obtain ⟨p, rfl⟩ := dim7EnumPt_surjective I x
      refine ⟨p, (vennCoord b).injective ?_, (coe_dim7EnumPt I p).symm.trans hv⟩
      rw [← vennRegionOf_dim7EnumPt_eq_vennCoord I hinj hdisj hodd, hx]
    · rw [vennRegionOf_dim7EnumPt_eq_vennCoord I hinj hdisj hodd, hp]
  rw [VennRegion.ncard_def, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_image_of_injective _ (sumElim_dim7BasisVec_injective hinj hdisj),
    Set.ncard_coe_finset]
private lemma isQuadCap_dim7SupportTemplate {r : ℕ} {I : Fin r → Finset (Fin 8)}
    (hinj : ∀ k₁ k₂ : Fin r,
      (∀ j : Fin 7, dim7SupportVec I k₁ j = dim7SupportVec I k₂ j) → k₁ = k₂)
    (hdisj : ∀ k : Fin r, 2 ≤ (Finset.univ.filter fun j : Fin 7 ↦ dim7SupportVec I k j = 1).card)
    (hodd : ∀ k : Fin r, Odd (I k).card)
    (hcap : ∀ c : Fin r → ZMod 2, c ≠ 0 →
      6 ≤ (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦
        dotProduct (dim7SupportVennCoord I p) c = 1).card) :
    IsQuadCap (dim7SupportTemplate I) := by
  let b := dim7SupportBasis I (injective_of_coord_eq hinj) (disjoint_dim7StdBasis_range hdisj)
  rw [isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord b]; intro c hc
  have heq : ∑ a ∈ Finset.univ.filter (fun a : Fin r → ZMod 2 ↦ dotProduct a c = 1),
      (vennCoord b a).ncard =
      (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦
        dotProduct (dim7SupportVennCoord I p) c = 1).card := by
    simp only [b, ncard_vennCoord_dim7SupportBasis I hodd]
    rw [Finset.card_eq_sum_card_fiberwise (f := dim7SupportVennCoord I)
      (t := Finset.univ.filter fun a : Fin r → ZMod 2 ↦ dotProduct a c = 1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
    refine Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card ?_
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hpa ↦ ⟨hpa ▸ (Finset.mem_filter.mp ha).2, hpa⟩, fun hp ↦ hp.2⟩
  rw [heq]; exact hcap c hc
private lemma vennCardMultiset_dim7Support {r : ℕ} {I : Fin r → Finset (Fin 8)} {hinj hdisj}
    (b : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule (dim7SupportTemplate I)))
    (hb : b = dim7SupportBasis I hinj hdisj) (hodd : ∀ k : Fin r, Odd (I k).card) {M : Multiset ℕ}
    (hM : ((Finset.univ : Finset (Fin r → ZMod 2)).val.map fun a ↦
      (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦ dim7SupportVennCoord I p = a).card) = M) :
    vennCardMultiset (evenZeroSumSubmodule (dim7SupportTemplate I)) = M := by
  rw [vennCardMultiset_eq_map_vennCoord b, ← hM]
  exact Multiset.map_congr rfl fun a _ ↦ hb ▸ ncard_vennCoord_dim7SupportBasis I hodd a
private lemma vennCoord_triple_eq_dim7Support {r : ℕ} {I₁ I₂ I₃ : Fin r → Finset (Fin 8)}
    {hinj₁ hdisj₁ hinj₂ hdisj₂ hinj₃ hdisj₃}
    (b₁ : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule (dim7SupportTemplate I₁)))
    (hb₁ : b₁ = dim7SupportBasis I₁ hinj₁ hdisj₁) (hodd₁ : ∀ k : Fin r, Odd (I₁ k).card)
    (b₂ : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule (dim7SupportTemplate I₂)))
    (hb₂ : b₂ = dim7SupportBasis I₂ hinj₂ hdisj₂) (hodd₂ : ∀ k : Fin r, Odd (I₂ k).card)
    (b₃ : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule (dim7SupportTemplate I₃)))
    (hb₃ : b₃ = dim7SupportBasis I₃ hinj₃ hdisj₃) (hodd₃ : ∀ k : Fin r, Odd (I₃ k).card)
    (a : Fin r → ZMod 2) {n₁ n₂ n₃ : ℕ}
    (hdec : ((Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦ dim7SupportVennCoord I₁ p = a).card,
      (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦ dim7SupportVennCoord I₂ p = a).card,
      (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦ dim7SupportVennCoord I₃ p = a).card) =
        (n₁, n₂, n₃)) :
    ((vennCoord b₁ a).ncard, (vennCoord b₂ a).ncard, (vennCoord b₃ a).ncard) = (n₁, n₂, n₃) := by
  rwa [hb₁, hb₂, hb₃, ncard_vennCoord_dim7SupportBasis I₁ hodd₁,
    ncard_vennCoord_dim7SupportBasis I₂ hodd₂, ncard_vennCoord_dim7SupportBasis I₃ hodd₃]
private lemma ncard_vennCoord_mulVec_dim7Support {r : ℕ} {I₁ I₂ : Fin r → Finset (Fin 8)}
    {hinj₁ hdisj₁ hinj₂ hdisj₂}
    (b₁ : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule (dim7SupportTemplate I₁)))
    (hb₁ : b₁ = dim7SupportBasis I₁ hinj₁ hdisj₁) (hodd₁ : ∀ k : Fin r, Odd (I₁ k).card)
    (b₂ : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule (dim7SupportTemplate I₂)))
    (hb₂ : b₂ = dim7SupportBasis I₂ hinj₂ hdisj₂) (hodd₂ : ∀ k : Fin r, Odd (I₂ k).card)
    (M : Matrix (Fin r) (Fin r) (ZMod 2))
    (hdec : ∀ a : Fin r → ZMod 2,
      (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦ dim7SupportVennCoord I₁ p = a).card =
        (Finset.univ.filter fun p : Fin 8 ⊕ Fin r ↦
          dim7SupportVennCoord I₂ p = M.mulVec a).card) (a : Fin r → ZMod 2) :
    (vennCoord b₁ a).ncard = (vennCoord b₂ (M.mulVec a)).ncard := by
  rw [hb₁, hb₂, ncard_vennCoord_dim7SupportBasis I₁ hodd₁,
    ncard_vennCoord_dim7SupportBasis I₂ hodd₂, hdec a]
private lemma affinelyEquivalent_of_mulVec_vennCoord_ncard {n r : ℕ} {S₁ S₂ : Set (Fin n → ZMod 2)}
    (b₁ : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S₁))
    (b₂ : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S₂))
    (M M_inv : Matrix (Fin r) (Fin r) (ZMod 2)) (hMul₁ : M_inv * M = 1) (hMul₂ : M * M_inv = 1)
    (hcard : ∀ a : Fin r → ZMod 2, (vennCoord b₁ a).ncard = (vennCoord b₂ (M.mulVec a)).ncard) :
    AffinelyEquivalent (ZMod 2) S₁ S₂ := by
  rw [affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard b₁ b₂]
  exact ⟨⟨M.mulVecLin, M_inv.mulVec, fun v ↦ by simp [Matrix.mulVec_mulVec, hMul₁],
    fun v ↦ by simp [Matrix.mulVec_mulVec, hMul₂]⟩, fun a ↦ (hcard a).symm⟩
end SupportInfrastructure

/-! ### 10-Caps of Dimension 7 -/

section Cap10Templates
/-- Support sets in `Fin 8` for the $7\text{-}5\text{-}(4)$ 10-cap template. -/
def cap10Support754 : Fin 2 → Finset (Fin 8) := ![{0, 1, 2, 3, 4, 5, 6}, {3, 4, 5, 6, 7}]
/-- Definitional equality for `cap10Support754`. -/
theorem cap10Support754_def :
    cap10Support754 = ![{0, 1, 2, 3, 4, 5, 6}, {3, 4, 5, 6, 7}] := by rfl
/-- Support sets in `Fin 8` for the $5\text{-}5\text{-}(2)$ 10-cap template. -/
def cap10Support552 : Fin 2 → Finset (Fin 8) := ![{0, 1, 2, 3, 4}, {3, 4, 5, 6, 7}]
/-- Definitional equality for `cap10Support552`. -/
theorem cap10Support552_def : cap10Support552 = ![{0, 1, 2, 3, 4}, {3, 4, 5, 6, 7}] := by rfl
/-- Support sets in `Fin 8` for the $5\text{-}5\text{-}(3)$ 10-cap template. -/
def cap10Support553 : Fin 2 → Finset (Fin 8) := ![{0, 1, 2, 3, 4}, {2, 3, 4, 5, 6}]
/-- Definitional equality for `cap10Support553`. -/
theorem cap10Support553_def : cap10Support553 = ![{0, 1, 2, 3, 4}, {2, 3, 4, 5, 6}] := by rfl
/-- The 7-dimensional 10-cap template of extended basis type $7\text{-}5\text{-}(4)$. -/
def cap10Template754 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap10Support754
/-- Definitional equality for `cap10Template754`. -/
theorem cap10Template754_def : cap10Template754 = dim7SupportTemplate cap10Support754 := by rfl
/-- The 7-dimensional 10-cap template of extended basis type $5\text{-}5\text{-}(2)$. -/
def cap10Template552 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap10Support552
/-- Definitional equality for `cap10Template552`. -/
theorem cap10Template552_def : cap10Template552 = dim7SupportTemplate cap10Support552 := by rfl
/-- The 7-dimensional 10-cap template of extended basis type $5\text{-}5\text{-}(3)$. -/
def cap10Template553 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap10Support553
/-- Definitional equality for `cap10Template553`. -/
theorem cap10Template553_def : cap10Template553 = dim7SupportTemplate cap10Support553 := by rfl
/-- `dim7StdBasis` is an affine basis of `cap10Template754` over `ZMod 2`. -/
theorem isAffineBasis_cap10Template754 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap10Template754 :=
  isAffineBasis_dim7SupportTemplate cap10Support754
/-- `dim7StdBasis` is an affine basis of `cap10Template552` over `ZMod 2`. -/
theorem isAffineBasis_cap10Template552 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap10Template552 :=
  isAffineBasis_dim7SupportTemplate cap10Support552
/-- `dim7StdBasis` is an affine basis of `cap10Template553` over `ZMod 2`. -/
theorem isAffineBasis_cap10Template553 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap10Template553 :=
  isAffineBasis_dim7SupportTemplate cap10Support553
/-- `cap10Template754` has cardinality `10`. -/
@[simp] theorem ncard_cap10Template754 : cap10Template754.ncard = 10 :=
  ncard_dim7SupportTemplate cap10Support754 (by decide) (by decide)
/-- `cap10Template552` has cardinality `10`. -/
@[simp] theorem ncard_cap10Template552 : cap10Template552.ncard = 10 :=
  ncard_dim7SupportTemplate cap10Support552 (by decide) (by decide)
/-- `cap10Template553` has cardinality `10`. -/
@[simp] theorem ncard_cap10Template553 : cap10Template553.ncard = 10 :=
  ncard_dim7SupportTemplate cap10Support553 (by decide) (by decide)
/-- `cap10Template754` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap10Template754 : affineDim (ZMod 2) cap10Template754 = 7 :=
  affineDim_dim7SupportTemplate cap10Support754
/-- `cap10Template552` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap10Template552 : affineDim (ZMod 2) cap10Template552 = 7 :=
  affineDim_dim7SupportTemplate cap10Support552
/-- `cap10Template553` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap10Template553 : affineDim (ZMod 2) cap10Template553 = 7 :=
  affineDim_dim7SupportTemplate cap10Support553
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap10Template754`. -/
noncomputable def cap10Basis754 :
    Module.Basis (Fin 2) (ZMod 2) (evenZeroSumSubmodule cap10Template754) :=
  dim7SupportBasis cap10Support754 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap10Template552`. -/
noncomputable def cap10Basis552 :
    Module.Basis (Fin 2) (ZMod 2) (evenZeroSumSubmodule cap10Template552) :=
  dim7SupportBasis cap10Support552 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap10Template553`. -/
noncomputable def cap10Basis553 :
    Module.Basis (Fin 2) (ZMod 2) (evenZeroSumSubmodule cap10Template553) :=
  dim7SupportBasis cap10Support553 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- `cap10Template754` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap10Template754 : IsQuadCap cap10Template754 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- `cap10Template552` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap10Template552 : IsQuadCap cap10Template552 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- `cap10Template553` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap10Template553 : IsQuadCap cap10Template553 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- Venn region cardinalities across all four bitstrings in $\mathbb{F}_2^2$ for the three
7-dimensional 10-cap templates. -/
theorem cap10_vennCoord_ncard_table :
    let t := fun a : Fin 2 → ZMod 2 ↦
      ((vennCoord cap10Basis754 a).ncard, (vennCoord cap10Basis552 a).ncard,
        (vennCoord cap10Basis553 a).ncard)
    t ![0, 0] = (0, 0, 1) ∧ t ![1, 0] = (4, 4, 3) ∧
      t ![0, 1] = (2, 4, 3) ∧ t ![1, 1] = (4, 2, 3) := by
  intro t
  have h : ∀ {a : Fin 2 → ZMod 2} {n₁ n₂ n₃ : ℕ},
      ((Finset.univ.filter fun p ↦ dim7SupportVennCoord cap10Support754 p = a).card,
        (Finset.univ.filter fun p ↦ dim7SupportVennCoord cap10Support552 p = a).card,
        (Finset.univ.filter fun p ↦ dim7SupportVennCoord cap10Support553 p = a).card) =
        (n₁, n₂, n₃) → t a = (n₁, n₂, n₃) := fun {a _ _ _} hn ↦
    vennCoord_triple_eq_dim7Support cap10Basis754 rfl (by decide) cap10Basis552 rfl (by decide)
      cap10Basis553 rfl (by decide) a hn
  exact ⟨h (by decide), h (by decide), h (by decide), h (by decide)⟩
/-- `cap10Template754` has Venn cardinality multiset `[0, 2, 4, 4]`. -/
theorem vennCardMultiset_cap10Template754 :
    vennCardMultiset (evenZeroSumSubmodule cap10Template754) = ([0, 2, 4, 4] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap10Basis754 rfl (by decide) (by decide)
/-- `cap10Template552` has Venn cardinality multiset `[0, 2, 4, 4]`. -/
theorem vennCardMultiset_cap10Template552 :
    vennCardMultiset (evenZeroSumSubmodule cap10Template552) = ([0, 2, 4, 4] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap10Basis552 rfl (by decide) (by decide)
/-- `cap10Template553` has Venn cardinality multiset `[1, 3, 3, 3]`. -/
theorem vennCardMultiset_cap10Template553 :
    vennCardMultiset (evenZeroSumSubmodule cap10Template553) = ([1, 3, 3, 3] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap10Basis553 rfl (by decide) (by decide)
/-- `cap10Template754` has `0` isolated points (`(0 : VennRegion _).ncard = 0`). -/
@[simp] theorem ncard_zero_vennRegion_cap10Template754 :
    (0 : VennRegion (evenZeroSumSubmodule cap10Template754)).ncard = 0 := by
  rw [← map_zero (vennCoord cap10Basis754), show (0 : Fin 2 → ZMod 2) = ![0, 0] by decide]
  exact congrArg Prod.fst cap10_vennCoord_ncard_table.1
/-- `cap10Template552` has `0` isolated points (`(0 : VennRegion _).ncard = 0`). -/
@[simp] theorem ncard_zero_vennRegion_cap10Template552 :
    (0 : VennRegion (evenZeroSumSubmodule cap10Template552)).ncard = 0 := by
  rw [← map_zero (vennCoord cap10Basis552), show (0 : Fin 2 → ZMod 2) = ![0, 0] by decide]
  exact congrArg (fun x ↦ x.2.1) cap10_vennCoord_ncard_table.1
/-- `cap10Template553` has `1` isolated point (`(0 : VennRegion _).ncard = 1`). -/
@[simp] theorem ncard_zero_vennRegion_cap10Template553 :
    (0 : VennRegion (evenZeroSumSubmodule cap10Template553)).ncard = 1 := by
  rw [← map_zero (vennCoord cap10Basis553), show (0 : Fin 2 → ZMod 2) = ![0, 0] by decide]
  exact congrArg (fun x ↦ x.2.2) cap10_vennCoord_ncard_table.1
private def cap10EquivMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![0, 1]]
/-- `cap10Template754` and `cap10Template552` are affinely equivalent over `ZMod 2`. -/
theorem affinelyEquivalent_cap10Template754_cap10Template552 :
    AffinelyEquivalent (ZMod 2) cap10Template754 cap10Template552 :=
  affinelyEquivalent_of_mulVec_vennCoord_ncard cap10Basis754 cap10Basis552
    cap10EquivMatrix cap10EquivMatrix (by decide) (by decide)
    (ncard_vennCoord_mulVec_dim7Support cap10Basis754 rfl (by decide)
      cap10Basis552 rfl (by decide) cap10EquivMatrix (by decide))
/-- `cap10Template754` and `cap10Template553` are not affinely equivalent over `ZMod 2`. -/
theorem not_affinelyEquivalent_cap10Template754_cap10Template553 :
    ¬ AffinelyEquivalent (ZMod 2) cap10Template754 cap10Template553 := by
  intro h; have hiso := h.ncard_isolatedPoints_eq
  rw [ncard_zero_vennRegion_cap10Template754, ncard_zero_vennRegion_cap10Template553] at hiso
  exact zero_ne_one hiso
/-- `cap10Template552` and `cap10Template553` are not affinely equivalent over `ZMod 2`. -/
theorem not_affinelyEquivalent_cap10Template552_cap10Template553 :
    ¬ AffinelyEquivalent (ZMod 2) cap10Template552 cap10Template553 :=
  fun h ↦ not_affinelyEquivalent_cap10Template754_cap10Template553
    (affinelyEquivalent_cap10Template754_cap10Template552.trans h)
end Cap10Templates

/-! ### 11-Caps of Dimension 7 -/

section Cap11Templates
/-- Support sets in `Fin 8` for the $7\text{-}5\text{-}5\text{-}(4,4,3)$ 11-cap template. -/
def cap11Support755443 : Fin 3 → Finset (Fin 8) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {3, 4, 5, 6, 7}, {0, 1, 5, 6, 7}]
/-- Definitional equality for `cap11Support755443`. -/
theorem cap11Support755443_def :
    cap11Support755443 = ![{0, 1, 2, 3, 4, 5, 6}, {3, 4, 5, 6, 7}, {0, 1, 5, 6, 7}] := by rfl
/-- Support sets in `Fin 8` for the $5\text{-}5\text{-}5\text{-}(3,3,3)$ 11-cap template. -/
def cap11Support555333 : Fin 3 → Finset (Fin 8) :=
  ![{0, 1, 2, 3, 4}, {2, 3, 4, 5, 6}, {0, 2, 3, 5, 7}]
/-- Definitional equality for `cap11Support555333`. -/
theorem cap11Support555333_def :
    cap11Support555333 = ![{0, 1, 2, 3, 4}, {2, 3, 4, 5, 6}, {0, 2, 3, 5, 7}] := by rfl
/-- Support sets in `Fin 8` for the $5\text{-}5\text{-}5\text{-}(3,3,2)$ 11-cap template. -/
def cap11Support555332 : Fin 3 → Finset (Fin 8) :=
  ![{0, 1, 2, 3, 4}, {2, 3, 4, 5, 6}, {0, 1, 2, 6, 7}]
/-- Definitional equality for `cap11Support555332`. -/
theorem cap11Support555332_def :
    cap11Support555332 = ![{0, 1, 2, 3, 4}, {2, 3, 4, 5, 6}, {0, 1, 2, 6, 7}] := by rfl
/-- The 7-dimensional 11-cap template of type $7\text{-}5\text{-}5\text{-}(4,4,3)$. -/
def cap11Template755443 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap11Support755443
/-- Definitional equality for `cap11Template755443`. -/
theorem cap11Template755443_def : cap11Template755443 = dim7SupportTemplate cap11Support755443 :=
  by rfl
/-- The 7-dimensional 11-cap template of type $5\text{-}5\text{-}5\text{-}(3,3,3)$. -/
def cap11Template555333 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap11Support555333
/-- Definitional equality for `cap11Template555333`. -/
theorem cap11Template555333_def : cap11Template555333 = dim7SupportTemplate cap11Support555333 :=
  by rfl
/-- The 7-dimensional 11-cap template of type $5\text{-}5\text{-}5\text{-}(3,3,2)$. -/
def cap11Template555332 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap11Support555332
/-- Definitional equality for `cap11Template555332`. -/
theorem cap11Template555332_def : cap11Template555332 = dim7SupportTemplate cap11Support555332 :=
  by rfl
/-- `dim7StdBasis` is an affine basis of `cap11Template755443` over `ZMod 2`. -/
theorem isAffineBasis_cap11Template755443 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap11Template755443 :=
  isAffineBasis_dim7SupportTemplate cap11Support755443
/-- `dim7StdBasis` is an affine basis of `cap11Template555333` over `ZMod 2`. -/
theorem isAffineBasis_cap11Template555333 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap11Template555333 :=
  isAffineBasis_dim7SupportTemplate cap11Support555333
/-- `dim7StdBasis` is an affine basis of `cap11Template555332` over `ZMod 2`. -/
theorem isAffineBasis_cap11Template555332 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap11Template555332 :=
  isAffineBasis_dim7SupportTemplate cap11Support555332
/-- `cap11Template755443` has cardinality `11`. -/
@[simp] theorem ncard_cap11Template755443 : cap11Template755443.ncard = 11 :=
  ncard_dim7SupportTemplate cap11Support755443 (by decide) (by decide)
/-- `cap11Template555333` has cardinality `11`. -/
@[simp] theorem ncard_cap11Template555333 : cap11Template555333.ncard = 11 :=
  ncard_dim7SupportTemplate cap11Support555333 (by decide) (by decide)
/-- `cap11Template555332` has cardinality `11`. -/
@[simp] theorem ncard_cap11Template555332 : cap11Template555332.ncard = 11 :=
  ncard_dim7SupportTemplate cap11Support555332 (by decide) (by decide)
/-- `cap11Template755443` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap11Template755443 : affineDim (ZMod 2) cap11Template755443 = 7 :=
  affineDim_dim7SupportTemplate cap11Support755443
/-- `cap11Template555333` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap11Template555333 : affineDim (ZMod 2) cap11Template555333 = 7 :=
  affineDim_dim7SupportTemplate cap11Support555333
/-- `cap11Template555332` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap11Template555332 : affineDim (ZMod 2) cap11Template555332 = 7 :=
  affineDim_dim7SupportTemplate cap11Support555332
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap11Template755443`. -/
noncomputable def cap11Basis755443 :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule cap11Template755443) :=
  dim7SupportBasis cap11Support755443 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap11Template555333`. -/
noncomputable def cap11Basis555333 :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule cap11Template555333) :=
  dim7SupportBasis cap11Support555333 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap11Template555332`. -/
noncomputable def cap11Basis555332 :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule cap11Template555332) :=
  dim7SupportBasis cap11Support555332 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- `cap11Template755443` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap11Template755443 : IsQuadCap cap11Template755443 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- `cap11Template555333` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap11Template555333 : IsQuadCap cap11Template555333 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- `cap11Template555332` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap11Template555332 : IsQuadCap cap11Template555332 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- Venn region cardinalities across all eight bitstrings in $\mathbb{F}_2^3$ for the three
7-dimensional 11-cap templates. -/
theorem cap11_vennCoord_ncard_table :
    let t := fun a : Fin 3 → ZMod 2 ↦
      ((vennCoord cap11Basis755443 a).ncard, (vennCoord cap11Basis555333 a).ncard,
        (vennCoord cap11Basis555332 a).ncard)
    t ![0, 0, 0] = (0, 0, 0) ∧ t ![1, 0, 0] = (2, 2, 1) ∧
      t ![0, 1, 0] = (1, 2, 2) ∧ t ![0, 0, 1] = (1, 2, 2) ∧
      t ![1, 1, 0] = (2, 1, 2) ∧ t ![0, 1, 1] = (1, 1, 1) ∧
      t ![1, 0, 1] = (2, 1, 2) ∧ t ![1, 1, 1] = (2, 2, 1) := by
  intro t
  have h : ∀ {a : Fin 3 → ZMod 2} {n₁ n₂ n₃ : ℕ},
      ((Finset.univ.filter fun p ↦ dim7SupportVennCoord cap11Support755443 p = a).card,
        (Finset.univ.filter fun p ↦ dim7SupportVennCoord cap11Support555333 p = a).card,
        (Finset.univ.filter fun p ↦ dim7SupportVennCoord cap11Support555332 p = a).card) =
        (n₁, n₂, n₃) → t a = (n₁, n₂, n₃) := fun {a _ _ _} hn ↦
    vennCoord_triple_eq_dim7Support cap11Basis755443 rfl (by decide) cap11Basis555333 rfl
      (by decide) cap11Basis555332 rfl (by decide) a hn
  exact ⟨h (by decide), h (by decide), h (by decide), h (by decide),
    h (by decide), h (by decide), h (by decide), h (by decide)⟩
/-- `cap11Template755443` has Venn cardinality multiset `[0, 1, 1, 1, 2, 2, 2, 2]`. -/
theorem vennCardMultiset_cap11Template755443 :
    vennCardMultiset (evenZeroSumSubmodule cap11Template755443) =
      ([0, 1, 1, 1, 2, 2, 2, 2] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap11Basis755443 rfl (by decide) (by decide)
/-- `cap11Template555333` has Venn cardinality multiset `[0, 1, 1, 1, 2, 2, 2, 2]`. -/
theorem vennCardMultiset_cap11Template555333 :
    vennCardMultiset (evenZeroSumSubmodule cap11Template555333) =
      ([0, 1, 1, 1, 2, 2, 2, 2] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap11Basis555333 rfl (by decide) (by decide)
/-- `cap11Template555332` has Venn cardinality multiset `[0, 1, 1, 1, 2, 2, 2, 2]`. -/
theorem vennCardMultiset_cap11Template555332 :
    vennCardMultiset (evenZeroSumSubmodule cap11Template555332) =
      ([0, 1, 1, 1, 2, 2, 2, 2] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap11Basis555332 rfl (by decide) (by decide)
/-- Matrix $A$ aligning Venn counts from `cap11Template755443` to `cap11Template555333`. -/
def cap11MatrixA : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
/-- Definitional equality for `cap11MatrixA`. -/
theorem cap11MatrixA_def :
    cap11MatrixA = Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] := by rfl
private def cap11MatrixAInv : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1]]
/-- Matrix $B$ aligning Venn counts from `cap11Template555333` to `cap11Template555332`. -/
def cap11MatrixB : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
/-- Definitional equality for `cap11MatrixB`. -/
theorem cap11MatrixB_def :
    cap11MatrixB = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]] := by rfl
/-- `cap11MatrixA` preserves Venn counts from `cap11Basis755443` to `cap11Basis555333`. -/
theorem ncard_vennCoord_cap11Basis755443_eq_mulVec (a : Fin 3 → ZMod 2) :
    (vennCoord cap11Basis755443 a).ncard =
      (vennCoord cap11Basis555333 (cap11MatrixA.mulVec a)).ncard :=
  ncard_vennCoord_mulVec_dim7Support cap11Basis755443 rfl (by decide)
    cap11Basis555333 rfl (by decide) cap11MatrixA (by decide) a
/-- `cap11MatrixB` preserves Venn counts from `cap11Basis555333` to `cap11Basis555332`. -/
theorem ncard_vennCoord_cap11Basis555333_eq_mulVec (a : Fin 3 → ZMod 2) :
    (vennCoord cap11Basis555333 a).ncard =
      (vennCoord cap11Basis555332 (cap11MatrixB.mulVec a)).ncard :=
  ncard_vennCoord_mulVec_dim7Support cap11Basis555333 rfl (by decide)
    cap11Basis555332 rfl (by decide) cap11MatrixB (by decide) a
/-- `cap11Template755443` and `cap11Template555333` are affinely equivalent over `ZMod 2`. -/
theorem affinelyEquivalent_cap11Template755443_cap11Template555333 :
    AffinelyEquivalent (ZMod 2) cap11Template755443 cap11Template555333 :=
  affinelyEquivalent_of_mulVec_vennCoord_ncard cap11Basis755443 cap11Basis555333
    cap11MatrixA cap11MatrixAInv (by decide) (by decide) ncard_vennCoord_cap11Basis755443_eq_mulVec
/-- `cap11Template555333` and `cap11Template555332` are affinely equivalent over `ZMod 2`. -/
theorem affinelyEquivalent_cap11Template555333_cap11Template555332 :
    AffinelyEquivalent (ZMod 2) cap11Template555333 cap11Template555332 :=
  affinelyEquivalent_of_mulVec_vennCoord_ncard cap11Basis555333 cap11Basis555332
    cap11MatrixB cap11MatrixB (by decide) (by decide) ncard_vennCoord_cap11Basis555333_eq_mulVec
/-- `cap11Template755443` and `cap11Template555332` are affinely equivalent over `ZMod 2`. -/
theorem affinelyEquivalent_cap11Template755443_cap11Template555332 :
    AffinelyEquivalent (ZMod 2) cap11Template755443 cap11Template555332 :=
  affinelyEquivalent_cap11Template755443_cap11Template555333.trans
    affinelyEquivalent_cap11Template555333_cap11Template555332
end Cap11Templates

/-! ### 12-Caps of Dimension 7 -/

section Cap12Templates
/-- Support sets in `Fin 8` for the $7\text{-}5\text{-}5\text{-}5\text{-}(4,4,4,3,3,3)$ template. -/
def cap12Support7555444333 : Fin 4 → Finset (Fin 8) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {3, 4, 5, 6, 7}, {0, 1, 5, 6, 7}, {0, 2, 4, 6, 7}]
/-- Definitional equality for `cap12Support7555444333`. -/
theorem cap12Support7555444333_def : cap12Support7555444333 =
    ![{0, 1, 2, 3, 4, 5, 6}, {3, 4, 5, 6, 7}, {0, 1, 5, 6, 7}, {0, 2, 4, 6, 7}] := by rfl
/-- Support sets in `Fin 8` for the $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,3)$ template. -/
def cap12Support5555233333 : Fin 4 → Finset (Fin 8) :=
  ![{0, 1, 2, 3, 4}, {0, 1, 2, 6, 7}, {2, 3, 4, 5, 6}, {1, 2, 3, 5, 7}]
/-- Definitional equality for `cap12Support5555233333`. -/
theorem cap12Support5555233333_def : cap12Support5555233333 =
    ![{0, 1, 2, 3, 4}, {0, 1, 2, 6, 7}, {2, 3, 4, 5, 6}, {1, 2, 3, 5, 7}] := by rfl
/-- Support sets in `Fin 8` for the $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,2)$ template. -/
def cap12Support5555233332 : Fin 4 → Finset (Fin 8) :=
  ![{0, 1, 2, 3, 4}, {0, 1, 2, 6, 7}, {2, 3, 4, 5, 6}, {1, 3, 5, 6, 7}]
/-- Definitional equality for `cap12Support5555233332`. -/
theorem cap12Support5555233332_def : cap12Support5555233332 =
    ![{0, 1, 2, 3, 4}, {0, 1, 2, 6, 7}, {2, 3, 4, 5, 6}, {1, 3, 5, 6, 7}] := by rfl
/-- 7-dimensional 12-cap template of type $7\text{-}5\text{-}5\text{-}5\text{-}(4,4,4,3,3,3)$. -/
def cap12Template7555444333 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap12Support7555444333
/-- Definitional equality for `cap12Template7555444333`. -/
theorem cap12Template7555444333_def :
    cap12Template7555444333 = dim7SupportTemplate cap12Support7555444333 := by rfl
/-- 7-dimensional 12-cap template of type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,3)$. -/
def cap12Template5555233333 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap12Support5555233333
/-- Definitional equality for `cap12Template5555233333`. -/
theorem cap12Template5555233333_def :
    cap12Template5555233333 = dim7SupportTemplate cap12Support5555233333 := by rfl
/-- 7-dimensional 12-cap template of type $5\text{-}5\text{-}5\text{-}5\text{-}(2,3,3,3,3,2)$. -/
def cap12Template5555233332 : Set (Fin 7 → ZMod 2) := dim7SupportTemplate cap12Support5555233332
/-- Definitional equality for `cap12Template5555233332`. -/
theorem cap12Template5555233332_def :
    cap12Template5555233332 = dim7SupportTemplate cap12Support5555233332 := by rfl
/-- `dim7StdBasis` is an affine basis of `cap12Template7555444333` over `ZMod 2`. -/
theorem isAffineBasis_cap12Template7555444333 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap12Template7555444333 :=
  isAffineBasis_dim7SupportTemplate cap12Support7555444333
/-- `dim7StdBasis` is an affine basis of `cap12Template5555233333` over `ZMod 2`. -/
theorem isAffineBasis_cap12Template5555233333 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap12Template5555233333 :=
  isAffineBasis_dim7SupportTemplate cap12Support5555233333
/-- `dim7StdBasis` is an affine basis of `cap12Template5555233332` over `ZMod 2`. -/
theorem isAffineBasis_cap12Template5555233332 :
    IsAffineBasis (ZMod 2) dim7StdBasis cap12Template5555233332 :=
  isAffineBasis_dim7SupportTemplate cap12Support5555233332
/-- `cap12Template7555444333` has cardinality `12`. -/
@[simp] theorem ncard_cap12Template7555444333 : cap12Template7555444333.ncard = 12 :=
  ncard_dim7SupportTemplate cap12Support7555444333 (by decide) (by decide)
/-- `cap12Template5555233333` has cardinality `12`. -/
@[simp] theorem ncard_cap12Template5555233333 : cap12Template5555233333.ncard = 12 :=
  ncard_dim7SupportTemplate cap12Support5555233333 (by decide) (by decide)
/-- `cap12Template5555233332` has cardinality `12`. -/
@[simp] theorem ncard_cap12Template5555233332 : cap12Template5555233332.ncard = 12 :=
  ncard_dim7SupportTemplate cap12Support5555233332 (by decide) (by decide)
/-- `cap12Template7555444333` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap12Template7555444333 :
    affineDim (ZMod 2) cap12Template7555444333 = 7 :=
  affineDim_dim7SupportTemplate cap12Support7555444333
/-- `cap12Template5555233333` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap12Template5555233333 :
    affineDim (ZMod 2) cap12Template5555233333 = 7 :=
  affineDim_dim7SupportTemplate cap12Support5555233333
/-- `cap12Template5555233332` has affine dimension `7` over `ZMod 2`. -/
@[simp] theorem affineDim_cap12Template5555233332 :
    affineDim (ZMod 2) cap12Template5555233332 = 7 :=
  affineDim_dim7SupportTemplate cap12Support5555233332
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap12Template7555444333`. -/
noncomputable def cap12Basis7555444333 :
    Module.Basis (Fin 4) (ZMod 2) (evenZeroSumSubmodule cap12Template7555444333) :=
  dim7SupportBasis cap12Support7555444333 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap12Template5555233333`. -/
noncomputable def cap12Basis5555233333 :
    Module.Basis (Fin 4) (ZMod 2) (evenZeroSumSubmodule cap12Template5555233333) :=
  dim7SupportBasis cap12Support5555233333 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule cap12Template5555233332`. -/
noncomputable def cap12Basis5555233332 :
    Module.Basis (Fin 4) (ZMod 2) (evenZeroSumSubmodule cap12Template5555233332) :=
  dim7SupportBasis cap12Support5555233332 (by exact injective_of_coord_eq (by decide))
    (by exact disjoint_dim7StdBasis_range (by decide))
/-- `cap12Template7555444333` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap12Template7555444333 : IsQuadCap cap12Template7555444333 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- `cap12Template5555233333` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap12Template5555233333 : IsQuadCap cap12Template5555233333 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- `cap12Template5555233332` is a quad cap in $\mathbb{F}_2^7$. -/
theorem isQuadCap_cap12Template5555233332 : IsQuadCap cap12Template5555233332 :=
  isQuadCap_dim7SupportTemplate (by decide) (by decide) (by decide) (by decide)
/-- Venn region cardinalities across all sixteen bitstrings in $\mathbb{F}_2^4$ for the three
7-dimensional 12-cap templates. -/
theorem cap12_vennCoord_ncard_table :
    let t := fun a : Fin 4 → ZMod 2 ↦
      ((vennCoord cap12Basis7555444333 a).ncard, (vennCoord cap12Basis5555233333 a).ncard,
        (vennCoord cap12Basis5555233332 a).ncard)
    t ![0, 0, 0, 0] = (0, 0, 0) ∧ t ![1, 0, 0, 0] = (1, 1, 1) ∧
      t ![0, 1, 0, 0] = (1, 1, 1) ∧ t ![0, 0, 1, 0] = (1, 1, 1) ∧
      t ![0, 0, 0, 1] = (1, 1, 1) ∧ t ![1, 1, 0, 0] = (1, 1, 1) ∧
      t ![1, 0, 1, 0] = (1, 1, 1) ∧ t ![1, 0, 0, 1] = (1, 0, 0) ∧
      t ![0, 1, 1, 0] = (0, 1, 0) ∧ t ![0, 1, 0, 1] = (0, 1, 1) ∧
      t ![0, 0, 1, 1] = (0, 1, 1) ∧ t ![1, 1, 1, 0] = (1, 0, 1) ∧
      t ![1, 1, 0, 1] = (1, 1, 1) ∧ t ![1, 0, 1, 1] = (1, 1, 1) ∧
      t ![0, 1, 1, 1] = (1, 0, 1) ∧ t ![1, 1, 1, 1] = (1, 1, 0) := by
  intro t
  have h : ∀ {a : Fin 4 → ZMod 2} {n₁ n₂ n₃ : ℕ},
      ((Finset.univ.filter fun p ↦ dim7SupportVennCoord cap12Support7555444333 p = a).card,
        (Finset.univ.filter fun p ↦ dim7SupportVennCoord cap12Support5555233333 p = a).card,
        (Finset.univ.filter fun p ↦ dim7SupportVennCoord cap12Support5555233332 p = a).card) =
        (n₁, n₂, n₃) → t a = (n₁, n₂, n₃) := fun {a _ _ _} hn ↦
    vennCoord_triple_eq_dim7Support cap12Basis7555444333 rfl (by decide)
      cap12Basis5555233333 rfl (by decide) cap12Basis5555233332 rfl (by decide) a hn
  exact ⟨h (by decide), h (by decide), h (by decide), h (by decide),
    h (by decide), h (by decide), h (by decide), h (by decide),
    h (by decide), h (by decide), h (by decide), h (by decide),
    h (by decide), h (by decide), h (by decide), h (by decide)⟩
/-- `cap12Template7555444333` has Venn cardinality multiset with four `0`s and twelve `1`s. -/
theorem vennCardMultiset_cap12Template7555444333 :
    vennCardMultiset (evenZeroSumSubmodule cap12Template7555444333) =
      ([0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap12Basis7555444333 rfl (by decide) (by decide)
/-- `cap12Template5555233333` has Venn cardinality multiset with four `0`s and twelve `1`s. -/
theorem vennCardMultiset_cap12Template5555233333 :
    vennCardMultiset (evenZeroSumSubmodule cap12Template5555233333) =
      ([0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap12Basis5555233333 rfl (by decide) (by decide)
/-- `cap12Template5555233332` has Venn cardinality multiset with four `0`s and twelve `1`s. -/
theorem vennCardMultiset_cap12Template5555233332 :
    vennCardMultiset (evenZeroSumSubmodule cap12Template5555233332) =
      ([0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Multiset ℕ) :=
  vennCardMultiset_dim7Support cap12Basis5555233332 rfl (by decide) (by decide)
/-- Matrix $A$ aligning Venn counts from `cap12Template7555444333` to `cap12Template5555233333`.
-/
def cap12MatrixA : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
/-- Definitional equality for `cap12MatrixA`. -/
theorem cap12MatrixA_def :
    cap12MatrixA = Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] := by
  rfl
private def cap12MatrixAInv : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 0]]
/-- Matrix $B$ aligning Venn counts from `cap12Template5555233333` to `cap12Template5555233332`.
-/
def cap12MatrixB : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
/-- Definitional equality for `cap12MatrixB`. -/
theorem cap12MatrixB_def :
    cap12MatrixB = Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  rfl
/-- `cap12MatrixA` preserves Venn counts from `cap12Basis7555444333` to `cap12Basis5555233333`. -/
theorem ncard_vennCoord_cap12Basis7555444333_eq_mulVec (a : Fin 4 → ZMod 2) :
    (vennCoord cap12Basis7555444333 a).ncard =
      (vennCoord cap12Basis5555233333 (cap12MatrixA.mulVec a)).ncard :=
  ncard_vennCoord_mulVec_dim7Support cap12Basis7555444333 rfl (by decide)
    cap12Basis5555233333 rfl (by decide) cap12MatrixA (by decide) a
/-- `cap12MatrixB` preserves Venn counts from `cap12Basis5555233333` to `cap12Basis5555233332`. -/
theorem ncard_vennCoord_cap12Basis5555233333_eq_mulVec (a : Fin 4 → ZMod 2) :
    (vennCoord cap12Basis5555233333 a).ncard =
      (vennCoord cap12Basis5555233332 (cap12MatrixB.mulVec a)).ncard :=
  ncard_vennCoord_mulVec_dim7Support cap12Basis5555233333 rfl (by decide)
    cap12Basis5555233332 rfl (by decide) cap12MatrixB (by decide) a
/-- `cap12Template7555444333` and `cap12Template5555233333` are `ZMod 2`-affinely equivalent. -/
theorem affinelyEquivalent_cap12Template7555444333_cap12Template5555233333 :
    AffinelyEquivalent (ZMod 2) cap12Template7555444333 cap12Template5555233333 :=
  affinelyEquivalent_of_mulVec_vennCoord_ncard cap12Basis7555444333 cap12Basis5555233333
    cap12MatrixA cap12MatrixAInv (by decide) (by decide)
    ncard_vennCoord_cap12Basis7555444333_eq_mulVec
/-- `cap12Template5555233333` and `cap12Template5555233332` are `ZMod 2`-affinely equivalent. -/
theorem affinelyEquivalent_cap12Template5555233333_cap12Template5555233332 :
    AffinelyEquivalent (ZMod 2) cap12Template5555233333 cap12Template5555233332 :=
  affinelyEquivalent_of_mulVec_vennCoord_ncard cap12Basis5555233333 cap12Basis5555233332
    cap12MatrixB cap12MatrixB (by decide) (by decide)
    ncard_vennCoord_cap12Basis5555233333_eq_mulVec
/-- `cap12Template7555444333` and `cap12Template5555233332` are `ZMod 2`-affinely equivalent. -/
theorem affinelyEquivalent_cap12Template7555444333_cap12Template5555233332 :
    AffinelyEquivalent (ZMod 2) cap12Template7555444333 cap12Template5555233332 :=
  affinelyEquivalent_cap12Template7555444333_cap12Template5555233333.trans
    affinelyEquivalent_cap12Template5555233333_cap12Template5555233332
end Cap12Templates

/-! ### Global Classification of 7-Dimensional 10-Caps, 11-Caps, and 12-Caps in $\mathbb{F}_2^n$ -/

section GlobalTemplateClassification

private lemma nonIsolatedVennCardMultiset_image_embedFinSeven {n : ℕ} (hn : 7 ≤ n)
    (T : Set (Fin 7 → ZMod 2)) :
    nonIsolatedVennCardMultiset (evenZeroSumSubmodule (embedFinSeven hn '' T)) =
      nonIsolatedVennCardMultiset (evenZeroSumSubmodule T) := by
  have hIso := isSubspaceIso_embedFinSeven hn T
  have hmult := hIso.vennCardMultiset_eq.symm
  have hiso : (0 : VennRegion (evenZeroSumSubmodule (embedFinSeven hn '' T))).ncard =
      (0 : VennRegion (evenZeroSumSubmodule T)).ncard := by
    rw [← map_zero hIso.vennLinearEquiv, hIso.ncard_vennLinearEquiv]
  rw [vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset,
    vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset, hiso] at hmult
  exact (Multiset.cons_inj_right _).mp hmult

/-- Every quad cap `S ⊆ Fin n → ZMod 2` (`7 ≤ n`) of cardinality `10` and affine dimension `7` is
affinely equivalent over `ZMod 2` to either `embedFinSeven hn '' cap10Template754` or
`embedFinSeven hn '' cap10Template553` (and not both). -/
theorem affinelyEquivalent_cap10Template_of_isQuadCap_ten_dim_seven {n : ℕ} (hn : 7 ≤ n)
    {S : Set (Fin n → ZMod 2)} (hScap : IsQuadCap S) (hSk : S.ncard = 10)
    (hSd : affineDim (ZMod 2) S = 7) :
    AffinelyEquivalent (ZMod 2) S (embedFinSeven hn '' cap10Template754) ∨
      AffinelyEquivalent (ZMod 2) S (embedFinSeven hn '' cap10Template553) := by
  have hSne : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by omega)
  have hcard3 : (nonIsolatedVennCardMultiset (evenZeroSumSubmodule S)).card = 3 := by
    rw [card_nonIsolatedVennCardMultiset, finrank_evenZeroSumSubmodule S hSne, hSk, hSd]; rfl
  obtain ⟨hab, hbc, hMeq⟩ := sortedTripleOfMultiset_spec hcard3
  set a := (sortedTripleOfMultiset (nonIsolatedVennCardMultiset (evenZeroSumSubmodule S))).1
  set b := (sortedTripleOfMultiset (nonIsolatedVennCardMultiset (evenZeroSumSubmodule S))).2.1
  set c := (sortedTripleOfMultiset (nonIsolatedVennCardMultiset (evenZeroSumSubmodule S))).2.2
  obtain ⟨hsum, hpar, h6⟩ :=
    (exists_quadCap_diff_three_in_ambient_iff (by omega : 0 < 10) (by omega : 10 ≤ n + 3)
      hab hbc).mp ⟨S, hScap, hSk, by omega, hMeq⟩
  have hcases : (a = 2 ∧ b = 4 ∧ c = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 3) := by
    rcases hpar with ⟨⟨ra, ha⟩, ⟨rb, hb⟩, ⟨rc, hc⟩⟩ | ⟨⟨ra, ha⟩, ⟨rb, hb⟩, ⟨rc, hc⟩⟩
    · left; omega
    · right; omega
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · left
    rw [affinelyEquivalent_iff_nonIsolatedVennCardMultiset_eq_of_diff_three hSk (by simp)
      hSd (by simp) rfl, hMeq, ha, hb, hc, nonIsolatedVennCardMultiset_image_embedFinSeven]
    have hm := vennCardMultiset_cap10Template754
    rw [vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset,
      ncard_zero_vennRegion_cap10Template754] at hm
    exact ((Multiset.cons_inj_right 0).mp hm).symm
  · right
    rw [affinelyEquivalent_iff_nonIsolatedVennCardMultiset_eq_of_diff_three hSk (by simp)
      hSd (by simp) rfl, hMeq, ha, hb, hc, nonIsolatedVennCardMultiset_image_embedFinSeven]
    have hm := vennCardMultiset_cap10Template553
    rw [vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset,
      ncard_zero_vennRegion_cap10Template553] at hm
    exact ((Multiset.cons_inj_right 1).mp hm).symm

/-- Every quad cap `S ⊆ Fin n → ZMod 2` (`7 ≤ n`) of cardinality `11` and affine dimension `7` is
affinely equivalent over `ZMod 2` to `embedFinSeven hn '' cap11Template755443`. -/
theorem affinelyEquivalent_cap11Template_of_isQuadCap_eleven_dim_seven {n : ℕ} (hn : 7 ≤ n)
    {S : Set (Fin n → ZMod 2)} (hScap : IsQuadCap S) (hSk : S.ncard = 11)
    (hSd : affineDim (ZMod 2) S = 7) :
    AffinelyEquivalent (ZMod 2) S (embedFinSeven hn '' cap11Template755443) :=
  affinelyEquivalent_of_isQuadCap_eleven_dim_seven hScap hSk hSd
    ((isQuadCap_image_embedFinSeven_iff hn _).mpr isQuadCap_cap11Template755443) (by simp) (by simp)

/-- Every quad cap `S ⊆ Fin n → ZMod 2` (`7 ≤ n`) of cardinality `12` and affine dimension `7` is
affinely equivalent over `ZMod 2` to `embedFinSeven hn '' cap12Template7555444333`. -/
theorem affinelyEquivalent_cap12Template_of_isQuadCap_twelve_dim_seven {n : ℕ} (hn : 7 ≤ n)
    {S : Set (Fin n → ZMod 2)} (hScap : IsQuadCap S) (hSk : S.ncard = 12)
    (hSd : affineDim (ZMod 2) S = 7) :
    AffinelyEquivalent (ZMod 2) S (embedFinSeven hn '' cap12Template7555444333) :=
  affinelyEquivalent_of_isQuadCap_twelve_dim_seven hScap hSk hSd
    ((isQuadCap_image_embedFinSeven_iff hn _).mpr isQuadCap_cap12Template7555444333)
    (by simp) (by simp)

end GlobalTemplateClassification

end Papers.arxiv_2509_00556

end
