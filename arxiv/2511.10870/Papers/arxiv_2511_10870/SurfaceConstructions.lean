module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Apolonskaya, Oleg R. Musin, "Minimal
   simplicial spherical mappings with a given degree", arXiv:2511.10870,
   https://arxiv.org/abs/2511.10870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import Papers.arxiv_2511_10870.CircleConstructions
public import Papers.arxiv_2511_10870.StellarConstructions

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Spherical Degree Bounds and Madahar–Sarkaria Surface Constructions

This module establishes the sharp vertex-count lower bound $\lambda(2, d) \ge 2|d| + 2$ and
explicit $(2|d| + 2)$-vertex combinatorial $2$-sphere triangulations for every $|d| \ge 3$ under
standard Lean axioms, following Ksenia Apolonskaya and Oleg R. Musin, *Minimal simplicial spherical
mappings with a given degree* (`arXiv:2511.10870`), together with the two-dimensional theorem of
K. V. Madahar and K. S. Sarkaria cited therein.

Combining the general facet-count lower bound `4 * d.natAbs ≤ K.faceCount 2` from
`Papers.arxiv_2511_10870.CircleConstructions` with the $2$-dimensional ridge handshaking identity
`3 * K.faceCount 2 = 2 * K.faceCount 1` and $\chi(K) = 2$ yields `2 * d.natAbs + 2 ≤ m`.
Conversely, starting from the $8$-vertex Kleetope $2$-sphere of chain degree $3$ (obtained by four
stellar subdivisions of $\partial \Delta^3$) and inductively applying a $2$-dimensional bistellar
edge flip followed by two facet stellar subdivisions constructs $(2d + 2)$-vertex combinatorial
$2$-spheres of chain degree $d$ for every $d \ge 3$.

## Main declarations

- `Papers.arxiv_2511_10870.two_mul_natAbs_add_two_le_of_two_dim_chainDegree`: sharp dimension
  $n = 2$ vertex lower bound `2 * d.natAbs + 2 ≤ m` for chain degree `d`.
- `Papers.arxiv_2511_10870.exists_combinatorialSphere_two_dim_chainDegree`,
  `Papers.arxiv_2511_10870.exists_combinatorialSphere_two_dim_int_chainDegree`: matching
  $(2|d| + 2)$-vertex combinatorial $2$-sphere constructions for every integer `d` with
  `3 ≤ d.natAbs`.

## Source correspondence

- Section 1, Madahar–Sarkaria $2$-sphere formula $\lambda(2, d) = 2|d| + 2$ for $|d| \ge 3$ and
  Section 2.4 base case $\lambda(2, 3) = 8$ (`Lambda_nd4.tex`, lines 116–118, 317):
  `two_mul_natAbs_add_two_le_of_two_dim_chainDegree`,
  `exists_combinatorialSphere_two_dim_chainDegree`,
  `exists_combinatorialSphere_two_dim_int_chainDegree`.
-/

public section

namespace Papers.arxiv_2511_10870

open TauCeti

/-! ### 1. Dimension `n = 2` Euler-handshaking lower bound -/

private theorem three_mul_faceCount_two_eq_two_mul_faceCount_one {m : ℕ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2) :
    3 * K.faceCount 2 = 2 * K.faceCount 1 := by
  classical
  have hfin : K.faces.Finite := Set.toFinite K.faces
  obtain ⟨hweak, hbot⟩ := PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
    hK.isClosedWeakPseudomanifold
  have hhand := PreAbstractSimplicialComplex.finsum_ncard_facetDoors_eq (by omega : 1 ≤ 2)
    hweak hfin (fun _ ↦ True)
  have hdoors : ∀ σ : {σ : Finset (Fin m) // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3},
      Set.ncard (PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1) = 3 := fun σ ↦ by
    have hset : PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1 =
        (σ.1.powersetCard 2 : Set (Finset (Fin m))) := by ext ρ; simp [Finset.mem_powersetCard]
    rw [hset, Set.ncard_coe_finset, Finset.card_powersetCard, σ.2.2]; decide
  have hlhs : (∑ᶠ σ : {σ : Finset (Fin m) // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3},
      Set.ncard (PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1)) =
      3 * K.faceCount 2 := by
    let _ : Fintype {σ : Finset (Fin m) //
        σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl (fun σ _ ↦ hdoors σ), Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm,
      AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
      Set.ncard_ofPred]
  have hbdry_zero : Set.ncard {ρ : Finset (Fin m) |
      K.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ ∧ True} = 0 := by
    have hemp : {ρ : Finset (Fin m) |
        K.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ ∧ True} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ρ ⟨hb, _⟩ ↦
        PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot ρ hb
    rw [hemp, Set.ncard_empty]
  have hint_eq : Set.ncard {ρ : Finset (Fin m) |
      K.toPreAbstractSimplicialComplex.IsInteriorRidge 2 ρ ∧ True} = K.faceCount 1 := by
    have hset : {ρ : Finset (Fin m) |
        K.toPreAbstractSimplicialComplex.IsInteriorRidge 2 ρ ∧ True} =
        {ρ : Finset (Fin m) | ρ ∈ K.toPreAbstractSimplicialComplex ∧ ρ.card = 2} := by
      ext ρ; simp only [Set.mem_ofPred_eq, and_true, hweak.isInteriorRidge_iff_not_isBoundaryRidge,
        PreAbstractSimplicialComplex.isRidge_iff]
      exact ⟨fun h ↦ h.1, fun h ↦
        ⟨h, PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot ρ⟩⟩
    rw [hset, ← PreAbstractSimplicialComplex.faceCount_def,
      ← AbstractSimplicialComplex.faceCount_def]
  rwa [hlhs, hbdry_zero, add_zero, hint_eq] at hhand

/-- **Madahar–Sarkaria $2$-sphere vertex lower bound**: every combinatorial $2$-sphere on `Fin m`
admitting a vertex coloring `L : Fin m → Fin 4` of chain degree `d` satisfies
`2 * d.natAbs + 2 ≤ m`. -/
theorem two_mul_natAbs_add_two_le_of_two_dim_chainDegree {m : ℕ} {d : ℤ}
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
    {c : OrderedSimplicialChain K ℤ 2} (hc : K.IsFundamentalChain 2 c) {L : Fin m → Fin 4}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2) :
    2 * d.natAbs + 2 ≤ m := by
  have hpure := (PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
    hK.isClosedWeakPseudomanifold).1.isPure
  have heuler₁ : K.eulerChar = 2 := by
    have : Finite (TauCeti.SetLike.Face K) := Subtype.finite
    have he := K.eulerChar_eq_sum_bettiNumber (ZMod 2) (fun σ hσ ↦ hpure.card_le hσ)
    have hhom := PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp
      (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_of_isCombinatorialSphere hK)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hhom 0, hhom 1, hhom 2] at he
    simp only [show (0 : ℕ) = 2 ↔ False by decide, show (1 : ℕ) = 0 ↔ False by decide,
      show (1 : ℕ) = 2 ↔ False by decide, show (2 : ℕ) = 0 ↔ False by decide, ↓reduceIte] at he
    norm_num at he; exact he
  have heuler₂ : K.eulerChar =
      (K.faceCount 0 : ℤ) - (K.faceCount 1 : ℤ) + (K.faceCount 2 : ℤ) := by
    rw [AbstractSimplicialComplex.eulerChar_eq_sum_faceCount (Set.toFinite K.faces) (d := 3)
      (fun σ hσ ↦ hpure.card_le hσ),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  rw [faceCount_zero_eq_card K, heuler₁] at heuler₂
  have hhand := three_mul_faceCount_two_eq_two_mul_faceCount_one hK
  have hbound := mul_natAbs_le_faceCount_of_chainDegree hK hc hdeg
  omega

/-! ### 4. Dimension `n = 2` diamond flip and stellar subdivision construction (`3 ≤ d`) -/

private theorem vertexEmbedding_eq_of_mem_of_strictMono {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (c : K.RealizationCell n)
    (g : Fin (n + 1) → ι) (hmem : ∀ i, g i ∈ c.1.1) (hmono : StrictMono g) :
    ⇑c.vertexEmbedding = g := by
  have himg : Finset.univ.image c.vertexEmbedding = Finset.univ.image g := by
    rw [c.image_vertexEmbedding]
    exact (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem i)
      (by rw [c.2, Finset.card_image_of_injective _ hmono.injective, Finset.card_fin])).symm
  have hfg : ∀ i, ∃ j, c.vertexEmbedding i = g j := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem c.vertexEmbedding (Finset.mem_univ i))
    exact ⟨j, hj.symm⟩
  let eFun : Fin (n + 1) → Fin (n + 1) := fun i ↦ (hfg i).choose
  have he : ∀ i, g (eFun i) = c.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by
    by_contra hnot
    have hgle : g (eFun j) ≤ g (eFun i) := hmono.monotone (le_of_not_gt hnot)
    rw [he, he] at hgle; exact not_lt_of_ge hgle (c.strictMono_vertexEmbedding hij)
  funext i; rw [← he i, hem.eq_id, id]

private theorem map_inclusion_injective {ι : Type*} [LinearOrder ι]
    {K L : AbstractSimplicialComplex ι}
    (hle : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) (k : ℕ) :
    Function.Injective (OrderedSimplicialChain.map ℤ
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion hle) k) := by
  intro x y hxy; ext σ
  let f := PreAbstractSimplicialComplex.SimplicialMap.inclusion hle
  have hmono : ∀ τ : K.RealizationCell k, StrictMonoOn f (↑τ.1.1 : Set ι) := fun _ _ _ _ _ hlt ↦ by
    simpa only [f, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply] using hlt
  have happ : ∀ z : OrderedSimplicialChain K ℤ k,
      OrderedSimplicialChain.map ℤ f k z (σ.map f (hmono σ).injOn) = z σ := fun z ↦ by
    have hz_sum : (∑ τ ∈ insert σ z.support, z τ • Finsupp.single τ (1 : ℤ)) = z := by
      ext ρ; rw [Finsupp.finsetSum_apply]; by_cases hρ : ρ ∈ insert σ z.support
      · rw [Finset.sum_eq_single ρ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h hρ).elim)]; simp
      · rw [Finset.sum_eq_zero fun τ hτ ↦ by have hne : τ ≠ ρ := fun e ↦ hρ (e ▸ hτ); simp [hne]]
        exact (Finsupp.notMem_support_iff.mp fun hm ↦ hρ (Finset.mem_insert_of_mem hm)).symm
    conv_lhs => rw [← hz_sum]
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single σ
      (fun τ _ hτσ ↦ by
        rw [map_zsmul, OrderedSimplicialChain.map_single_of_strictMonoOn _ τ (hmono τ),
          Finsupp.smul_apply]
        have hne : τ.map f (hmono τ).injOn ≠ σ.map f (hmono σ).injOn := fun heq ↦ hτσ <|
          AbstractSimplicialComplex.RealizationCell.ext (by
            simpa [f] using congrArg (fun c ↦ c.1.1) heq)
        simp [hne]) (by simp)]
    rw [map_zsmul, OrderedSimplicialChain.map_single_of_strictMonoOn _ σ (hmono σ),
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [← happ x, ← happ y, hxy]

private theorem vertexEmbedding_standardFacet (n : ℕ) (j : Fin (n + 2)) :
    ⇑(AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j).vertexEmbedding =
      j.succAbove :=
  vertexEmbedding_eq_of_mem_of_strictMono _ _ (fun i ↦ by
    rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val, Finset.mem_erase]
    exact ⟨j.succAbove_ne i, Finset.mem_univ _⟩) (Fin.strictMono_succAbove j)

private theorem sum_alt_tupleChain_perm_eq (π : Equiv.Perm (Fin 4)) :
    (∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • OrderedSimplicialChain.tupleChain
        (K := AbstractSimplicialComplex.standardSuccSimplexBoundary 2) ℤ (⇑π ∘ j.succAbove)) =
      (Equiv.Perm.sign π : ℤ) •
        AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 := by
  let S₂ := AbstractSimplicialComplex.standardSuccSimplexBoundary 2
  let T₄ := (⊤ : AbstractSimplicialComplex (Fin 4))
  have hle : S₂.toPreAbstractSimplicialComplex ≤ T₄.toPreAbstractSimplicialComplex :=
    fun _ h ↦ (S₂.isRelLowerSet_faces h).1
  let ιS := PreAbstractSimplicialComplex.SimplicialMap.inclusion hle
  have hcoe_ιS : (⇑ιS : Fin 4 → Fin 4) = id :=
    funext fun x ↦ PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply hle x
  apply map_inclusion_injective hle 2
  have hmemS : ∀ j : Fin 4, Finset.univ.image (⇑π ∘ j.succAbove) ∈ S₂ := fun j ↦ by
    have hinj := π.injective.comp (Fin.strictMono_succAbove j).injective
    rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
    refine ⟨Finset.univ_nonempty.image _, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun hall ↦ ?_⟩⟩
    have hc := congrArg Finset.card hall
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin] at hc; omega
  have hlhs : OrderedSimplicialChain.map ℤ ιS 2
      (∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) •
        OrderedSimplicialChain.tupleChain (K := S₂) ℤ (⇑π ∘ j.succAbove)) =
      ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) •
        OrderedSimplicialChain.tupleChain (K := T₄) ℤ (⇑π ∘ j.succAbove) := by
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) ?_
    rw [OrderedSimplicialChain.map_tupleChain ιS (hmemS j), hcoe_ιS, Function.id_comp]
  have hrhs : OrderedSimplicialChain.map ℤ ιS 2
      ((Equiv.Perm.sign π : ℤ) •
        AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2) =
      (Equiv.Perm.sign π : ℤ) • ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) •
        OrderedSimplicialChain.tupleChain (K := T₄) ℤ j.succAbove := by
    rw [map_zsmul, AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain_def,
      map_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let F_j := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet 2 j
    rw [map_zsmul, ← OrderedSimplicialChain.tupleChain_vertexEmbedding (c := F_j),
      OrderedSimplicialChain.map_tupleChain ιS (F_j.image_vertexEmbedding ▸ F_j.1.2),
      hcoe_ιS, Function.id_comp, vertexEmbedding_standardFacet 2 j]
  have hbdry_π := OrderedSimplicialChain.boundary_tupleChain (R := ℤ) (K := T₄)
    (Finset.univ_nonempty.image (⇑π : Fin 4 → Fin 4))
  have hbdry_id := OrderedSimplicialChain.boundary_tupleChain (R := ℤ) (K := T₄)
    (Finset.univ_nonempty.image (id : Fin 4 → Fin 4))
  have hperm : OrderedSimplicialChain.tupleChain (K := T₄) ℤ (⇑π) =
      (Equiv.Perm.sign π : ℤ) • OrderedSimplicialChain.tupleChain (K := T₄) ℤ id := by
    simpa [Units.smul_def] using OrderedSimplicialChain.tupleChain_comp_perm (R := ℤ) (K := T₄) id π
  change OrderedSimplicialChain.map ℤ ιS 2 _ = OrderedSimplicialChain.map ℤ ιS 2 _
  rw [hlhs, hrhs, ← hbdry_π, hperm, map_zsmul, hbdry_id]; rfl

private theorem comp_succAbove_four {α : Type*} (f : Fin 4 → α) :
    f ∘ (0 : Fin 4).succAbove = ![f 1, f 2, f 3] ∧
      f ∘ (1 : Fin 4).succAbove = ![f 0, f 2, f 3] ∧
      f ∘ (2 : Fin 4).succAbove = ![f 0, f 1, f 3] ∧
      f ∘ (3 : Fin 4).succAbove = ![f 0, f 1, f 2] :=
  ⟨by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl,
   by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩

private theorem tupleChain_swap01 {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (a b w : ι) : OrderedSimplicialChain.tupleChain (K := K) ℤ ![b, a, w] =
      -OrderedSimplicialChain.tupleChain (K := K) ℤ ![a, b, w] := by
  rw [show (![b, a, w] : Fin 3 → ι) = ![a, b, w] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) by
    funext i; fin_cases i <;> rfl, OrderedSimplicialChain.tupleChain_comp_perm,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.neg_smul, one_smul]
private theorem tupleChain_swap12 {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (a b w : ι) : OrderedSimplicialChain.tupleChain (K := K) ℤ ![a, w, b] =
      -OrderedSimplicialChain.tupleChain (K := K) ℤ ![a, b, w] := by
  rw [show (![a, w, b] : Fin 3 → ι) = ![a, b, w] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) by
    funext i; fin_cases i <;> rfl, OrderedSimplicialChain.tupleChain_comp_perm,
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), Units.neg_smul, one_smul]
private theorem tupleChain_rot {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (a b w : ι) : OrderedSimplicialChain.tupleChain (K := K) ℤ ![w, a, b] =
      OrderedSimplicialChain.tupleChain (K := K) ℤ ![a, b, w] := by
  rw [tupleChain_swap01 (K := K) a w b, tupleChain_swap12 (K := K) a b w, neg_neg]
private theorem tupleChain_rot' {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (a b w : ι) : OrderedSimplicialChain.tupleChain (K := K) ℤ ![b, w, a] =
      OrderedSimplicialChain.tupleChain (K := K) ℤ ![a, b, w] := by
  rw [← tupleChain_rot (K := K) b w a]

private theorem subdivide_color_delta_eq_c0 (π : Equiv.Perm (Fin 4)) (j : Fin 4) (δ : ℤ)
    (hδ : δ = -((-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign π : ℤ))) :
    -δ • OrderedSimplicialChain.tupleChain
        (K := AbstractSimplicialComplex.standardSuccSimplexBoundary 2) ℤ
        ![π (j.succAbove 0), π (j.succAbove 1), π (j.succAbove 2)] +
      δ • (OrderedSimplicialChain.tupleChain ℤ ![π j, π (j.succAbove 1), π (j.succAbove 2)] +
        OrderedSimplicialChain.tupleChain ℤ ![π (j.succAbove 0), π j, π (j.succAbove 2)] +
        OrderedSimplicialChain.tupleChain ℤ ![π (j.succAbove 0), π (j.succAbove 1), π j]) =
      AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 := by
  let ε : ℤ := Equiv.Perm.sign π
  have hsq : ε * ε = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [ε, h]
  let S₂ := AbstractSimplicialComplex.standardSuccSimplexBoundary 2
  let A₀ := OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![π 1, π 2, π 3]
  let A₁ := OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![π 0, π 2, π 3]
  let A₂ := OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![π 0, π 1, π 3]
  let A₃ := OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![π 0, π 1, π 2]
  have hc₀ : AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 =
      ε • (A₀ - A₁ + A₂ - A₃) := by
    have hsum := congrArg (ε • ·) (sum_alt_tupleChain_perm_eq π)
    obtain ⟨h0, h1, h2, h3⟩ := comp_succAbove_four ⇑π
    rw [smul_smul, hsq, one_smul, Fin.sum_univ_four, h0, h1, h2, h3] at hsum; rw [← hsum]; congr 1
    simp only [A₀, A₁, A₂, A₃, S₂, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by norm_num,
      show (-1 : ℤ) ^ 3 = -1 by norm_num, one_smul, neg_one_smul]; abel
  rw [hc₀, hδ]; fin_cases j
  · change -(-((-1 : ℤ) ^ (0 : ℕ) * ε)) • A₀ + (-((-1 : ℤ) ^ (0 : ℕ) * ε)) •
      (A₁ + OrderedSimplicialChain.tupleChain ℤ ![π 1, π 0, π 3] +
        OrderedSimplicialChain.tupleChain ℤ ![π 1, π 2, π 0]) = ε • (A₀ - A₁ + A₂ - A₃)
    rw [pow_zero, one_mul, neg_neg, tupleChain_swap01 (K := S₂) (π 0) (π 1) (π 3),
      tupleChain_rot' (K := S₂) (π 0) (π 1) (π 2), neg_smul, ← smul_neg, ← smul_add]
    congr 1; dsimp only [A₂, A₃]; abel
  · change -(-((-1 : ℤ) ^ (1 : ℕ) * ε)) • A₁ + (-((-1 : ℤ) ^ (1 : ℕ) * ε)) •
      (A₀ + A₂ + OrderedSimplicialChain.tupleChain ℤ ![π 0, π 2, π 1]) = ε • (A₀ - A₁ + A₂ - A₃)
    simp only [pow_one, neg_mul, one_mul, neg_neg]
    rw [neg_smul, ← smul_neg, tupleChain_swap12 (K := S₂) (π 0) (π 1) (π 2), ← smul_add]
    congr 1; dsimp only [A₃]; abel
  · change -(-((-1 : ℤ) ^ (2 : ℕ) * ε)) • A₂ + (-((-1 : ℤ) ^ (2 : ℕ) * ε)) •
      (OrderedSimplicialChain.tupleChain ℤ ![π 2, π 1, π 3] + A₁ + A₃) = ε • (A₀ - A₁ + A₂ - A₃)
    rw [show (-1 : ℤ) ^ (2 : ℕ) = 1 by norm_num, one_mul, neg_neg,
      tupleChain_swap01 (K := S₂) (π 1) (π 2) (π 3), neg_smul, ← smul_neg, ← smul_add]
    congr 1; dsimp only [A₀]; abel
  · change -(-((-1 : ℤ) ^ (3 : ℕ) * ε)) • A₃ + (-((-1 : ℤ) ^ (3 : ℕ) * ε)) •
      (OrderedSimplicialChain.tupleChain ℤ ![π 3, π 1, π 2] +
        OrderedSimplicialChain.tupleChain ℤ ![π 0, π 3, π 2] + A₂) = ε • (A₀ - A₁ + A₂ - A₃)
    simp only [show (-1 : ℤ) ^ (3 : ℕ) = -1 by norm_num, neg_mul, one_mul, neg_neg]
    rw [neg_smul, ← smul_neg, tupleChain_rot (K := S₂) (π 1) (π 2) (π 3),
      tupleChain_swap12 (K := S₂) (π 0) (π 2) (π 3), ← smul_add]
    congr 1; dsimp only [A₀, A₁]; abel

private theorem cycleIcc_last_castSucc {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    Fin.cycleIcc i (Fin.last n) k.castSucc = i.succAbove k := by
  rcases lt_or_ge k.castSucc i with hlt | hge
  · rw [Fin.cycleIcc_of_lt hlt, Fin.succAbove_of_castSucc_lt _ _ hlt]
  · rw [Fin.cycleIcc_of_ge_of_lt hge (Fin.castSucc_lt_last k),
      Fin.succAbove_of_le_castSucc _ _ hge, Fin.coeSucc_eq_succ]

private theorem lastCases_comp_succAbove_eq_update_comp_cycleIcc {α : Type*} {n : ℕ}
    (g : Fin (n + 1) → α) (i : Fin (n + 1)) (a : α) :
    Fin.lastCases a (g ∘ i.succAbove) = Function.update g i a ∘ Fin.cycleIcc i (Fin.last n) := by
  funext k; induction k using Fin.lastCases with
  | last => simp [Fin.cycleIcc_of_last (Fin.le_last i)]
  | cast k =>
    simp only [Fin.lastCases_castSucc, Function.comp_apply, cycleIcc_last_castSucc]
    rw [Function.update_of_ne (i.succAbove_ne k)]

private theorem exists_perm_vertexEmbedding {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (u : K.RealizationCell n)
    {g : Fin (n + 1) → ι} (hinj : Function.Injective g) (hu_set : Finset.univ.image g = u.1.1) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), g = ⇑u.vertexEmbedding ∘ ⇑σ := by
  obtain ⟨u₀, σ, hg_eq⟩ :=
    AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj (hu_set ▸ u.1.2)
  have hu₀ : u₀ = u := AbstractSimplicialComplex.RealizationCell.ext (by
    have hp : Finset.univ.image (⇑σ) = Finset.univ := Finset.eq_univ_of_forall fun x ↦
      Finset.mem_image.mpr ⟨σ.symm x, Finset.mem_univ _, σ.apply_symm_apply x⟩
    rw [← hu_set, hg_eq, ← Finset.image_image, hp, u₀.image_vertexEmbedding])
  exact ⟨σ, hu₀ ▸ hg_eq⟩

private theorem facetSubdivide_tuple_spec {M : ℕ} {K : AbstractSimplicialComplex (Fin M)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
    (c : OrderedSimplicialChain K ℤ 2) (L : Fin M → Fin 4)
    (u : K.RealizationCell 2) (g : Fin 3 → Fin M) (hinj : Function.Injective g)
    (hu_set : Finset.univ.image g = u.1.1) (δ : ℤ)
    (hu_chain : c u • Finsupp.single u (1 : ℤ) = δ • OrderedSimplicialChain.tupleChain ℤ g)
    (col : Fin 4) :
    let K' := facetSubdivide (by omega : 1 ≤ 2) K u
    let hK' := isCombinatorialSphere_facetSubdivide (by omega : 1 ≤ 2) hK u
    let c' := facetSubdivideChain (by omega : 1 ≤ 2) K u c
    let L' : Fin (M + 1) → Fin 4 := Fin.lastCases col L
    (OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') 2 c' =
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c -
        δ • OrderedSimplicialChain.tupleChain ℤ ![L (g 0), L (g 1), L (g 2)] +
        δ • (OrderedSimplicialChain.tupleChain ℤ ![col, L (g 1), L (g 2)] +
          OrderedSimplicialChain.tupleChain ℤ ![L (g 0), col, L (g 2)] +
          OrderedSimplicialChain.tupleChain ℤ ![L (g 0), L (g 1), col])) ∧
    (∀ k : Fin 3, ∃ u_new : K'.RealizationCell 2,
      Finset.univ.image (Function.update (Fin.castSucc ∘ g) k (Fin.last M)) = u_new.1.1 ∧
      c' u_new • Finsupp.single u_new (1 : ℤ) =
        δ • OrderedSimplicialChain.tupleChain ℤ
          (Function.update (Fin.castSucc ∘ g) k (Fin.last M))) ∧
    (∀ (t : K.RealizationCell 2) (ht : t ≠ u) (h : Fin 3 → Fin M),
      Function.Injective h → Finset.univ.image h = t.1.1 →
      ∀ η : ℤ, c t • Finsupp.single t (1 : ℤ) = η • OrderedSimplicialChain.tupleChain ℤ h →
        let t' := facetSubdivideOldCell (by omega : 1 ≤ 2) K u t ht
        Finset.univ.image (Fin.castSucc ∘ h) = t'.1.1 ∧
          c' t' • Finsupp.single t' (1 : ℤ) =
            η • OrderedSimplicialChain.tupleChain ℤ (Fin.castSucc ∘ h)) ∧
    (∀ x : Fin M, x ∉ u.1.1 → ({x.castSucc, Fin.last M} : Finset (Fin (M + 1))) ∉ K') := by
  intro K' hK' c' L'; obtain ⟨σ, hg_eq⟩ := exists_perm_vertexEmbedding u hinj hu_set
  let εσ : ℤ := Equiv.Perm.sign σ
  have hcu : c u = δ * εσ := by
    have heval := congrArg (fun z ↦ z u) hu_chain
    rw [hg_eq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      smul_smul, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same] at heval
    simpa [εσ, smul_eq_mul] using heval
  refine ⟨?_, ?_, ?_, ?_⟩
  · let S₂ := AbstractSimplicialComplex.standardSuccSimplexBoundary 2
    rw [map_facetSubdivideChain (by omega : 1 ≤ 2) hK u c (L := L) (L' := L')
      (fun x ↦ Fin.lastCases_castSucc x), show L' (Fin.last M) = col from Fin.lastCases_last]
    have hold_term : c u • OrderedSimplicialChain.tupleChain (K := S₂) ℤ (L ∘ u.vertexEmbedding) =
        δ • OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![L (g 0), L (g 1), L (g 2)] := by
      have hLg : (![L (g 0), L (g 1), L (g 2)] : Fin 3 → Fin 4) =
          (L ∘ u.vertexEmbedding) ∘ ⇑σ := by funext i; fin_cases i <;> simp [hg_eq]
      rw [hLg, OrderedSimplicialChain.tupleChain_comp_perm, Units.smul_def, smul_smul, hcu]
    have hnew_sum : (∑ i : Fin 3, c u • OrderedSimplicialChain.tupleChain (K := S₂) ℤ
          (Function.update (L ∘ u.vertexEmbedding) i col)) =
        δ • (OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![col, L (g 1), L (g 2)] +
          OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![L (g 0), col, L (g 2)] +
          OrderedSimplicialChain.tupleChain (K := S₂) ℤ ![L (g 0), L (g 1), col]) := by
      rw [← Equiv.sum_comp σ]
      have hterm : ∀ k : Fin 3, c u • OrderedSimplicialChain.tupleChain (K := S₂) ℤ
            (Function.update (L ∘ u.vertexEmbedding) (σ k) col) =
          δ • OrderedSimplicialChain.tupleChain (K := S₂) ℤ (Function.update (L ∘ g) k col) :=
        fun k ↦ by
          have hupd : Function.update (L ∘ g) k col =
              Function.update (L ∘ u.vertexEmbedding) (σ k) col ∘ ⇑σ := by
            funext r; by_cases hr : r = k; · subst hr; simp
            · simp [hr, σ.injective.ne hr, hg_eq]
          rw [hupd, OrderedSimplicialChain.tupleChain_comp_perm, Units.smul_def, smul_smul, hcu]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Fin.sum_univ_three, smul_add, smul_add,
        show Function.update (L ∘ g) 0 col = ![col, L (g 1), L (g 2)] by
          funext r; fin_cases r <;> rfl,
        show Function.update (L ∘ g) 1 col = ![L (g 0), col, L (g 2)] by
          funext r; fin_cases r <;> rfl,
        show Function.update (L ∘ g) 2 col = ![L (g 0), L (g 1), col] by
          funext r; fin_cases r <;> rfl]
    rw [hold_term, hnew_sum]
  · intro k; let u_new := facetSubdivideNewCell (by omega : 1 ≤ 2) K u (σ k); refine ⟨u_new, ?_, ?_⟩
    · rw [facetSubdivideNewCell_val, show u.vertexEmbedding (σ k) = g k by simp [hg_eq],
        ← hu_set, ← Finset.image_erase hinj]
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hz ↦ ?_⟩
      · subst hr; by_cases hrk : r = k; · subst r; exact Or.inl (Function.update_self k _ _)
        · exact Or.inr ⟨g r, ⟨r, ⟨hrk, trivial⟩, rfl⟩, by simp [Function.update_of_ne hrk]⟩
      · rcases hz with rfl | ⟨_, ⟨r, ⟨hrk, -⟩, rfl⟩, rfl⟩
        · exact ⟨k, Function.update_self k _ _⟩
        · exact ⟨r, by simp [Function.update_of_ne hrk]⟩
    · have hc'_val := facetSubdivideChain_apply_new (by omega : 1 ≤ 2) K u (σ k) c
      have hemb' : ⇑u_new.vertexEmbedding =
          Function.update (Fin.castSucc ∘ u.vertexEmbedding) (σ k) (Fin.last M) ∘
            ⇑(Fin.cycleIcc (σ k) (Fin.last 2)) :=
        (vertexEmbedding_facetSubdivideNewCell (by omega : 1 ≤ 2) K u (σ k)).trans
          (lastCases_comp_succAbove_eq_update_comp_cycleIcc
            (Fin.castSucc ∘ u.vertexEmbedding) (σ k) (Fin.last M))
      have hupd : Function.update (Fin.castSucc ∘ g) k (Fin.last M) =
          Function.update (Fin.castSucc ∘ u.vertexEmbedding) (σ k) (Fin.last M) ∘ ⇑σ := by
        funext r; by_cases hr : r = k; · subst hr; simp
        · simp [hr, σ.injective.ne hr, hg_eq]
      rw [← OrderedSimplicialChain.tupleChain_vertexEmbedding (c := u_new), hc'_val, hemb',
        OrderedSimplicialChain.tupleChain_comp_perm,
        Fin.sign_cycleIcc_of_le (Fin.le_last (σ k)), Fin.val_last, Units.smul_def,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_smul, hupd,
        OrderedSimplicialChain.tupleChain_comp_perm, Units.smul_def, smul_smul, hcu]; congr 1
      have hpow : (-1 : ℤ) ^ (2 - (σ k : ℕ)) * (-1 : ℤ) ^ (2 - (σ k : ℕ)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (δ * εσ) * hpow
  · intro t ht h h_inj ht_set η ht_chain
    let t' := facetSubdivideOldCell (by omega : 1 ≤ 2) K u t ht
    refine ⟨by rw [facetSubdivideOldCell_val, ← ht_set, Finset.image_image], ?_⟩
    obtain ⟨τ, hh_eq⟩ := exists_perm_vertexEmbedding t h_inj ht_set
    have hct : c t = η * (Equiv.Perm.sign τ : ℤ) := by
      have heval := congrArg (fun z ↦ z t) ht_chain
      rw [hh_eq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
        smul_smul, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same] at heval
      simpa [smul_eq_mul] using heval
    have hh'_eq : Fin.castSucc ∘ h = ⇑t'.vertexEmbedding ∘ ⇑τ := by
      rw [vertexEmbedding_facetSubdivideOldCell, hh_eq, Function.comp_assoc]
    rw [facetSubdivideChain_apply_old (by omega : 1 ≤ 2) K u t ht c, hct, hh'_eq,
      OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, smul_smul]
  · intro x hx hmem
    have hpure := (PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
      hK.isClosedWeakPseudomanifold).1.isPure
    have hmem' : insert (Fin.last M) ({x.castSucc} : Finset (Fin (M + 1))) ∈
        PreAbstractSimplicialComplex.stellarSubdivision
          (K.toPreAbstractSimplicialComplex.map Fin.castSucc)
          (u.1.1.image Fin.castSucc) (Fin.last M) := by
      have hpair : ({x.castSucc, Fin.last M} : Finset (Fin (M + 1))) =
          insert (Fin.last M) {x.castSucc} := by ext z; simp [or_comm]
      rwa [← hpair, ← facetSubdivide_toPreAbstractSimplicialComplex (by omega : 1 ≤ 2) K u,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    have hnot_last := Finset.notMem_singleton.mpr (Fin.castSucc_lt_last x).ne'
    obtain ⟨-, hunion⟩ :=
      (PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff hnot_last).mp hmem'
    rw [Finset.singleton_union, ← Finset.image_insert] at hunion
    obtain ⟨η, hηK, hη_eq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hunion
    have hcard_le := hpure.card_le
      (((Finset.image_inj (Fin.castSucc_injective M)).mp hη_eq) ▸ hηK)
    rw [Finset.card_insert_of_notMem hx, u.2] at hcard_le; omega

private def complexOfPre {V : Type*} (P : PreAbstractSimplicialComplex V)
    (hsing : ∀ v : V, ({v} : Finset V) ∈ P) : AbstractSimplicialComplex V where
  faces := P.faces
  isRelLowerSet_faces := P.isRelLowerSet_faces
  singleton_mem := hsing

private theorem image_vec3 {α : Type*} [DecidableEq α] (a b w : α) :
    Finset.univ.image ![a, b, w] = ({a, b, w} : Finset α) := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, fun hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private theorem pair_union_erase_left {α : Type*} [DecidableEq α] {c d : α}
    (a b : α) (hcd : c ≠ d) : ({a, b} : Finset α) ∪ ({c, d} : Finset α).erase c = {a, b, d} := by
  ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxc : x = c; · subst hxc; simp [hcd]
  · simp [hxc]; tauto

private theorem pair_union_erase_right {α : Type*} [DecidableEq α] {c d : α}
    (a b : α) (hcd : c ≠ d) : ({a, b} : Finset α) ∪ ({c, d} : Finset α).erase d = {c, a, b} := by
  ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxd : x = d; · subst hxd; simp [hcd.symm]
  · simp [hxd]; tauto

private theorem injective_vec3 {α : Type*} {a b w : α} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) :
    Function.Injective (![a, b, w] : Fin 3 → α) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private def HasDiamondConfig {M : ℕ} (K : AbstractSimplicialComplex (Fin M))
    (c : OrderedSimplicialChain K ℤ 2) (L : Fin M → Fin 4) : Prop :=
  ∃ (g : Fin 4 → Fin M) (π : Equiv.Perm (Fin 4)) (t₀ t₃ : K.RealizationCell 2),
    L ∘ g = ⇑π ∧ ({g 0, g 3} : Finset (Fin M)) ∉ K ∧
    Finset.univ.image ![g 0, g 1, g 2] = t₀.1.1 ∧
    Finset.univ.image ![g 1, g 2, g 3] = t₃.1.1 ∧
    c t₀ • Finsupp.single t₀ (1 : ℤ) =
      -(Equiv.Perm.sign π : ℤ) • OrderedSimplicialChain.tupleChain ℤ ![g 0, g 1, g 2] ∧
    c t₃ • Finsupp.single t₃ (1 : ℤ) =
      (Equiv.Perm.sign π : ℤ) • OrderedSimplicialChain.tupleChain ℤ ![g 1, g 2, g 3]

private theorem exists_edgeFlip_two_dim {M : ℕ} (d : ℤ) {K : AbstractSimplicialComplex (Fin M)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
    {c : OrderedSimplicialChain K ℤ 2} (hc : K.IsFundamentalChain 2 c) {L : Fin M → Fin 4}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2)
    {g : Fin 4 → Fin M} {π : Equiv.Perm (Fin 4)} {t₀ t₃ : K.RealizationCell 2}
    (hLg : L ∘ g = ⇑π) (hnot : ({g 0, g 3} : Finset (Fin M)) ∉ K)
    (ht₀_set : Finset.univ.image ![g 0, g 1, g 2] = t₀.1.1)
    (ht₃_set : Finset.univ.image ![g 1, g 2, g 3] = t₃.1.1)
    (ht₀_chain : c t₀ • Finsupp.single t₀ (1 : ℤ) =
      -(Equiv.Perm.sign π : ℤ) • OrderedSimplicialChain.tupleChain ℤ ![g 0, g 1, g 2])
    (ht₃_chain : c t₃ • Finsupp.single t₃ (1 : ℤ) =
      (Equiv.Perm.sign π : ℤ) • OrderedSimplicialChain.tupleChain ℤ ![g 1, g 2, g 3]) :
    ∃ (K₁ : AbstractSimplicialComplex (Fin M))
      (hK₁ : K₁.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
      (c₁ : OrderedSimplicialChain K₁ ℤ 2) (s₁ s₂ : K₁.RealizationCell 2),
      K₁.IsFundamentalChain 2 c₁ ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK₁ L) 2 c₁ =
        (d - 1) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 ∧
      s₁ ≠ s₂ ∧ Finset.univ.image ![g 0, g 2, g 3] = s₁.1.1 ∧
      Finset.univ.image ![g 0, g 1, g 3] = s₂.1.1 ∧
      c₁ s₁ • Finsupp.single s₁ (1 : ℤ) =
        (Equiv.Perm.sign π : ℤ) • OrderedSimplicialChain.tupleChain ℤ ![g 0, g 2, g 3] ∧
      c₁ s₂ • Finsupp.single s₂ (1 : ℤ) =
        -(Equiv.Perm.sign π : ℤ) • OrderedSimplicialChain.tupleChain ℤ ![g 0, g 1, g 3] ∧
      ({g 0, g 3} : Finset (Fin M)) ∈ K₁ := by
  classical
  have hinj_g : Function.Injective g :=
    Function.Injective.of_comp (f := L) (hLg.symm ▸ π.injective)
  have hclosed := hK.isClosedWeakPseudomanifold
  obtain ⟨hweak, hbot⟩ := PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed
  let F : Finset (Finset (Fin M)) := Finset.univ.filter fun φ ↦ φ ∈ K ∧ φ.card = 3
  have hK_eq : K.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.ofFacetFinset F := SetLike.ext fun ρ ↦ by
    rw [PreAbstractSimplicialComplex.mem_ofFacetFinset_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    refine ⟨fun hρ ↦ ⟨(K.isRelLowerSet_faces hρ).1, ?_⟩, fun ⟨hρne, φ, hφF, hρφ⟩ ↦
      (K.isRelLowerSet_faces (Finset.mem_filter.mp hφF).2.1).2 hρφ hρne⟩
    obtain ⟨φ, hφK, hρφ, hφc⟩ := hweak.isPure.exists_coface hρ
    exact ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφK, hφc⟩, hρφ⟩
  let σ : Finset (Fin M) := {g 1, g 2}
  let τ : Finset (Fin M) := {g 0, g 3}
  have ht₀_val : t₀.1.1 = {g 0, g 1, g 2} := ht₀_set.symm.trans (image_vec3 _ _ _)
  have ht₃_val : t₃.1.1 = {g 1, g 2, g 3} := ht₃_set.symm.trans (image_vec3 _ _ _)
  have ht₀_ne_t₃ : t₀.1.1 ≠ t₃.1.1 := fun heq ↦ by
    have hm : g 0 ∈ ({g 1, g 2, g 3} : Finset (Fin M)) :=
      ht₃_val ▸ heq ▸ ht₀_val.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> exact absurd (hinj_g h) (by decide)
  have hdisj : Disjoint σ τ := Finset.disjoint_left.mpr fun x hxσ hxτ ↦ by
    simp only [σ, τ, Finset.mem_insert, Finset.mem_singleton] at hxσ hxτ
    rcases hxσ with rfl | rfl <;> rcases hxτ with h | h <;> exact absurd (hinj_g h) (by decide)
  have herase_τ0 : σ ∪ τ.erase (g 0) = t₃.1.1 :=
    (pair_union_erase_left _ _ (hinj_g.ne (by decide))).trans ht₃_val.symm
  have herase_τ3 : σ ∪ τ.erase (g 3) = t₀.1.1 :=
    (pair_union_erase_right _ _ (hinj_g.ne (by decide))).trans ht₀_val.symm
  have hAsub : ∀ x ∈ τ, σ ∪ τ.erase x ∈ F := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx3
    · rw [herase_τ0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₃.1.2, t₃.2⟩
    · rw [Finset.mem_singleton.mp hx3, herase_τ3]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀.1.2, t₀.2⟩
  have hstar : ∀ φ ∈ F, σ ⊆ φ → ∃ x ∈ τ, φ = σ ∪ τ.erase x := fun φ hφF hσφ ↦ by
    have hσ_sub : σ ⊆ t₀.1.1 := fun x hx ↦ by
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [ht₀_val]; rcases hx with rfl | rfl <;> simp
    have hσ_ridge := PreAbstractSimplicialComplex.isRidge_iff.mpr
      ⟨(K.isRelLowerSet_faces t₀.1.2).2 hσ_sub (Finset.insert_nonempty _ _),
        Finset.card_pair (hinj_g.ne (by decide))⟩
    have hσ_int := (hweak.isInteriorRidge_iff_not_isBoundaryRidge).mpr
      ⟨hσ_ridge, PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot σ⟩
    obtain ⟨_, ψ₁, ψ₂, _, hinc⟩ :=
      PreAbstractSimplicialComplex.isInteriorRidge_iff_exists_pair.mp hσ_int
    have ht₀_inc : t₀.1.1 ∈ ({ψ₁, ψ₂} : Set (Finset (Fin M))) :=
      hinc ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨t₀.1.2, hσ_sub, t₀.2⟩
    have ht₃_inc : t₃.1.1 ∈ ({ψ₁, ψ₂} : Set (Finset (Fin M))) := by
      have hσ_sub₃ : σ ⊆ t₃.1.1 := fun x hx ↦ by
        simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [ht₃_val]; rcases hx with rfl | rfl <;> simp
      exact hinc ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨t₃.1.2, hσ_sub₃, t₃.2⟩
    have hφ_inc : φ ∈ ({ψ₁, ψ₂} : Set (Finset (Fin M))) :=
      hinc ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
        ⟨(Finset.mem_filter.mp hφF).2.1, hσφ, (Finset.mem_filter.mp hφF).2.2⟩
    have hφ_or : φ = t₀.1.1 ∨ φ = t₃.1.1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht₀_inc ht₃_inc hφ_inc
      rcases ht₀_inc with h0 | h0 <;> rcases ht₃_inc with h3 | h3
      · exact absurd (h0.trans h3.symm) ht₀_ne_t₃
      · rcases hφ_inc with hp | hp; exacts [Or.inl (hp.trans h0.symm), Or.inr (hp.trans h3.symm)]
      · rcases hφ_inc with hp | hp; exacts [Or.inr (hp.trans h3.symm), Or.inl (hp.trans h0.symm)]
      · exact absurd (h0.trans h3.symm) ht₀_ne_t₃
    rcases hφ_or with rfl | rfl
    · exact ⟨g 3, by simp [τ], herase_τ3.symm⟩
    · exact ⟨g 0, by simp [τ], herase_τ0.symm⟩
  let F' := (F \ τ.image fun x ↦ σ ∪ τ.erase x) ∪ σ.image fun y ↦ τ ∪ σ.erase y
  let φ₁ : Finset (Fin M) := {g 0, g 2, g 3}
  let φ₂ : Finset (Fin M) := {g 0, g 1, g 3}
  have herase_σ1 : τ ∪ σ.erase (g 1) = φ₁ := by
    rw [pair_union_erase_left _ _ (hinj_g.ne (by decide))]; ext x; simp [φ₁]; tauto
  have herase_σ2 : τ ∪ σ.erase (g 2) = φ₂ := by
    rw [pair_union_erase_right _ _ (hinj_g.ne (by decide))]; ext x; simp [φ₂]; tauto
  have hφ₁_mem : φ₁ ∈ F' := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨g 1, by simp [σ], herase_σ1⟩)
  have hφ₂_mem : φ₂ ∈ F' := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨g 2, by simp [σ], herase_σ2⟩)
  have hinj_s₁ := injective_vec3 (a := g 0) (b := g 2) (w := g 3)
    (hinj_g.ne (by decide)) (hinj_g.ne (by decide)) (hinj_g.ne (by decide))
  have hinj_s₂ := injective_vec3 (a := g 0) (b := g 1) (w := g 3)
    (hinj_g.ne (by decide)) (hinj_g.ne (by decide)) (hinj_g.ne (by decide))
  have hφ₁_card : φ₁.card = 3 := by
    rw [show φ₁ = Finset.univ.image ![g 0, g 2, g 3] from (image_vec3 _ _ _).symm,
      Finset.card_image_of_injective _ hinj_s₁, Finset.card_fin]
  have hφ₂_card : φ₂.card = 3 := by
    rw [show φ₂ = Finset.univ.image ![g 0, g 1, g 3] from (image_vec3 _ _ _).symm,
      Finset.card_image_of_injective _ hinj_s₂, Finset.card_fin]
  have hcard_F' : ∀ ψ ∈ F', ψ.card = 3 := fun ψ hψ ↦ by
    rcases Finset.mem_union.mp hψ with hdiff | himg
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hdiff).1).2.2
    · obtain ⟨y, hyσ, rfl⟩ := Finset.mem_image.mp himg
      rcases Finset.mem_insert.mp hyσ with rfl | hy2
      · rw [herase_σ1]; exact hφ₁_card
      · rw [Finset.mem_singleton.mp hy2, herase_σ2]; exact hφ₂_card
  have hsing_F' : ∀ v : Fin M, ({v} : Finset (Fin M)) ∈
      PreAbstractSimplicialComplex.ofFacetFinset F' := fun v ↦ by
    refine PreAbstractSimplicialComplex.mem_ofFacetFinset_iff.mpr ⟨Finset.singleton_nonempty v, ?_⟩
    obtain ⟨-, φ, hφF, hvφ⟩ := PreAbstractSimplicialComplex.mem_ofFacetFinset_iff.mp
      (hK_eq ▸ K.singleton_mem v)
    by_cases hφ_rem : φ ∈ τ.image fun x ↦ σ ∪ τ.erase x
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hφ_rem
      rcases Finset.mem_union.mp (Finset.singleton_subset_iff.mp hvφ) with hvσ | hvτ
      · rcases Finset.mem_insert.mp hvσ with rfl | hv2
        · exact ⟨φ₂, hφ₂_mem, by simp [φ₂]⟩
        · rw [Finset.mem_singleton.mp hv2]; exact ⟨φ₁, hφ₁_mem, by simp [φ₁]⟩
      · rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hvτ) with rfl | hv3
        · exact ⟨φ₁, hφ₁_mem, by simp [φ₁]⟩
        · rw [Finset.mem_singleton.mp hv3]; exact ⟨φ₁, hφ₁_mem, by simp [φ₁]⟩
    · exact ⟨φ, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hφF, hφ_rem⟩), hvφ⟩
  let K₁ := complexOfPre (PreAbstractSimplicialComplex.ofFacetFinset F') hsing_F'
  have hK₁ : K₁.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 :=
    (PreAbstractSimplicialComplex.ofFacetFinset_isCombinatorialSphere_iff_of_flip (F := F)
      (σ := σ) (τ := τ) (n := 2) (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
      hdisj (by rwa [← hK_eq]) hAsub hstar).mp (hK_eq ▸ hK)
  let s₁ : K₁.RealizationCell 2 := ⟨⟨φ₁, PreAbstractSimplicialComplex.mem_ofFacetFinset_iff.mpr
    ⟨Finset.card_pos.mp (by omega), φ₁, hφ₁_mem, Finset.Subset.rfl⟩⟩, hφ₁_card⟩
  let s₂ : K₁.RealizationCell 2 := ⟨⟨φ₂, PreAbstractSimplicialComplex.mem_ofFacetFinset_iff.mpr
    ⟨Finset.card_pos.mp (by omega), φ₂, hφ₂_mem, Finset.Subset.rfl⟩⟩, hφ₂_card⟩
  have hs₁_ne_s₂ : s₁ ≠ s₂ := fun heq ↦ by
    have heq_set : φ₁ = φ₂ := congrArg (fun z ↦ z.1.1) heq
    have hm : g 2 ∈ φ₂ := heq_set ▸ (by simp [φ₁] : g 2 ∈ φ₁)
    simp only [φ₂, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> exact absurd (hinj_g h) (by decide)
  have hτ_mem_K₁ : τ ∈ K₁ := PreAbstractSimplicialComplex.mem_ofFacetFinset_iff.mpr
    ⟨Finset.insert_nonempty _ _, φ₁, hφ₁_mem, fun x hx ↦ by
      simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [φ₁]⟩
  have hold_mem : ∀ (t : K.RealizationCell 2), t ≠ t₀ → t ≠ t₃ → t.1.1 ∈ K₁ := fun t ht0 ht3 ↦ by
    refine PreAbstractSimplicialComplex.mem_ofFacetFinset_iff.mpr
      ⟨(K.isRelLowerSet_faces t.1.2).1, t.1.1, Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.1.2, t.2⟩,
          fun hrem ↦ ?_⟩), Finset.Subset.rfl⟩
    obtain ⟨x, hxτ, hx_eq⟩ := Finset.mem_image.mp hrem
    rcases Finset.mem_insert.mp hxτ with rfl | hx3
    · exact ht3 (AbstractSimplicialComplex.RealizationCell.ext (hx_eq.symm.trans herase_τ0))
    · rw [Finset.mem_singleton.mp hx3] at hx_eq
      exact ht0 (AbstractSimplicialComplex.RealizationCell.ext (hx_eq.symm.trans herase_τ3))
  let oldCell : ∀ (t : K.RealizationCell 2), t ≠ t₀ → t ≠ t₃ → K₁.RealizationCell 2 :=
    fun t ht0 ht3 ↦ ⟨⟨t.1.1, hold_mem t ht0 ht3⟩, t.2⟩
  have hold_ne_s₁ : ∀ (t : K.RealizationCell 2) (ht0 : t ≠ t₀) (ht3 : t ≠ t₃),
      oldCell t ht0 ht3 ≠ s₁ := fun t _ _ heq ↦ hnot ((K.isRelLowerSet_faces t.1.2).2
    (by have hs : t.1.1 = φ₁ := congrArg (fun z ↦ z.1.1) heq
        rw [hs]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx3
        · simp [φ₁]
        · rw [Finset.mem_singleton.mp hx3]; simp [φ₁]) (Finset.insert_nonempty _ _))
  have hold_ne_s₂ : ∀ (t : K.RealizationCell 2) (ht0 : t ≠ t₀) (ht3 : t ≠ t₃),
      oldCell t ht0 ht3 ≠ s₂ := fun t _ _ heq ↦ hnot ((K.isRelLowerSet_faces t.1.2).2
    (by have hs : t.1.1 = φ₂ := congrArg (fun z ↦ z.1.1) heq
        rw [hs]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx3
        · simp [φ₂]
        · rw [Finset.mem_singleton.mp hx3]; simp [φ₂]) (Finset.insert_nonempty _ _))
  let ε : ℤ := Equiv.Perm.sign π
  have hsq : ε * ε = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [ε, h]
  have hfinK : Finite (K.RealizationCell 2) :=
    AbstractSimplicialComplex.finite_realizationCell_of_finite (Set.toFinite K.faces)
  let _ : Fintype (K.RealizationCell 2) := Fintype.ofFinite (K.RealizationCell 2)
  let rem : Finset (K.RealizationCell 2) := (Finset.univ.erase t₀).erase t₃
  let c₁ : OrderedSimplicialChain K₁ ℤ 2 :=
    (∑ t ∈ rem.attach, c t.1 • Finsupp.single (oldCell t.1
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase t.2)) (Finset.ne_of_mem_erase t.2)) 1) +
    ε • OrderedSimplicialChain.tupleChain (K := K₁) ℤ ![g 0, g 2, g 3] -
    ε • OrderedSimplicialChain.tupleChain (K := K₁) ℤ ![g 0, g 1, g 3]
  have hs₁_set : Finset.univ.image ![g 0, g 2, g 3] = s₁.1.1 := image_vec3 _ _ _
  have hs₂_set : Finset.univ.image ![g 0, g 1, g 3] = s₂.1.1 := image_vec3 _ _ _
  obtain ⟨α₁, hα₁⟩ := exists_perm_vertexEmbedding s₁ hinj_s₁ hs₁_set
  obtain ⟨α₂, hα₂⟩ := exists_perm_vertexEmbedding s₂ hinj_s₂ hs₂_set
  have htc₁ : OrderedSimplicialChain.tupleChain (K := K₁) ℤ ![g 0, g 2, g 3] =
      (Equiv.Perm.sign α₁ : ℤ) • Finsupp.single s₁ 1 := by
    rw [hα₁, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def]
  have htc₂ : OrderedSimplicialChain.tupleChain (K := K₁) ℤ ![g 0, g 1, g 3] =
      (Equiv.Perm.sign α₂ : ℤ) • Finsupp.single s₂ 1 := by
    rw [hα₂, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def]
  have hc₁_s₁ : c₁ s₁ = ε * (Equiv.Perm.sign α₁ : ℤ) := by
    simp only [c₁, htc₁, htc₂, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun t _ ↦ by simp [(hold_ne_s₁ _ _ _).symm]]; simp [hs₁_ne_s₂.symm]
  have hc₁_s₂ : c₁ s₂ = -(ε * (Equiv.Perm.sign α₂ : ℤ)) := by
    simp only [c₁, htc₁, htc₂, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun t _ ↦ by simp [(hold_ne_s₂ _ _ _).symm]]; simp [hs₁_ne_s₂]
  have hc₁_coeff : ∀ w : K₁.RealizationCell 2, c₁ w = 1 ∨ c₁ w = -1 := fun w ↦ by
    obtain ⟨-, ψ, hψF', hwψ⟩ := PreAbstractSimplicialComplex.mem_ofFacetFinset_iff.mp w.1.2
    have hw_eq : w.1.1 = ψ := Finset.eq_of_subset_of_card_le hwψ (by rw [w.2, hcard_F' ψ hψF'])
    rcases Finset.mem_union.mp hψF' with hdiff | himg
    · obtain ⟨hψF, hψnrem⟩ := Finset.mem_sdiff.mp hdiff
      let t_orig : K.RealizationCell 2 := ⟨⟨w.1.1, hw_eq ▸ (Finset.mem_filter.mp hψF).2.1⟩, w.2⟩
      have ht0 : t_orig ≠ t₀ := fun e ↦ hψnrem (Finset.mem_image.mpr ⟨g 3, by simp [τ],
        herase_τ3.trans (hw_eq ▸ congrArg (fun z : K.RealizationCell 2 ↦ z.1.1) e).symm⟩)
      have ht3 : t_orig ≠ t₃ := fun e ↦ hψnrem (Finset.mem_image.mpr ⟨g 0, by simp [τ],
        herase_τ0.trans (hw_eq ▸ congrArg (fun z : K.RealizationCell 2 ↦ z.1.1) e).symm⟩)
      rw [show w = oldCell t_orig ht0 ht3 from AbstractSimplicialComplex.RealizationCell.ext rfl]
      have hmem_rem : t_orig ∈ rem :=
        Finset.mem_erase.mpr ⟨ht3, Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩⟩
      have heval : c₁ (oldCell t_orig ht0 ht3) = c t_orig := by
        simp only [c₁, htc₁, htc₂, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne (hold_ne_s₁ t_orig ht0 ht3),
          Finsupp.single_eq_of_ne (hold_ne_s₂ t_orig ht0 ht3), mul_zero, add_zero, sub_zero]
        rw [Finset.sum_eq_single ⟨t_orig, hmem_rem⟩ (fun b _ hb ↦ by
          have hne : oldCell b.1 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase b.2))
              (Finset.ne_of_mem_erase b.2) ≠ oldCell t_orig ht0 ht3 := fun heq ↦
            hb (Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext
              (congrArg (fun z : K₁.RealizationCell 2 ↦ z.1.1) heq)))
          simp [hne.symm]) (by simp)]; simp
      rw [heval]; exact (AbstractSimplicialComplex.isFundamentalChain_def K 2 c |>.mp hc).1 t_orig
    · obtain ⟨y, hyσ, rfl⟩ := Finset.mem_image.mp himg
      rcases Finset.mem_insert.mp hyσ with rfl | hy2
      · rw [show w = s₁ from AbstractSimplicialComplex.RealizationCell.ext
          (hw_eq.trans herase_σ1), hc₁_s₁]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π * Equiv.Perm.sign α₁) with h | h <;>
          [exact Or.inl (by simp [ε, ← Units.val_mul, h]);
           exact Or.inr (by simp [ε, ← Units.val_mul, h])]
      · rw [Finset.mem_singleton.mp hy2] at hw_eq
        rw [show w = s₂ from AbstractSimplicialComplex.RealizationCell.ext
          (hw_eq.trans herase_σ2), hc₁_s₂]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π * Equiv.Perm.sign α₂) with h | h <;>
          [exact Or.inr (by simp [ε, ← Units.val_mul, h]);
           exact Or.inl (by simp [ε, ← Units.val_mul, h])]
  have hc_decomp : (∑ t ∈ rem.attach, c t.1 • Finsupp.single t.1 (1 : ℤ)) +
      c t₀ • Finsupp.single t₀ 1 + c t₃ • Finsupp.single t₃ 1 = c := by
    have ht0_ne_t3_cell : t₀ ≠ t₃ := fun e ↦
      ht₀_ne_t₃ (congrArg (fun z : K.RealizationCell 2 ↦ z.1.1) e)
    ext w; rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply]
    by_cases hw0 : w = t₀
    · subst w; rw [Finset.sum_eq_zero fun b _ ↦ by
        have hne : b.1 ≠ t₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase b.2)
        simp [hne.symm]]; simp [ht0_ne_t3_cell.symm]
    · by_cases hw3 : w = t₃
      · subst w; rw [Finset.sum_eq_zero fun b _ ↦ by
          have hne : b.1 ≠ t₃ := Finset.ne_of_mem_erase b.2; simp [hne.symm]]; simp [ht0_ne_t3_cell]
      · have hw_rem : w ∈ rem :=
          Finset.mem_erase.mpr ⟨hw3, Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ _⟩⟩
        rw [Finset.sum_eq_single ⟨w, hw_rem⟩ (fun b _ hb ↦ by
          have hne : b.1 ≠ w := fun e ↦ hb (Subtype.ext e); simp [hne.symm]) (by simp)]
        simp [hw0, hw3]
  have hc₁_fund : K₁.IsFundamentalChain 2 c₁ := by
    have hKclosed :=
      AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
        hclosed
    have hK₁closed :=
      AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
        hK₁.isClosedWeakPseudomanifold
    have hc_bdry := (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero
      (by omega : 1 ≤ 2) hKclosed).mp hc |>.2
    rw [AbstractSimplicialComplex.outBoundary_succ] at hc_bdry
    rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero_of_coeff
      (by omega : 1 ≤ 2) hK₁closed hc₁_coeff, AbstractSimplicialComplex.outBoundary_succ]
    let TM := (⊤ : AbstractSimplicialComplex (Fin M))
    have hleK : K.toPreAbstractSimplicialComplex ≤ TM.toPreAbstractSimplicialComplex :=
      fun _ h ↦ (K.isRelLowerSet_faces h).1
    have hleK₁ : K₁.toPreAbstractSimplicialComplex ≤ TM.toPreAbstractSimplicialComplex :=
      fun _ h ↦ (K₁.isRelLowerSet_faces h).1
    let ιK := PreAbstractSimplicialComplex.SimplicialMap.inclusion hleK
    let ιK₁ := PreAbstractSimplicialComplex.SimplicialMap.inclusion hleK₁
    have hcoeK : (⇑ιK : Fin M → Fin M) = id :=
      funext fun x ↦ PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply hleK x
    have hcoeK₁ : (⇑ιK₁ : Fin M → Fin M) = id :=
      funext fun x ↦ PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply hleK₁ x
    apply map_inclusion_injective hleK₁ 1; rw [map_zero]
    have hold_eq : OrderedSimplicialChain.map ℤ ιK₁ 2
        (∑ t ∈ rem.attach, c t.1 • Finsupp.single (oldCell t.1
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase t.2))
          (Finset.ne_of_mem_erase t.2)) 1) =
        OrderedSimplicialChain.map ℤ ιK 2
          (∑ t ∈ rem.attach, c t.1 • Finsupp.single t.1 1) := by
      simp only [map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (c t.1 • ·) ?_
      have hm₁ : StrictMonoOn ιK₁ (↑t.1.1.1 : Set (Fin M)) := fun _ _ _ _ hlt ↦ by
        simpa [ιK₁, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply] using hlt
      have hm₀ : StrictMonoOn ιK (↑t.1.1.1 : Set (Fin M)) := fun _ _ _ _ hlt ↦ by
        simpa [ιK, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply] using hlt
      rw [OrderedSimplicialChain.map_single_of_strictMonoOn _ _ hm₁,
        OrderedSimplicialChain.map_single_of_strictMonoOn _ _ hm₀]
      congr 1; apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.map_face,
        AbstractSimplicialComplex.RealizationCell.map_face,
        PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
        PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
        hcoeK₁, hcoeK, Finset.image_id]
    have hmap_c := congrArg (OrderedSimplicialChain.map ℤ ιK 2) hc_decomp.symm
    rw [map_add, map_add, ht₀_chain, ht₃_chain, map_zsmul, map_zsmul,
      OrderedSimplicialChain.map_tupleChain ιK (ht₀_set ▸ t₀.1.2),
      OrderedSimplicialChain.map_tupleChain ιK (ht₃_set ▸ t₃.1.2),
      hcoeK, Function.id_comp, Function.id_comp] at hmap_c
    have hmap_c₁ : OrderedSimplicialChain.map ℤ ιK₁ 2 c₁ =
        OrderedSimplicialChain.map ℤ ιK 2 c -
          ε • OrderedSimplicialChain.boundary (K := TM) ℤ 2
            (OrderedSimplicialChain.tupleChain (K := TM) ℤ g) := by
      have hg_TM : Finset.univ.image g ∈ TM := Finset.univ_nonempty.image _
      have hbdry_g := OrderedSimplicialChain.boundary_tupleChain (R := ℤ) (K := TM) hg_TM
      obtain ⟨h0, h1, h2, h3⟩ := comp_succAbove_four g
      rw [Fin.sum_univ_four, h0, h1, h2, h3] at hbdry_g
      simp only [c₁, map_sub, map_add, hold_eq, map_zsmul,
        OrderedSimplicialChain.map_tupleChain ιK₁ (hs₁_set ▸ s₁.1.2),
        OrderedSimplicialChain.map_tupleChain ιK₁ (hs₂_set ▸ s₂.1.2), hcoeK₁, Function.id_comp]
      rw [hmap_c, hbdry_g]
      simp only [ε, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
        pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        one_smul, smul_add, smul_neg, neg_smul]; abel
    have hcomm₁ := LinearMap.congr_fun
      (OrderedSimplicialChain.boundary_comp_map (R := ℤ) ιK₁ 1) c₁
    have hcomm₀ := LinearMap.congr_fun
      (OrderedSimplicialChain.boundary_comp_map (R := ℤ) ιK 1) c
    have hbb := LinearMap.congr_fun (OrderedSimplicialChain.boundary_boundary (K := TM) ℤ 1)
      (OrderedSimplicialChain.tupleChain (K := TM) ℤ g)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomm₁ hcomm₀ hbb
    change (OrderedSimplicialChain.map ℤ ιK₁ 1) (OrderedSimplicialChain.boundary ℤ 1 c₁) = 0
    rw [← hcomm₁, hmap_c₁, map_sub, hcomm₀, hc_bdry, map_zero, map_zsmul, hbb, smul_zero,
      sub_zero]
  have hdeg₁ : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₁ L) 2 c₁ =
      (d - 1) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 := by
    let S₂ := AbstractSimplicialComplex.standardSuccSimplexBoundary 2
    have hold_L : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₁ L) 2
        (∑ t ∈ rem.attach, c t.1 • Finsupp.single (oldCell t.1
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase t.2))
          (Finset.ne_of_mem_erase t.2)) 1) =
        OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2
          (∑ t ∈ rem.attach, c t.1 • Finsupp.single t.1 1) := by
      simp only [map_sum, map_zsmul, OrderedSimplicialChain.map_single, one_smul,
        coe_stellarColoringMap]
      refine Finset.sum_congr rfl fun t _ ↦ congrArg (c t.1 • ·) ?_
      rw [vertexEmbedding_eq_of_mem_of_strictMono
        (oldCell t.1 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase t.2))
          (Finset.ne_of_mem_erase t.2))
        ⇑t.1.vertexEmbedding (fun i ↦ t.1.vertexEmbedding_mem i) t.1.strictMono_vertexEmbedding]
    have hmapL_c := congrArg (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2)
      hc_decomp.symm
    rw [map_add, map_add, ht₀_chain, ht₃_chain, map_zsmul, map_zsmul,
      OrderedSimplicialChain.map_tupleChain _ (ht₀_set ▸ t₀.1.2),
      OrderedSimplicialChain.map_tupleChain _ (ht₃_set ▸ t₃.1.2),
      coe_stellarColoringMap] at hmapL_c
    have hmapL_c₁ : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₁ L) 2 c₁ =
        OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c -
          ε • ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) •
            OrderedSimplicialChain.tupleChain (K := S₂) ℤ (⇑π ∘ j.succAbove) := by
      simp only [c₁, map_sub, map_add, hold_L, map_zsmul,
        OrderedSimplicialChain.map_tupleChain _ (hs₁_set ▸ s₁.1.2),
        OrderedSimplicialChain.map_tupleChain _ (hs₂_set ▸ s₂.1.2), coe_stellarColoringMap]
      obtain ⟨h0, h1, h2, h3⟩ := comp_succAbove_four g
      rw [← h0, ← h3] at hmapL_c
      simp only [← Function.comp_assoc, hLg] at hmapL_c
      rw [hmapL_c, ← h1, ← h2]
      simp only [← Function.comp_assoc, hLg, Fin.sum_univ_four]
      simp only [ε, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
        pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        one_smul, smul_add, smul_neg, neg_smul]; abel
    rw [hmapL_c₁, hdeg, sum_alt_tupleChain_perm_eq π, smul_smul, hsq, one_smul, sub_smul, one_smul]
  refine ⟨K₁, hK₁, c₁, s₁, s₂, hc₁_fund, hdeg₁, hs₁_ne_s₂, hs₁_set, hs₂_set, ?_, ?_, hτ_mem_K₁⟩
  · rw [hc₁_s₁, htc₁, smul_smul]
  · rw [hc₁_s₂, htc₂, smul_smul, neg_mul]

private theorem exists_subdivide_perm_color {M : ℕ} (d : ℤ) {K : AbstractSimplicialComplex (Fin M)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
    {c : OrderedSimplicialChain K ℤ 2} (hc : K.IsFundamentalChain 2 c) {L : Fin M → Fin 4}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2)
    (u : K.RealizationCell 2) (g : Fin 3 → Fin M) (hinj : Function.Injective g)
    (hu_set : Finset.univ.image g = u.1.1) (π : Equiv.Perm (Fin 4)) (j : Fin 4)
    (hLg : ∀ i : Fin 3, L (g i) = π (j.succAbove i)) (δ : ℤ)
    (hδ : δ = -((-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign π : ℤ)))
    (hu_chain : c u • Finsupp.single u (1 : ℤ) = δ • OrderedSimplicialChain.tupleChain ℤ g) :
    ∃ (K' : AbstractSimplicialComplex (Fin (M + 1)))
      (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
      (c' : OrderedSimplicialChain K' ℤ 2) (L' : Fin (M + 1) → Fin 4),
      (∀ x : Fin M, L' x.castSucc = L x) ∧ L' (Fin.last M) = π j ∧ K'.IsFundamentalChain 2 c' ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') 2 c' =
        (d + 1) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 ∧
      (∀ k : Fin 3, ∃ u_new : K'.RealizationCell 2,
        Finset.univ.image (Function.update (Fin.castSucc ∘ g) k (Fin.last M)) = u_new.1.1 ∧
        c' u_new • Finsupp.single u_new (1 : ℤ) =
          δ • OrderedSimplicialChain.tupleChain ℤ
            (Function.update (Fin.castSucc ∘ g) k (Fin.last M))) ∧
      (∀ (t : K.RealizationCell 2), t ≠ u → ∀ (h : Fin 3 → Fin M), Function.Injective h →
        Finset.univ.image h = t.1.1 → ∀ η : ℤ,
          c t • Finsupp.single t (1 : ℤ) = η • OrderedSimplicialChain.tupleChain ℤ h →
          ∃ t' : K'.RealizationCell 2, Finset.univ.image (Fin.castSucc ∘ h) = t'.1.1 ∧
            c' t' • Finsupp.single t' (1 : ℤ) =
              η • OrderedSimplicialChain.tupleChain ℤ (Fin.castSucc ∘ h)) ∧
      (∀ x : Fin M, x ∉ u.1.1 → ({x.castSucc, Fin.last M} : Finset (Fin (M + 1))) ∉ K') := by
  let K' := facetSubdivide (by omega : 1 ≤ 2) K u
  have hK' := isCombinatorialSphere_facetSubdivide (by omega : 1 ≤ 2) hK u
  let c' := facetSubdivideChain (by omega : 1 ≤ 2) K u c
  have hc' := isFundamentalChain_facetSubdivideChain (by omega : 1 ≤ 2) hK u hc
  let L' : Fin (M + 1) → Fin 4 := Fin.lastCases (π j) L
  obtain ⟨hdeg_raw, hnew, hold, hnonadj⟩ :=
    facetSubdivide_tuple_spec hK c L u g hinj hu_set δ hu_chain (π j)
  have hdeg' : OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') 2 c' =
      (d + 1) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 := by
    have hdelta := subdivide_color_delta_eq_c0 π j δ hδ
    have ht0 : (![L (g 0), L (g 1), L (g 2)] : Fin 3 → Fin 4) =
        ![π (j.succAbove 0), π (j.succAbove 1), π (j.succAbove 2)] := by
      funext i; fin_cases i <;> exact hLg _
    have ht1 : (![π j, L (g 1), L (g 2)] : Fin 3 → Fin 4) =
        ![π j, π (j.succAbove 1), π (j.succAbove 2)] := by
      funext i; fin_cases i <;> [rfl; exact hLg _; exact hLg _]
    have ht2 : (![L (g 0), π j, L (g 2)] : Fin 3 → Fin 4) =
        ![π (j.succAbove 0), π j, π (j.succAbove 2)] := by
      funext i; fin_cases i <;> [exact hLg _; rfl; exact hLg _]
    have ht3 : (![L (g 0), L (g 1), π j] : Fin 3 → Fin 4) =
        ![π (j.succAbove 0), π (j.succAbove 1), π j] := by
      funext i; fin_cases i <;> [exact hLg _; exact hLg _; rfl]
    change _ = _ at hdeg_raw
    rw [hdeg_raw, hdeg, ht0, ht1, ht2, ht3, sub_eq_add_neg, add_assoc, ← neg_smul, hdelta,
      add_smul, one_smul]
  refine ⟨K', hK', c', L', fun x ↦ Fin.lastCases_castSucc x, Fin.lastCases_last, hc', hdeg',
    hnew, fun t ht h hi hs η hc_t ↦ ⟨_, hold t ht h hi hs η hc_t⟩, hnonadj⟩

private theorem cell_ne_of_vec3 {M : ℕ} {K : AbstractSimplicialComplex (Fin M)}
    {u v : K.RealizationCell 2} {a₁ b₁ w₁ a₂ b₂ w₂ : Fin M}
    (hu : Finset.univ.image ![a₁, b₁, w₁] = u.1.1) (hv : Finset.univ.image ![a₂, b₂, w₂] = v.1.1)
    (x : Fin M) (h : x ∈ ({a₁, b₁, w₁} : Finset (Fin M)) ∧
      x ∉ ({a₂, b₂, w₂} : Finset (Fin M)) := by decide) : u ≠ v := fun heq ↦ h.2 <| by
  rw [← image_vec3, hv, ← congrArg (fun z ↦ z.1.1) heq, ← hu, image_vec3]; exact h.1

private theorem castSucc_comp_vec3 {M : ℕ} (a b w : Fin M) :
    Fin.castSucc ∘ ![a, b, w] = ![a.castSucc, b.castSucc, w.castSucc] := by
  funext i; fin_cases i <;> rfl

private theorem exists_diamond_step {M : ℕ} (d : ℤ) {K : AbstractSimplicialComplex (Fin M)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
    {c : OrderedSimplicialChain K ℤ 2} (hc : K.IsFundamentalChain 2 c) {L : Fin M → Fin 4}
    (hdeg : OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2)
    (hdiam : HasDiamondConfig K c L) :
    ∃ (K' : AbstractSimplicialComplex (Fin (M + 2)))
      (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
      (c' : OrderedSimplicialChain K' ℤ 2) (L' : Fin (M + 2) → Fin 4),
      K'.IsFundamentalChain 2 c' ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') 2 c' =
        (d + 1) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 ∧
      HasDiamondConfig K' c' L' := by
  obtain ⟨g, π, t₀, t₃, hLg, hnot, ht₀_set, ht₃_set, ht₀_chain, ht₃_chain⟩ := hdiam
  have hinj_g : Function.Injective g :=
    Function.Injective.of_comp (f := L) (hLg.symm ▸ π.injective)
  obtain ⟨K₁, hK₁, c₁, s₁, s₂, hc₁, hdeg₁, hs₁_ne_s₂, hs₁_set, hs₂_set, hs₁_chain, hs₂_chain, -⟩ :=
    exists_edgeFlip_two_dim d hK hc hdeg hLg hnot ht₀_set ht₃_set ht₀_chain ht₃_chain
  let ε : ℤ := Equiv.Perm.sign π
  have hinj_s₁ := injective_vec3 (a := g 0) (b := g 2) (w := g 3)
    (hinj_g.ne (by decide)) (hinj_g.ne (by decide)) (hinj_g.ne (by decide))
  have hinj_s₂ := injective_vec3 (a := g 0) (b := g 1) (w := g 3)
    (hinj_g.ne (by decide)) (hinj_g.ne (by decide)) (hinj_g.ne (by decide))
  obtain ⟨K₂, hK₂, c₂, L₂, hL₂c, hL₂l, hc₂, hdeg₂, hnew₂, hold₂, -⟩ :=
    exists_subdivide_perm_color (d - 1) hK₁ hc₁ hdeg₁ s₂ ![g 0, g 1, g 3] hinj_s₂ hs₂_set π 2
      (fun i ↦ by fin_cases i <;> exact congrFun hLg _) (-ε) (by simp [ε]) hs₂_chain
  obtain ⟨u_y₂, hu_y₂_set, hu_y₂_chain⟩ := hnew₂ 1
  have hupd_y₂ : Function.update (Fin.castSucc ∘ ![g 0, g 1, g 3]) 1 (Fin.last M) =
      ![(g 0).castSucc, Fin.last M, (g 3).castSucc] := by funext i; fin_cases i <;> rfl
  rw [hupd_y₂] at hu_y₂_set hu_y₂_chain
  obtain ⟨s₁', hs₁'_set, hs₁'_chain⟩ :=
    hold₂ s₁ hs₁_ne_s₂ ![g 0, g 2, g 3] hinj_s₁ hs₁_set ε hs₁_chain
  have hinj_s₁' : Function.Injective ![(g 0).castSucc, (g 2).castSucc, (g 3).castSucc] :=
    castSucc_comp_vec3 (g 0) (g 2) (g 3) ▸ (Fin.castSucc_injective M).comp hinj_s₁
  rw [castSucc_comp_vec3] at hs₁'_set hs₁'_chain
  obtain ⟨K₃, hK₃, c₃, L₃, hL₃c, hL₃l, hc₃, hdeg₃, hnew₃, hold₃, hnonadj₃⟩ :=
    exists_subdivide_perm_color d hK₂ hc₂ (by rwa [sub_add_cancel] at hdeg₂) s₁'
      ![(g 0).castSucc, (g 2).castSucc, (g 3).castSucc] hinj_s₁' hs₁'_set π 1
      (fun i ↦ by fin_cases i <;> exact (hL₂c _).trans (congrFun hLg _)) ε (by simp [ε]) hs₁'_chain
  have hlast_not_s₁' : Fin.last M ∉ s₁'.1.1 := fun hm ↦ by
    rw [← hs₁'_set] at hm; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
    fin_cases i <;> exact (Fin.castSucc_lt_last _).ne hi
  have hu_y₂_ne_s₁' : u_y₂ ≠ s₁' := fun heq ↦ hlast_not_s₁'
    (congrArg (fun z ↦ z.1.1) heq ▸ hu_y₂_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 1))
  have hinj_uy₂ : Function.Injective ![(g 0).castSucc, Fin.last M, (g 3).castSucc] :=
    injective_vec3 (Fin.castSucc_lt_last _).ne
      ((Fin.castSucc_injective M).ne (hinj_g.ne (by decide))) (Fin.castSucc_lt_last _).ne'
  obtain ⟨t₃', ht₃'_set_raw, ht₃'_chain_raw⟩ := hold₃ u_y₂ hu_y₂_ne_s₁'
    ![(g 0).castSucc, Fin.last M, (g 3).castSucc] hinj_uy₂ hu_y₂_set (-ε) hu_y₂_chain
  obtain ⟨t₀', ht₀'_set_raw, ht₀'_chain_raw⟩ := hnew₃ 1
  have hupd_y₁ : Function.update
      (Fin.castSucc ∘ ![(g 0).castSucc, (g 2).castSucc, (g 3).castSucc]) 1 (Fin.last (M + 1)) =
      ![(g 0).castSucc.castSucc, Fin.last (M + 1), (g 3).castSucc.castSucc] := by
    funext i; fin_cases i <;> rfl
  rw [hupd_y₁] at ht₀'_set_raw ht₀'_chain_raw
  rw [castSucc_comp_vec3] at ht₃'_set_raw ht₃'_chain_raw
  let y₁ : Fin (M + 2) := Fin.last (M + 1); let y₂ : Fin (M + 2) := (Fin.last M).castSucc
  let x₀' : Fin (M + 2) := (g 0).castSucc.castSucc; let x₃' : Fin (M + 2) := (g 3).castSucc.castSucc
  let g' : Fin 4 → Fin (M + 2) := ![y₁, x₀', x₃', y₂]
  let τ_perm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let π' : Equiv.Perm (Fin 4) := π * τ_perm
  have hsign_π' : (Equiv.Perm.sign π' : ℤ) = ε := by
    simp only [π', τ_perm, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3), neg_mul_neg, mul_one, ε]
  refine ⟨K₃, hK₃, c₃, L₃, hc₃, hdeg₃, g', π', t₀', t₃', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i
    · change L₃ y₁ = π (τ_perm 0); rw [hL₃l]; congr 1
    · change L₃ x₀' = π (τ_perm 1); rw [hL₃c, hL₂c]; exact congrFun hLg 0
    · change L₃ x₃' = π (τ_perm 2); rw [hL₃c, hL₂c]; exact congrFun hLg 3
    · change L₃ y₂ = π (τ_perm 3); rw [hL₃c, hL₂l]; congr 1
  · have hpair : ({g' 0, g' 3} : Finset (Fin (M + 2))) = {y₂, y₁} := by ext z; simp [g', or_comm]
    exact hpair ▸ hnonadj₃ (Fin.last M) hlast_not_s₁'
  · rw [← ht₀'_set_raw, image_vec3, image_vec3]; ext z; simp [g', y₁, x₀', x₃']; tauto
  · rw [← ht₃'_set_raw, image_vec3, image_vec3]; ext z; simp [g', y₂, x₀', x₃']; tauto
  · rw [hsign_π']
    change c₃ t₀' • Finsupp.single t₀' 1 = -ε • OrderedSimplicialChain.tupleChain ℤ ![y₁, x₀', x₃']
    rw [ht₀'_chain_raw, tupleChain_swap01 (K := K₃) x₀' y₁ x₃', neg_smul, smul_neg, neg_neg]
  · rw [hsign_π']
    change c₃ t₃' • Finsupp.single t₃' 1 = ε • OrderedSimplicialChain.tupleChain ℤ ![x₀', x₃', y₂]
    rw [ht₃'_chain_raw, tupleChain_swap12 (K := K₃) x₀' x₃' y₂, smul_neg, neg_smul, neg_neg]

private theorem fin_inj3 {M : ℕ} (a b w : Fin M) (h : a ≠ b ∧ a ≠ w ∧ b ≠ w := by decide) :
    Function.Injective ![a, b, w] := injective_vec3 h.1 h.2.1 h.2.2

private theorem exists_kleetope_diamond_base :
    ∃ (K : AbstractSimplicialComplex (Fin 8))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
      (c : OrderedSimplicialChain K ℤ 2) (L : Fin 8 → Fin 4),
      K.IsFundamentalChain 2 c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
        (3 : ℤ) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 ∧
      HasDiamondConfig K c L := by
  let S₂ := AbstractSimplicialComplex.standardSuccSimplexBoundary 2
  let c₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2
  have hK₀ : S₂.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 := by
    rw [AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary (by simp)
  have hc₀_neg : S₂.IsFundamentalChain 2 (-c₀) := isFundamentalChain_neg (by omega : 1 ≤ 2) hK₀
    (AbstractSimplicialComplex.isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain 2).1
  have hid : stellarColoringMap hK₀ id = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    DFunLike.ext _ _ fun v ↦ by
      rw [stellarColoringMap_apply, id, PreAbstractSimplicialComplex.SimplicialMap.id_apply]
  have hdeg₀ : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₀ id) 2 (-c₀) = (-1 : ℤ) • c₀ :=
    by rw [hid, OrderedSimplicialChain.map_id, LinearMap.id_apply, neg_one_smul]
  let F := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet 2
  have hF_emb := vertexEmbedding_standardFacet 2
  have hF_set : ∀ j : Fin 4, Finset.univ.image j.succAbove = (F j).1.1 :=
    fun j ↦ by rw [← hF_emb j, (F j).image_vertexEmbedding]
  have hF_chain : ∀ j : Fin 4, (-c₀) (F j) • Finsupp.single (F j) (1 : ℤ) =
      (-((-1 : ℤ) ^ (j : ℕ))) • OrderedSimplicialChain.tupleChain (K := S₂) ℤ j.succAbove :=
    fun j ↦ by rw [← hF_emb j, OrderedSimplicialChain.tupleChain_vertexEmbedding, Finsupp.neg_apply,
      standardFundamentalChain_apply]
  obtain ⟨h0, h1, h2, h3⟩ := comp_succAbove_four (id : Fin 4 → Fin 4)
  simp only [Function.id_comp] at h0 h1 h2 h3
  obtain ⟨K₁, hK₁, c₁, L₁, hL₁c, hL₁l, hc₁, hdeg₁, hnew₁, hold₁, -⟩ :=
    exists_subdivide_perm_color (-1) hK₀ hc₀_neg hdeg₀ (F 0) ![1, 2, 3] (fin_inj3 1 2 3)
      (h0 ▸ hF_set 0) 1 0 (fun i ↦ by fin_cases i <;> rfl) (-1) (by simp)
      (by have hc := hF_chain 0; rw [h0] at hc; simpa using hc)
  obtain ⟨t₀₁, ht₀₁_set, ht₀₁_chain⟩ := hnew₁ 2
  have hupd₀ : Function.update (Fin.castSucc ∘ (![1, 2, 3] : Fin 3 → Fin 4)) 2 (Fin.last 4) =
      (![1, 2, 4] : Fin 3 → Fin 5) := by funext i; fin_cases i <;> rfl
  rw [hupd₀] at ht₀₁_set ht₀₁_chain
  obtain ⟨f₁₁, hf₁₁_set, hf₁₁_chain⟩ := hold₁ (F 1) ((standardFacet_injective 2).ne (by decide))
    ![0, 2, 3] (fin_inj3 0 2 3) (h1 ▸ hF_set 1) 1
    (by have hc := hF_chain 1; rw [h1] at hc; simpa using hc)
  obtain ⟨f₂₁, hf₂₁_set, hf₂₁_chain⟩ := hold₁ (F 2) ((standardFacet_injective 2).ne (by decide))
    ![0, 1, 3] (fin_inj3 0 1 3) (h2 ▸ hF_set 2) (-1)
    (by have hc := hF_chain 2; rw [h2, show ((2 : Fin 4) : ℕ) = 2 from rfl] at hc; simpa using hc)
  obtain ⟨f₃₁, hf₃₁_set, hf₃₁_chain⟩ := hold₁ (F 3) ((standardFacet_injective 2).ne (by decide))
    ![0, 1, 2] (fin_inj3 0 1 2) (h3 ▸ hF_set 3) 1
    (by have hc := hF_chain 3; rw [h3, show ((3 : Fin 4) : ℕ) = 3 from rfl] at hc; simpa using hc)
  rw [castSucc_comp_vec3] at hf₁₁_set hf₁₁_chain hf₂₁_set hf₂₁_chain hf₃₁_set hf₃₁_chain
  obtain ⟨K₂, hK₂, c₂, L₂, hL₂c, hL₂l, hc₂, hdeg₂, -, hold₂, -⟩ :=
    exists_subdivide_perm_color 0 hK₁ hc₁ (by simpa using hdeg₁) f₁₁ ![0, 2, 3] (fin_inj3 0 2 3)
      hf₁₁_set 1 1 (fun i ↦ by fin_cases i; exacts [hL₁c 0, hL₁c 2, hL₁c 3]) 1 (by simp) hf₁₁_chain
  obtain ⟨t₀₂, ht₀₂_set, ht₀₂_chain⟩ := hold₂ t₀₁ (cell_ne_of_vec3 ht₀₁_set hf₁₁_set 4)
    ![1, 2, 4] (fin_inj3 1 2 4) ht₀₁_set (-1) ht₀₁_chain
  obtain ⟨f₂₂, hf₂₂_set, hf₂₂_chain⟩ := hold₂ f₂₁ (cell_ne_of_vec3 hf₂₁_set hf₁₁_set 1)
    ![0, 1, 3] (fin_inj3 0 1 3) hf₂₁_set (-1) hf₂₁_chain
  obtain ⟨f₃₂, hf₃₂_set, hf₃₂_chain⟩ := hold₂ f₃₁ (cell_ne_of_vec3 hf₃₁_set hf₁₁_set 1)
    ![0, 1, 2] (fin_inj3 0 1 2) hf₃₁_set 1 hf₃₁_chain
  rw [castSucc_comp_vec3] at ht₀₂_set ht₀₂_chain hf₂₂_set hf₂₂_chain hf₃₂_set hf₃₂_chain
  obtain ⟨K₃, hK₃, c₃, L₃, hL₃c, hL₃l, hc₃, hdeg₃, -, hold₃, -⟩ :=
    exists_subdivide_perm_color 1 hK₂ hc₂ (by simpa using hdeg₂) f₂₂ ![0, 1, 3] (fin_inj3 0 1 3)
      hf₂₂_set 1 2 (fun i ↦ by
        fin_cases i; exacts [(hL₂c 0).trans (hL₁c 0), (hL₂c 1).trans (hL₁c 1),
          (hL₂c 3).trans (hL₁c 3)]) (-1) (by simp) hf₂₂_chain
  obtain ⟨t₀₃, ht₀₃_set, ht₀₃_chain⟩ := hold₃ t₀₂ (cell_ne_of_vec3 ht₀₂_set hf₂₂_set 4)
    ![1, 2, 4] (fin_inj3 1 2 4) ht₀₂_set (-1) ht₀₂_chain
  obtain ⟨f₃₃, hf₃₃_set, hf₃₃_chain⟩ := hold₃ f₃₂ (cell_ne_of_vec3 hf₃₂_set hf₂₂_set 2)
    ![0, 1, 2] (fin_inj3 0 1 2) hf₃₂_set 1 hf₃₂_chain
  rw [castSucc_comp_vec3] at ht₀₃_set ht₀₃_chain hf₃₃_set hf₃₃_chain
  obtain ⟨K₄, hK₄, c₄, L₄, hL₄c, hL₄l, hc₄, hdeg₄, hnew₄, hold₄, hnonadj₄⟩ :=
    exists_subdivide_perm_color 2 hK₃ hc₃ (by simpa using hdeg₃) f₃₃ ![0, 1, 2] (fin_inj3 0 1 2)
      hf₃₃_set 1 3 (fun i ↦ by
        fin_cases i; exacts [(hL₃c 0).trans ((hL₂c 0).trans (hL₁c 0)),
          (hL₃c 1).trans ((hL₂c 1).trans (hL₁c 1)),
          (hL₃c 2).trans ((hL₂c 2).trans (hL₁c 2))]) 1
      (by rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; simp) hf₃₃_chain
  obtain ⟨t₀₄, ht₀₄_set, ht₀₄_chain⟩ := hold₄ t₀₃ (cell_ne_of_vec3 ht₀₃_set hf₃₃_set 4)
    ![1, 2, 4] (fin_inj3 1 2 4) ht₀₃_set (-1) ht₀₃_chain
  rw [castSucc_comp_vec3] at ht₀₄_set ht₀₄_chain
  obtain ⟨t₃₄, ht₃₄_set, ht₃₄_chain⟩ := hnew₄ 0
  have hupd₃ : Function.update (Fin.castSucc ∘ (![0, 1, 2] : Fin 3 → Fin 7)) 0 (Fin.last 7) =
      (![7, 1, 2] : Fin 3 → Fin 8) := by funext i; fin_cases i <;> rfl
  rw [hupd₃] at ht₃₄_set ht₃₄_chain
  have hdeg₄' : OrderedSimplicialChain.map ℤ (stellarColoringMap hK₄ L₄) 2 c₄ = (3 : ℤ) • c₀ := by
    rwa [show (2 : ℤ) + 1 = 3 by norm_num] at hdeg₄
  refine ⟨K₄, hK₄, c₄, L₄, hc₄, hdeg₄', ![4, 1, 2, 7], 1, t₀₄, t₃₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i
    · change L₄ (Fin.last 4).castSucc.castSucc.castSucc = 0; rw [hL₄c, hL₃c, hL₂c, hL₁l]; rfl
    · change L₄ (1 : Fin 4).castSucc.castSucc.castSucc.castSucc = 1
      rw [hL₄c, hL₃c, hL₂c, hL₁c]; rfl
    · change L₄ (2 : Fin 4).castSucc.castSucc.castSucc.castSucc = 2
      rw [hL₄c, hL₃c, hL₂c, hL₁c]; rfl
    · change L₄ (Fin.last 7) = 3; exact hL₄l
  · exact hnonadj₄ 4 (by rw [← hf₃₃_set, image_vec3]; decide)
  · rw [← ht₀₄_set, image_vec3, image_vec3]; ext z; simp; tauto
  · rw [← ht₃₄_set, image_vec3, image_vec3]; ext z; simp; tauto
  · simp only [Equiv.Perm.sign_one, Units.val_one]
    change c₄ t₀₄ • Finsupp.single t₀₄ 1 = -1 • OrderedSimplicialChain.tupleChain ℤ ![4, 1, 2]
    have hvec0 : (![(1 : Fin 7).castSucc, (2 : Fin 7).castSucc, (4 : Fin 7).castSucc] :
        Fin 3 → Fin 8) = ![1, 2, 4] := by funext i; fin_cases i <;> rfl
    rw [ht₀₄_chain, hvec0, ← tupleChain_rot (K := K₄) (1 : Fin 8) 2 4]
  · simp only [Equiv.Perm.sign_one, Units.val_one]
    change c₄ t₃₄ • Finsupp.single t₃₄ 1 = 1 • OrderedSimplicialChain.tupleChain ℤ ![1, 2, 7]
    rw [ht₃₄_chain, tupleChain_rot (K := K₄) (1 : Fin 8) 2 7]

/-- **Madahar–Sarkaria $2$-sphere upper-bound construction**: for every $d \ge 3$, there exists a
combinatorial $2$-sphere on `Fin (2 * d + 2)` with a fundamental $2$-chain `c` and vertex coloring
`L : Fin (2 * d + 2) → Fin 4` of chain degree `d`. -/
theorem exists_combinatorialSphere_two_dim_chainDegree {d : ℕ} (hd : 3 ≤ d) :
    ∃ (K : AbstractSimplicialComplex (Fin (2 * d + 2)))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
      (c : OrderedSimplicialChain K ℤ 2) (L : Fin (2 * d + 2) → Fin 4),
      K.IsFundamentalChain 2 c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
        (d : ℤ) • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := Nat.exists_eq_add_of_le' hd
  suffices hind : ∀ (j M : ℕ), M = 2 * (j + 3) + 2 →
      ∃ (K : AbstractSimplicialComplex (Fin M))
        (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
        (c : OrderedSimplicialChain K ℤ 2) (L : Fin M → Fin 4),
        K.IsFundamentalChain 2 c ∧ OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
          ((j + 3 : ℕ) : ℤ) •
            AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 ∧
        HasDiamondConfig K c L by
    obtain ⟨K, hK, c, L, hc, hdeg, -⟩ := hind k (2 * (k + 3) + 2) rfl; exact ⟨K, hK, c, L, hc, hdeg⟩
  intro j; induction j with
  | zero => intro M hM; subst M; exact exists_kleetope_diamond_base
  | succ j ih =>
    intro M hM; obtain ⟨Kj, hKj, cj, Lj, hcj, hdegj, hdiamj⟩ := ih (2 * (j + 3) + 2) rfl
    obtain ⟨K', hK', c', L', hc', hdeg', hdiam'⟩ :=
      exists_diamond_step ((j + 3 : ℕ) : ℤ) hKj hcj hdegj hdiamj
    have hM' : M = (2 * (j + 3) + 2) + 2 := by omega
    subst hM'
    have hD : ((j + 3 : ℕ) : ℤ) + 1 = ((j + 1 + 3 : ℕ) : ℤ) := by push_cast; ring
    exact ⟨K', hK', c', L', hc', hD ▸ hdeg', hdiam'⟩

/-- Signed integer version of `exists_combinatorialSphere_two_dim_chainDegree`: for every integer
`d` with `3 ≤ d.natAbs`, there exists a combinatorial $2$-sphere on `Fin (2 * d.natAbs + 2)`
realizing chain degree `d`. -/
theorem exists_combinatorialSphere_two_dim_int_chainDegree {d : ℤ} (hd : 3 ≤ d.natAbs) :
    ∃ (K : AbstractSimplicialComplex (Fin (2 * d.natAbs + 2)))
      (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
      (c : OrderedSimplicialChain K ℤ 2) (L : Fin (2 * d.natAbs + 2) → Fin 4),
      K.IsFundamentalChain 2 c ∧
      OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) 2 c =
        d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain 2 := by
  obtain ⟨K, hK, c, L, hc, hdeg⟩ := exists_combinatorialSphere_two_dim_chainDegree hd
  rcases Int.natAbs_eq d with hd_eq | hd_eq
  · exact ⟨K, hK, c, L, hc, by rw [hdeg, ← hd_eq]⟩
  · refine ⟨K, hK, -c, L, isFundamentalChain_neg (by omega) hK hc, ?_⟩
    rw [map_neg, hdeg, ← neg_smul, show -((d.natAbs : ℤ)) = d by omega]

end Papers.arxiv_2511_10870
