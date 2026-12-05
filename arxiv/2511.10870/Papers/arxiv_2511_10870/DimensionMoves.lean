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

public import Papers.arxiv_2511_10870.StellarConstructions

import Mathlib.Data.Fin.Parity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Dimension-Changing Constructions on Oriented Combinatorial Spheres

This module formalizes the two dimension-changing spherical triangulation constructions and their
simplicial chain-degree invariance under standard Lean axioms, following Ksenia Apolonskaya and
Oleg R. Musin, *Minimal simplicial spherical mappings with a given degree* (`arXiv:2511.10870`):
one-point suspension (dimension `$+1$`, vertex `$+1$`) and active-link restriction at a
unique-preimage vertex (dimension `$-1$`, vertex `$-1$`).

## Main declarations

- `Papers.arxiv_2511_10870.onePointSuspension`, `onePointSuspension_def`,
  `mem_onePointSuspension_iff`, `isCombinatorialSphere_onePointSuspension`: one-point suspension of
  an abstract simplicial complex on `Fin m` pivoted at `v₀ : Fin m`, sending combinatorial
  $n$-spheres to combinatorial $(n + 1)$-spheres.
- `Papers.arxiv_2511_10870.exists_combinatorialSphere_succ_dim_chainDegree`: dimension-$+1$,
  vertex-$+1$ chain-degree preservation on oriented combinatorial spheres.
- `Papers.arxiv_2511_10870.exists_combinatorialSphere_pred_dim_of_unique_preimage`:
  dimension-$-1$, vertex-$-1$ chain-degree preservation at a unique-preimage target color.

## Source correspondence

- Section 2.1, Lemma 1 (`Lambda_nd4.tex`, lines 171–180): `onePointSuspension`,
  `isCombinatorialSphere_onePointSuspension`, `exists_combinatorialSphere_succ_dim_chainDegree`.
- Section 2.1, Lemma 2 and Lemma 4 (`Lambda_nd4.tex`, lines 190–196, 214):
  `exists_combinatorialSphere_pred_dim_of_unique_preimage`.
-/

public section

namespace Papers.arxiv_2511_10870

open TauCeti

/-! ### Cycle rigidity and tuple-extension sign calculus -/

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem sum_support_smul_single {α : Type*} (z : α →₀ ℤ) :
    (∑ σ ∈ z.support, z σ • Finsupp.single σ (1 : ℤ)) = z := by
  classical
  ext σ; rw [Finsupp.finsetSum_apply]
  by_cases hσ : σ ∈ z.support
  · rw [Finset.sum_eq_single σ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h hσ).elim)]; simp
  · rw [Finset.sum_eq_zero fun τ hτ ↦ by have hne : τ ≠ σ := fun e ↦ hσ (e ▸ hτ); simp [hne]]
    exact (Finsupp.notMem_support_iff.mp hσ).symm

private theorem vertexEmbedding_eq_of_mem_of_strictMono {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (c : K.RealizationCell n)
    (g : Fin (n + 1) → ι) (hmem : ∀ i, g i ∈ c.1.1) (hmono : StrictMono g) :
    ⇑c.vertexEmbedding = g := by
  have himg : Finset.univ.image c.vertexEmbedding = Finset.univ.image g :=
    c.image_vertexEmbedding.trans (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem i)
      (by rw [c.2, Finset.card_image_of_injective _ hmono.injective, Finset.card_fin])).symm
  have hfg : ∀ i, ∃ j, c.vertexEmbedding i = g j := fun i ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem c.vertexEmbedding (Finset.mem_univ i))
    exact ⟨j, hj.symm⟩
  let eFun : Fin (n + 1) → Fin (n + 1) := fun i ↦ (hfg i).choose
  have he : ∀ i, g (eFun i) = c.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by_contra fun hnot ↦
    not_lt_of_ge (he i ▸ he j ▸ hmono.monotone (le_of_not_gt hnot))
      (c.strictMono_vertexEmbedding hij)
  funext i; rw [← he i, hem.eq_id, id]

private theorem isPure_of_isCombinatorialSphere {V : Type*} [DecidableEq V] {n : ℕ}
    {K : PreAbstractSimplicialComplex V} (hK : K.IsCombinatorialSphere n) : K.IsPure n :=
  (PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
    hK.isClosedWeakPseudomanifold).1.isPure

private theorem isFundamentalChain_zsmul {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hK : K.IsClosedWeakPseudomanifold d) {c : OrderedSimplicialChain K ℤ d}
    (hc : K.IsFundamentalChain d c) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    K.IsFundamentalChain d (s • c) := by
  obtain ⟨hc_coeff, hc_bdry⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd hK).mp hc
  rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd hK]
  refine ⟨fun σ ↦ ?_, by rw [map_zsmul, hc_bdry, smul_zero]⟩
  rw [Finsupp.smul_apply, zsmul_eq_mul]
  rcases hs with rfl | rfl <;> rcases hc_coeff σ with h1 | h1 <;> rw [h1] <;> simp

private theorem standardSuccSimplexBoundaryFacet_injective (n : ℕ) :
    Function.Injective (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n) := fun _ _ h ↦
  (Finset.erase_inj Finset.univ (Finset.mem_univ _)).mp <| by
    simpa only [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] using
      congrArg (fun σ ↦ σ.1.1) h

private theorem standardSuccSimplexBoundaryFacet_surjective (n : ℕ) :
    Function.Surjective (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n) := fun σ ↦ by
  have hcard : (Finset.univ \ σ.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, σ.2]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val]; ext x
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun hx ↦ by_contra fun hnx ↦ hx <| Finset.mem_singleton.mp <| hj ▸
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnx⟩,
    fun hx hxj ↦ (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton.mpr hxj)).2 hx⟩

private theorem vertexEmbedding_standardSuccSimplexBoundaryFacet (n : ℕ) (j : Fin (n + 2)) :
    ⇑(AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j).vertexEmbedding =
      j.succAbove :=
  vertexEmbedding_eq_of_mem_of_strictMono _ _
    (fun i ↦ by
      rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val, Finset.mem_erase]
      exact ⟨j.succAbove_ne i, Finset.mem_univ _⟩)
    (Fin.strictMono_succAbove j)

private theorem standardSuccSimplexBoundaryFundamentalChain_apply (n : ℕ) (j : Fin (n + 2)) :
    AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j) = (-1 : ℤ) ^ (j : ℕ) := by
  rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain_def,
    Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne
        ((standardSuccSimplexBoundaryFacet_injective n).ne hij.symm), smul_zero]) (by simp)]
  simp

private theorem eq_smul_standardSuccSimplexBoundaryFundamentalChain_at {n : ℕ} (hn : 1 ≤ n)
    (z : OrderedSimplicialChain (AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ n)
    (hz : (AbstractSimplicialComplex.standardSuccSimplexBoundary n).outBoundary ℤ n z = 0)
    (j : Fin (n + 2)) :
    z = ((-1 : ℤ) ^ (j : ℕ) *
        z (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j)) •
      AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_add_of_le' hn
  let F := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (r + 1)
  let c₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain (r + 1)
  let a : ℤ := (-1 : ℤ) ^ (r + 2) * z (F (Fin.last (r + 2)))
  let w := z - a • c₀
  have hc₀_bdry :=
    (AbstractSimplicialComplex.isFundamentalChain_standardSuccSimplexBoundaryFundamentalChain
      (r + 1)).2
  have hw_bdry : OrderedSimplicialChain.boundary ℤ r w = 0 := by
    have h1 : (AbstractSimplicialComplex.standardSuccSimplexBoundary (r + 1)).outBoundary
        ℤ (r + 1) w = 0 := by
      simp only [w, c₀, map_sub, map_zsmul, hz, hc₀_bdry, smul_zero, sub_self]
    rwa [AbstractSimplicialComplex.outBoundary_succ] at h1
  have hw_last : w (F (Fin.last (r + 2))) = 0 := by
    simp only [w, a, F, c₀, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
      standardSuccSimplexBoundaryFundamentalChain_apply, Fin.val_last, smul_eq_mul]
    linear_combination -z (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (r + 1)
      (Fin.last (r + 2))) * neg_one_pow_mul_self (r + 2)
  have hw_cast : ∀ i : Fin (r + 2), w (F i.castSucc) = 0 := fun i ↦ by
    let ρ := (F (Fin.last (r + 2))).face i
    have hρ_val : ρ.1.1 = (Finset.univ.erase (Fin.last (r + 2))).erase i.castSucc := by
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        congrFun (vertexEmbedding_standardSuccSimplexBoundaryFacet (r + 1) (Fin.last (r + 2))) i,
        Fin.succAbove_last]
      dsimp only [F]; rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val]
    have hρ_face : (F i.castSucc).face (Fin.last (r + 1)) = ρ := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        congrFun (vertexEmbedding_standardSuccSimplexBoundaryFacet (r + 1) i.castSucc)
          (Fin.last (r + 1)),
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_last i), Fin.succ_last, hρ_val]
      dsimp only [F]
      rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val, Finset.erase_right_comm]
    have hw_sum : (∑ k : Fin (r + 3), w (F k) • Finsupp.single (F k) (1 : ℤ)) = w := by
      ext σ; obtain ⟨k, rfl⟩ := standardSuccSimplexBoundaryFacet_surjective (r + 1) σ
      change (∑ s : Fin (r + 3), w (F s) • Finsupp.single (F s) (1 : ℤ)) (F k) = w (F k)
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k (fun s _ hsk ↦ by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne
          ((standardSuccSimplexBoundaryFacet_injective (r + 1)).ne hsk.symm), smul_zero])
        (by simp)]; simp
    have happ := congrArg (fun x ↦ OrderedSimplicialChain.boundary ℤ r x ρ) hw_sum.symm
    rw [hw_bdry, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply,
      Fin.sum_univ_castSucc] at happ
    have hlast_zero : OrderedSimplicialChain.boundary ℤ r
        (w (F (Fin.last (r + 2))) • Finsupp.single (F (Fin.last (r + 2))) (1 : ℤ)) ρ = 0 := by
      rw [hw_last, zero_smul, map_zero, Finsupp.zero_apply]
    rw [hlast_zero, add_zero, Finset.sum_eq_single i] at happ
    · rw [map_zsmul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
        ← hρ_face, OrderedSimplicialChain.boundaryCell_apply_face, Fin.val_last,
        zsmul_eq_mul, Int.cast_id] at happ
      rcases neg_one_pow_eq_or ℤ (r + 1) with h1 | h1 <;> rw [h1] at happ <;> linarith
    · intro k _ hki
      rw [map_zsmul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
        OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ (F k.castSucc) ρ ?_,
        smul_zero]
      intro hsub
      have hk_in := hsub (by
        rw [hρ_val, Finset.mem_erase, Finset.mem_erase]
        exact ⟨(Fin.castSucc_injective (r + 2)).ne hki, (Fin.castSucc_lt_last k).ne,
          Finset.mem_univ _⟩)
      dsimp only [F] at hk_in
      rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] at hk_in
      exact Finset.notMem_erase k.castSucc Finset.univ hk_in
    · simp
  have hz_eq : z = a • c₀ := sub_eq_zero.mp <| by
    ext σ; obtain ⟨k, rfl⟩ := standardSuccSimplexBoundaryFacet_surjective (r + 1) σ
    induction k using Fin.lastCases with | last => exact hw_last | cast i => exact hw_cast i
  have hj_eval : z (F j) = a * (-1 : ℤ) ^ (j : ℕ) := by
    rw [hz_eq, Finsupp.smul_apply, standardSuccSimplexBoundaryFundamentalChain_apply, smul_eq_mul]
  have ha_eq : (-1 : ℤ) ^ (j : ℕ) * z (F j) = a := by
    rw [hj_eval]; linear_combination a * neg_one_pow_mul_self (j : ℕ)
  rw [ha_eq, ← hz_eq]

private theorem map_eq_smul_standardSuccSimplexBoundaryFundamentalChain_at
    {V : Type*} [LinearOrder V] {n : ℕ} (hn : 1 ≤ n) {K : AbstractSimplicialComplex V}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) (L : V → Fin (n + 2))
    (j : Fin (n + 2)) :
    OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      ((-1 : ℤ) ^ (j : ℕ) * (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c)
        (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n j)) •
      AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n := by
  apply eq_smul_standardSuccSimplexBoundaryFundamentalChain_at hn _ _ j
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_add_of_le' hn
  have hKclosed : K.IsClosedWeakPseudomanifold (r + 1) :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK.isClosedWeakPseudomanifold
  have hc_bdry := ((AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero (by omega)
    hKclosed).mp hc).2
  rw [AbstractSimplicialComplex.outBoundary_succ] at hc_bdry ⊢
  have hcomm := LinearMap.congr_fun
    (OrderedSimplicialChain.boundary_comp_map (R := ℤ) (stellarColoringMap hK L) r) c
  simp only [LinearMap.comp_apply] at hcomm; rw [hcomm, hc_bdry, map_zero]

private theorem image_mem_standardSuccSimplexBoundary_of_injective {q : ℕ}
    {g : Fin (q + 1) → Fin (q + 2)} (hg : Function.Injective g) :
    Finset.univ.image g ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary q := by
  rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff]
  refine ⟨Finset.univ_nonempty.image g, Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun heq ↦ ?_⟩⟩
  have hcard := congrArg Finset.card heq
  simp only [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem tupleChain_apply_eq_zero_of_forall_ne {q : ℕ}
    {g : Fin (q + 1) → Fin (q + 2)} {i₀ j : Fin (q + 2)} (hij : i₀ ≠ j)
    (hno : ∀ k : Fin (q + 1), g k ≠ i₀) :
    OrderedSimplicialChain.tupleChain
      (K := AbstractSimplicialComplex.standardSuccSimplexBoundary q) ℤ g
      (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet q j) = 0 := by
  by_cases hinj : Function.Injective g
  · obtain ⟨τ, π, hg_eq⟩ :=
      AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj
        (image_mem_standardSuccSimplexBoundary_of_injective hinj)
    have hne : τ ≠ AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet q j := fun heq ↦ by
      have hi₀_mem : i₀ ∈ τ.1.1 := by
        rw [heq, AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val]
        exact Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
      rw [← τ.image_vertexEmbedding] at hi₀_mem
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hi₀_mem; exact hno (π.symm k) (by simp [hg_eq, hk])
    rw [hg_eq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, Finsupp.zero_apply]

private theorem injective_cons_succAbove {q : ℕ} (i₀ : Fin (q + 3))
    {g : Fin (q + 1) → Fin (q + 2)} (hg : Function.Injective g) :
    Function.Injective (Fin.cons i₀ (i₀.succAbove ∘ g)) := fun a b hab ↦ by
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ b => exact absurd hab.symm (i₀.succAbove_ne (g b))
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (i₀.succAbove_ne (g a))
    | succ b => exact congrArg Fin.succ (hg (Fin.succAbove_right_injective hab))

private theorem exists_sign_tupleChain_cons_succAbove (q : ℕ) (i₀ : Fin (q + 3)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ g : Fin (q + 1) → Fin (q + 2),
        OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary (q + 1)) ℤ
          (Fin.cons i₀ (i₀.succAbove ∘ g))
          (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (q + 1) (i₀.succAbove 0)) =
        ε * OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary q) ℤ g
          (AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet q 0) := by
  let F₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet q 0
  let F₁ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (q + 1) (i₀.succAbove 0)
  let H₀ : Fin (q + 2) → Fin (q + 3) := Fin.cons i₀ (i₀.succAbove ∘ F₀.vertexEmbedding)
  have hH₀_inj : Function.Injective H₀ := injective_cons_succAbove i₀ F₀.vertexEmbedding.injective
  have hH₀_img : Finset.univ.image H₀ = F₁.1.1 := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
      (by rw [F₁.2, Finset.card_image_of_injective _ hH₀_inj, Finset.card_univ, Fintype.card_fin])
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val, Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    induction a using Fin.cases with
    | zero => exact (i₀.succAbove_ne 0).symm
    | succ k =>
      have hk_mem := F₀.vertexEmbedding_mem k
      rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val,
        Finset.mem_erase] at hk_mem
      exact Fin.succAbove_right_injective.ne hk_mem.1
  obtain ⟨τ₀, σ₀, hH₀_eq⟩ :=
    AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp
      hH₀_inj (hH₀_img ▸ F₁.1.2)
  have hτ₀ : τ₀ = F₁ := AbstractSimplicialComplex.RealizationCell.ext <| by
    have h1 := congrArg (Finset.univ.image ·) hH₀_eq
    have hπ : Finset.univ.image σ₀ = Finset.univ :=
      Finset.eq_univ_of_forall fun x ↦ Finset.mem_image.mpr ⟨σ₀.symm x, Finset.mem_univ _, by simp⟩
    rw [hH₀_img, ← Finset.image_image, hπ, τ₀.image_vertexEmbedding] at h1; exact h1.symm
  subst hτ₀
  let ε : ℤ := (Equiv.Perm.sign σ₀ : ℤ)
  have hε_unit : ε = 1 ∨ ε = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [ε, h]
  have hH₀_eval : OrderedSimplicialChain.tupleChain
      (K := AbstractSimplicialComplex.standardSuccSimplexBoundary (q + 1)) ℤ H₀ F₁ = ε := by
    rw [hH₀_eq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  refine ⟨ε, hε_unit, fun g ↦ ?_⟩
  set G : Fin (q + 2) → Fin (q + 3) := Fin.cons i₀ (i₀.succAbove ∘ g) with hG_def
  by_cases hg_inj : Function.Injective g
  · have hG_inj : Function.Injective G := injective_cons_succAbove i₀ hg_inj
    by_cases h0 : ∃ k : Fin (q + 1), g k = 0
    · obtain ⟨k, hk⟩ := h0
      obtain ⟨τ, π, hg_eq⟩ :=
        AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hg_inj
          (image_mem_standardSuccSimplexBoundary_of_injective hg_inj)
      have hτ_ne : τ ≠ F₀ := fun heq ↦ Finset.notMem_erase (0 : Fin (q + 2)) Finset.univ <| by
        have hm : (0 : Fin (q + 2)) ∈ τ.1.1 := hk ▸ (hg_eq ▸ τ.vertexEmbedding_mem (π k))
        rwa [heq, AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] at hm
      obtain ⟨τ', π', hG_eq⟩ :=
        AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hG_inj
          (image_mem_standardSuccSimplexBoundary_of_injective hG_inj)
      have hτ'_ne : τ' ≠ F₁ := fun heq ↦ Finset.notMem_erase (i₀.succAbove 0) Finset.univ <| by
        have hGk : G k.succ = i₀.succAbove 0 := by simp [hG_def, hk]
        have hm : i₀.succAbove 0 ∈ τ'.1.1 := hGk ▸ (hG_eq ▸ τ'.vertexEmbedding_mem (π' k.succ))
        rwa [heq, AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val] at hm
      have hLHS : OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary (q + 1)) ℤ G F₁ = 0 := by
        rw [hG_eq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
          Finsupp.smul_apply, Finsupp.single_eq_of_ne hτ'_ne.symm, smul_zero]
      have hRHS : OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary q) ℤ g F₀ = 0 := by
        rw [hg_eq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
          Finsupp.smul_apply, Finsupp.single_eq_of_ne hτ_ne.symm, smul_zero]
      dsimp only [F₀, F₁] at hLHS hRHS; rw [hLHS, hRHS, mul_zero]
    · push Not at h0
      have hg_img : Finset.univ.image g = F₀.1.1 := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
          rw [AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet_val, Finset.mem_erase]
          exact ⟨h0 k, Finset.mem_univ _⟩)
        (by rw [F₀.2, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin])
      obtain ⟨τ, π, hg_eq⟩ :=
        AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hg_inj
          (hg_img ▸ F₀.1.2)
      have hτ : τ = F₀ := AbstractSimplicialComplex.RealizationCell.ext <| by
        have h1 := congrArg (Finset.univ.image ·) hg_eq
        have hπ : Finset.univ.image π = Finset.univ := Finset.eq_univ_of_forall fun x ↦
          Finset.mem_image.mpr ⟨π.symm x, Finset.mem_univ _, by simp⟩
        rw [hg_img, ← Finset.image_image, hπ, τ.image_vertexEmbedding] at h1; exact h1.symm
      subst hτ
      let π' : Equiv.Perm (Fin (q + 2)) := Equiv.Perm.decomposeFin'Symm 0 π
      have hG_comp : G = H₀ ∘ π' := by
        funext a; induction a using Fin.cases with
        | zero => simp [hG_def, H₀, π']
        | succ k => simp [hG_def, H₀, π', hg_eq]
      have hLHS : OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary (q + 1)) ℤ G F₁ =
          (Equiv.Perm.sign π : ℤ) * ε := by
        rw [hG_comp, OrderedSimplicialChain.tupleChain_comp_perm,
          Equiv.Perm.sign_decomposeFin'Symm, Fin.val_zero, pow_zero, one_mul, Units.smul_def,
          Finsupp.smul_apply, hH₀_eval, smul_eq_mul]
      have hRHS : OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary q) ℤ g F₀ =
          (Equiv.Perm.sign π : ℤ) := by
        rw [hg_eq, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
          Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      dsimp only [F₀, F₁] at hLHS hRHS; rw [hLHS, hRHS, mul_comm]
  · have hG_not : ¬ Function.Injective G := fun hG ↦ hg_inj fun a b hab ↦
      Fin.succ_injective _ (hG (by simp [hG_def, hab]))
    rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hg_inj,
      OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hG_not,
      Finsupp.zero_apply, Finsupp.zero_apply, mul_zero]

private theorem map_inclusion_injective {ι : Type*} [LinearOrder ι]
    {K L : AbstractSimplicialComplex ι}
    (hle : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) (k : ℕ) :
    Function.Injective (OrderedSimplicialChain.map ℤ
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion hle) k) := fun x y hxy ↦ by
  ext σ; let f := PreAbstractSimplicialComplex.SimplicialMap.inclusion hle
  have hmono : ∀ τ : K.RealizationCell k, StrictMonoOn f (↑τ.1.1 : Set ι) := fun _ _ _ _ _ hlt ↦ by
    simpa only [f, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply] using hlt
  have hmap_ne : ∀ {τ : K.RealizationCell k}, τ ≠ σ →
      τ.map f (hmono τ).injOn ≠ σ.map f (hmono σ).injOn := fun hτσ heq ↦ hτσ <|
    AbstractSimplicialComplex.RealizationCell.ext (by simpa [f] using congrArg (fun c ↦ c.1.1) heq)
  have happ : ∀ z : OrderedSimplicialChain K ℤ k,
      OrderedSimplicialChain.map ℤ f k z (σ.map f (hmono σ).injOn) = z σ := fun z ↦ by
    conv_lhs => rw [← sum_support_smul_single z]
    rw [map_sum, Finsupp.finsetSum_apply]
    by_cases hσ : σ ∈ z.support
    · rw [Finset.sum_eq_single σ, map_zsmul,
        OrderedSimplicialChain.map_single_of_strictMonoOn _ σ (hmono σ),
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro τ _ hτσ
        rw [map_zsmul, OrderedSimplicialChain.map_single_of_strictMonoOn _ τ (hmono τ)]
        simp [hmap_ne hτσ]
      · exact fun h ↦ (h hσ).elim
    · rw [Finset.sum_eq_zero fun τ hτ ↦ by
        rw [map_zsmul, OrderedSimplicialChain.map_single_of_strictMonoOn _ τ (hmono τ)]
        simp [hmap_ne (fun e ↦ hσ (e ▸ hτ))]]
      exact (Finsupp.notMem_support_iff.mp hσ).symm
  rw [← happ x, ← happ y, hxy]

/-! ### One-point suspension and dimension `+1` chain-degree preservation -/

/-- The **one-point suspension** of an abstract simplicial complex `K` on `Fin m` pivoted at a
vertex `v₀ : Fin m`, realized on `Fin (m + 1)`. Faces containing the new apex `Fin.last m` form the
cone `Fin.last m * K` (with old vertices embedded via `Fin.castSucc`), while faces avoiding
`Fin.last m` form the cone `v₀.castSucc * deletion K {v₀}` triangulating the interior ball. -/
def onePointSuspension {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) (v₀ : Fin m) :
    AbstractSimplicialComplex (Fin (m + 1)) where
  faces := {τ : Finset (Fin (m + 1)) |
    τ.Nonempty ∧
      if Fin.last m ∈ τ then
        τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn = ∅ ∨
          τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∈ K
      else
        (τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).erase v₀ = ∅ ∨
          (τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).erase v₀ ∈ K}
  isRelLowerSet_faces := by
    intro τ ⟨hτne, hτ⟩
    refine ⟨hτne, fun {ω} hωτ hωne ↦ ⟨hωne, ?_⟩⟩
    have hpre : ω.preimage Fin.castSucc (Fin.castSucc_injective m).injOn ⊆
        τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn :=
      fun x hx ↦ Finset.mem_preimage.mpr (hωτ (Finset.mem_preimage.mp hx))
    by_cases hlast_ω : Fin.last m ∈ ω
    · rw [ite_eq_left hlast_ω]; rw [ite_eq_left (hωτ hlast_ω)] at hτ
      rcases (ω.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).eq_empty_or_nonempty with
        h0 | hne
      · exact Or.inl h0
      · exact Or.inr ((K.isRelLowerSet_faces (hτ.resolve_left (hne.mono hpre).ne_empty)).2
          hpre hne)
    · rw [ite_eq_right hlast_ω]
      rcases ((ω.preimage Fin.castSucc
          (Fin.castSucc_injective m).injOn).erase v₀).eq_empty_or_nonempty with h0 | hne
      · exact Or.inl h0
      · by_cases hlast_τ : Fin.last m ∈ τ
        · rw [ite_eq_left hlast_τ] at hτ
          have hsub := (Finset.erase_subset v₀ _).trans hpre
          exact Or.inr ((K.isRelLowerSet_faces (hτ.resolve_left (hne.mono hsub).ne_empty)).2
            hsub hne)
        · rw [ite_eq_right hlast_τ] at hτ
          have hsub := Finset.erase_subset_erase v₀ hpre
          exact Or.inr ((K.isRelLowerSet_faces (hτ.resolve_left (hne.mono hsub).ne_empty)).2
            hsub hne)
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    induction v using Fin.lastCases with
    | last =>
      rw [ite_eq_left (Finset.mem_singleton_self _)]
      exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (Fin.castSucc_lt_last x).ne (Finset.mem_singleton.mp (Finset.mem_preimage.mp hx)))
    | cast x =>
      rw [ite_eq_right (fun h ↦ (Fin.castSucc_lt_last x).ne' (Finset.mem_singleton.mp h))]
      have hpre : ({x.castSucc} : Finset (Fin (m + 1))).preimage
          Fin.castSucc (Fin.castSucc_injective m).injOn = {x} := by
        ext y; simp [(Fin.castSucc_injective m).eq_iff]
      rw [hpre]
      by_cases hxv : x = v₀
      · subst hxv; exact Or.inl (Finset.erase_singleton x)
      · rw [Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr (Ne.symm hxv))]
        exact Or.inr (K.singleton_mem x)

/-- Definitional equation for `onePointSuspension`. -/
theorem onePointSuspension_def {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) (v₀ : Fin m) :
    (onePointSuspension K v₀).faces =
      {τ : Finset (Fin (m + 1)) |
        τ.Nonempty ∧
          if Fin.last m ∈ τ then
            τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn = ∅ ∨
              τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∈ K
          else
            (τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).erase v₀ = ∅ ∨
              (τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).erase v₀ ∈ K} := by
  rfl

/-- Face membership characterization for `onePointSuspension`. -/
@[simp, grind =]
theorem mem_onePointSuspension_iff {m : ℕ} {K : AbstractSimplicialComplex (Fin m)} {v₀ : Fin m}
    {τ : Finset (Fin (m + 1))} :
    τ ∈ onePointSuspension K v₀ ↔
      τ.Nonempty ∧
        if Fin.last m ∈ τ then
          τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn = ∅ ∨
            τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∈ K
        else
          (τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).erase v₀ = ∅ ∨
            (τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).erase v₀ ∈ K := by
  rfl

private def suspOptionEquiv {m : ℕ} (v₀ : Fin m) : Bool ⊕ Fin m ≃ Option (Fin (m + 1)) where
  toFun
    | Sum.inl false => some v₀.castSucc
    | Sum.inl true => some (Fin.last m)
    | Sum.inr v => if v = v₀ then none else some v.castSucc
  invFun
    | none => Sum.inr v₀
    | some y => Fin.lastCases (Sum.inl true) (fun v ↦ if v = v₀ then Sum.inl false else Sum.inr v) y
  left_inv x := by rcases x with (_ | _) | v <;> [simp; simp; (by_cases hv : v = v₀ <;> simp [hv])]
  right_inv y := by
    rcases y with _ | y; · simp
    induction y using Fin.lastCases with
    | last => simp
    | cast v => by_cases hv : v = v₀ <;> simp [hv]

/-- The one-point suspension of any combinatorial $n$-sphere on `Fin m` is a combinatorial
$(n + 1)$-sphere on `Fin (m + 1)`. -/
theorem isCombinatorialSphere_onePointSuspension {m n : ℕ}
    {K : AbstractSimplicialComplex (Fin m)} (v₀ : Fin m)
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n) :
    (onePointSuspension K v₀).toPreAbstractSimplicialComplex.IsCombinatorialSphere (n + 1) := by
  let P' := (onePointSuspension K v₀).toPreAbstractSimplicialComplex
  let edge : Finset (Fin (m + 1)) := {v₀.castSucc, Fin.last m}
  have hedge_mem : edge ∈ P' := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_onePointSuspension_iff]
    have hlast : Fin.last m ∈ edge := by simp [edge]
    have hpre : edge.preimage Fin.castSucc (Fin.castSucc_injective m).injOn = {v₀} := by
      ext x; simp [edge, (Fin.castSucc_injective m).eq_iff, (Fin.castSucc_lt_last x).ne]
    rw [ite_eq_left hlast, hpre]; exact ⟨⟨Fin.last m, hlast⟩, Or.inr (K.singleton_mem v₀)⟩
  have hnone_not : ({none} : Finset (Option (Fin (m + 1)))) ∉ P'.map Option.some := fun h ↦ by
    obtain ⟨_, -, hρ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hρ.symm ▸ Finset.mem_singleton_self none)
    exact Option.some_ne_none x hx
  let e := suspOptionEquiv v₀
  have hsub_eq : PreAbstractSimplicialComplex.stellarSubdivision (P'.map Option.some)
      (edge.image Option.some) none =
      K.toPreAbstractSimplicialComplex.suspension.map e := by
    have himg_some : ∀ η : Finset (Option (Fin (m + 1))), none ∉ η →
        ∃ τ : Finset (Fin (m + 1)), τ.image Option.some = η := fun η hη ↦
      ⟨η.preimage Option.some (Option.some_injective _).injOn, by ext (_ | a) <;> simp [hη]⟩
    have hmap_some : ∀ τ : Finset (Fin (m + 1)),
        τ.image Option.some ∈ P'.map Option.some ↔ τ ∈ onePointSuspension K v₀ := fun τ ↦
      ⟨fun h ↦ by
        obtain ⟨ρ, hρ, heq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
        exact (Finset.image_inj (Option.some_injective _)).mp heq ▸ hρ,
       fun h ↦ PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨τ, h, rfl⟩⟩
    have hmap_e : ∀ ω : Finset (Option (Fin (m + 1))),
        ω ∈ K.toPreAbstractSimplicialComplex.suspension.map e ↔
          ω.map e.symm.toEmbedding ∈ K.toPreAbstractSimplicialComplex.suspension := fun ω ↦
      ⟨fun h ↦ by
        obtain ⟨σ, hσ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
        convert hσ using 1; ext s; simp [e],
       fun h ↦ PreAbstractSimplicialComplex.mem_map_iff.mpr
        ⟨ω.map e.symm.toEmbedding, h, by
          ext y; simp only [Finset.mem_image, Finset.mem_map]
          exact ⟨fun ⟨s, ⟨z, hz, hzs⟩, hsy⟩ ↦ by
              rw [← hsy, ← hzs]; change e (e.symm z) ∈ ω; rwa [e.apply_symm_apply],
            fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩⟩⟩
    refine SetLike.ext fun ω ↦ ?_; rw [hmap_e, PreAbstractSimplicialComplex.mem_suspension_iff]
    set S := ω.map e.symm.toEmbedding with hS_def
    have hSne : S.Nonempty ↔ ω.Nonempty := Finset.map_nonempty
    have hSleft : S.toLeft = {false, true} ↔ edge.image Option.some ⊆ ω := by
      have hf : false ∈ S.toLeft ↔ some v₀.castSucc ∈ ω := by
        rw [hS_def, Finset.mem_toLeft, Finset.mem_map_equiv]; rfl
      have ht : true ∈ S.toLeft ↔ some (Fin.last m) ∈ ω := by
        rw [hS_def, Finset.mem_toLeft, Finset.mem_map_equiv]; rfl
      refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
      · simp only [edge, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
          Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> [exact hf.mp (by rw [h]; simp); exact ht.mp (by rw [h]; simp)]
      · have h0 : some v₀.castSucc ∈ ω := h (by simp [edge])
        have h1 : some (Fin.last m) ∈ ω := h (by simp [edge])
        ext b; cases b <;> simp [hf, ht, h0, h1]
    rw [hSne, Ne, hSleft]
    by_cases hnone : none ∈ ω
    · obtain ⟨ρ, hρ⟩ := himg_some (ω.erase none) (Finset.notMem_erase none ω)
      have hω_eq : ω = insert none (ρ.image Option.some) := by rw [hρ, Finset.insert_erase hnone]
      have hSright : S.toRight =
          insert v₀ (ρ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn) := by
        ext v; rw [hS_def, Finset.mem_toRight, Finset.mem_map_equiv, hω_eq, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_preimage]
        by_cases hv : v = v₀
        · subst hv; simp [e, suspOptionEquiv]
        · simp [e, suspOptionEquiv, hv]
      have hedge_sub : edge.image Option.some ⊆ ω ↔ edge ⊆ ρ := by
        rw [hω_eq]
        exact ⟨fun h x hx ↦ by simpa using h (Finset.mem_image_of_mem Option.some hx),
          fun h ↦ (Finset.image_subset_image h).trans (Finset.subset_insert _ _)⟩
      have hpre_union : (ρ ∪ edge).preimage Fin.castSucc (Fin.castSucc_injective m).injOn =
          S.toRight := by
        rw [hSright]; ext v
        simp [edge, (Fin.castSucc_injective m).eq_iff, (Fin.castSucc_lt_last v).ne]
      have hSne0 : S.toRight ≠ ∅ := by rw [hSright]; exact Finset.insert_ne_empty _ _
      rw [hedge_sub, hω_eq, PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff
        (by simp), ← Finset.image_union, Finset.image_subset_image_iff (Option.some_injective _),
        hmap_some, mem_onePointSuspension_iff,
        ite_eq_left (show Fin.last m ∈ ρ ∪ edge by simp [edge]), hpre_union,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
      have hρedge_ne : (ρ ∪ edge).Nonempty := ⟨Fin.last m, by simp [edge]⟩
      simp [hSne0, hρedge_ne]
    · obtain ⟨τ, hτ_eq⟩ := himg_some ω hnone
      have hnone_τ : none ∉ τ.image Option.some := hτ_eq ▸ hnone
      have hSright : S.toRight =
          (τ.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).erase v₀ := by
        ext v; rw [hS_def, Finset.mem_toRight, Finset.mem_map_equiv, ← hτ_eq, Finset.mem_erase,
          Finset.mem_preimage]
        by_cases hv : v = v₀
        · subst hv; simp [e, suspOptionEquiv]
        · simp [e, suspOptionEquiv, hv]
      rw [← hτ_eq, PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hnone_τ,
        Finset.image_subset_image_iff (Option.some_injective _), hmap_some,
        mem_onePointSuspension_iff, Finset.image_nonempty, hSright,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
      by_cases hedge_τ : edge ⊆ τ
      · simp [hedge_τ]
      · simp only [hedge_τ, not_false_eq_true, and_true, true_and]
        refine and_congr_right fun _ ↦ ?_
        by_cases hlast : Fin.last m ∈ τ
        · have hv₀_not : v₀.castSucc ∉ τ := fun hv₀ ↦ hedge_τ fun x hx ↦ by
            simp only [edge, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [ite_eq_left hlast, Finset.erase_eq_of_notMem (by simpa using hv₀_not)]
        · rw [ite_eq_right hlast]
  have hsusp : (K.toPreAbstractSimplicialComplex.suspension.map e).IsCombinatorialSphere
      (n + 1) := (PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff e.injective).mpr
        hK.suspension
  rw [← hsub_eq] at hsusp
  exact (PreAbstractSimplicialComplex.IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling
    (PreAbstractSimplicialComplex.stellarEquivalent_stellarSubdivision
      (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨edge, hedge_mem, rfl⟩)
      hnone_not).stellarEquivalentUpToRelabeling hsusp).of_map (Option.some_injective _)

private def onePointSuspensionType2Cell {m n : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (v₀ : Fin m) (σ : K.RealizationCell n) :
    (onePointSuspension K v₀).RealizationCell (n + 1) :=
  have hnot : Fin.last m ∉ σ.1.1.image Fin.castSucc := fun h ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h; exact (Fin.castSucc_lt_last x).ne hx
  ⟨⟨insert (Fin.last m) (σ.1.1.image Fin.castSucc), by
      rw [mem_onePointSuspension_iff, ite_eq_left (Finset.mem_insert_self _ _)]
      refine ⟨Finset.insert_nonempty _ _, Or.inr ?_⟩
      convert σ.1.2 using 1; ext x
      simp [(Fin.castSucc_lt_last x).ne, (Fin.castSucc_injective m).eq_iff]⟩,
    by rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Fin.castSucc_injective m), σ.2]⟩

private theorem vertexEmbedding_onePointSuspensionType2Cell {m n : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) (v₀ : Fin m) (σ : K.RealizationCell n) :
    ⇑(onePointSuspensionType2Cell K v₀ σ).vertexEmbedding =
      Fin.lastCases (Fin.last m) (Fin.castSucc ∘ σ.vertexEmbedding) :=
  vertexEmbedding_eq_of_mem_of_strictMono _ _
    (fun k ↦ by
      change _ ∈ insert (Fin.last m) (σ.1.1.image Fin.castSucc)
      induction k using Fin.lastCases with
      | last => simp
      | cast k =>
        rw [Fin.lastCases_castSucc]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (σ.vertexEmbedding_mem k)))
    (fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
      | cast a =>
        induction b using Fin.lastCases with
        | last => rw [Fin.lastCases_castSucc, Fin.lastCases_last]; exact Fin.castSucc_lt_last _
        | cast b =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact Fin.strictMono_castSucc
            (σ.strictMono_vertexEmbedding (Fin.castSucc_lt_castSucc_iff.mp hab)))

private def onePointSuspensionType1Cell {m n : ℕ} (hm : 0 < m)
    (K : AbstractSimplicialComplex (Fin m)) (ρ : K.RealizationCell n)
    (hρ : (⟨0, hm⟩ : Fin m) ∉ ρ.1.1) :
    (onePointSuspension K ⟨0, hm⟩).RealizationCell (n + 1) :=
  have hv₀_not : (⟨0, hm⟩ : Fin m).castSucc ∉ ρ.1.1.image Fin.castSucc := fun h ↦ by
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
    rw [Fin.castSucc_injective m heq] at hx; exact hρ hx
  have hlast_not : Fin.last m ∉ insert (⟨0, hm⟩ : Fin m).castSucc (ρ.1.1.image Fin.castSucc) :=
    fun h ↦ (Finset.mem_insert.mp h).elim (fun heq ↦ (Fin.castSucc_lt_last _).ne heq.symm)
      fun hm' ↦ by
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm'; exact (Fin.castSucc_lt_last x).ne hx
  ⟨⟨insert (⟨0, hm⟩ : Fin m).castSucc (ρ.1.1.image Fin.castSucc), by
      rw [mem_onePointSuspension_iff, ite_eq_right hlast_not]
      refine ⟨Finset.insert_nonempty _ _, Or.inr ?_⟩
      convert ρ.1.2 using 1; ext x
      simp only [Finset.mem_erase, Finset.mem_preimage, Finset.mem_insert, Finset.mem_image,
        (Fin.castSucc_injective m).eq_iff, exists_eq_right]
      exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hx ↦ ⟨fun e ↦ hρ (e ▸ hx), Or.inr hx⟩⟩⟩,
    by rw [Finset.card_insert_of_notMem hv₀_not,
      Finset.card_image_of_injective _ (Fin.castSucc_injective m), ρ.2]⟩

private theorem vertexEmbedding_onePointSuspensionType1Cell {m n : ℕ} (hm : 0 < m)
    (K : AbstractSimplicialComplex (Fin m)) (ρ : K.RealizationCell n)
    (hρ : (⟨0, hm⟩ : Fin m) ∉ ρ.1.1) :
    ⇑(onePointSuspensionType1Cell hm K ρ hρ).vertexEmbedding =
      Fin.cons (⟨0, hm⟩ : Fin m).castSucc (Fin.castSucc ∘ ρ.vertexEmbedding) :=
  have hpos : ∀ k : Fin (n + 1), (⟨0, hm⟩ : Fin m) < ρ.vertexEmbedding k := fun k ↦
    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun e ↦ by
      have he0 : (⟨0, hm⟩ : Fin m) = ρ.vertexEmbedding k := Fin.ext e.symm
      exact hρ (he0 ▸ ρ.vertexEmbedding_mem k))
  vertexEmbedding_eq_of_mem_of_strictMono _ _
    (fun k ↦ by
      change _ ∈ insert (⟨0, hm⟩ : Fin m).castSucc (ρ.1.1.image Fin.castSucc)
      induction k using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact Finset.mem_insert_self _ _
      | succ k =>
        rw [Fin.cons_succ]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (ρ.vertexEmbedding_mem k)))
    (fun a b hab ↦ by
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b => rw [Fin.cons_zero, Fin.cons_succ]; exact Fin.strictMono_castSucc (hpos b)
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (not_lt_of_ge (Fin.zero_le _))
        | succ b =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact Fin.strictMono_castSucc
            (ρ.strictMono_vertexEmbedding (Fin.succ_lt_succ_iff.mp hab)))

private theorem type2Cell_injective {m n : ℕ} (K : AbstractSimplicialComplex (Fin m))
    (v₀ : Fin m) : Function.Injective (onePointSuspensionType2Cell (n := n) K v₀) :=
  fun σ₁ σ₂ h ↦ by
    have hnot : ∀ σ : K.RealizationCell n, Fin.last m ∉ σ.1.1.image Fin.castSucc := fun _ hm' ↦ by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm'; exact (Fin.castSucc_lt_last x).ne hx
    have hval := congrArg (fun τ ↦ τ.1.1.erase (Fin.last m)) h
    change (insert (Fin.last m) (σ₁.1.1.image Fin.castSucc)).erase _ =
      (insert (Fin.last m) (σ₂.1.1.image Fin.castSucc)).erase _ at hval
    rw [Finset.erase_insert (hnot σ₁), Finset.erase_insert (hnot σ₂)] at hval
    exact AbstractSimplicialComplex.RealizationCell.ext
      ((Finset.image_inj (Fin.castSucc_injective m)).mp hval)

private theorem type1Cell_injective {m n : ℕ} (hm : 0 < m) (K : AbstractSimplicialComplex (Fin m))
    {ρ₁ ρ₂ : K.RealizationCell n} (hρ₁ : (⟨0, hm⟩ : Fin m) ∉ ρ₁.1.1)
    (hρ₂ : (⟨0, hm⟩ : Fin m) ∉ ρ₂.1.1)
    (h : onePointSuspensionType1Cell hm K ρ₁ hρ₁ = onePointSuspensionType1Cell hm K ρ₂ hρ₂) :
    ρ₁ = ρ₂ := by
  have hnot : ∀ (ρ : K.RealizationCell n), (⟨0, hm⟩ : Fin m) ∉ ρ.1.1 →
      (⟨0, hm⟩ : Fin m).castSucc ∉ ρ.1.1.image Fin.castSucc := fun ρ hρ hm' ↦ by
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm'; rw [Fin.castSucc_injective m heq] at hx
    exact hρ hx
  have hval := congrArg (fun τ ↦ τ.1.1.erase (⟨0, hm⟩ : Fin m).castSucc) h
  change (insert (⟨0, hm⟩ : Fin m).castSucc (ρ₁.1.1.image Fin.castSucc)).erase _ =
    (insert (⟨0, hm⟩ : Fin m).castSucc (ρ₂.1.1.image Fin.castSucc)).erase _ at hval
  rw [Finset.erase_insert (hnot ρ₁ hρ₁), Finset.erase_insert (hnot ρ₂ hρ₂)] at hval
  exact AbstractSimplicialComplex.RealizationCell.ext
    ((Finset.image_inj (Fin.castSucc_injective m)).mp hval)

private theorem type1Cell_ne_type2Cell {m n : ℕ} (hm : 0 < m)
    (K : AbstractSimplicialComplex (Fin m)) (ρ σ : K.RealizationCell n)
    (hρ : (⟨0, hm⟩ : Fin m) ∉ ρ.1.1) :
    onePointSuspensionType1Cell hm K ρ hρ ≠ onePointSuspensionType2Cell K ⟨0, hm⟩ σ := fun h ↦ by
  rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self (Fin.last m) _ :
    Fin.last m ∈ (onePointSuspensionType1Cell hm K ρ hρ).1.1) with heq | hm'
  · exact (Fin.castSucc_lt_last _).ne heq.symm
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm'; exact (Fin.castSucc_lt_last x).ne hx

private theorem realizationCell_onePointSuspension_cases {m n : ℕ} (hm : 0 < m)
    {K : AbstractSimplicialComplex (Fin m)} (hpure : K.toPreAbstractSimplicialComplex.IsPure n)
    (τ : (onePointSuspension K ⟨0, hm⟩).RealizationCell (n + 1)) :
    (∃ σ : K.RealizationCell n, τ = onePointSuspensionType2Cell K ⟨0, hm⟩ σ) ∨
      ∃ (ρ : K.RealizationCell n) (hρ : (⟨0, hm⟩ : Fin m) ∉ ρ.1.1),
        τ = onePointSuspensionType1Cell hm K ρ hρ := by
  let σ₀ := τ.1.1.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
  have himg_pre : σ₀.image Fin.castSucc = τ.1.1.erase (Fin.last m) := by
    ext y; induction y using Fin.lastCases with
    | last => simp [fun x : Fin m ↦ (Fin.castSucc_lt_last x).ne]
    | cast x => simp [σ₀, (Fin.castSucc_injective m).eq_iff, (Fin.castSucc_lt_last x).ne]
  have hτ_mem := (mem_onePointSuspension_iff.mp τ.1.2).2
  by_cases hlast : Fin.last m ∈ τ.1.1
  · left; rw [ite_eq_left hlast] at hτ_mem
    have hσ₀_card : σ₀.card = n + 1 := by
      have hc := congrArg Finset.card himg_pre
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m),
        Finset.card_erase_of_mem hlast, τ.2] at hc; omega
    refine ⟨⟨⟨σ₀, hτ_mem.resolve_left (Finset.card_pos.mp (by rw [hσ₀_card]; omega)).ne_empty⟩,
      hσ₀_card⟩, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
    change τ.1.1 = insert (Fin.last m) (σ₀.image Fin.castSucc)
    rw [himg_pre, Finset.insert_erase hlast]
  · right; rw [ite_eq_right hlast] at hτ_mem
    have himg_eq : σ₀.image Fin.castSucc = τ.1.1 := by
      rw [himg_pre, Finset.erase_eq_of_notMem hlast]
    have hσ₀_card : σ₀.card = n + 2 := by
      have hc := congrArg Finset.card himg_eq
      rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective m), τ.2] at hc
    have hv₀_mem : (⟨0, hm⟩ : Fin m) ∈ σ₀ := by
      by_contra hv₀_not; rw [Finset.erase_eq_of_notMem hv₀_not] at hτ_mem
      have hle := hpure.card_le
        (hτ_mem.resolve_left (Finset.card_pos.mp (by rw [hσ₀_card]; omega)).ne_empty)
      omega
    let ρ₀ := σ₀.erase ⟨0, hm⟩
    have hρ₀_card : ρ₀.card = n + 1 := by rw [Finset.card_erase_of_mem hv₀_mem, hσ₀_card]; omega
    refine ⟨⟨⟨ρ₀, hτ_mem.resolve_left (Finset.card_pos.mp (by rw [hρ₀_card]; omega)).ne_empty⟩,
      hρ₀_card⟩, Finset.notMem_erase _ σ₀, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
    change τ.1.1 = insert (⟨0, hm⟩ : Fin m).castSucc (ρ₀.image Fin.castSucc)
    rw [← himg_eq, ← Finset.image_insert, Finset.insert_erase hv₀_mem]

private theorem lastCases_comp_castSucc_succAbove {α : Type*} {r : ℕ} (a : α)
    (f : Fin (r + 2) → α) (i : Fin (r + 2)) :
    Fin.lastCases a f ∘ i.castSucc.succAbove = Fin.lastCases a (f ∘ i.succAbove) := by
  funext k; induction k using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply, Fin.lastCases_last]
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)),
      Fin.succ_last, Fin.lastCases_last]
  | cast s =>
    simp only [Function.comp_apply, Fin.lastCases_castSucc]
    rcases lt_or_ge s.castSucc i with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
        Fin.lastCases_castSucc]
    · rw [Fin.succAbove_of_le_castSucc _ _ hge,
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge),
        Fin.succ_castSucc, Fin.lastCases_castSucc]

private theorem cons_comp_succ_succAbove {α : Type*} {r : ℕ} (a : α)
    (f : Fin (r + 2) → α) (i : Fin (r + 2)) :
    Fin.cons a f ∘ i.succ.succAbove = Fin.cons a (f ∘ i.succAbove) := by
  funext k; induction k using Fin.cases with
  | zero =>
    simp only [Function.comp_apply, Fin.cons_zero]
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i), Fin.castSucc_zero, Fin.cons_zero]
  | succ s => simp only [Function.comp_apply, Fin.cons_succ, Fin.succ_succAbove_succ]

private noncomputable def onePointSuspensionChain {m n : ℕ} (hm : 0 < m)
    (K : AbstractSimplicialComplex (Fin m)) (c : OrderedSimplicialChain K ℤ n) :
    OrderedSimplicialChain (onePointSuspension K ⟨0, hm⟩) ℤ (n + 1) :=
  (∑ σ ∈ c.support, c σ • Finsupp.single (onePointSuspensionType2Cell K ⟨0, hm⟩ σ) (1 : ℤ)) +
    ∑ ρ ∈ (c.support.filter fun ρ ↦ (⟨0, hm⟩ : Fin m) ∉ ρ.1.1).attach,
      ((-1 : ℤ) ^ n * c ρ.1) •
        Finsupp.single (onePointSuspensionType1Cell hm K ρ.1 (Finset.mem_filter.mp ρ.2).2) (1 : ℤ)

private theorem onePointSuspensionChain_apply_type2 {m n : ℕ} (hm : 0 < m)
    (K : AbstractSimplicialComplex (Fin m)) (c : OrderedSimplicialChain K ℤ n)
    (σ : K.RealizationCell n) :
    onePointSuspensionChain hm K c (onePointSuspensionType2Cell K ⟨0, hm⟩ σ) = c σ := by
  rw [onePointSuspensionChain, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have h1 : (∑ ρ ∈ (c.support.filter fun ρ ↦ (⟨0, hm⟩ : Fin m) ∉ ρ.1.1).attach,
      (((-1 : ℤ) ^ n * c ρ.1) • Finsupp.single
        (onePointSuspensionType1Cell hm K ρ.1 (Finset.mem_filter.mp ρ.2).2) (1 : ℤ))
        (onePointSuspensionType2Cell K ⟨0, hm⟩ σ)) = 0 :=
    Finset.sum_eq_zero fun ρ _ ↦ by
      simp [type1Cell_ne_type2Cell hm K ρ.1 σ (Finset.mem_filter.mp ρ.2).2]
  rw [h1, add_zero]
  by_cases hmem : σ ∈ c.support
  · rw [Finset.sum_eq_single σ (fun τ _ hτσ ↦ by simp [(type2Cell_injective K ⟨0, hm⟩).ne hτσ])
      (fun hnot ↦ (hnot hmem).elim)]; simp
  · rw [Finset.sum_eq_zero fun τ hτ ↦ by
      have hne : τ ≠ σ := fun e ↦ hmem (e ▸ hτ)
      simp [(type2Cell_injective K ⟨0, hm⟩).ne hne]]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

private theorem onePointSuspensionChain_apply_type1 {m n : ℕ} (hm : 0 < m)
    (K : AbstractSimplicialComplex (Fin m)) (c : OrderedSimplicialChain K ℤ n)
    (ρ : K.RealizationCell n) (hρ : (⟨0, hm⟩ : Fin m) ∉ ρ.1.1) :
    onePointSuspensionChain hm K c (onePointSuspensionType1Cell hm K ρ hρ) =
      (-1 : ℤ) ^ n * c ρ := by
  rw [onePointSuspensionChain, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have h2 : (∑ σ ∈ c.support,
      (c σ • Finsupp.single (onePointSuspensionType2Cell K ⟨0, hm⟩ σ) (1 : ℤ))
        (onePointSuspensionType1Cell hm K ρ hρ)) = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by simp [(type1Cell_ne_type2Cell hm K ρ σ hρ).symm]
  rw [h2, zero_add]
  by_cases hmem : ρ ∈ c.support
  · have hflt : ρ ∈ c.support.filter fun τ ↦ (⟨0, hm⟩ : Fin m) ∉ τ.1.1 :=
      Finset.mem_filter.mpr ⟨hmem, hρ⟩
    rw [Finset.sum_eq_single ⟨ρ, hflt⟩ (fun τ _ hτρ ↦ by
        simp [show onePointSuspensionType1Cell hm K τ.1 (Finset.mem_filter.mp τ.2).2 ≠
          onePointSuspensionType1Cell hm K ρ hρ from
            fun heq ↦ hτρ (Subtype.ext (type1Cell_injective hm K _ hρ heq))])
      (fun hnot ↦ (hnot (Finset.mem_attach _ ⟨ρ, hflt⟩)).elim)]; simp
  · rw [Finset.sum_eq_zero fun τ _ ↦ by
      have hτρ : τ.1 ≠ ρ := fun e ↦ hmem (e ▸ (Finset.mem_filter.mp τ.2).1)
      simp [show onePointSuspensionType1Cell hm K τ.1 (Finset.mem_filter.mp τ.2).2 ≠
        onePointSuspensionType1Cell hm K ρ hρ from
          fun heq ↦ hτρ (type1Cell_injective hm K _ hρ heq)],
      Finsupp.notMem_support_iff.mp hmem, mul_zero]

private theorem isFundamentalChain_onePointSuspensionChain {m n : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {K : AbstractSimplicialComplex (Fin m)}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    {c : OrderedSimplicialChain K ℤ n} (hc : K.IsFundamentalChain n c) :
    (onePointSuspension K ⟨0, hm⟩).IsFundamentalChain (n + 1)
      (onePointSuspensionChain hm K c) := by
  have hpure := isPure_of_isCombinatorialSphere hK
  have hK' := isCombinatorialSphere_onePointSuspension ⟨0, hm⟩ hK
  have hKclosed : K.IsClosedWeakPseudomanifold n :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK.isClosedWeakPseudomanifold
  have hK'closed : (onePointSuspension K ⟨0, hm⟩).IsClosedWeakPseudomanifold (n + 1) :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK'.isClosedWeakPseudomanifold
  obtain ⟨hc_coeff, hc_bdry⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hn hKclosed).mp hc
  rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero (by omega) hK'closed]
  refine ⟨fun τ ↦ ?_, ?_⟩
  · rcases realizationCell_onePointSuspension_cases hm hpure τ with ⟨σ, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · rw [onePointSuspensionChain_apply_type2]; exact hc_coeff σ
    · rw [onePointSuspensionChain_apply_type1]
      rcases neg_one_pow_eq_or ℤ n with h1 | h1 <;>
        rcases hc_coeff ρ with h2 | h2 <;> rw [h1, h2] <;> simp
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := Nat.exists_eq_add_of_le' hn
    rw [AbstractSimplicialComplex.outBoundary_succ] at hc_bdry ⊢
    let v₀ : Fin m := ⟨0, hm⟩
    let TopM : AbstractSimplicialComplex (Fin (m + 1)) := ⊤
    have hle : (onePointSuspension K v₀).toPreAbstractSimplicialComplex ≤
        TopM.toPreAbstractSimplicialComplex :=
      fun _ hτ ↦ ((onePointSuspension K v₀).isRelLowerSet_faces hτ).1
    let ιSub := PreAbstractSimplicialComplex.SimplicialMap.inclusion hle
    let castMap : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
        TopM.toPreAbstractSimplicialComplex :=
      ⟨Fin.castSucc, fun _ hσ ↦ (K.isRelLowerSet_faces hσ).1.image Fin.castSucc⟩
    let coneLastMap : ∀ k : ℕ,
        OrderedSimplicialChain K ℤ k →ₗ[ℤ] OrderedSimplicialChain TopM ℤ (k + 1) := fun k ↦
      Finsupp.linearCombination ℤ fun σ ↦ OrderedSimplicialChain.tupleChain (K := TopM) ℤ
        (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ σ.vertexEmbedding))
    let coneZeroMap : ∀ k : ℕ,
        OrderedSimplicialChain K ℤ k →ₗ[ℤ] OrderedSimplicialChain TopM ℤ (k + 1) := fun k ↦
      Finsupp.linearCombination ℤ fun σ ↦ OrderedSimplicialChain.tupleChain (K := TopM) ℤ
        (Fin.cons v₀.castSucc (Fin.castSucc ∘ σ.vertexEmbedding))
    have hbdry_last : OrderedSimplicialChain.boundary ℤ (r + 1) ∘ₗ coneLastMap (r + 1) =
        coneLastMap r ∘ₗ OrderedSimplicialChain.boundary ℤ r +
          (-1 : ℤ) ^ (r + 2) • OrderedSimplicialChain.map ℤ castMap (r + 1) := by
      refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      have hmemG : Finset.univ.image
          (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ σ.vertexEmbedding)) ∈ TopM :=
        Finset.univ_nonempty.image _
      simp only [coneLastMap, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
        OrderedSimplicialChain.boundary_tupleChain hmemG, OrderedSimplicialChain.boundary_single,
        map_sum, map_zsmul, OrderedSimplicialChain.map_single]
      rw [Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_castSucc, lastCases_comp_castSucc_succAbove,
          AbstractSimplicialComplex.RealizationCell.vertexEmbedding_face, Function.comp_assoc]
      · rw [Fin.val_last, Fin.succAbove_last]
        congr 1; congr 1; funext k; dsimp only [Function.comp_apply, castMap]
        exact Fin.lastCases_castSucc k
    have hbdry_zero : OrderedSimplicialChain.boundary ℤ (r + 1) ∘ₗ coneZeroMap (r + 1) =
        OrderedSimplicialChain.map ℤ castMap (r + 1) -
          coneZeroMap r ∘ₗ OrderedSimplicialChain.boundary ℤ r := by
      refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
      have hmemG : Finset.univ.image
          (Fin.cons v₀.castSucc (Fin.castSucc ∘ σ.vertexEmbedding)) ∈ TopM :=
        Finset.univ_nonempty.image _
      simp only [coneZeroMap, LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply,
        Finsupp.linearCombination_single, one_smul,
        OrderedSimplicialChain.boundary_tupleChain hmemG, OrderedSimplicialChain.boundary_single,
        map_sum, map_zsmul, OrderedSimplicialChain.map_single]
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, cons_comp_succ_succAbove,
        AbstractSimplicialComplex.RealizationCell.vertexEmbedding_face, Function.comp_assoc]
    have hmap_c_raw : OrderedSimplicialChain.map ℤ ιSub (r + 2) (onePointSuspensionChain hm K c) =
        coneLastMap (r + 1) c + (-1 : ℤ) ^ (r + 1) • coneZeroMap (r + 1) c := by
      conv_rhs => rw [← sum_support_smul_single c]
      simp only [onePointSuspensionChain, coneLastMap, coneZeroMap, map_add, map_sum, map_zsmul,
        OrderedSimplicialChain.map_single, Finsupp.linearCombination_single, one_smul,
        Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun σ _ ↦ congrArg (c σ • ·) ?_
        rw [vertexEmbedding_onePointSuspensionType2Cell]; congr 1
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion]; exact Function.id_comp _
      · rw [(Finset.sum_filter_add_sum_filter_not c.support (fun σ ↦ v₀ ∉ σ.1.1)
          (fun σ ↦ (-1 : ℤ) ^ (r + 1) • c σ • OrderedSimplicialChain.tupleChain (K := TopM) ℤ
            (Fin.cons v₀.castSucc (Fin.castSucc ∘ σ.vertexEmbedding)))).symm]
        have hmem_zero : ∑ σ ∈ c.support.filter (fun σ ↦ ¬ v₀ ∉ σ.1.1),
            (-1 : ℤ) ^ (r + 1) • c σ • OrderedSimplicialChain.tupleChain (K := TopM) ℤ
              (Fin.cons v₀.castSucc (Fin.castSucc ∘ σ.vertexEmbedding)) = 0 :=
          Finset.sum_eq_zero fun σ hσ ↦ by
            have hv₀_in : v₀ ∈ σ.1.1 := by simpa using (Finset.mem_filter.mp hσ).2
            rw [← σ.image_vertexEmbedding] at hv₀_in
            obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hv₀_in
            have hk0 : k = 0 := by
              ext; by_contra hne
              have hv := σ.strictMono_vertexEmbedding
                (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne hne))
              rw [hk] at hv; exact Nat.not_lt_zero _ (Fin.lt_def.mp hv)
            have hσ0 : σ.vertexEmbedding 0 = v₀ := hk0 ▸ hk
            let g₀ : Fin (r + 3) → Fin (m + 1) :=
              Fin.cons v₀.castSucc (Fin.castSucc ∘ σ.vertexEmbedding)
            have hnot_inj : ¬ Function.Injective g₀ := fun hinj ↦
              absurd (hinj (by simp [g₀, hσ0] : g₀ 0 = g₀ ((0 : Fin (r + 2)).succ)))
                (Fin.succ_ne_zero 0).symm
            rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hnot_inj,
              smul_zero, smul_zero]
        rw [hmem_zero, add_zero, ← Finset.sum_attach (c.support.filter fun σ ↦ v₀ ∉ σ.1.1)]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [smul_smul, vertexEmbedding_onePointSuspensionType1Cell]; congr 2
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion]; exact Function.id_comp _
    apply map_inclusion_injective hle (r + 1); rw [map_zero]
    have hcomm := LinearMap.congr_fun
      (OrderedSimplicialChain.boundary_comp_map (R := ℤ) ιSub (r + 1))
      (onePointSuspensionChain hm K c)
    simp only [LinearMap.comp_apply] at hcomm; rw [← hcomm, hmap_c_raw, map_add, map_zsmul]
    have h1 := LinearMap.congr_fun hbdry_last c
    have h2 := LinearMap.congr_fun hbdry_zero c
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, hc_bdry, map_zero, zero_add, sub_zero] at h1 h2
    rw [h1, h2]
    have hsum_pow : (-1 : ℤ) ^ (r + 2) + (-1 : ℤ) ^ (r + 1) = 0 := by rw [pow_succ]; ring
    rw [← add_smul, hsum_pow, zero_smul]

/-- **One-point suspension degree invariance**: given a combinatorial $n$-sphere (`1 ≤ n`) on
`Fin m` with fundamental $n$-chain `c` and coloring `L : Fin m → Fin (n + 2)` pushing `c` forward
to `d • standardSuccSimplexBoundaryFundamentalChain n`, there exists a combinatorial
$(n + 1)$-sphere on `Fin (m + 1)` with a fundamental $(n + 1)$-chain `c'` and coloring
`L' : Fin (m + 1) → Fin (n + 3)` pushing `c'` forward to
`d • standardSuccSimplexBoundaryFundamentalChain (n + 1)`. -/
theorem exists_combinatorialSphere_succ_dim_chainDegree {n m : ℕ} (hn : 1 ≤ n) {d : ℤ}
    (K : AbstractSimplicialComplex (Fin m))
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere n)
    (c : TauCeti.OrderedSimplicialChain K ℤ n) (L : Fin m → Fin (n + 2))
    (hc : K.IsFundamentalChain n c)
    (hdeg : TauCeti.OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain n) :
    ∃ (K' : AbstractSimplicialComplex (Fin (m + 1)))
      (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere (n + 1))
      (c' : TauCeti.OrderedSimplicialChain K' ℤ (n + 1))
      (L' : Fin (m + 1) → Fin (n + 3)),
      K'.IsFundamentalChain (n + 1) c' ∧
      TauCeti.OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') (n + 1) c' =
        d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain (n + 1) := by
  have hpure := isPure_of_isCombinatorialSphere hK
  have hm : 0 < m := by
    obtain ⟨η, hη, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hK.ne_bot)
    obtain ⟨σ, -, -, hσc⟩ := hpure.exists_coface hη
    have hle : σ.card ≤ m := (σ.card_le_univ).trans_eq (by simp); omega
  let K' := onePointSuspension K ⟨0, hm⟩
  have hK' := isCombinatorialSphere_onePointSuspension ⟨0, hm⟩ hK
  have hK'closed : K'.IsClosedWeakPseudomanifold (n + 1) :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK'.isClosedWeakPseudomanifold
  let c_raw := onePointSuspensionChain hm K c
  have hc_raw_fund := isFundamentalChain_onePointSuspensionChain hn hm hK hc
  let i₀ : Fin (n + 3) := Fin.last (n + 2)
  let L' : Fin (m + 1) → Fin (n + 3) := Fin.lastCases i₀ (Fin.castSucc ∘ L)
  obtain ⟨ε, hε_unit, hε_tuple⟩ := exists_sign_tupleChain_cons_succAbove n i₀
  let F₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet n 0
  let j₁ : Fin (n + 3) := i₀.succAbove 0
  let F₁ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (n + 1) j₁
  have hz_eval : (OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') (n + 1) c_raw) F₁ =
      ((-1 : ℤ) ^ (n + 1) * ε) * d := by
    simp only [c_raw, onePointSuspensionChain, map_add, map_sum, map_zsmul,
      OrderedSimplicialChain.map_single, one_smul, coe_stellarColoringMap, Finsupp.add_apply,
      Finsupp.finsetSum_apply]
    have htype1_zero : (∑ ρ ∈ (c.support.filter fun ρ ↦ (⟨0, hm⟩ : Fin m) ∉ ρ.1.1).attach,
        (((-1 : ℤ) ^ n * c ρ.1) • OrderedSimplicialChain.tupleChain ℤ
          (L' ∘ (onePointSuspensionType1Cell hm K ρ.1
            (Finset.mem_filter.mp ρ.2).2).vertexEmbedding)) F₁) = 0 := by
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      rw [Finsupp.smul_apply, tupleChain_apply_eq_zero_of_forall_ne (i₀.succAbove_ne 0).symm,
        smul_zero]
      intro k; simp only [L', i₀, Function.comp_apply]
      rw [congrFun (vertexEmbedding_onePointSuspensionType1Cell hm K ρ.1
        (Finset.mem_filter.mp ρ.2).2) k]
      induction k using Fin.cases with
      | zero => rw [Fin.cons_zero, Fin.lastCases_castSucc]; exact (Fin.castSucc_lt_last _).ne
      | succ k =>
        rw [Fin.cons_succ, Function.comp_apply, Fin.lastCases_castSucc]
        exact (Fin.castSucc_lt_last _).ne
    rw [htype1_zero, add_zero]
    have htype2_term : ∀ σ : K.RealizationCell n,
        OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary (n + 1)) ℤ
          (L' ∘ (onePointSuspensionType2Cell K ⟨0, hm⟩ σ).vertexEmbedding) F₁ =
        ((-1 : ℤ) ^ (n + 1) * ε) * OrderedSimplicialChain.tupleChain
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary n) ℤ
          (L ∘ σ.vertexEmbedding) F₀ := fun σ ↦ by
      let π_last : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.decomposeFin'Symm (Fin.last (n + 1)) 1
      have hcomp : (L' ∘ (onePointSuspensionType2Cell K ⟨0, hm⟩ σ).vertexEmbedding) ∘ π_last =
          Fin.cons i₀ (i₀.succAbove ∘ (L ∘ σ.vertexEmbedding)) := by
        rw [vertexEmbedding_onePointSuspensionType2Cell]
        funext k; induction k using Fin.cases with
        | zero => simp [π_last, L', i₀]
        | succ k => simp [π_last, L', i₀, Fin.succAbove_last]
      have hperm := congrArg (fun x ↦ x F₁)
        (OrderedSimplicialChain.tupleChain_comp_perm
          (K := AbstractSimplicialComplex.standardSuccSimplexBoundary (n + 1)) (R := ℤ)
          (L' ∘ (onePointSuspensionType2Cell K ⟨0, hm⟩ σ).vertexEmbedding) π_last)
      rw [hcomp, hε_tuple (L ∘ σ.vertexEmbedding), Equiv.Perm.sign_decomposeFin'Symm,
        Fin.val_last, Equiv.Perm.sign_one, mul_one, Units.smul_def, Finsupp.smul_apply,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_eq_mul] at hperm
      dsimp only [F₀] at hperm ⊢
      linear_combination -(-1 : ℤ) ^ (n + 1) * hperm -
        (OrderedSimplicialChain.tupleChain ℤ
          (L' ∘ (onePointSuspensionType2Cell K ⟨0, hm⟩ σ).vertexEmbedding) F₁) *
            neg_one_pow_mul_self (n + 1)
    have hdeg_F₀ : (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) n c) F₀ = d := by
      rw [hdeg, Finsupp.smul_apply, standardSuccSimplexBoundaryFundamentalChain_apply,
        Fin.val_zero, pow_zero, smul_eq_mul, mul_one]
    conv at hdeg_F₀ => lhs; rw [← sum_support_smul_single c, map_sum, Finsupp.finsetSum_apply]
    simp only [map_zsmul, OrderedSimplicialChain.map_single, one_smul, coe_stellarColoringMap,
      Finsupp.smul_apply, smul_eq_mul] at hdeg_F₀ ⊢
    rw [← hdeg_F₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by rw [htype2_term σ]; ring
  let s : ℤ := (-1 : ℤ) ^ (j₁ : ℕ) * (-1 : ℤ) ^ (n + 1) * ε
  have hs_unit : s = 1 ∨ s = -1 := by
    rcases neg_one_pow_eq_or ℤ (j₁ : ℕ) with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℤ (n + 1) with h2 | h2 <;>
      rcases hε_unit with h3 | h3 <;> simp [s, h1, h2, h3]
  have hc'_fund := isFundamentalChain_zsmul (by omega) hK'closed hc_raw_fund hs_unit
  refine ⟨K', hK', s • c_raw, L', hc'_fund, ?_⟩
  rw [map_eq_smul_standardSuccSimplexBoundaryFundamentalChain_at (by omega) hK' hc'_fund L' j₁]
  congr 1; rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, hz_eval]
  have hsq3 : ε * ε = 1 := by rcases hε_unit with rfl | rfl <;> norm_num
  dsimp only [s]
  linear_combination d * (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) * ε * ε *
      neg_one_pow_mul_self (j₁ : ℕ) +
    d * ε * ε * neg_one_pow_mul_self (n + 1) + d * hsq3

/-! ### Unique-preimage vertex-link reduction and dimension `-1` chain-degree preservation -/

private theorem sign_succAbove_predAbove {q : ℕ} (i : Fin (q + 3)) (j : Fin (q + 2)) :
    (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (j : ℕ) =
      -((-1 : ℤ) ^ (j.predAbove i : ℕ) * (-1 : ℤ) ^ (i.succAbove j : ℕ)) := by
  rw [← pow_add, mul_comm ((-1 : ℤ) ^ (j.predAbove i : ℕ)), ← pow_add,
    Fin.neg_one_pow_succAbove_add_predAbove i j, neg_neg]

private theorem exists_fin_orderEmbedding_link {m : ℕ}
    (K : AbstractSimplicialComplex (Fin m)) (x : Fin m) :
    ∃ (m' : ℕ) (_ : m' + 1 ≤ m) (emb : Fin m' ↪o Fin m)
      (K' : AbstractSimplicialComplex (Fin m')),
      (∀ u : Fin m', emb u ≠ x) ∧
      K'.toPreAbstractSimplicialComplex.map emb =
        K.toPreAbstractSimplicialComplex.link {x} := by
  let P_lk := K.toPreAbstractSimplicialComplex.link {x}
  have hexV : ∃ V : Finset (Fin m), ∀ v : Fin m, v ∈ V ↔ ({v} : Finset (Fin m)) ∈ P_lk := by
    classical exact ⟨Finset.univ.filter fun v ↦ ({v} : Finset (Fin m)) ∈ P_lk, fun v ↦ by simp⟩
  obtain ⟨V, hV⟩ := hexV
  have hx_not_V : x ∉ V := fun hx ↦ Finset.disjoint_singleton.mp
    (PreAbstractSimplicialComplex.mem_link_nonempty.mp ((hV x).mp hx)).2.1 rfl
  have hm' : V.card + 1 ≤ m := by
    have hsub : V ⊆ Finset.univ.erase x :=
      fun v hv ↦ Finset.mem_erase.mpr ⟨fun e ↦ hx_not_V (e ▸ hv), Finset.mem_univ v⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
    have hx_lt := x.2; omega
  let emb : Fin V.card ↪o Fin m := V.orderEmbOfFin rfl
  have hemb_mem : ∀ u : Fin V.card, emb u ∈ V := fun u ↦ Finset.orderEmbOfFin_mem V rfl u
  have hemb_ne_x : ∀ u : Fin V.card, emb u ≠ x := fun u e ↦ hx_not_V (e ▸ hemb_mem u)
  let K' : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {σ | σ.image emb ∈ P_lk}
      isRelLowerSet_faces := fun {_} hσ ↦
        ⟨Finset.Nonempty.of_image (P_lk.isRelLowerSet_faces hσ).1,
          fun {_} hτσ hτne ↦ (P_lk.isRelLowerSet_faces hσ).2
            (Finset.image_subset_image hτσ) (hτne.image emb)⟩
      singleton_mem := fun u ↦ by
        rw [Set.mem_ofPred_eq, Finset.image_singleton]; exact (hV (emb u)).mp (hemb_mem u) }
  refine ⟨V.card, hm', emb, K', hemb_ne_x, SetLike.ext fun τ ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨fun ⟨σ, hσ, heq⟩ ↦ heq ▸ hσ, fun hτ ↦ ?_⟩
  have hτ_sub : τ ⊆ Finset.univ.image emb := by
    rw [show Finset.univ.image emb = V from Finset.image_orderEmbOfFin_univ V rfl]
    exact fun y hy ↦ (hV y).mpr (PreAbstractSimplicialComplex.singleton_mem_of_mem hτ hy)
  obtain ⟨σ, -, rfl⟩ := Finset.subset_image_iff.mp hτ_sub
  exact ⟨σ, hτ, rfl⟩

/-- **Unique-preimage vertex-link reduction**: given a combinatorial $(p + 1)$-sphere (`1 ≤ p`) on
`Fin m` with fundamental $(p + 1)$-chain `c` and coloring `L : Fin m → Fin (p + 3)` of chain degree
`d` such that color `i₀` has a unique preimage `x : Fin m`, the active vertex complex of the link of
`{x}` relabeled to `Fin m'` (`m' + 1 ≤ m`) is a combinatorial $p$-sphere admitting a fundamental
$p$-chain `c'` and coloring `L' : Fin m' → Fin (p + 2)` of chain degree `d`. -/
theorem exists_combinatorialSphere_pred_dim_of_unique_preimage {p m : ℕ} (hp : 1 ≤ p) {d : ℤ}
    (K : AbstractSimplicialComplex (Fin m))
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (p + 1))
    (c : TauCeti.OrderedSimplicialChain K ℤ (p + 1)) (L : Fin m → Fin (p + 3))
    (hc : K.IsFundamentalChain (p + 1) c)
    (hdeg : TauCeti.OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) (p + 1) c =
      d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain (p + 1))
    {x : Fin m} {i₀ : Fin (p + 3)} (huniq : ∀ v : Fin m, L v = i₀ ↔ v = x) :
    ∃ (m' : ℕ) (_ : m' + 1 ≤ m) (K' : AbstractSimplicialComplex (Fin m'))
      (hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere p)
      (c' : TauCeti.OrderedSimplicialChain K' ℤ p)
      (L' : Fin m' → Fin (p + 2)),
      K'.IsFundamentalChain p c' ∧
      TauCeti.OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') p c' =
        d • AbstractSimplicialComplex.standardSuccSimplexBoundaryFundamentalChain p := by
  have hP_lk_sphere : (K.toPreAbstractSimplicialComplex.link {x}).IsCombinatorialSphere p := by
    simpa using hK.link_isCombinatorialSphere (K.singleton_mem x)
      (by rw [Finset.card_singleton]; omega)
  obtain ⟨m', hm', emb, K', hemb_ne_x, hmap_K'⟩ := exists_fin_orderEmbedding_link K x
  have hK' : K'.toPreAbstractSimplicialComplex.IsCombinatorialSphere p :=
    (PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff emb.injective).mp
      (hmap_K'.symm ▸ hP_lk_sphere)
  have hx_not_img : ∀ {k : ℕ} (τ : K'.RealizationCell k), x ∉ τ.1.1.image emb := fun τ hx_in ↦ by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hx_in; exact hemb_ne_x u hu
  let liftCell : ∀ {k : ℕ}, K'.RealizationCell k → K.RealizationCell (k + 1) := fun {k} τ ↦
    ⟨⟨insert x (τ.1.1.image emb), by
        have hlk : τ.1.1.image emb ∈ K.toPreAbstractSimplicialComplex.link {x} :=
          hmap_K' ▸ PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨τ.1.1, τ.1.2, rfl⟩
        have hunion := (PreAbstractSimplicialComplex.mem_link_nonempty.mp hlk).2.2
        rwa [Finset.union_comm, Finset.singleton_union] at hunion⟩,
      by rw [Finset.card_insert_of_notMem (hx_not_img τ),
        Finset.card_image_of_injective _ emb.injective, τ.2]⟩
  have hlift_inj : ∀ {k : ℕ}, Function.Injective (liftCell (k := k)) := fun {k} τ₁ τ₂ h ↦ by
    have hval := congrArg (fun σ : K.RealizationCell (k + 1) ↦ σ.1.1.erase x) h
    change (insert x (τ₁.1.1.image emb)).erase x = (insert x (τ₂.1.1.image emb)).erase x at hval
    rw [Finset.erase_insert (hx_not_img τ₁), Finset.erase_insert (hx_not_img τ₂)] at hval
    exact AbstractSimplicialComplex.RealizationCell.ext
      ((Finset.image_inj emb.injective).mp hval)
  have hex_lift : ∀ {k : ℕ} (σ : K.RealizationCell (k + 1)), x ∈ σ.1.1 →
      ∃ τ : K'.RealizationCell k, liftCell τ = σ := fun {k} σ hx_in ↦ by
    have herase_card : (σ.1.1.erase x).card = k + 1 := by
      rw [Finset.card_erase_of_mem hx_in, σ.2]; omega
    have hlk : σ.1.1.erase x ∈ K.toPreAbstractSimplicialComplex.link {x} :=
      PreAbstractSimplicialComplex.mem_link_nonempty.mpr ⟨Finset.card_pos.mp (by omega),
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _),
        by rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hx_in]; exact σ.1.2⟩
    rw [← hmap_K'] at hlk
    obtain ⟨τ₀, hτ₀, hτ₀_img⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hlk
    have hτ₀_card : τ₀.card = k + 1 := by
      simpa [Finset.card_image_of_injective _ emb.injective, herase_card] using
        congrArg Finset.card hτ₀_img
    refine ⟨⟨⟨τ₀, hτ₀⟩, hτ₀_card⟩, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
    change insert x (τ₀.image emb) = σ.1.1; rw [hτ₀_img, Finset.insert_erase hx_in]
  have hx_mem_lift : ∀ {k : ℕ} (τ : K'.RealizationCell k),
      ∃ r : Fin (k + 2), (liftCell τ).vertexEmbedding r = x := fun τ ↦ by
    have hx_in : x ∈ Finset.univ.image (liftCell τ).vertexEmbedding := by
      rw [(liftCell τ).image_vertexEmbedding]; exact Finset.mem_insert_self _ _
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hx_in; exact ⟨r, hr⟩
  let idx : ∀ {k : ℕ}, K'.RealizationCell k → Fin (k + 2) := fun τ ↦ (hx_mem_lift τ).choose
  have hidx_eq : ∀ {k : ℕ} (τ : K'.RealizationCell k),
      (liftCell τ).vertexEmbedding (idx τ) = x := fun τ ↦ (hx_mem_lift τ).choose_spec
  have hlift_emb_succAbove : ∀ {k : ℕ} (τ : K'.RealizationCell k),
      ⇑(liftCell τ).vertexEmbedding ∘ (idx τ).succAbove = emb ∘ τ.vertexEmbedding := fun τ ↦ by
    rw [← AbstractSimplicialComplex.RealizationCell.vertexEmbedding_face]
    refine vertexEmbedding_eq_of_mem_of_strictMono ((liftCell τ).face (idx τ))
      (emb ∘ τ.vertexEmbedding) (fun s ↦ ?_) (emb.strictMono.comp τ.strictMono_vertexEmbedding)
    rw [AbstractSimplicialComplex.RealizationCell.face_val, hidx_eq τ]
    change emb (τ.vertexEmbedding s) ∈ (insert x (τ.1.1.image emb)).erase x
    rw [Finset.erase_insert (hx_not_img τ)]
    exact Finset.mem_image_of_mem _ (τ.vertexEmbedding_mem s)
  have hlift_face : ∀ {q : ℕ} (τ : K'.RealizationCell (q + 1)) (j : Fin (q + 2)),
      (liftCell τ).face ((idx τ).succAbove j) = liftCell (τ.face j) ∧
        idx (τ.face j) = j.predAbove (idx τ) := fun {q} τ j ↦ by
    have hv_eq : (liftCell τ).vertexEmbedding ((idx τ).succAbove j) =
        emb (τ.vertexEmbedding j) := congrFun (hlift_emb_succAbove τ) j
    have hface_eq : (liftCell τ).face ((idx τ).succAbove j) = liftCell (τ.face j) := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [AbstractSimplicialComplex.RealizationCell.face_val, hv_eq]
      change (insert x (τ.1.1.image emb)).erase _ = insert x ((τ.face j).1.1.image emb)
      rw [AbstractSimplicialComplex.RealizationCell.face_val,
        Finset.erase_insert_of_ne (hemb_ne_x _).symm, Finset.image_erase emb.injective]
    refine ⟨hface_eq, (liftCell (τ.face j)).vertexEmbedding.injective ?_⟩
    rw [hidx_eq (τ.face j), ← hface_eq,
      congrFun (AbstractSimplicialComplex.RealizationCell.vertexEmbedding_face (liftCell τ)
        ((idx τ).succAbove j)) (j.predAbove (idx τ)),
      Function.comp_apply, Fin.succAbove_succAbove_predAbove, hidx_eq τ]
  obtain ⟨U', hU'⟩ : ∃ U' : Finset (K'.RealizationCell p), ∀ τ, τ ∈ U' := by
    classical exact ⟨Finset.univ, fun _ ↦ Finset.mem_univ _⟩
  let c'_raw : OrderedSimplicialChain K' ℤ p :=
    ∑ τ ∈ U', ((-1 : ℤ) ^ (idx τ : ℕ) * c (liftCell τ)) • Finsupp.single τ (1 : ℤ)
  have hc'_raw_apply : ∀ τ : K'.RealizationCell p,
      c'_raw τ = (-1 : ℤ) ^ (idx τ : ℕ) * c (liftCell τ) := fun τ ↦ by
    simp only [c'_raw, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single τ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h (hU' τ)).elim)]; simp
  have hKclosed : K.IsClosedWeakPseudomanifold (p + 1) :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK.isClosedWeakPseudomanifold
  have hK'closed : K'.IsClosedWeakPseudomanifold p :=
    AbstractSimplicialComplex.isClosedWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
      hK'.isClosedWeakPseudomanifold
  obtain ⟨hc_coeff, hc_bdry⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero (by omega) hKclosed).mp hc
  have hfilter_eq : c.support.filter (fun σ : K.RealizationCell (p + 1) ↦ x ∈ σ.1.1) =
      U'.image (liftCell (k := p)) := by
    ext σ; simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
    refine ⟨fun ⟨_, hx_in⟩ ↦ ?_, fun ⟨τ, _, heq⟩ ↦ heq ▸ ⟨?_, Finset.mem_insert_self _ _⟩⟩
    · obtain ⟨τ, rfl⟩ := hex_lift σ hx_in; exact ⟨τ, hU' τ, rfl⟩
    · rcases hc_coeff (liftCell τ) with h1 | h1 <;> rw [h1] <;> decide
  have hc'_raw_fund : K'.IsFundamentalChain p c'_raw := by
    rw [AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hp hK'closed]
    refine ⟨fun τ ↦ ?_, ?_⟩
    · rw [hc'_raw_apply]
      rcases neg_one_pow_eq_or ℤ (idx τ : ℕ) with h1 | h1 <;>
        rcases hc_coeff (liftCell τ) with h2 | h2 <;> rw [h1, h2] <;> simp
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_add_of_le' hp
      rw [AbstractSimplicialComplex.outBoundary_succ] at hc_bdry ⊢; ext ρ; rw [Finsupp.zero_apply]
      have hbdry_c_ρ : OrderedSimplicialChain.boundary ℤ (q + 1) c (liftCell ρ) = 0 := by
        rw [hc_bdry, Finsupp.zero_apply]
      conv at hbdry_c_ρ => lhs; rw [← sum_support_smul_single c, map_sum, Finsupp.finsetSum_apply,
        ← Finset.sum_filter_add_sum_filter_not c.support (fun σ ↦ x ∈ σ.1.1)]
      have hnot_x_zero : (∑ σ ∈ c.support.filter (fun σ ↦ x ∉ σ.1.1),
          (OrderedSimplicialChain.boundary ℤ (q + 1)
            (c σ • Finsupp.single σ (1 : ℤ))) (liftCell ρ)) = 0 :=
        Finset.sum_eq_zero fun σ hσ ↦ by
          rw [map_zsmul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
            OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ σ (liftCell ρ)
              (fun hsub ↦ (Finset.mem_filter.mp hσ).2 (hsub (Finset.mem_insert_self _ _))),
            smul_zero]
      rw [hnot_x_zero, add_zero, hfilter_eq,
        Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)] at hbdry_c_ρ
      simp only [c'_raw, map_sum, map_zsmul, OrderedSimplicialChain.boundary_single_one,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hbdry_c_ρ ⊢
      have hterm : ∀ τ : K'.RealizationCell (q + 1),
          ((-1 : ℤ) ^ (idx τ : ℕ) * c (liftCell τ)) *
            OrderedSimplicialChain.boundaryCell ℤ τ ρ =
          -((-1 : ℤ) ^ (idx ρ : ℕ) *
            (c (liftCell τ) * OrderedSimplicialChain.boundaryCell ℤ (liftCell τ) (liftCell ρ))) :=
        fun τ ↦ by
          by_cases hsub : ρ.1.1 ⊆ τ.1.1
          · obtain ⟨j, hτj⟩ := (τ.exists_face_eq_iff_subset ρ).mpr hsub
            obtain ⟨hlift_j, hidx_j⟩ := hlift_face τ j
            rw [hτj] at hlift_j hidx_j
            rw [← hτj, OrderedSimplicialChain.boundaryCell_apply_face, hτj, ← hlift_j,
              OrderedSimplicialChain.boundaryCell_apply_face, hidx_j]
            linear_combination c (liftCell τ) * sign_succAbove_predAbove (idx τ) j
          · have hnot_lift : ¬ (liftCell ρ).1.1 ⊆ (liftCell τ).1.1 := fun hsub' ↦ hsub fun u hu ↦ by
              rcases Finset.mem_insert.mp
                (hsub' (Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hu))) with heq | hm_in
              · exact absurd heq (hemb_ne_x u)
              · obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hm_in; exact emb.injective hvu ▸ hv
            rw [OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ τ ρ hsub,
              OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ
                (liftCell τ) (liftCell ρ) hnot_lift]; ring
      rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_neg_distrib, ← Finset.mul_sum,
        hbdry_c_ρ, mul_zero, neg_zero]
  have hL_ne : ∀ u : Fin m', L (emb u) ≠ i₀ := fun u hLu ↦ hemb_ne_x u ((huniq (emb u)).mp hLu)
  let L' : Fin m' → Fin (p + 2) := fun u ↦ (Fin.exists_succAbove_eq (hL_ne u)).choose
  have hL'_spec : ∀ u : Fin m', i₀.succAbove (L' u) = L (emb u) :=
    fun u ↦ (Fin.exists_succAbove_eq (hL_ne u)).choose_spec
  obtain ⟨ε, hε_unit, hε_tuple⟩ := exists_sign_tupleChain_cons_succAbove p i₀
  let F₀ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet p 0
  let j₁ : Fin (p + 3) := i₀.succAbove 0
  let F₁ := AbstractSimplicialComplex.standardSuccSimplexBoundaryFacet (p + 1) j₁
  have hrel_eval : d * (-1 : ℤ) ^ (j₁ : ℕ) =
      ε * (OrderedSimplicialChain.map ℤ (stellarColoringMap hK' L') p c'_raw) F₀ := by
    have hdeg_F₁ : (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) (p + 1) c) F₁ =
        d * (-1 : ℤ) ^ (j₁ : ℕ) := by
      rw [hdeg, Finsupp.smul_apply, standardSuccSimplexBoundaryFundamentalChain_apply, smul_eq_mul]
    rw [← hdeg_F₁, ← sum_support_smul_single c, map_sum, Finsupp.finsetSum_apply,
      ← Finset.sum_filter_add_sum_filter_not c.support (fun σ ↦ x ∈ σ.1.1)]
    have hnot_x_zero : (∑ σ ∈ c.support.filter (fun σ ↦ x ∉ σ.1.1),
        (OrderedSimplicialChain.map ℤ (stellarColoringMap hK L) (p + 1)
          (c σ • Finsupp.single σ (1 : ℤ))) F₁) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        rw [map_zsmul, OrderedSimplicialChain.map_single, one_smul, coe_stellarColoringMap,
          Finsupp.smul_apply, tupleChain_apply_eq_zero_of_forall_ne (i₀.succAbove_ne 0).symm,
          smul_zero]
        exact fun k hk ↦ (Finset.mem_filter.mp hσ).2
          (((huniq (σ.vertexEmbedding k)).mp hk) ▸ σ.vertexEmbedding_mem k)
    rw [hnot_x_zero, add_zero, hfilter_eq, Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
    simp only [c'_raw, map_sum, map_zsmul, OrderedSimplicialChain.map_single, one_smul,
      coe_stellarColoringMap, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let r := idx τ
    let π_r : Equiv.Perm (Fin (p + 2)) := Equiv.Perm.decomposeFin'Symm r 1
    have hcomp : (L ∘ (liftCell τ).vertexEmbedding) ∘ π_r =
        Fin.cons i₀ (i₀.succAbove ∘ (L' ∘ τ.vertexEmbedding)) := by
      funext k; induction k using Fin.cases with
      | zero =>
        simp only [π_r, Function.comp_apply, Equiv.Perm.decomposeFin'Symm_zero, Fin.cons_zero]
        rw [hidx_eq τ]; exact (huniq x).mpr rfl
      | succ s =>
        simp only [π_r, r, Function.comp_apply, Equiv.Perm.decomposeFin'Symm_succ,
          Equiv.Perm.coe_one, id_eq, Fin.cons_succ]
        have hv_s : (liftCell τ).vertexEmbedding ((idx τ).succAbove s) =
            emb (τ.vertexEmbedding s) := congrFun (hlift_emb_succAbove τ) s
        rw [hv_s, hL'_spec]
    have hperm := congrArg (fun z ↦ z F₁) (OrderedSimplicialChain.tupleChain_comp_perm
      (K := AbstractSimplicialComplex.standardSuccSimplexBoundary (p + 1)) (R := ℤ)
      (L ∘ (liftCell τ).vertexEmbedding) π_r)
    rw [hcomp, hε_tuple (L' ∘ τ.vertexEmbedding), Equiv.Perm.sign_decomposeFin'Symm,
      Equiv.Perm.sign_one, mul_one, Units.smul_def, Finsupp.smul_apply,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_eq_mul] at hperm
    dsimp only [F₀] at hperm ⊢
    have htuple_eq : OrderedSimplicialChain.tupleChain ℤ (L ∘ (liftCell τ).vertexEmbedding) F₁ =
        ε * ((-1 : ℤ) ^ (r : ℕ) *
          OrderedSimplicialChain.tupleChain ℤ (L' ∘ τ.vertexEmbedding) F₀) := by
      linear_combination -(-1 : ℤ) ^ (r : ℕ) * hperm -
        (OrderedSimplicialChain.tupleChain ℤ (L ∘ (liftCell τ).vertexEmbedding) F₁) *
          neg_one_pow_mul_self (r : ℕ)
    rw [htuple_eq]; dsimp only [r]; ring
  let s : ℤ := (-1 : ℤ) ^ (j₁ : ℕ) * ε
  have hs_unit : s = 1 ∨ s = -1 := by
    rcases neg_one_pow_eq_or ℤ (j₁ : ℕ) with h1 | h1 <;>
      rcases hε_unit with h2 | h2 <;> simp [s, h1, h2]
  have hc'_fund := isFundamentalChain_zsmul hp hK'closed hc'_raw_fund hs_unit
  refine ⟨m', hm', K', hK', s • c'_raw, L', hc'_fund, ?_⟩
  rw [map_eq_smul_standardSuccSimplexBoundaryFundamentalChain_at hp hK' hc'_fund L' 0]
  congr 1; rw [Fin.val_zero, pow_zero, one_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  dsimp only [s, F₀] at hrel_eval ⊢
  linear_combination -(-1 : ℤ) ^ (j₁ : ℕ) * hrel_eval + d * neg_one_pow_mul_self (j₁ : ℕ)

end Papers.arxiv_2511_10870
