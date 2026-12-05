module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.Forms
public import Papers.arxiv_2510_15546.Schur
public import Papers.arxiv_2510_15546.UnitaryColor

import Mathlib.SetTheory.Cardinal.Order

/-!
# Top-Degree Line-Complex Kernel, Potential, Unitary Renormalization, and Orientation Signs

Formalizes the line-complex kernel, diagonal potential, unitary renormalization, and orientation
sign infrastructure of Section 6 (`subsec:line-complex`, Steps 1–2 of `thm:kn-esa`) of Ennaceur
and Jadlaoui (`arXiv:2510.15546`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `lineComplexCommonFace`, `codimOneFaces`, `topWeightedKernel`, `topDiagPotential`:
  line-complex intersection face `σ ∩ σ'`, codimension-one faces `τ ≺ σ`, non-negative symmetric
  adjacency kernel `w(σ, σ')`, and diagonal potential `V_n(σ)`.
* `finite_neighborSet_lineComplex`, `summable_topWeightedKernel_of_isLocallyFinite`:
  local finiteness of `G` implies local finiteness of `lineComplex G n` and row summability of `w`.
* `defaultRefRep`, `unweightedRefUnitary`, `lineComplexUnitaryOfRef`, `lineComplexUnitary`:
  unitary renormalization `U : ℓ²(m_n) ≃ₗᵢ[ℂ] ℓ²(V̂)` for any reference orientation family and its
  canonical color-ordered compatibility `lineComplexUnitaryOfRef_canonRep_eq`.
* `cliqueIncidenceSign`, `incidenceSignOfRef`, `orientationSignOfRef`, `topOrientationSign`,
  `topSignedKernelOfRef`, `topSignedKernel`: incidence signs `θ(τ, σ) ∈ {±1}`, symmetric relative
  orientation signs `η(σ, σ') ∈ {±1}`, switching covariance `orientationSignOfRef_switching`, and
  signed symmetric kernels `w_η(σ, σ') = η(σ, σ') w(σ, σ')`.
* `unsharedColorRank`, `face_canonRep_unsharedColorRank`, `orientationSignOfRef_canonRep`:
  closed-form canonical sign `η_can(σ, σ') = (-1)^(i + j)` in terms of color ranks.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `thm:kn-esa` (Steps 1–2): `topWeightedKernel`, `topDiagPotential`, `lineComplexUnitaryOfRef`,
  `lineComplexUnitary`, `cliqueIncidenceSign`, `incidenceSignOfRef`, `orientationSignOfRef`,
  `topOrientationSign`, `topSignedKernelOfRef`, `topSignedKernel`, `unsharedColorRank`,
  `orientationSignOfRef_canonRep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15546

open scoped ENNReal InnerProductSpace

/-! ### 1. Line-complex common faces, `topWeightedKernel`, and `topDiagPotential` -/

noncomputable section KernelAndPotential

variable {V : Type*} {n : ℕ}

/-- Unique shared `(n - 1)`-face `σ ∩ σ'` of two adjacent `n`-simplices in `lineComplex G n`. -/
def lineComplexCommonFace {G : SimpleGraph V} (hn : 1 ≤ n) {σ σ' : UnorientedSimplex G n}
    (hadj : (lineComplex G n).Adj σ σ') : UnorientedSimplex G (n - 1) :=
  let _ := Classical.decEq V
  ⟨σ.1 ∩ σ'.1, by rw [(lineComplex_adj_iff.mp hadj).2]; omega,
    σ.2.2.subset (by exact_mod_cast Finset.inter_subset_left)⟩

theorem lineComplexCommonFace_subset_left {G : SimpleGraph V} (hn : 1 ≤ n)
    {σ σ' : UnorientedSimplex G n} (hadj : (lineComplex G n).Adj σ σ') :
    (lineComplexCommonFace hn hadj).1 ⊆ σ.1 := by
  classical exact Finset.inter_subset_left

theorem lineComplexCommonFace_subset_right {G : SimpleGraph V} (hn : 1 ≤ n)
    {σ σ' : UnorientedSimplex G n} (hadj : (lineComplex G n).Adj σ σ') :
    (lineComplexCommonFace hn hadj).1 ⊆ σ'.1 := by
  classical exact Finset.inter_subset_right

theorem eq_lineComplexCommonFace_iff {G : SimpleGraph V} (hn : 1 ≤ n)
    {σ σ' : UnorientedSimplex G n} (hadj : (lineComplex G n).Adj σ σ')
    {τ : UnorientedSimplex G (n - 1)} :
    τ = lineComplexCommonFace hn hadj ↔ τ.1 ⊆ σ.1 ∧ τ.1 ⊆ σ'.1 := by
  obtain ⟨_, τ₀, hτ₀, huniq⟩ := (lineComplex_adj_iff_exists_unique_common_face hn).mp hadj
  have hc : lineComplexCommonFace hn hadj = τ₀ := huniq _
    ⟨lineComplexCommonFace_subset_left hn hadj, lineComplexCommonFace_subset_right hn hadj⟩
  exact ⟨fun h ↦ h ▸ hc ▸ hτ₀, fun h ↦ (huniq τ h).trans hc.symm⟩

theorem lineComplexCommonFace_symm {G : SimpleGraph V} (hn : 1 ≤ n)
    {σ σ' : UnorientedSimplex G n} (hadj : (lineComplex G n).Adj σ σ') :
    lineComplexCommonFace hn hadj.symm = lineComplexCommonFace hn hadj :=
  (eq_lineComplexCommonFace_iff hn hadj).mpr
    ⟨lineComplexCommonFace_subset_right hn hadj.symm,
     lineComplexCommonFace_subset_left hn hadj.symm⟩

/-- Codimension-one face obtained by erasing a vertex `v ∈ σ.1` from an `n`-simplex `σ`. -/
def simplexEraseVertex {G : SimpleGraph V} (hn : 1 ≤ n) (σ : UnorientedSimplex G n)
    (v : σ.1) : UnorientedSimplex G (n - 1) :=
  let _ := Classical.decEq V
  ⟨σ.1.erase v.1, by rw [Finset.card_erase_of_mem v.2, σ.2.1]; omega,
    σ.2.2.subset (by exact_mod_cast Finset.erase_subset v.1 σ.1)⟩

theorem mem_simplexEraseVertex_iff {G : SimpleGraph V} (hn : 1 ≤ n)
    (σ : UnorientedSimplex G n) (v : σ.1) {w : V} :
    w ∈ (simplexEraseVertex hn σ v).1 ↔ w ≠ v.1 ∧ w ∈ σ.1 := by
  classical exact Finset.mem_erase

theorem simplexEraseVertex_injective {G : SimpleGraph V} (hn : 1 ≤ n)
    (σ : UnorientedSimplex G n) : Function.Injective (simplexEraseVertex hn σ) := by
  intro u v huv; apply Subtype.ext; by_contra hne
  have hu := (mem_simplexEraseVertex_iff hn σ v).mpr ⟨hne, u.2⟩
  rw [← huv, mem_simplexEraseVertex_iff] at hu; exact hu.1 rfl

/-- Finite set of all `n + 1` codimension-one faces `τ ≺ σ` of an unoriented `n`-simplex `σ`. -/
def codimOneFaces {G : SimpleGraph V} (hn : 1 ≤ n) (σ : UnorientedSimplex G n) :
    Finset (UnorientedSimplex G (n - 1)) :=
  let _ := Classical.decEq (UnorientedSimplex G (n - 1))
  σ.1.attach.image (simplexEraseVertex hn σ)

@[simp] theorem mem_codimOneFaces_iff {G : SimpleGraph V} {hn : 1 ≤ n}
    {σ : UnorientedSimplex G n} {τ : UnorientedSimplex G (n - 1)} :
    τ ∈ codimOneFaces hn σ ↔ τ.1 ⊆ σ.1 := by
  classical
  have hdef : codimOneFaces hn σ = σ.1.attach.image (simplexEraseVertex hn σ) := by
    unfold codimOneFaces; convert rfl
  rw [hdef, Finset.mem_image]
  refine ⟨fun ⟨v, _, hv⟩ ↦ hv ▸ fun w hw ↦ ((mem_simplexEraseVertex_iff hn σ v).mp hw).2,
    fun hsub ↦ ?_⟩
  obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by have := τ.2.1; have := σ.2.1; omega : τ.1.card < σ.1.card)
  refine ⟨⟨v, hvσ⟩, Finset.mem_attach _ _, Subtype.ext (Finset.eq_of_subset_of_card_le
    (fun w hw ↦ ?_) (by rw [(simplexEraseVertex hn σ ⟨v, hvσ⟩).2.1, τ.2.1]))⟩
  rw [mem_simplexEraseVertex_iff] at hw; by_contra hwτ
  have hcard := Finset.card_le_card (s := Insert.insert v (Insert.insert w τ.1)) (t := σ.1)
    (Finset.insert_subset_iff.mpr ⟨hvσ, Finset.insert_subset_iff.mpr ⟨hw.2, hsub⟩⟩)
  rw [Finset.card_insert_of_notMem (by simp [hw.1.symm, hvτ]),
    Finset.card_insert_of_notMem hwτ, τ.2.1, σ.2.1] at hcard; omega

@[simp] theorem card_codimOneFaces {G : SimpleGraph V} (hn : 1 ≤ n)
    (σ : UnorientedSimplex G n) : (codimOneFaces hn σ).card = n + 1 := by
  classical
  have hdef : codimOneFaces hn σ = σ.1.attach.image (simplexEraseVertex hn σ) := by
    unfold codimOneFaces; convert rfl
  rw [hdef, Finset.card_image_of_injective _ (simplexEraseVertex_injective hn σ),
    Finset.card_attach, σ.2.1]

/-- Non-negative symmetric kernel `w(σ, σ')` on the line-complex of `S` at top degree `n`. -/
def topWeightedKernel (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) : ℝ :=
  let _ := Classical.propDecidable ((lineComplex S.graph.toSimpleGraph n).Adj σ σ')
  if hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ' then
    Real.sqrt (S.weightOnUnoriented σ * S.weightOnUnoriented σ') /
      S.weightOnUnoriented (lineComplexCommonFace S.hn hadj)
  else 0

theorem topWeightedKernel_of_adj (S : WeightedFlagComplex V n)
    {σ σ' : UnorientedSimplex S.graph.toSimpleGraph n}
    (hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ') :
    topWeightedKernel S σ σ' =
      Real.sqrt (S.weightOnUnoriented σ * S.weightOnUnoriented σ') /
        S.weightOnUnoriented (lineComplexCommonFace S.hn hadj) := by
  unfold topWeightedKernel; split_ifs; rfl

theorem topWeightedKernel_of_not_adj (S : WeightedFlagComplex V n)
    {σ σ' : UnorientedSimplex S.graph.toSimpleGraph n}
    (hnadj : ¬ (lineComplex S.graph.toSimpleGraph n).Adj σ σ') :
    topWeightedKernel S σ σ' = 0 := by
  unfold topWeightedKernel; split_ifs; rfl

@[simp] theorem topWeightedKernel_self (S : WeightedFlagComplex V n)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) : topWeightedKernel S σ σ = 0 :=
  topWeightedKernel_of_not_adj S ((lineComplex S.graph.toSimpleGraph n).loopless.irrefl σ)

theorem topWeightedKernel_symm (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    topWeightedKernel S σ σ' = topWeightedKernel S σ' σ := by
  by_cases hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ'
  · rw [topWeightedKernel_of_adj S hadj, topWeightedKernel_of_adj S hadj.symm,
      mul_comm (S.weightOnUnoriented σ), lineComplexCommonFace_symm]
  · rw [topWeightedKernel_of_not_adj S hadj, topWeightedKernel_of_not_adj S (fun h ↦ hadj h.symm)]

theorem topWeightedKernel_nonneg (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) : 0 ≤ topWeightedKernel S σ σ' := by
  by_cases hadj : (lineComplex S.graph.toSimpleGraph n).Adj σ σ'
  · rw [topWeightedKernel_of_adj S hadj]
    exact div_nonneg (Real.sqrt_nonneg _) (S.weightOnUnoriented_pos (Nat.sub_le n 1) _).le
  · rw [topWeightedKernel_of_not_adj S hadj]

@[simp] theorem abs_topWeightedKernel (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    |topWeightedKernel S σ σ'| = topWeightedKernel S σ σ' :=
  abs_of_nonneg (topWeightedKernel_nonneg S σ σ')

/-- Diagonal potential `V_n(σ) = ∑_{τ ≺ σ} m_n(σ) / m_{n-1}(τ)` at top degree `n`. -/
def topDiagPotential (S : WeightedFlagComplex V n)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) : ℝ :=
  ∑ τ ∈ codimOneFaces S.hn σ, S.weightOnUnoriented σ / S.weightOnUnoriented τ

theorem topDiagPotential_def (S : WeightedFlagComplex V n)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    topDiagPotential S σ =
      ∑ τ ∈ codimOneFaces S.hn σ, S.weightOnUnoriented σ / S.weightOnUnoriented τ := by rfl

theorem topDiagPotential_nonneg (S : WeightedFlagComplex V n)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) : 0 ≤ topDiagPotential S σ :=
  Finset.sum_nonneg fun τ _ ↦ div_nonneg (S.weightOnUnoriented_pos le_rfl σ).le
    (S.weightOnUnoriented_pos (Nat.sub_le n 1) τ).le

theorem topDiagPotential_pos (S : WeightedFlagComplex V n)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) : 0 < topDiagPotential S σ :=
  Finset.sum_pos (fun τ _ ↦ div_pos (S.weightOnUnoriented_pos le_rfl σ)
    (S.weightOnUnoriented_pos (Nat.sub_le n 1) τ))
    (Finset.card_pos.mp (by rw [card_codimOneFaces]; omega))

@[simp] theorem abs_topDiagPotential (S : WeightedFlagComplex V n)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    |topDiagPotential S σ| = topDiagPotential S σ :=
  abs_of_nonneg (topDiagPotential_nonneg S σ)

/-- Local finiteness of `G` implies local finiteness of `lineComplex G n`. -/
theorem finite_neighborSet_lineComplex {G : SimpleGraph V} (hn : 1 ≤ n)
    (hlf : ∀ x : V, (G.neighborSet x).Finite) (σ : UnorientedSimplex G n) :
    ((lineComplex G n).neighborSet σ).Finite := by
  classical
  let W : Set V := (σ.1 : Set V) ∪ ⋃ u ∈ (σ.1 : Set V), G.neighborSet u
  have hW : W.Finite := σ.1.finite_toSet.union (σ.1.finite_toSet.biUnion fun u _ ↦ hlf u)
  have himg : (Subtype.val '' (lineComplex G n).neighborSet σ).Finite := by
    refine hW.toFinset.powerset.finite_toSet.subset ?_
    rintro s ⟨σ', hσ', rfl⟩; rw [Finset.mem_coe, Finset.mem_powerset]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp ((lineComplex_adj_iff.mp hσ').2.symm ▸ (by omega : 0 < n))
    rcases Finset.mem_inter.mp hu with ⟨hu₁, hu₂⟩
    intro w hw; rw [Set.Finite.mem_toFinset]
    exact if hwu : w = u then Or.inl (hwu ▸ hu₁)
      else Or.inr (Set.mem_biUnion hu₁ (σ'.2.2 hu₂ hw (Ne.symm hwu)))
  exact himg.of_finite_image fun _ _ _ _ h ↦ Subtype.ext h

theorem summable_topWeightedKernel_of_isLocallyFinite (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    Summable fun σ' ↦ |topWeightedKernel S σ σ'| := by
  classical
  have hfin := finite_neighborSet_lineComplex S.hn hlf σ
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun σ' hσ' ↦ by
    simp [topWeightedKernel_of_not_adj S (fun hadj ↦ hσ' (hfin.mem_toFinset.mpr hadj))]

end KernelAndPotential

/-! ### 2. Reference orientations, `lineComplexUnitary`, and incidence / relative signs -/

noncomputable section UnitaryAndSigns

variable {V : Type*} {n : ℕ}

/-- Arbitrary chosen reference orientation `σ_ref` of each unoriented `k`-simplex. -/
def defaultRefRep (G : SimpleGraph V) (k : ℕ) (s : UnorientedSimplex G k) : OrderedClique G k :=
  (OrderedClique.toUnoriented_surjective G k s).choose

@[simp] theorem defaultRefRep_toUnoriented (G : SimpleGraph V) (k : ℕ)
    (s : UnorientedSimplex G k) : (defaultRefRep G k s).toUnoriented = s :=
  (OrderedClique.toUnoriented_surjective G k s).choose_spec

theorem refRep_injective {G : SimpleGraph V} {k : ℕ}
    (refRep : UnorientedSimplex G k → OrderedClique G k)
    (href : ∀ s, (refRep s).toUnoriented = s) : Function.Injective refRep :=
  fun s t h ↦ by rw [← href s, ← href t, h]

private lemma norm_unit_int_cast_top (z : ℤˣ) : ‖((z : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

private lemma unit_int_cast_mul_self (z : ℤˣ) : ((z : ℤ) : ℂ) * ((z : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

private lemma signLpEquiv_mem {ι : Type*} (ε : ι → ℤˣ) (f : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun i ↦ ((ε i : ℤ) : ℂ) * f i) 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp f.2).congr fun i ↦ by
      rw [norm_mul, norm_unit_int_cast_top, one_mul]

private def signLpEquiv {ι : Type*} (ε : ι → ℤˣ) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun i ↦ ((ε i : ℤ) : ℂ) * f i, signLpEquiv_mem ε f⟩
  invFun f := ⟨fun i ↦ ((ε i : ℤ) : ℂ) * f i, signLpEquiv_mem ε f⟩
  left_inv f := by
    ext i; change ((ε i : ℤ) : ℂ) * (((ε i : ℤ) : ℂ) * f i) = f i
    rw [← mul_assoc, unit_int_cast_mul_self, one_mul]
  right_inv f := by
    ext i; change ((ε i : ℤ) : ℂ) * (((ε i : ℤ) : ℂ) * f i) = f i
    rw [← mul_assoc, unit_int_cast_mul_self, one_mul]
  map_add' f g := by ext i; exact mul_add _ (f i) (g i)
  map_smul' c f := by ext i; exact mul_left_comm _ c (f i)
  norm_map' f := by
    let out : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun i ↦ ((ε i : ℤ) : ℂ) * f i, signLpEquiv_mem ε f⟩
    change ‖out‖ = ‖f‖
    have h₁ := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) out
    have h₂ := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h₁ h₂
    have hsq : ‖out‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [h₁, h₂]; refine tsum_congr fun i ↦ ?_
      change ‖((ε i : ℤ) : ℂ) * f i‖ ^ 2 = ‖f i‖ ^ 2
      rw [norm_mul, norm_unit_int_cast_top, one_mul]
    nlinarith [norm_nonneg out, norm_nonneg f]

private def unweightedRefAux {G : SimpleGraph V} {k : ℕ}
    (refRep : UnorientedSimplex G k → OrderedClique G k) :
    skewL2Subspace G k ≃ₗᵢ[ℂ] lp (fun _ : UnorientedSimplex G k ↦ ℂ) 2 :=
  let _ : LinearOrder V := @linearOrderOfSTO V WellOrderingRel inferInstance (Classical.decRel _)
  let c₀ : G.Coloring V := SimpleGraph.Coloring.mk id fun hadj ↦ G.ne_of_adj hadj
  (unweightedColorUnitary G c₀ k).trans (signLpEquiv fun s ↦ colorSign (c₀ ∘ (refRep s).1))

private lemma unweightedRefAux_apply {G : SimpleGraph V} {k : ℕ}
    (refRep : UnorientedSimplex G k → OrderedClique G k)
    (href : ∀ s, (refRep s).toUnoriented = s) (u : skewL2Subspace G k)
    (s : UnorientedSimplex G k) :
    unweightedRefAux refRep u s = unweightedToCochain u (refRep s) := by
  let _ : LinearOrder V := @linearOrderOfSTO V WellOrderingRel inferInstance (Classical.decRel _)
  let c₀ : G.Coloring V := SimpleGraph.Coloring.mk id fun hadj ↦ G.ne_of_adj hadj
  change ((colorSign (c₀ ∘ (refRep s).1) : ℤ) : ℂ) *
    unweightedToCochain u (canonRep c₀ s) = unweightedToCochain u (refRep s)
  have h := isSkewCochain_apply_eq_colorSign_mul_canonRep c₀
    (isSkewCochain_unweightedToCochain u) (refRep s)
  rw [href s] at h; exact h.symm

private lemma unweightedRefUnitary_mem {G : SimpleGraph V} {k : ℕ}
    (refRep : UnorientedSimplex G k → OrderedClique G k)
    (href : ∀ s, (refRep s).toUnoriented = s) (u : skewL2Subspace G k) :
    Memℓp (fun s ↦ unweightedToCochain u (refRep s)) 2 := by
  have heq : (fun s ↦ unweightedToCochain u (refRep s)) =
      (unweightedRefAux refRep u : UnorientedSimplex G k → ℂ) :=
    funext fun s ↦ (unweightedRefAux_apply refRep href u s).symm
  rw [heq]; exact (unweightedRefAux refRep u).2

/-- Unweighted unitary `skewL2Subspace G k ≃ₗᵢ[ℂ] ℓ²(UnorientedSimplex G k)` via `refRep`. -/
def unweightedRefUnitary {G : SimpleGraph V} {k : ℕ}
    (refRep : UnorientedSimplex G k → OrderedClique G k)
    (href : ∀ s, (refRep s).toUnoriented = s) :
    skewL2Subspace G k ≃ₗᵢ[ℂ] lp (fun _ : UnorientedSimplex G k ↦ ℂ) 2 where
  toFun u := ⟨fun s ↦ unweightedToCochain u (refRep s), unweightedRefUnitary_mem refRep href u⟩
  invFun := (unweightedRefAux refRep).symm
  left_inv u := by
    have h : (⟨fun s ↦ unweightedToCochain u (refRep s),
        unweightedRefUnitary_mem refRep href u⟩ :
        lp (fun _ : UnorientedSimplex G k ↦ ℂ) 2) = unweightedRefAux refRep u := by
      ext s; exact (unweightedRefAux_apply refRep href u s).symm
    exact (congrArg (unweightedRefAux refRep).symm h).trans
      ((unweightedRefAux refRep).symm_apply_apply u)
  right_inv g := by
    ext s
    change unweightedToCochain ((unweightedRefAux refRep).symm g) (refRep s) = g s
    rw [← unweightedRefAux_apply refRep href ((unweightedRefAux refRep).symm g) s,
      LinearIsometryEquiv.apply_symm_apply]
  map_add' u v := by
    ext s; change unweightedToCochain (u + v) (refRep s) = _
    simp only [unweightedToCochain_def, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c u := by
    ext s; change unweightedToCochain (c • u) (refRep s) = _
    simp only [unweightedToCochain_def, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring
  norm_map' u := by
    let out : lp (fun _ : UnorientedSimplex G k ↦ ℂ) 2 :=
      ⟨fun s ↦ unweightedToCochain u (refRep s), unweightedRefUnitary_mem refRep href u⟩
    change ‖out‖ = ‖u‖
    have h : out = unweightedRefAux refRep u := by
      ext s; exact (unweightedRefAux_apply refRep href u s).symm
    rw [h, (unweightedRefAux refRep).norm_map]

@[simp] theorem unweightedRefUnitary_apply {G : SimpleGraph V} {k : ℕ}
    (refRep : UnorientedSimplex G k → OrderedClique G k)
    (href : ∀ s, (refRep s).toUnoriented = s) (u : skewL2Subspace G k)
    (s : UnorientedSimplex G k) :
    unweightedRefUnitary refRep href u s = unweightedToCochain u (refRep s) := by rfl

/-- Unitary renormalization `U : ℓ²(m_n) ≃ₗᵢ[ℂ] ℓ²(V̂)` sending `f` to `√(m_n(σ)) f(σ_ref)`. -/
def lineComplexUnitaryOfRef (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) :
    WeightedL2Cochain S n le_rfl ≃ₗᵢ[ℂ]
      lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2 :=
  (unweightedToWeightedEquiv S n le_rfl).symm.trans (unweightedRefUnitary refN hrefN)

@[simp] theorem lineComplexUnitaryOfRef_apply (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (f : WeightedL2Cochain S n le_rfl) (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    lineComplexUnitaryOfRef S refN hrefN f σ =
      (Real.sqrt (S.weightOnUnoriented σ) : ℂ) * f.toCochain (refN σ) := by
  change unweightedRefUnitary refN hrefN ((unweightedToWeightedEquiv S n le_rfl).symm f) σ = _
  rw [unweightedRefUnitary_apply, unweightedToWeightedEquiv_symm_apply, unweightedToCochain_def,
    toSkewLp_apply_eq_sqrt_mul_toCochain]
  have hw : S.weightOnClique (refN σ) = S.weightOnUnoriented σ := by
    simpa [hrefN σ] using (S.weightOnUnoriented_toUnoriented_eq (refN σ)).symm
  have hfac : (Real.sqrt ((n + 1).factorial) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  rw [hw, Real.sqrt_div (S.weightOnUnoriented_pos le_rfl σ).le, Complex.ofReal_div]
  field_simp [hfac]

@[simp] theorem lineComplexUnitaryOfRef_symm_toCochain_ref (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (g : lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    ((lineComplexUnitaryOfRef S refN hrefN).symm g).toCochain (refN σ) =
      g σ / (Real.sqrt (S.weightOnUnoriented σ) : ℂ) := by
  have hpos : (Real.sqrt (S.weightOnUnoriented σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (S.weightOnUnoriented_pos le_rfl σ)).ne'
  have happ := lineComplexUnitaryOfRef_apply S refN hrefN
    ((lineComplexUnitaryOfRef S refN hrefN).symm g) σ
  rw [LinearIsometryEquiv.apply_symm_apply] at happ
  exact eq_div_of_mul_eq hpos (by linear_combination -happ)

/-- Compatibility between `lineComplexUnitaryOfRef` at `canonRep c` and `colorUnitary`. -/
theorem lineComplexUnitaryOfRef_canonRep_eq {C : Type*} [LinearOrder C]
    (S : WeightedFlagComplex V n) (c : S.graph.toSimpleGraph.Coloring C) :
    lineComplexUnitaryOfRef S (canonRep c) (canonRep_toUnoriented c) =
      (colorUnitary S c n le_rfl).trans (unweightedToCanonicalEquiv S n le_rfl).symm := by
  ext f σ; rw [lineComplexUnitaryOfRef_apply, LinearIsometryEquiv.trans_apply]
  change _ = (colorUnitary S c n le_rfl f).toLp σ
  rw [toLp_apply_eq_sqrt_mul_toCochain, colorUnitary_toCochain]

/-- Default unitary renormalization `U : ℓ²(m_n) ≃ₗᵢ[ℂ] ℓ²(V̂)` using `defaultRefRep`. -/
def lineComplexUnitary (S : WeightedFlagComplex V n) :
    WeightedL2Cochain S n le_rfl ≃ₗᵢ[ℂ]
      lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph n ↦ ℂ) 2 :=
  lineComplexUnitaryOfRef S (defaultRefRep S.graph.toSimpleGraph n)
    (defaultRefRep_toUnoriented S.graph.toSimpleGraph n)

theorem lineComplexUnitary_def (S : WeightedFlagComplex V n) :
    lineComplexUnitary S =
      lineComplexUnitaryOfRef S (defaultRefRep S.graph.toSimpleGraph n)
        (defaultRefRep_toUnoriented S.graph.toSimpleGraph n) := by rfl

@[simp] theorem lineComplexUnitary_apply (S : WeightedFlagComplex V n)
    (f : WeightedL2Cochain S n le_rfl) (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    lineComplexUnitary S f σ =
      (Real.sqrt (S.weightOnUnoriented σ) : ℂ) *
        f.toCochain (defaultRefRep S.graph.toSimpleGraph n σ) :=
  lineComplexUnitaryOfRef_apply S _ _ f σ

/-- Unique face index `i : Fin (m + 2)` of `x` omitting the single vertex outside `τ`. -/
theorem existsUnique_face_toUnoriented_eq {G : SimpleGraph V} {m : ℕ}
    (x : OrderedClique G (m + 1)) (τ : UnorientedSimplex G m)
    (hsub : τ.1 ⊆ x.toUnoriented.1) :
    ∃! i : Fin (m + 2), (x.face i).toUnoriented = τ := by
  classical
  obtain ⟨v, hvx, hvτ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [τ.2.1, x.toUnoriented.2.1]; omega : τ.1.card < x.toUnoriented.1.card)
  obtain ⟨i, rfl⟩ := x.mem_toUnoriented_iff.mp hvx
  refine ⟨i, Subtype.ext (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
    (by rw [τ.2.1, (x.face i).toUnoriented.2.1])), fun j hj ↦ ?_⟩
  · rcases (x.face i).mem_toUnoriented_iff.mp hw with ⟨a, rfl⟩
    rw [OrderedClique.face_apply]; by_contra hwτ
    have hcard := Finset.card_le_card
      (s := Insert.insert (x.1 i) (Insert.insert (x.1 (i.succAbove a)) τ.1))
      (Finset.insert_subset_iff.mpr ⟨x.apply_mem_toUnoriented i,
        Finset.insert_subset_iff.mpr ⟨x.apply_mem_toUnoriented _, hsub⟩⟩)
    rw [Finset.card_insert_of_notMem (by simp [x.injective.ne (Fin.succAbove_ne i a).symm, hvτ]),
      Finset.card_insert_of_notMem hwτ, τ.2.1, x.toUnoriented.2.1] at hcard; omega
  · by_contra hij
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    exact hvτ (hj ▸ (x.face j).mem_toUnoriented_iff.mpr ⟨a, by simp [ha]⟩)

/-- Incidence sign `θ(y, x) ∈ {±1}` between ordered cliques `y` (degree `m`) and `x` (`m + 1`). -/
def cliqueIncidenceSign {G : SimpleGraph V} {m : ℕ}
    (y : OrderedClique G m) (x : OrderedClique G (m + 1))
    (hsub : y.toUnoriented.1 ⊆ x.toUnoriented.1) : ℤˣ :=
  let i := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose
  let hi := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose_spec.1
  (-1 : ℤˣ) ^ (i : ℕ) * Equiv.Perm.sign ((orderedCliqueFiberEquiv y).symm ⟨x.face i, hi⟩)

theorem cliqueIncidenceSign_eq_of_face_eq_permute {G : SimpleGraph V} {m : ℕ}
    (y : OrderedClique G m) (x : OrderedClique G (m + 1))
    (hsub : y.toUnoriented.1 ⊆ x.toUnoriented.1)
    {i : Fin (m + 2)} {π : Equiv.Perm (Fin (m + 1))} (hface : x.face i = y.permute π) :
    cliqueIncidenceSign y x hsub = (-1 : ℤˣ) ^ (i : ℕ) * Equiv.Perm.sign π := by
  let j := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose
  let hj := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose_spec.1
  have hj_eq : j = i := ((existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose_spec.2
    i (by dsimp only; rw [hface, OrderedClique.toUnoriented_permute])).symm
  change
    (-1 : ℤˣ) ^ (j : ℕ) * Equiv.Perm.sign ((orderedCliqueFiberEquiv y).symm ⟨x.face j, hj⟩) = _
  have hπ : (orderedCliqueFiberEquiv y).symm ⟨x.face j, hj⟩ = π :=
    ((orderedCliqueFiberEquiv y).symm_apply_eq).mpr <| Subtype.ext <| by
      dsimp only [orderedCliqueFiberEquiv_apply_coe]; rw [hj_eq, hface]
  rw [hπ, hj_eq]

theorem coboundary_skewIndicator_eq_cliqueIncidenceSign {G : SimpleGraph V} {m : ℕ}
    (y : OrderedClique G m) (x : OrderedClique G (m + 1))
    (hsub : y.toUnoriented.1 ⊆ x.toUnoriented.1) :
    coboundary G m (skewIndicator G m y) x = ((cliqueIncidenceSign y x hsub : ℤ) : ℂ) := by
  classical
  let i := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose
  have hi := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose_spec.1
  have huniq := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose_spec.2
  let π := (orderedCliqueFiberEquiv y).symm ⟨x.face i, hi⟩
  have hface : x.face i = y.permute π := (congr_arg Subtype.val
    ((orderedCliqueFiberEquiv y).apply_symm_apply ⟨x.face i, hi⟩)).symm
  rw [coboundary_def, Finset.sum_eq_single i]
  · rw [hface, isSkewCochain_def G m _ |>.mp (isSkewCochain_skewIndicator y) y π,
      skewIndicator_self, mul_one, cliqueIncidenceSign_eq_of_face_eq_permute y x hsub hface,
      Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val]; simp
  · intro j _ hji
    have hne : (x.face j).toUnoriented ≠ y.toUnoriented := fun h ↦ hji (huniq j h)
    have hzero : skewIndicator G m y (x.face j) = 0 := by
      rw [skewIndicator_def]
      exact Finset.sum_eq_zero fun ρ _ ↦ ite_eq_right_iff.mpr fun hρ ↦
        (hne (by rw [hρ, OrderedClique.toUnoriented_permute])).elim
    simp [hzero]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

theorem cliqueIncidenceSign_permute_right {G : SimpleGraph V} {m : ℕ}
    (y : OrderedClique G m) (x : OrderedClique G (m + 1))
    (ρ : Equiv.Perm (Fin (m + 2))) (hsub : y.toUnoriented.1 ⊆ x.toUnoriented.1) :
    cliqueIncidenceSign y (x.permute ρ) (by rwa [OrderedClique.toUnoriented_permute]) =
      Equiv.Perm.sign ρ * cliqueIncidenceSign y x hsub := by
  have hskew := isSkewCochain_def G (m + 1) _ |>.mp
    (isSkewCochain_coboundary (isSkewCochain_skewIndicator y)) x ρ
  rw [coboundary_skewIndicator_eq_cliqueIncidenceSign y (x.permute ρ)
      (by rwa [OrderedClique.toUnoriented_permute]),
    coboundary_skewIndicator_eq_cliqueIncidenceSign y x hsub,
    ← Int.cast_mul, ← Units.val_mul] at hskew
  exact Units.ext (Int.cast_injective hskew)

theorem cliqueIncidenceSign_permute_left {G : SimpleGraph V} {m : ℕ}
    (y : OrderedClique G m) (x : OrderedClique G (m + 1))
    (σ : Equiv.Perm (Fin (m + 1))) (hsub : y.toUnoriented.1 ⊆ x.toUnoriented.1) :
    cliqueIncidenceSign (y.permute σ) x (by rwa [OrderedClique.toUnoriented_permute]) =
      Equiv.Perm.sign σ * cliqueIncidenceSign y x hsub := by
  let i := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose
  have hi := (existsUnique_face_toUnoriented_eq x y.toUnoriented hsub).choose_spec.1
  let π := (orderedCliqueFiberEquiv y).symm ⟨x.face i, hi⟩
  have hface : x.face i = y.permute π := (congr_arg Subtype.val
    ((orderedCliqueFiberEquiv y).apply_symm_apply ⟨x.face i, hi⟩)).symm
  have hface' : x.face i = (y.permute σ).permute (σ⁻¹ * π) := by
    rw [OrderedClique.permute_permute, mul_inv_cancel_left, hface]
  rw [cliqueIncidenceSign_eq_of_face_eq_permute (y.permute σ) x _ hface',
    cliqueIncidenceSign_eq_of_face_eq_permute y x hsub hface,
    map_mul, map_inv, Int.units_inv_eq_self]; ac_rfl

/-- Incidence sign `θ(τ, σ) ∈ {±1}` in a pair of reference bases `(refSub, refTop)`. -/
def incidenceSignOfRef {G : SimpleGraph V} (hn : 1 ≤ n)
    (refSub : UnorientedSimplex G (n - 1) → OrderedClique G (n - 1))
    (hrefSub : ∀ τ, (refSub τ).toUnoriented = τ)
    (refTop : UnorientedSimplex G n → OrderedClique G n)
    (hrefTop : ∀ σ, (refTop σ).toUnoriented = σ)
    (τ : UnorientedSimplex G (n - 1)) (σ : UnorientedSimplex G n)
    (hτσ : τ.1 ⊆ σ.1) : ℤˣ :=
  match n, hn, refSub, hrefSub, refTop, hrefTop, τ, σ, hτσ with
  | _ + 1, _, refSub, hrefSub, refTop, hrefTop, τ, σ, hτσ =>
    cliqueIncidenceSign (refSub τ) (refTop σ) (by rwa [hrefSub τ, hrefTop σ])

@[simp] theorem incidenceSignOfRef_succ {G : SimpleGraph V} {m : ℕ} (hn : 1 ≤ m + 1)
    (refSub : UnorientedSimplex G m → OrderedClique G m)
    (hrefSub : ∀ τ, (refSub τ).toUnoriented = τ)
    (refTop : UnorientedSimplex G (m + 1) → OrderedClique G (m + 1))
    (hrefTop : ∀ σ, (refTop σ).toUnoriented = σ)
    (τ : UnorientedSimplex G m) (σ : UnorientedSimplex G (m + 1))
    (hτσ : τ.1 ⊆ σ.1) :
    incidenceSignOfRef hn refSub hrefSub refTop hrefTop τ σ hτσ =
      cliqueIncidenceSign (refSub τ) (refTop σ) (by rwa [hrefSub τ, hrefTop σ]) := by rfl

theorem incidenceSignOfRef_congr_face {G : SimpleGraph V} (hn : 1 ≤ n)
    (refSub : UnorientedSimplex G (n - 1) → OrderedClique G (n - 1))
    (hrefSub : ∀ τ, (refSub τ).toUnoriented = τ)
    (refTop : UnorientedSimplex G n → OrderedClique G n)
    (hrefTop : ∀ σ, (refTop σ).toUnoriented = σ)
    {τ₁ τ₂ : UnorientedSimplex G (n - 1)} (hτ : τ₁ = τ₂)
    (σ : UnorientedSimplex G n) (h₁ : τ₁.1 ⊆ σ.1) (h₂ : τ₂.1 ⊆ σ.1) :
    incidenceSignOfRef hn refSub hrefSub refTop hrefTop τ₁ σ h₁ =
      incidenceSignOfRef hn refSub hrefSub refTop hrefTop τ₂ σ h₂ := by subst hτ; rfl

/-- Relative orientation sign `η(σ, σ') ∈ {±1}` attached to a reference section `refN`. -/
def orientationSignOfRef {G : SimpleGraph V} (hn : 1 ≤ n)
    (refN : UnorientedSimplex G n → OrderedClique G n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (σ σ' : UnorientedSimplex G n) : ℤˣ :=
  let _ := Classical.propDecidable ((lineComplex G n).Adj σ σ')
  if hadj : (lineComplex G n).Adj σ σ' then
    let τ := lineComplexCommonFace hn hadj
    incidenceSignOfRef hn (defaultRefRep G (n - 1)) (defaultRefRep_toUnoriented G (n - 1))
      refN hrefN τ σ (lineComplexCommonFace_subset_left hn hadj) *
    incidenceSignOfRef hn (defaultRefRep G (n - 1)) (defaultRefRep_toUnoriented G (n - 1))
      refN hrefN τ σ' (lineComplexCommonFace_subset_right hn hadj)
  else 1

theorem orientationSignOfRef_of_not_adj {G : SimpleGraph V} (hn : 1 ≤ n)
    (refN : UnorientedSimplex G n → OrderedClique G n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    {σ σ' : UnorientedSimplex G n} (hnadj : ¬ (lineComplex G n).Adj σ σ') :
    orientationSignOfRef hn refN hrefN σ σ' = 1 := by
  unfold orientationSignOfRef; split_ifs; rfl

/-- For adjacent `σ ~ σ'`, `η(σ, σ') = θ(τ, σ) θ(τ, σ')` independently of `refSub`. -/
theorem orientationSignOfRef_of_adj {G : SimpleGraph V} (hn : 1 ≤ n)
    (refSub : UnorientedSimplex G (n - 1) → OrderedClique G (n - 1))
    (hrefSub : ∀ τ, (refSub τ).toUnoriented = τ)
    (refN : UnorientedSimplex G n → OrderedClique G n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    {σ σ' : UnorientedSimplex G n} (hadj : (lineComplex G n).Adj σ σ') :
    orientationSignOfRef hn refN hrefN σ σ' =
      incidenceSignOfRef hn refSub hrefSub refN hrefN (lineComplexCommonFace hn hadj) σ
        (lineComplexCommonFace_subset_left hn hadj) *
      incidenceSignOfRef hn refSub hrefSub refN hrefN (lineComplexCommonFace hn hadj) σ'
        (lineComplexCommonFace_subset_right hn hadj) := by
  rcases n with _ | m
  · cases Nat.not_succ_le_zero 0 hn
  · let τ : UnorientedSimplex G m := lineComplexCommonFace hn hadj
    have hadj_def : orientationSignOfRef hn refN hrefN σ σ' =
        incidenceSignOfRef hn (defaultRefRep G m) (defaultRefRep_toUnoriented G m)
          refN hrefN τ σ (lineComplexCommonFace_subset_left hn hadj) *
        incidenceSignOfRef hn (defaultRefRep G m) (defaultRefRep_toUnoriented G m)
          refN hrefN τ σ' (lineComplexCommonFace_subset_right hn hadj) := by
      unfold orientationSignOfRef; split_ifs; rfl
    rw [hadj_def]
    obtain ⟨π, hπ⟩ := OrderedClique.toUnoriented_eq_iff_exists_perm.mp
      (by rw [hrefSub, defaultRefRep_toUnoriented] :
        (refSub τ).toUnoriented = (defaultRefRep G m τ).toUnoriented)
    simp only [incidenceSignOfRef_succ]
    have hcongr : ∀ {x : OrderedClique G (m + 1)} (y₁ y₂ : OrderedClique G m) (_ : y₁ = y₂)
        (hs₁ : y₁.toUnoriented.1 ⊆ x.toUnoriented.1)
        (hs₂ : y₂.toUnoriented.1 ⊆ x.toUnoriented.1),
        cliqueIncidenceSign y₁ x hs₁ = cliqueIncidenceSign y₂ x hs₂ := by
      rintro _ _ _ rfl _ _; rfl
    have h₁ := (hcongr (refSub τ) ((defaultRefRep G m τ).permute π) hπ
      (by rw [hrefSub, hrefN]; exact lineComplexCommonFace_subset_left hn hadj)
      (by rw [OrderedClique.toUnoriented_permute, defaultRefRep_toUnoriented, hrefN]
          exact lineComplexCommonFace_subset_left hn hadj)).trans
      (cliqueIncidenceSign_permute_left (defaultRefRep G m τ) (refN σ) π
        (by
          rw [defaultRefRep_toUnoriented, hrefN]
          exact lineComplexCommonFace_subset_left hn hadj))
    have h₂ := (hcongr (refSub τ) ((defaultRefRep G m τ).permute π) hπ
      (by rw [hrefSub, hrefN]; exact lineComplexCommonFace_subset_right hn hadj)
      (by rw [OrderedClique.toUnoriented_permute, defaultRefRep_toUnoriented, hrefN]
          exact lineComplexCommonFace_subset_right hn hadj)).trans
      (cliqueIncidenceSign_permute_left (defaultRefRep G m τ) (refN σ') π
        (by
          rw [defaultRefRep_toUnoriented, hrefN]
          exact lineComplexCommonFace_subset_right hn hadj))
    rw [h₁, h₂]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]

theorem orientationSignOfRef_symm {G : SimpleGraph V} (hn : 1 ≤ n)
    (refN : UnorientedSimplex G n → OrderedClique G n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) (σ σ' : UnorientedSimplex G n) :
    orientationSignOfRef hn refN hrefN σ σ' = orientationSignOfRef hn refN hrefN σ' σ := by
  by_cases hadj : (lineComplex G n).Adj σ σ'
  · rw [orientationSignOfRef_of_adj hn (defaultRefRep G (n - 1))
      (defaultRefRep_toUnoriented G (n - 1)) refN hrefN hadj,
      orientationSignOfRef_of_adj hn (defaultRefRep G (n - 1))
      (defaultRefRep_toUnoriented G (n - 1)) refN hrefN hadj.symm,
      incidenceSignOfRef_congr_face hn _ _ refN hrefN (lineComplexCommonFace_symm hn hadj),
      incidenceSignOfRef_congr_face hn _ _ refN hrefN (lineComplexCommonFace_symm hn hadj),
      mul_comm]
  · rw [orientationSignOfRef_of_not_adj hn refN hrefN hadj,
      orientationSignOfRef_of_not_adj hn refN hrefN (fun h ↦ hadj h.symm)]

@[simp] theorem abs_orientationSignOfRef {G : SimpleGraph V} (hn : 1 ≤ n)
    (refN : UnorientedSimplex G n → OrderedClique G n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) (σ σ' : UnorientedSimplex G n) :
    |((orientationSignOfRef hn refN hrefN σ σ' : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (orientationSignOfRef hn refN hrefN σ σ') with h | h <;> simp [h]

/-- Switching sign `s(σ) ∈ {±1}` carrying `ref₁ σ` to `ref₂ σ` (`ref₂ σ = (ref₁ σ).permute π`). -/
def refSwitchingSign {G : SimpleGraph V} {k : ℕ}
    (ref₁ : UnorientedSimplex G k → OrderedClique G k) (href₁ : ∀ σ, (ref₁ σ).toUnoriented = σ)
    (ref₂ : UnorientedSimplex G k → OrderedClique G k) (href₂ : ∀ σ, (ref₂ σ).toUnoriented = σ)
    (σ : UnorientedSimplex G k) : ℤˣ :=
  Equiv.Perm.sign
    ((orderedCliqueFiberEquiv (ref₁ σ)).symm ⟨ref₂ σ, (href₂ σ).trans (href₁ σ).symm⟩)

theorem isSkewCochain_apply_refSwitchingSign {G : SimpleGraph V} {k : ℕ}
    (ref₁ : UnorientedSimplex G k → OrderedClique G k) (href₁ : ∀ σ, (ref₁ σ).toUnoriented = σ)
    (ref₂ : UnorientedSimplex G k → OrderedClique G k) (href₂ : ∀ σ, (ref₂ σ).toUnoriented = σ)
    {f : OrderedClique G k → ℂ} (hf : IsSkewCochain G k f) (σ : UnorientedSimplex G k) :
    f (ref₂ σ) = ((refSwitchingSign ref₁ href₁ ref₂ href₂ σ : ℤ) : ℂ) * f (ref₁ σ) := by
  let el : { y : OrderedClique G k // y.toUnoriented = (ref₁ σ).toUnoriented } :=
    ⟨ref₂ σ, (href₂ σ).trans (href₁ σ).symm⟩
  let π := (orderedCliqueFiberEquiv (ref₁ σ)).symm el
  have hπ : ref₂ σ = (ref₁ σ).permute π :=
    (congr_arg Subtype.val ((orderedCliqueFiberEquiv (ref₁ σ)).apply_symm_apply el)).symm
  conv_lhs => rw [hπ]
  exact isSkewCochain_def G k f |>.mp hf (ref₁ σ) π

/-- Changing reference orientations multiplies `η(σ, σ')` by the switching `s(σ) s(σ')` on edges. -/
theorem orientationSignOfRef_switching {G : SimpleGraph V} (hn : 1 ≤ n)
    (ref₁ : UnorientedSimplex G n → OrderedClique G n) (href₁ : ∀ σ, (ref₁ σ).toUnoriented = σ)
    (ref₂ : UnorientedSimplex G n → OrderedClique G n) (href₂ : ∀ σ, (ref₂ σ).toUnoriented = σ)
    {σ σ' : UnorientedSimplex G n} (hadj : (lineComplex G n).Adj σ σ') :
    orientationSignOfRef hn ref₂ href₂ σ σ' =
      refSwitchingSign ref₁ href₁ ref₂ href₂ σ *
        orientationSignOfRef hn ref₁ href₁ σ σ' *
        refSwitchingSign ref₁ href₁ ref₂ href₂ σ' := by
  rcases n with _ | m
  · cases Nat.not_succ_le_zero 0 hn
  · rw [orientationSignOfRef_of_adj hn (defaultRefRep G m)
      (defaultRefRep_toUnoriented G m) ref₂ href₂ hadj,
      orientationSignOfRef_of_adj hn (defaultRefRep G m)
      (defaultRefRep_toUnoriented G m) ref₁ href₁ hadj]
    simp only [incidenceSignOfRef_succ]
    let y₀ := defaultRefRep G m (lineComplexCommonFace hn hadj)
    let el₁ : { y : OrderedClique G (m + 1) // y.toUnoriented = (ref₁ σ).toUnoriented } :=
      ⟨ref₂ σ, (href₂ σ).trans (href₁ σ).symm⟩
    let el₂ : { y : OrderedClique G (m + 1) // y.toUnoriented = (ref₁ σ').toUnoriented } :=
      ⟨ref₂ σ', (href₂ σ').trans (href₁ σ').symm⟩
    let π₁ := (orderedCliqueFiberEquiv (ref₁ σ)).symm el₁
    let π₂ := (orderedCliqueFiberEquiv (ref₁ σ')).symm el₂
    have hπ₁ : ref₂ σ = (ref₁ σ).permute π₁ :=
      (congr_arg Subtype.val ((orderedCliqueFiberEquiv (ref₁ σ)).apply_symm_apply el₁)).symm
    have hπ₂ : ref₂ σ' = (ref₁ σ').permute π₂ :=
      (congr_arg Subtype.val ((orderedCliqueFiberEquiv (ref₁ σ')).apply_symm_apply el₂)).symm
    have hcongr : ∀ (y : OrderedClique G m) (x₁ x₂ : OrderedClique G (m + 1)) (_ : x₁ = x₂)
        (hs₁ : y.toUnoriented.1 ⊆ x₁.toUnoriented.1)
        (hs₂ : y.toUnoriented.1 ⊆ x₂.toUnoriented.1),
        cliqueIncidenceSign y x₁ hs₁ = cliqueIncidenceSign y x₂ hs₂ := by
      rintro _ _ _ rfl _ _; rfl
    have hs₁ : y₀.toUnoriented.1 ⊆ (ref₁ σ).toUnoriented.1 := by
      rw [defaultRefRep_toUnoriented, href₁]; exact lineComplexCommonFace_subset_left hn hadj
    have hs₂ : y₀.toUnoriented.1 ⊆ (ref₁ σ').toUnoriented.1 := by
      rw [defaultRefRep_toUnoriented, href₁]; exact lineComplexCommonFace_subset_right hn hadj
    have heq₁ := (hcongr y₀ (ref₂ σ) ((ref₁ σ).permute π₁) hπ₁
      (by rw [defaultRefRep_toUnoriented, href₂]
          exact lineComplexCommonFace_subset_left hn hadj)
      (by rwa [OrderedClique.toUnoriented_permute])).trans
      (cliqueIncidenceSign_permute_right y₀ (ref₁ σ) π₁ hs₁)
    have heq₂ := (hcongr y₀ (ref₂ σ') ((ref₁ σ').permute π₂) hπ₂
      (by rw [defaultRefRep_toUnoriented, href₂]
          exact lineComplexCommonFace_subset_right hn hadj)
      (by rwa [OrderedClique.toUnoriented_permute])).trans
      (cliqueIncidenceSign_permute_right y₀ (ref₁ σ') π₂ hs₂)
    rw [heq₁, heq₂]; change _ = Equiv.Perm.sign π₁ * _ * Equiv.Perm.sign π₂; ac_rfl

/-- Default orientation sign `η(σ, σ') ∈ {±1}` attached to `defaultRefRep`. -/
def topOrientationSign (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) : ℤˣ :=
  orientationSignOfRef S.hn (defaultRefRep S.graph.toSimpleGraph n)
    (defaultRefRep_toUnoriented S.graph.toSimpleGraph n) σ σ'

theorem topOrientationSign_def (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    topOrientationSign S σ σ' =
      orientationSignOfRef S.hn (defaultRefRep S.graph.toSimpleGraph n)
        (defaultRefRep_toUnoriented S.graph.toSimpleGraph n) σ σ' := by rfl

theorem topOrientationSign_symm (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    topOrientationSign S σ σ' = topOrientationSign S σ' σ :=
  orientationSignOfRef_symm S.hn _ _ σ σ'

/-- Signed symmetric kernel `w_η(σ, σ') = η(σ, σ') w(σ, σ')` on the line-complex. -/
def topSignedKernelOfRef (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) : ℝ :=
  ((orientationSignOfRef S.hn refN hrefN σ σ' : ℤ) : ℝ) * topWeightedKernel S σ σ'

theorem topSignedKernelOfRef_def (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    topSignedKernelOfRef S refN hrefN σ σ' =
      ((orientationSignOfRef S.hn refN hrefN σ σ' : ℤ) : ℝ) * topWeightedKernel S σ σ' := by rfl

theorem topSignedKernelOfRef_symm (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    topSignedKernelOfRef S refN hrefN σ σ' = topSignedKernelOfRef S refN hrefN σ' σ := by
  rw [topSignedKernelOfRef_def, topSignedKernelOfRef_def,
    orientationSignOfRef_symm, topWeightedKernel_symm]

@[simp] theorem abs_topSignedKernelOfRef (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    |topSignedKernelOfRef S refN hrefN σ σ'| = topWeightedKernel S σ σ' := by
  rw [topSignedKernelOfRef_def, abs_mul, abs_orientationSignOfRef, one_mul, abs_topWeightedKernel]

@[simp] theorem schurDegree_topSignedKernelOfRef (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ)
    (σ : UnorientedSimplex S.graph.toSimpleGraph n) :
    schurDegree (topSignedKernelOfRef S refN hrefN) σ = schurDegree (topWeightedKernel S) σ := by
  simp only [schurDegree_def, abs_topSignedKernelOfRef, abs_topWeightedKernel]

@[simp] theorem schurDegreeSup_topSignedKernelOfRef (S : WeightedFlagComplex V n)
    (refN : UnorientedSimplex S.graph.toSimpleGraph n → OrderedClique S.graph.toSimpleGraph n)
    (hrefN : ∀ σ, (refN σ).toUnoriented = σ) :
    schurDegreeSup (topSignedKernelOfRef S refN hrefN) =
      schurDegreeSup (topWeightedKernel S) := by
  rw [schurDegreeSup_def, schurDegreeSup_def]; congr 1; ext r; simp

/-- Default signed kernel `w_η` attached to `defaultRefRep`. -/
def topSignedKernel (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) : ℝ :=
  topSignedKernelOfRef S (defaultRefRep S.graph.toSimpleGraph n)
    (defaultRefRep_toUnoriented S.graph.toSimpleGraph n) σ σ'

theorem topSignedKernel_def (S : WeightedFlagComplex V n)
    (σ σ' : UnorientedSimplex S.graph.toSimpleGraph n) :
    topSignedKernel S σ σ' =
      ((topOrientationSign S σ σ' : ℤ) : ℝ) * topWeightedKernel S σ σ' := by rfl

private lemma exists_notMem_canonRep {G : SimpleGraph V} {C : Type*} [LinearOrder C]
    (c : G.Coloring C) {σ σ' : UnorientedSimplex G n}
    (hadj : (lineComplex G n).Adj σ σ') : ∃ i : Fin (n + 1), (canonRep c σ).1 i ∉ σ'.1 := by
  classical
  by_contra hall; push Not at hall
  refine (lineComplex_adj_iff.mp hadj).1 <| Subtype.ext <|
    Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) (by rw [σ.2.1, σ'.2.1])
  rw [← canonRep_toUnoriented c σ] at hv
  rcases (canonRep c σ).mem_toUnoriented_iff.mp hv with ⟨i, rfl⟩; exact hall i

/-- Color rank `i ∈ Fin (n + 1)` in `canonRep c σ` of the unique vertex of `σ` not in `σ'`. -/
def unsharedColorRank {G : SimpleGraph V} {C : Type*} [LinearOrder C]
    (c : G.Coloring C) {σ σ' : UnorientedSimplex G n}
    (hadj : (lineComplex G n).Adj σ σ') : Fin (n + 1) :=
  (exists_notMem_canonRep c hadj).choose

theorem unsharedColorRank_notMem {G : SimpleGraph V} {C : Type*} [LinearOrder C]
    (c : G.Coloring C) {σ σ' : UnorientedSimplex G n}
    (hadj : (lineComplex G n).Adj σ σ') :
    (canonRep c σ).1 (unsharedColorRank c hadj) ∉ σ'.1 :=
  (exists_notMem_canonRep c hadj).choose_spec

theorem eq_unsharedColorRank_iff {G : SimpleGraph V} {C : Type*} [LinearOrder C]
    (c : G.Coloring C) {σ σ' : UnorientedSimplex G n}
    (hadj : (lineComplex G n).Adj σ σ') {i : Fin (n + 1)} :
    i = unsharedColorRank c hadj ↔ (canonRep c σ).1 i ∉ σ'.1 := by
  classical
  refine ⟨fun h ↦ h ▸ unsharedColorRank_notMem c hadj, fun hi ↦ ?_⟩
  by_contra hne
  let j := unsharedColorRank c hadj
  have hj : (canonRep c σ).1 j ∉ σ'.1 := unsharedColorRank_notMem c hadj
  have hmem : ∀ k : Fin (n + 1), (canonRep c σ).1 k ∈ σ.1 := fun k ↦ by
    have hk := (canonRep c σ).apply_mem_toUnoriented k; rwa [canonRep_toUnoriented c σ] at hk
  have hdisj : Disjoint ({(canonRep c σ).1 i, (canonRep c σ).1 j} :
      Finset V) (σ.1 ∩ σ'.1) := Finset.disjoint_left.mpr fun v hv hinter ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hi (Finset.mem_inter.mp hinter).2
    · exact hj (Finset.mem_inter.mp (Finset.mem_singleton.mp hv' ▸ hinter)).2
  have hcard := Finset.card_le_card (Finset.union_subset
    (Finset.insert_subset_iff.mpr ⟨hmem i, Finset.singleton_subset_iff.mpr (hmem j)⟩)
    (Finset.inter_subset_left (s₁ := σ.1) (s₂ := σ'.1)))
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_pair ((canonRep c σ).injective.ne hne),
    (lineComplex_adj_iff.mp hadj).2, σ.2.1] at hcard; omega

theorem face_canonRep_unsharedColorRank {G : SimpleGraph V} {C : Type*} [LinearOrder C]
    {m : ℕ} (c : G.Coloring C) {σ σ' : UnorientedSimplex G (m + 1)}
    (hadj : (lineComplex G (m + 1)).Adj σ σ') :
    ((canonRep c σ).face (unsharedColorRank c hadj)).toUnoriented =
      lineComplexCommonFace (Nat.succ_pos m) hadj := by
  let i := unsharedColorRank c hadj
  refine eq_lineComplexCommonFace_iff (Nat.succ_pos m) hadj |>.mpr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases ((canonRep c σ).face i).mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
    rw [OrderedClique.face_apply]
    have hm := (canonRep c σ).apply_mem_toUnoriented (i.succAbove a)
    rwa [canonRep_toUnoriented c σ] at hm
  · rcases ((canonRep c σ).face i).mem_toUnoriented_iff.mp hv with ⟨a, rfl⟩
    change (canonRep c σ).1 (i.succAbove a) ∈ σ'.1
    by_contra hnot; exact Fin.succAbove_ne i a ((eq_unsharedColorRank_iff c hadj).mpr hnot)

/-- Closed-form canonical sign `η_can(σ, σ') = (-1)^(i + j)` in terms of `unsharedColorRank`. -/
theorem orientationSignOfRef_canonRep {G : SimpleGraph V} {C : Type*} [LinearOrder C]
    (hn : 1 ≤ n) (c : G.Coloring C) {σ σ' : UnorientedSimplex G n}
    (hadj : (lineComplex G n).Adj σ σ') :
    orientationSignOfRef hn (canonRep c) (canonRep_toUnoriented c) σ σ' =
      (-1 : ℤˣ) ^ ((unsharedColorRank c hadj : ℕ) + (unsharedColorRank c hadj.symm : ℕ)) := by
  rw [orientationSignOfRef_of_adj hn (canonRep c) (canonRep_toUnoriented c)
    (canonRep c) (canonRep_toUnoriented c) hadj]
  rcases n with _ | m
  · cases Nat.not_succ_le_zero 0 hn
  · simp only [incidenceSignOfRef_succ]
    let i := unsharedColorRank c hadj; let j := unsharedColorRank c hadj.symm
    have hfi : (canonRep c σ).face i =
        (canonRep c (lineComplexCommonFace hn hadj)).permute 1 := by
      rw [OrderedClique.permute_one, face_canonRep_eq c σ i,
        face_canonRep_unsharedColorRank c hadj]
    have hfj : (canonRep c σ').face j =
        (canonRep c (lineComplexCommonFace hn hadj)).permute 1 := by
      rw [OrderedClique.permute_one, face_canonRep_eq c σ' j,
        face_canonRep_unsharedColorRank c hadj.symm, lineComplexCommonFace_symm]
    rw [cliqueIncidenceSign_eq_of_face_eq_permute _ _ _ hfi,
      cliqueIncidenceSign_eq_of_face_eq_permute _ _ _ hfj, map_one, mul_one, mul_one, pow_add]

end UnitaryAndSigns

end Papers.arxiv_2510_15546
