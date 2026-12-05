module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Janasz, Izabela Leśniak, "On free
   line arrangements with double, triple and quadruple points", arXiv:2504.05872,
   https://arxiv.org/abs/2504.05872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05872.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incidence Degrees, Deletion Bounds, and Real Obstructions for `arxiv-2504.05872`

Incidence counts along a line, quadruple-point pair packing, one- and two-line deletion Melchior
inequalities, and real projective obstructions (Sylvester–Gallai/Fano and `3 × 3` grid) for
Theorem `\label{classy}` (`source.tex:346-352`).

## Main declarations

* `existsUnique_inter_of_ne`, `eq_of_mem_of_mem_of_ne`, `submodule_eq_span_pair`.
* `linePointCount`, `linePointCount_def`, `sum_linePointCount_eq`, `line_incident_sum_quadruple`.
* `sum_choose_two_linePointCount_four_le`, `exists_line_mem_both_of_sum_choose_two_eq`.
* `exists_unique_triple_point`, `one_line_deletion_melchior_quadruple`,
  `two_line_deletion_melchior_triple`.
* `not_realizable_triple_covered_subarrangement`, `real_grid_two_concurrencies_false`.
-/

public section

namespace Papers.arxiv_2504_05872

open scoped LinearAlgebra.Projectivization
open Projectivization (IsProjectiveLineArrangement pointMultiplicity singularPoints
  concurrencyCount)

/-! ### 1. Basic projective line incidence and subset/erasure utilities -/

section IncidenceBasics

variable {K : Type*} [Field K]

/-- Two distinct projective lines in `ℙ K (Fin 3 → K)` meet in a unique projective point. -/
theorem existsUnique_inter_of_ne {L₁ L₂ : Projectivization.Subspace K (Fin 3 → K)}
    (h₁ : Module.finrank K L₁.submodule = 2) (h₂ : Module.finrank K L₂.submodule = 2)
    (hne : L₁ ≠ L₂) : ∃! p : ℙ K (Fin 3 → K), p ∈ L₁ ∧ p ∈ L₂ := by
  have hlt : L₁.submodule < (L₁ ⊔ L₂).submodule :=
    lt_of_le_of_ne (Projectivization.Subspace.submodule.monotone le_sup_left) fun heq ↦ hne <|
      Projectivization.Subspace.submodule.injective <| (Submodule.eq_of_le_of_finrank_eq
        (heq ▸ Projectivization.Subspace.submodule.monotone le_sup_right)
        (h₂.trans h₁.symm)).symm
  have hgt : 2 < Module.finrank K (L₁ ⊔ L₂).submodule :=
    h₁ ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank K (L₁ ⊔ L₂).submodule ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (L₁ ⊔ L₂).submodule
  have hinf : Module.finrank K (L₁ ⊓ L₂).submodule = 1 := by
    have := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (L₁ ⊓ L₂).submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hinf; omega)
  refine ⟨Projectivization.mk K v hv0,
    (Projectivization.Subspace.mem_submodule_iff (L₁ ⊓ L₂) hv0).mp hv, fun q hq ↦ ?_⟩
  induction q using Projectivization.ind with
  | h w hw =>
    have hspan : K ∙ v = (L₁ ⊓ L₂).submodule := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rw [finrank_span_singleton hv0, hinf])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ (Projectivization.Subspace.mem_submodule_iff (L₁ ⊓ L₂) hw).mpr hq)
    exact (Projectivization.mk_eq_mk_iff' K w v hw hv0).mpr ⟨c, hc⟩

/-- Two projective lines in `ℙ K (Fin 3 → K)` sharing two distinct points coincide. -/
theorem eq_of_mem_of_mem_of_ne {L₁ L₂ : Projectivization.Subspace K (Fin 3 → K)}
    (h₁ : Module.finrank K L₁.submodule = 2) (h₂ : Module.finrank K L₂.submodule = 2)
    {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q)
    (hp₁ : p ∈ L₁) (hq₁ : q ∈ L₁) (hp₂ : p ∈ L₂) (hq₂ : q ∈ L₂) : L₁ = L₂ := by
  by_contra hne; exact hpq ((existsUnique_inter_of_ne h₁ h₂ hne).unique ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩)

/-- Two projective points whose chosen representatives differ by a scalar coincide. -/
theorem mk_eq_of_smul_rep {p q : ℙ K (Fin 3 → K)} {c : K} (h : c • q.rep = p.rep) : p = q := by
  have hm := (Projectivization.mk_eq_mk_iff' K p.rep q.rep p.rep_ne_zero q.rep_ne_zero).mpr ⟨c, h⟩
  rwa [p.mk_rep, q.mk_rep] at hm

/-- The representative vector of a point `p ∈ L` lies in `L.submodule`. -/
theorem rep_mem_submodule {L : Projectivization.Subspace K (Fin 3 → K)} {p : ℙ K (Fin 3 → K)}
    (h : p ∈ L) : p.rep ∈ L.submodule :=
  (Projectivization.Subspace.mem_submodule_iff L p.rep_ne_zero).mpr (by rwa [p.mk_rep])

/-- Representatives of two distinct projective points are linearly independent. -/
theorem linearIndependent_pair_rep {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    LinearIndependent K (![p.rep, q.rep] : Fin 2 → Fin 3 → K) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_two] at hg; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have h1 : g 0 • p.rep = -(g 1 • q.rep) := eq_neg_of_add_eq_zero_left hg
    refine hpq (mk_eq_of_smul_rep (c := -(g 0)⁻¹ * g 1) ?_)
    calc (-(g 0)⁻¹ * g 1) • q.rep = (g 0)⁻¹ • (-(g 1 • q.rep)) := by
          rw [neg_mul, neg_smul, smul_neg, smul_smul]
      _ = p.rep := by rw [← h1, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact (smul_eq_zero.mp hg).resolve_right q.rep_ne_zero
  intro i; fin_cases i <;> assumption

/-- A projective line `L` containing two distinct points `p, q` has underlying `2`-plane
spanned by `p.rep` and `q.rep`. -/
theorem submodule_eq_span_pair {L : Projectivization.Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) {p q : ℙ K (Fin 3 → K)}
    (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) :
    L.submodule = Submodule.span K {p.rep, q.rep} := by
  have hrange : Set.range (![p.rep, q.rep] : Fin 2 → Fin 3 → K) = {p.rep, q.rep} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hdim : Module.finrank K (Submodule.span K {p.rep, q.rep}) = 2 := by
    rw [← hrange, finrank_span_eq_card (linearIndependent_pair_rep hpq), Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.pair_subset (rep_mem_submodule hp) (rep_mem_submodule hq)))
    (hdim.trans hL.symm)).symm

/-- Every subarrangement of a projective line arrangement is a projective line arrangement. -/
theorem isProjectiveLineArrangement_subset {𝒜 ℬ : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (hsub : ℬ ⊆ 𝒜) (h𝒜 : IsProjectiveLineArrangement 𝒜) : IsProjectiveLineArrangement ℬ :=
  (Projectivization.isProjectiveLineArrangement_iff ℬ).mpr fun L hL ↦
    (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜 L (hsub hL)

/-- Point multiplicity is monotone with respect to inclusion of line arrangements. -/
theorem pointMultiplicity_le_of_subset {𝒜 ℬ : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (hsub : ℬ ⊆ 𝒜) (p : ℙ K (Fin 3 → K)) : pointMultiplicity ℬ p ≤ pointMultiplicity 𝒜 p := by
  classical
  rw [Projectivization.pointMultiplicity_def, Projectivization.pointMultiplicity_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- Every subarrangement of a quadruple-bounded arrangement has at most quadruple points. -/
theorem hasAtMostQuadruplePoints_subset {𝒜 ℬ : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (hsub : ℬ ⊆ 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) : HasAtMostQuadruplePoints ℬ :=
  (hasAtMostQuadruplePoints_iff ℬ).mpr fun p ↦
    (pointMultiplicity_le_of_subset hsub p).trans ((hasAtMostQuadruplePoints_iff 𝒜).mp h4 p)

/-- Deleting a line `L ∈ 𝒜` passing through `p` decreases `pointMultiplicity 𝒜 p` by `1`. -/
theorem pointMultiplicity_erase_of_mem [DecidableEq (Projectivization.Subspace K (Fin 3 → K))]
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    {L : Projectivization.Subspace K (Fin 3 → K)} (hL : L ∈ 𝒜) {p : ℙ K (Fin 3 → K)} (hpL : p ∈ L) :
    pointMultiplicity (𝒜.erase L) p = pointMultiplicity 𝒜 p - 1 := by
  classical
  rw [Projectivization.pointMultiplicity_def, Projectivization.pointMultiplicity_def]
  have hfilt : (𝒜.erase L).filter (fun M ↦ p ∈ M) = (𝒜.filter (fun M ↦ p ∈ M)).erase L := by
    ext M; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [hfilt]; exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hL, hpL⟩)

/-- Deleting a line `L` not passing through `p` leaves `pointMultiplicity 𝒜 p` unchanged. -/
theorem pointMultiplicity_erase_of_notMem [DecidableEq (Projectivization.Subspace K (Fin 3 → K))]
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    {L : Projectivization.Subspace K (Fin 3 → K)} {p : ℙ K (Fin 3 → K)} (hpL : p ∉ L) :
    pointMultiplicity (𝒜.erase L) p = pointMultiplicity 𝒜 p := by
  classical
  rw [Projectivization.pointMultiplicity_def, Projectivization.pointMultiplicity_def]
  congr 1; ext M; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hM⟩, hpM⟩ ↦ ⟨hM, hpM⟩, fun ⟨hM, hpM⟩ ↦ ⟨⟨fun h ↦ hpL (h ▸ hpM), hM⟩, hpM⟩⟩

/-- Elementary quadratic identity `2 * r.choose 2 = r * (r - 1)`. -/
theorem two_mul_choose_two (r : ℕ) : 2 * r.choose 2 = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel] at ih ⊢; linarith

/-- Elementary convexity bound `4 * r ≤ 2 * r.choose 2 + 6`. -/
theorem four_mul_le_two_mul_choose_two_add_six (r : ℕ) : 4 * r ≤ 2 * r.choose 2 + 6 := by
  have h := two_mul_choose_two r
  rcases r with _ | _ | _ | r
  · simp
  · simp
  · simp
  · simp only [Nat.add_sub_cancel] at h; nlinarith

/-- Equality characterization in `four_mul_le_two_mul_choose_two_add_six`. -/
theorem four_mul_eq_two_mul_choose_two_add_six_iff (r : ℕ) :
    4 * r = 2 * r.choose 2 + 6 ↔ r = 2 ∨ r = 3 := by
  have h := two_mul_choose_two r
  rcases r with _ | _ | _ | _ | r
  · simp
  · simp
  · simp
  · simp
  · simp only [Nat.add_sub_cancel] at h; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by omega⟩

end IncidenceBasics

/-! ### 2. Incidence counts along a line and quadruple-point pair packing -/

section LinePointCounts

variable {K : Type*} [Field K]

/-- Number `r_k(L)` of singular points of `𝒜` of multiplicity `k` lying on the line `L`. -/
noncomputable def linePointCount (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K)))
    (L : Projectivization.Subspace K (Fin 3 → K)) (k : ℕ) : ℕ := by
  classical exact ((singularPoints 𝒜).filter fun p ↦ p ∈ L ∧ pointMultiplicity 𝒜 p = k).card

/-- Definitional expansion of `linePointCount` with an explicit `DecidablePred` instance. -/
theorem linePointCount_def (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K)))
    (L : Projectivization.Subspace K (Fin 3 → K)) (k : ℕ)
    [DecidablePred fun p : ℙ K (Fin 3 → K) ↦ p ∈ L ∧ pointMultiplicity 𝒜 p = k] :
    linePointCount 𝒜 L k =
      ((singularPoints 𝒜).filter fun p ↦ p ∈ L ∧ pointMultiplicity 𝒜 p = k).card := by
  classical dsimp only [linePointCount]; congr 1; ext p; simp

/-- Double counting of `k`-fold points across all lines of `𝒜`:
`∑ L ∈ 𝒜, linePointCount 𝒜 L k = k * concurrencyCount 𝒜 k`. -/
theorem sum_linePointCount_eq (𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))) (k : ℕ) :
    ∑ L ∈ 𝒜, linePointCount 𝒜 L k = k * concurrencyCount 𝒜 k := by
  classical
  let Pk := (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = k
  have hstep : ∀ L ∈ 𝒜, linePointCount 𝒜 L k = ∑ p ∈ Pk, if p ∈ L then 1 else 0 := fun L _ ↦ by
    rw [linePointCount_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext p; simp only [Pk, Finset.mem_filter]; tauto
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hinner : ∀ p ∈ Pk, (∑ L ∈ 𝒜, if p ∈ L then 1 else 0) = k := fun p hp ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Projectivization.pointMultiplicity_def]
    exact (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm,
    Projectivization.concurrencyCount_def]

/-- Incidence identity along a line `L ∈ 𝒜` in an arrangement with at most quadruple points:
`r₂(L) + 2 * r₃(L) + 3 * r₄(L) = |𝒜| - 1`. -/
theorem line_incident_sum_quadruple
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    {L : Projectivization.Subspace K (Fin 3 → K)} (hL : L ∈ 𝒜) :
    linePointCount 𝒜 L 2 + 2 * linePointCount 𝒜 L 3 + 3 * linePointCount 𝒜 L 4 = 𝒜.card - 1 := by
  classical
  have h𝒜' := (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  have h4' := (hasAtMostQuadruplePoints_iff 𝒜).mp h4
  let SL := (singularPoints 𝒜).filter fun p ↦ p ∈ L
  let interL : Projectivization.Subspace K (Fin 3 → K) → ℙ K (Fin 3 → K) := fun M ↦
    if h : ∃! p : ℙ K (Fin 3 → K), p ∈ L ∧ p ∈ M then h.choose
    else Projectivization.mk K ![1, 0, 0] (fun h0 ↦ by simpa using congr_fun h0 0)
  have hmaps : ∀ M ∈ 𝒜.erase L, interL M ∈ SL := fun M hM ↦ by
    rcases Finset.mem_erase.mp hM with ⟨hML, hM𝒜⟩
    have hu := existsUnique_inter_of_ne (h𝒜' L hL) (h𝒜' M hM𝒜) hML.symm
    have hm : interL M ∈ L ∧ interL M ∈ M := by
      simp only [interL, hu, ↓reduceDIte]; exact hu.choose_spec.1
    exact Finset.mem_filter.mpr ⟨(Projectivization.mem_singularPoints_iff h𝒜 _).mpr
      ((Projectivization.two_le_pointMultiplicity_iff 𝒜 _).mpr
        ⟨L, hL, M, hM𝒜, hML.symm, hm.1, hm.2⟩), hm.1⟩
  have hfib : ∀ p ∈ SL,
      ((𝒜.erase L).filter fun M ↦ interL M = p).card = pointMultiplicity 𝒜 p - 1 := fun p hp ↦ by
    have hpL : p ∈ L := (Finset.mem_filter.mp hp).2
    rw [← pointMultiplicity_erase_of_mem hL hpL, Projectivization.pointMultiplicity_def]
    congr 1; ext M; simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨⟨hML, hM𝒜⟩, hEq⟩ ↦ ?_, fun ⟨⟨hML, hM𝒜⟩, hpM⟩ ↦ ?_⟩
    · have hu := existsUnique_inter_of_ne (h𝒜' L hL) (h𝒜' M hM𝒜) hML.symm
      exact ⟨⟨hML, hM𝒜⟩, hEq ▸ (by simp only [interL, hu, ↓reduceDIte]; exact hu.choose_spec.1.2)⟩
    · have hu := existsUnique_inter_of_ne (h𝒜' L hL) (h𝒜' M hM𝒜) hML.symm
      refine ⟨⟨hML, hM𝒜⟩, ?_⟩
      simp only [interL, hu, ↓reduceDIte]; exact hu.unique hu.choose_spec.1 ⟨hpL, hpM⟩
  have hcard : 𝒜.card - 1 = ∑ p ∈ SL, (pointMultiplicity 𝒜 p - 1) := by
    rw [← Finset.card_erase_of_mem hL, Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl hfib
  have hmaps_mult : ∀ p ∈ SL, pointMultiplicity 𝒜 p ∈ ({2, 3, 4} : Finset ℕ) := fun p hp ↦ by
    have := (Projectivization.mem_singularPoints_iff h𝒜 p).mp (Finset.mem_filter.mp hp).1
    have := h4' p; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hcard, ← Finset.sum_fiberwise_of_maps_to hmaps_mult]
  have hpart : ∀ k : ℕ, (∑ p ∈ SL.filter (fun p ↦ pointMultiplicity 𝒜 p = k),
      (pointMultiplicity 𝒜 p - 1)) = (k - 1) * linePointCount 𝒜 L k := fun k ↦ by
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
      smul_eq_mul, mul_comm, linePointCount_def]
    congr 2; ext p; simp only [SL, Finset.mem_filter]; tauto
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hpart 2, hpart 3, hpart 4]; omega

private lemma quadPairBiUnion_spec [DecidableEq (ℙ K (Fin 3 → K))]
    [∀ L : Projectivization.Subspace K (Fin 3 → K), DecidablePred fun p : ℙ K (Fin 3 → K) ↦ p ∈ L]
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    let Q := (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 4
    let P : Projectivization.Subspace K (Fin 3 → K) → Finset (Finset (ℙ K (Fin 3 → K))) :=
      fun L ↦ (Q.filter fun p ↦ p ∈ L).powersetCard 2
    𝒜.biUnion P ⊆ Q.powersetCard 2 ∧
      (𝒜.biUnion P).card = ∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2 := by
  classical
  have h𝒜' := (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  let Q := (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 4
  let P : Projectivization.Subspace K (Fin 3 → K) → Finset (Finset (ℙ K (Fin 3 → K))) :=
    fun L ↦ (Q.filter fun p ↦ p ∈ L).powersetCard 2
  have hdisj : Set.PairwiseDisjoint (𝒜 : Set (Projectivization.Subspace K (Fin 3 → K))) P := by
    intro L₁ hL₁ L₂ hL₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_powersetCard.mp hs₁ with ⟨hs₁sub, hscard⟩
    rcases Finset.mem_powersetCard.mp hs₂ with ⟨hs₂sub, -⟩
    rcases Finset.card_eq_two.mp hscard with ⟨p, q, hpq, rfl⟩
    exact hne (eq_of_mem_of_mem_of_ne (h𝒜' L₁ hL₁) (h𝒜' L₂ hL₂) hpq
      (Finset.mem_filter.mp (hs₁sub (by simp))).2 (Finset.mem_filter.mp (hs₁sub (by simp))).2
      (Finset.mem_filter.mp (hs₂sub (by simp))).2 (Finset.mem_filter.mp (hs₂sub (by simp))).2)
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hs with ⟨L, _, hsL⟩
    rcases Finset.mem_powersetCard.mp hsL with ⟨hsubL, hcard⟩
    exact Finset.mem_powersetCard.mpr ⟨hsubL.trans (Finset.filter_subset _ Q), hcard⟩
  · rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.card_powersetCard, linePointCount_def]
    congr 2; ext p; simp only [Q, Finset.mem_filter]; tauto

/-- Quadruple-point pair packing bound: the unordered pairs of distinct `4`-points on each line
are pairwise disjoint subsets of the unordered pairs of all `4`-points. -/
theorem sum_choose_two_linePointCount_four_le
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    ∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2 ≤ (concurrencyCount 𝒜 4).choose 2 := by
  classical
  obtain ⟨hsub, hcard⟩ := quadPairBiUnion_spec h𝒜
  calc ∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2
      = _ := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = (concurrencyCount 𝒜 4).choose 2 := by
        rw [Finset.card_powersetCard, Projectivization.concurrencyCount_def]

/-- Equality characterization in `sum_choose_two_linePointCount_four_le`: when equality holds,
every pair of distinct `4`-points is joined by a line in `𝒜`. -/
theorem exists_line_mem_both_of_sum_choose_two_eq
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (heq : ∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2 = (concurrencyCount 𝒜 4).choose 2)
    {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q)
    (hp : pointMultiplicity 𝒜 p = 4) (hq : pointMultiplicity 𝒜 q = 4) :
    ∃ L ∈ 𝒜, p ∈ L ∧ q ∈ L := by
  classical
  obtain ⟨hsub, hcard⟩ := quadPairBiUnion_spec h𝒜
  let Q := (singularPoints 𝒜).filter fun r ↦ pointMultiplicity 𝒜 r = 4
  have hcard_eq : (𝒜.biUnion fun L ↦ (Q.filter fun r ↦ r ∈ L).powersetCard 2).card =
      (Q.powersetCard 2).card := by
    rw [hcard, heq, Finset.card_powersetCard, Projectivization.concurrencyCount_def]
  have hunion := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hpQ : p ∈ Q :=
    Finset.mem_filter.mpr ⟨(Projectivization.mem_singularPoints_iff h𝒜 p).mpr (by omega), hp⟩
  have hqQ : q ∈ Q :=
    Finset.mem_filter.mpr ⟨(Projectivization.mem_singularPoints_iff h𝒜 q).mpr (by omega), hq⟩
  have hpair : ({p, q} : Finset (ℙ K (Fin 3 → K))) ∈
      𝒜.biUnion fun L ↦ (Q.filter fun r ↦ r ∈ L).powersetCard 2 := by
    rw [hunion, Finset.mem_powersetCard]
    refine ⟨fun r hr ↦ ?_, Finset.card_pair hpq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  rcases Finset.mem_biUnion.mp hpair with ⟨L, hL, hpairL⟩
  rcases Finset.mem_powersetCard.mp hpairL with ⟨hpairsub, -⟩
  exact ⟨L, hL, (Finset.mem_filter.mp (hpairsub (by simp))).2,
    (Finset.mem_filter.mp (hpairsub (by simp))).2⟩

/-- When `concurrencyCount 𝒜 3 = 1`, there is a unique triple point `p`, and `linePointCount 𝒜 L 3`
equals `1` if `p ∈ L` and `0` if `p ∉ L`. -/
theorem exists_unique_triple_point
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hn3 : concurrencyCount 𝒜 3 = 1) :
    ∃ p : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 p = 3 ∧
      (∀ q : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 q = 3 → q = p) ∧
      (∀ L ∈ 𝒜, p ∈ L → linePointCount 𝒜 L 3 = 1) ∧
      (∀ L ∈ 𝒜, p ∉ L → linePointCount 𝒜 L 3 = 0) := by
  classical
  have hcard : ((singularPoints 𝒜).filter fun q ↦ pointMultiplicity 𝒜 q = 3).card = 1 := by
    rwa [← Projectivization.concurrencyCount_def]
  rcases Finset.card_eq_one.mp hcard with ⟨p, hp⟩
  have hp_mem : p ∈ (singularPoints 𝒜).filter fun q ↦ pointMultiplicity 𝒜 q = 3 :=
    hp ▸ Finset.mem_singleton_self p
  have hpm : pointMultiplicity 𝒜 p = 3 := (Finset.mem_filter.mp hp_mem).2
  have huniq : ∀ q : ℙ K (Fin 3 → K), pointMultiplicity 𝒜 q = 3 → q = p := fun q hq ↦
    Finset.mem_singleton.mp (hp ▸ Finset.mem_filter.mpr
      ⟨(Projectivization.mem_singularPoints_iff h𝒜 q).mpr (by omega), hq⟩)
  refine ⟨p, hpm, huniq, fun L _ hpL ↦ ?_, fun L _ hpL ↦ ?_⟩
  · have hfilt : ((singularPoints 𝒜).filter fun q ↦ q ∈ L ∧ pointMultiplicity 𝒜 q = 3) = {p} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, hq3⟩ ↦ huniq q hq3, fun h ↦ h ▸ ⟨(Finset.mem_filter.mp hp_mem).1, hpL, hpm⟩⟩
    rw [linePointCount_def, hfilt, Finset.card_singleton]
  · rw [linePointCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun q _ hq ↦ hpL (huniq q hq.2 ▸ hq.1)

end LinePointCounts

/-! ### 3. One-line and two-line deletion Melchior inequalities -/

section RealDeletionMelchior

private lemma card_filter_add_card_filter_not_eq {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p),
    Finset.filter_union_filter_not_eq]

/-- **One-line deletion Melchior inequality** for a real line arrangement of `d ≥ 6` lines with at
most quadruple points: deleting `L ∈ 𝒜` yields
`d + 2 + n₄ - n₂ ≤ 4 * r₄(L) + 3 * r₃(L)`. -/
theorem one_line_deletion_melchior_quadruple
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (h6 : 6 ≤ 𝒜.card) {L : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hL : L ∈ 𝒜) :
    (𝒜.card : ℤ) + 2 + (concurrencyCount 𝒜 4 : ℤ) - (concurrencyCount 𝒜 2 : ℤ) ≤
      4 * (linePointCount 𝒜 L 4 : ℤ) + 3 * (linePointCount 𝒜 L 3 : ℤ) := by
  classical
  have h4' := (hasAtMostQuadruplePoints_iff 𝒜).mp h4
  let 𝒜' := 𝒜.erase L; have hsub : 𝒜' ⊆ 𝒜 := Finset.erase_subset L 𝒜
  have h𝒜' := isProjectiveLineArrangement_subset hsub h𝒜
  have h4'' := hasAtMostQuadruplePoints_subset hsub h4
  have hcard' : 𝒜'.card = 𝒜.card - 1 := Finset.card_erase_of_mem hL
  have hm := melchior_quadruple h𝒜' (isNonPencil_of_five_le_card h4'' (by omega)) h4''
  have h4_eq : concurrencyCount 𝒜' 4 + linePointCount 𝒜 L 4 = concurrencyCount 𝒜 4 := by
    rw [Projectivization.concurrencyCount_def, linePointCount_def,
      Projectivization.concurrencyCount_def]
    let Q := (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 4
    have h1 : (singularPoints 𝒜').filter (fun p ↦ pointMultiplicity 𝒜' p = 4) =
        Q.filter (fun p ↦ p ∉ L) := by
      ext p; simp only [Q, Finset.mem_filter, Projectivization.mem_singularPoints_iff h𝒜',
        Projectivization.mem_singularPoints_iff h𝒜]; have := h4' p
      by_cases hpL : p ∈ L
      · change (2 ≤ pointMultiplicity (𝒜.erase L) p ∧ pointMultiplicity (𝒜.erase L) p = 4) ↔ _
        rw [pointMultiplicity_erase_of_mem hL hpL]; simp [hpL]; omega
      · change (2 ≤ pointMultiplicity (𝒜.erase L) p ∧ pointMultiplicity (𝒜.erase L) p = 4) ↔ _
        rw [pointMultiplicity_erase_of_notMem (𝒜 := 𝒜) hpL]; simp [hpL]
    have h2 : (singularPoints 𝒜).filter (fun p ↦ p ∈ L ∧ pointMultiplicity 𝒜 p = 4) =
        Q.filter (fun p ↦ p ∈ L) := by ext p; simp only [Q, Finset.mem_filter]; tauto
    rw [h1, h2, add_comm]; exact card_filter_add_card_filter_not_eq Q (fun p ↦ p ∈ L)
  have h2_eq : concurrencyCount 𝒜' 2 + linePointCount 𝒜 L 2 =
      concurrencyCount 𝒜 2 + linePointCount 𝒜 L 3 := by
    rw [Projectivization.concurrencyCount_def, linePointCount_def,
      Projectivization.concurrencyCount_def, linePointCount_def]
    let D := (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 2
    let T3L := (singularPoints 𝒜).filter fun p ↦ p ∈ L ∧ pointMultiplicity 𝒜 p = 3
    have hsplit : (singularPoints 𝒜').filter (fun p ↦ pointMultiplicity 𝒜' p = 2) =
        D.filter (fun p ↦ p ∉ L) ∪ T3L := by
      ext p; simp only [D, T3L, Finset.mem_union, Finset.mem_filter,
        Projectivization.mem_singularPoints_iff h𝒜', Projectivization.mem_singularPoints_iff h𝒜]
      by_cases hpL : p ∈ L
      · change (2 ≤ pointMultiplicity (𝒜.erase L) p ∧ pointMultiplicity (𝒜.erase L) p = 2) ↔ _
        rw [pointMultiplicity_erase_of_mem hL hpL]; simp [hpL]; omega
      · change (2 ≤ pointMultiplicity (𝒜.erase L) p ∧ pointMultiplicity (𝒜.erase L) p = 2) ↔ _
        rw [pointMultiplicity_erase_of_notMem (𝒜 := 𝒜) hpL]; simp [hpL]
    have hdisj : Disjoint (D.filter fun p ↦ p ∉ L) T3L := Finset.disjoint_left.mpr
      fun _ h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    have h2L : (singularPoints 𝒜).filter (fun p ↦ p ∈ L ∧ pointMultiplicity 𝒜 p = 2) =
        D.filter (fun p ↦ p ∈ L) := by ext p; simp only [D, Finset.mem_filter]; tauto
    have hD := card_filter_add_card_filter_not_eq D (fun p ↦ p ∈ L)
    change ((singularPoints 𝒜').filter fun p ↦ pointMultiplicity 𝒜' p = 2).card +
        ((singularPoints 𝒜).filter fun p ↦ p ∈ L ∧ pointMultiplicity 𝒜 p = 2).card =
      D.card + T3L.card
    rw [hsplit, Finset.card_union_of_disjoint hdisj, h2L]; omega
  have := line_incident_sum_quadruple h𝒜 h4 hL; omega

/-- **Two-line deletion Melchior inequality at a triple point**: deleting two distinct lines
`L₁, L₂ ∈ 𝒜` concurrent at a triple point `p` in a real arrangement of `d ≥ 7` lines with at most
quadruple points yields
`2 * (d - 1) + 5 + n₄ - n₂ ≤ 4 * (r₄(L₁) + r₄(L₂)) + 3 * (r₃(L₁) + r₃(L₂))`. -/
theorem two_line_deletion_melchior_triple
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (h7 : 7 ≤ 𝒜.card) {L₁ L₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (h12 : L₁ ≠ L₂)
    {p : ℙ ℝ (Fin 3 → ℝ)} (hp1 : p ∈ L₁) (hp2 : p ∈ L₂) (hpm : pointMultiplicity 𝒜 p = 3) :
    2 * ((𝒜.card : ℤ) - 1) + 5 + (concurrencyCount 𝒜 4 : ℤ) - (concurrencyCount 𝒜 2 : ℤ) ≤
      4 * ((linePointCount 𝒜 L₁ 4 : ℤ) + (linePointCount 𝒜 L₂ 4 : ℤ)) +
        3 * ((linePointCount 𝒜 L₁ 3 : ℤ) + (linePointCount 𝒜 L₂ 3 : ℤ)) := by
  classical
  have h𝒜_raw := (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  have h4_raw := (hasAtMostQuadruplePoints_iff 𝒜).mp h4
  let 𝒜₁ := 𝒜.erase L₁; let 𝒜'' := 𝒜₁.erase L₂
  have hL₂' : L₂ ∈ 𝒜₁ := Finset.mem_erase.mpr ⟨h12.symm, hL₂⟩
  have hsub : 𝒜'' ⊆ 𝒜 := (Finset.erase_subset L₂ 𝒜₁).trans (Finset.erase_subset L₁ 𝒜)
  have h𝒜'' := isProjectiveLineArrangement_subset hsub h𝒜
  have h4'' := hasAtMostQuadruplePoints_subset hsub h4
  have hcard'' : 𝒜''.card = 𝒜.card - 2 := by
    rw [Finset.card_erase_of_mem hL₂', Finset.card_erase_of_mem hL₁]; omega
  have hm := melchior_quadruple h𝒜'' (isNonPencil_of_five_le_card h4'' (by omega)) h4''
  have huniq_p : ∀ q : ℙ ℝ (Fin 3 → ℝ), q ∈ L₁ → q ∈ L₂ → q = p := fun q hq1 hq2 ↦
    (existsUnique_inter_of_ne (h𝒜_raw L₁ hL₁) (h𝒜_raw L₂ hL₂) h12).unique ⟨hq1, hq2⟩ ⟨hp1, hp2⟩
  have hmult'' : ∀ q : ℙ ℝ (Fin 3 → ℝ), pointMultiplicity 𝒜'' q =
      if q ∈ L₁ ∧ q ∈ L₂ then pointMultiplicity 𝒜 q - 2
      else if q ∈ L₁ ∨ q ∈ L₂ then pointMultiplicity 𝒜 q - 1 else pointMultiplicity 𝒜 q := by
    intro q; by_cases hq1 : q ∈ L₁ <;> by_cases hq2 : q ∈ L₂
    · simp only [hq1, hq2, and_self, ↓reduceIte]
      rw [pointMultiplicity_erase_of_mem hL₂' hq2, pointMultiplicity_erase_of_mem hL₁ hq1]; omega
    · simp only [hq1, hq2, and_false, ↓reduceIte, or_false]
      rw [pointMultiplicity_erase_of_notMem hq2, pointMultiplicity_erase_of_mem hL₁ hq1]
    · simp only [hq1, hq2, false_and, ↓reduceIte, false_or]
      rw [pointMultiplicity_erase_of_mem hL₂' hq2, pointMultiplicity_erase_of_notMem hq1]
    · simp only [hq1, hq2, and_self, ↓reduceIte, or_self]
      rw [pointMultiplicity_erase_of_notMem hq2, pointMultiplicity_erase_of_notMem hq1]
  have h4_eq : concurrencyCount 𝒜'' 4 + linePointCount 𝒜 L₁ 4 + linePointCount 𝒜 L₂ 4 =
      concurrencyCount 𝒜 4 := by
    rw [Projectivization.concurrencyCount_def, linePointCount_def, linePointCount_def,
      Projectivization.concurrencyCount_def]
    let Q := (singularPoints 𝒜).filter fun q ↦ pointMultiplicity 𝒜 q = 4
    let Q'' := (singularPoints 𝒜'').filter fun q ↦ pointMultiplicity 𝒜'' q = 4
    let Q₁ := (singularPoints 𝒜).filter fun q ↦ q ∈ L₁ ∧ pointMultiplicity 𝒜 q = 4
    let Q₂ := (singularPoints 𝒜).filter fun q ↦ q ∈ L₂ ∧ pointMultiplicity 𝒜 q = 4
    have hdisj12 : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have hqp := huniq_p q (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hq4 := (Finset.mem_filter.mp h1).2.2; rw [hqp, hpm] at hq4; omega
    have hdisj01 : Disjoint Q'' (Q₁ ∪ Q₂) := Finset.disjoint_left.mpr fun q h0 h12 ↦ by
      have hq4'' := (Finset.mem_filter.mp h0).2; rw [hmult'' q] at hq4''; have := h4_raw q
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have h1' := (Finset.mem_filter.mp h1).2.1
        by_cases h2' : q ∈ L₂ <;> simp [h1', h2'] at hq4'' <;> omega
      · have h2' := (Finset.mem_filter.mp h2).2.1
        by_cases h1' : q ∈ L₁ <;> simp [h1', h2'] at hq4'' <;> omega
    have hunion : Q'' ∪ (Q₁ ∪ Q₂) = Q := by
      ext q; simp only [Q, Q'', Q₁, Q₂, Finset.mem_union, Finset.mem_filter,
        Projectivization.mem_singularPoints_iff h𝒜'', Projectivization.mem_singularPoints_iff h𝒜,
        hmult'' q]; have := h4_raw q
      by_cases h1 : q ∈ L₁ <;> by_cases h2 : q ∈ L₂ <;> simp [h1, h2] <;> omega
    change Q''.card + Q₁.card + Q₂.card = Q.card
    rw [← hunion, Finset.card_union_of_disjoint hdisj01, Finset.card_union_of_disjoint hdisj12]
    omega
  have h2_eq : concurrencyCount 𝒜'' 2 + linePointCount 𝒜 L₁ 2 + linePointCount 𝒜 L₂ 2 + 2 =
      concurrencyCount 𝒜 2 + linePointCount 𝒜 L₁ 3 + linePointCount 𝒜 L₂ 3 := by
    rw [Projectivization.concurrencyCount_def, linePointCount_def, linePointCount_def,
      Projectivization.concurrencyCount_def, linePointCount_def, linePointCount_def]
    let D := (singularPoints 𝒜).filter fun q ↦ pointMultiplicity 𝒜 q = 2
    let D₀ := D.filter fun q ↦ q ∉ L₁ ∧ q ∉ L₂
    let D₁ := (singularPoints 𝒜).filter fun q ↦ q ∈ L₁ ∧ pointMultiplicity 𝒜 q = 2
    let D₂ := (singularPoints 𝒜).filter fun q ↦ q ∈ L₂ ∧ pointMultiplicity 𝒜 q = 2
    let T₁ := (singularPoints 𝒜).filter fun q ↦ q ∈ L₁ ∧ pointMultiplicity 𝒜 q = 3
    let T₂ := (singularPoints 𝒜).filter fun q ↦ q ∈ L₂ ∧ pointMultiplicity 𝒜 q = 3
    have hD_disj12 : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have hqp := huniq_p q (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hq2 := (Finset.mem_filter.mp h1).2.2; rw [hqp, hpm] at hq2; omega
    have hD_disj0 : Disjoint D₀ (D₁ ∪ D₂) := Finset.disjoint_left.mpr fun q h0 h12 ↦
      (Finset.mem_union.mp h12).elim (fun h1 ↦ (Finset.mem_filter.mp h0).2.1
        (Finset.mem_filter.mp h1).2.1) (fun h2 ↦ (Finset.mem_filter.mp h0).2.2
        (Finset.mem_filter.mp h2).2.1)
    have hD_union : D₀ ∪ (D₁ ∪ D₂) = D := by
      ext q; simp only [D, D₀, D₁, D₂, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : q ∈ L₁ <;> by_cases h2 : q ∈ L₂ <;> simp [h1, h2]
    have hD_card : D₀.card + D₁.card + D₂.card = D.card := by
      rw [← hD_union, Finset.card_union_of_disjoint hD_disj0,
        Finset.card_union_of_disjoint hD_disj12]; omega
    have hpT₁ : p ∈ T₁ := Finset.mem_filter.mpr
      ⟨(Projectivization.mem_singularPoints_iff h𝒜 p).mpr (by omega), hp1, hpm⟩
    have hpT₂ : p ∈ T₂ := Finset.mem_filter.mpr
      ⟨(Projectivization.mem_singularPoints_iff h𝒜 p).mpr (by omega), hp2, hpm⟩
    have hT_disj : Disjoint (T₁.erase p) (T₂.erase p) := Finset.disjoint_left.mpr fun q h1 h2 ↦
      (Finset.mem_erase.mp h1).1 (huniq_p q (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.1
        (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2.1)
    have hDT_disj : Disjoint D₀ (T₁.erase p ∪ T₂.erase p) := Finset.disjoint_left.mpr fun q h0 hT ↦
      (Finset.mem_union.mp hT).elim
        (fun h1 ↦ (Finset.mem_filter.mp h0).2.1
          (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.1)
        (fun h2 ↦ (Finset.mem_filter.mp h0).2.2
          (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2.1)
    have h2_union : (singularPoints 𝒜'').filter (fun q ↦ pointMultiplicity 𝒜'' q = 2) =
        D₀ ∪ (T₁.erase p ∪ T₂.erase p) := by
      ext q; simp only [D, D₀, T₁, T₂, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
        Projectivization.mem_singularPoints_iff h𝒜'', Projectivization.mem_singularPoints_iff h𝒜,
        hmult'' q]
      by_cases hqp : q = p
      · subst hqp; simp [hp1, hp2, hpm]
      · have hnb : ¬ (q ∈ L₁ ∧ q ∈ L₂) := fun ⟨h1, h2⟩ ↦ hqp (huniq_p q h1 h2)
        by_cases h1 : q ∈ L₁
        · have h2 : q ∉ L₂ := fun h2 ↦ hnb ⟨h1, h2⟩; simp [hqp, h1, h2]; omega
        · by_cases h2 : q ∈ L₂ <;> [ (simp [hqp, h1, h2]; omega); simp [hqp, h1, h2] ]
    have hT₁_card := Finset.card_erase_of_mem hpT₁; have hT₁_pos := Finset.card_pos.mpr ⟨p, hpT₁⟩
    have hT₂_card := Finset.card_erase_of_mem hpT₂; have hT₂_pos := Finset.card_pos.mpr ⟨p, hpT₂⟩
    change ((singularPoints 𝒜'').filter fun q ↦ pointMultiplicity 𝒜'' q = 2).card +
        D₁.card + D₂.card + 2 = D.card + T₁.card + T₂.card
    rw [h2_union, Finset.card_union_of_disjoint hDT_disj, Finset.card_union_of_disjoint hT_disj]
    omega
  have := line_incident_sum_quadruple h𝒜 h4 hL₁; have := line_incident_sum_quadruple h𝒜 h4 hL₂
  omega

/-- **Sylvester–Gallai / Melchior non-realizability**: a real projective line arrangement with at
most quadruple points cannot contain a subconfiguration of `n ≥ 5` lines in which every pair of
distinct lines shares a point with a third line of the subconfiguration (in particular, a Fano
`7`-line subconfiguration). -/
theorem not_realizable_triple_covered_subarrangement
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    {n : ℕ} (hn : 5 ≤ n) (f : Fin n → Projectivization.Subspace ℝ (Fin 3 → ℝ))
    (hf_mem : ∀ i, f i ∈ 𝒜) (hf_inj : Function.Injective f)
    (hcov : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      ∃ (p : ℙ ℝ (Fin 3 → ℝ)) (i₃ : Fin n),
        i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ p ∈ f i₁ ∧ p ∈ f i₂ ∧ p ∈ f i₃) : False := by
  classical
  let 𝒮 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) := Finset.univ.image f
  have hsub : 𝒮 ⊆ 𝒜 := fun L hL ↦ by rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩; exact hf_mem i
  have h𝒮 := isProjectiveLineArrangement_subset hsub h𝒜
  have h𝒮_raw := (Projectivization.isProjectiveLineArrangement_iff 𝒮).mp h𝒮
  have h4𝒮 := hasAtMostQuadruplePoints_subset hsub h4
  have hcard : 𝒮.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hnp : IsNonPencil 𝒮 := isNonPencil_of_five_le_card h4𝒮 (by omega)
  have hn2 : concurrencyCount 𝒮 2 = 0 := by
    rw [Projectivization.concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp2
    rcases (Projectivization.two_le_pointMultiplicity_iff 𝒮 p).mp (by omega) with
      ⟨L₁, hL₁, L₂, hL₂, h12, hp1, hp2'⟩
    rcases Finset.mem_image.mp hL₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hL₂ with ⟨i₂, _, rfl⟩
    obtain ⟨q, i₃, hi31, hi32, hq1, hq2, hq3⟩ := hcov i₁ i₂ (fun h ↦ h12 (congrArg f h))
    have hpeq : p = q := (existsUnique_inter_of_ne (h𝒮_raw _ hL₁) (h𝒮_raw _ hL₂) h12).unique
      ⟨hp1, hp2'⟩ ⟨hq1, hq2⟩
    have h3sub : ({f i₁, f i₂, f i₃} : Finset _) ⊆ 𝒮.filter (fun L ↦ p ∈ L) := fun L hL ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hL₁, hp1⟩
      · exact Finset.mem_filter.mpr ⟨hL₂, hp2'⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i₃), hpeq ▸ hq3⟩
    have h3card : ({f i₁, f i₂, f i₃} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (hf_inj.ne hi32.symm)]
      simp [h12, hf_inj.ne hi31.symm]
    have hle : 3 ≤ pointMultiplicity 𝒮 p := by
      rw [Projectivization.pointMultiplicity_def]
      calc 3 = ({f i₁, f i₂, f i₃} : Finset _).card := h3card.symm
        _ ≤ _ := Finset.card_le_card h3sub
    omega
  have hm := melchior_quadruple h𝒮 hnp h4𝒮; omega

/-- **Real `3 × 3` projective grid obstruction**: if two distinct real projective lines `L₀, L₁`
meet at `pInf` and carry triples `R i ∈ L₀ \ {pInf}`, `C j ∈ L₁ \ {pInf}` with `R 1 ≠ R 0` and
`C 1 ≠ C 0`, then the joining lines `E i j = ⟨R i, C j⟩` cannot have both `{E i i}` and
`{E i (i + 1)}` concurrent over `ℝ` (since `t² - t + 1 = 0` has no real root). -/
theorem real_grid_two_concurrencies_false
    {L₀ L₁ : Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hL₀ : Module.finrank ℝ L₀.submodule = 2) (hL₁ : Module.finrank ℝ L₁.submodule = 2)
    (h01 : L₀ ≠ L₁) {pInf : ℙ ℝ (Fin 3 → ℝ)} (hp0 : pInf ∈ L₀) (hp1 : pInf ∈ L₁)
    {R C : Fin 3 → ℙ ℝ (Fin 3 → ℝ)}
    (hR_mem : ∀ i, R i ∈ L₀) (hR_ne : ∀ i, R i ≠ pInf) (hR_01 : R 1 ≠ R 0)
    (hC_mem : ∀ j, C j ∈ L₁) (hC_ne : ∀ j, C j ≠ pInf) (hC_01 : C 1 ≠ C 0)
    {E : Fin 3 → Fin 3 → Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hE_dim : ∀ i j, Module.finrank ℝ (E i j).submodule = 2)
    (hE_R : ∀ i j, R i ∈ E i j) (hE_C : ∀ i j, C j ∈ E i j)
    {t₁ t₂ : ℙ ℝ (Fin 3 → ℝ)}
    (ht₁ : ∀ i : Fin 3, t₁ ∈ E i i) (ht₂ : ∀ i : Fin 3, t₂ ∈ E i (i + 1)) : False := by
  let u₀ := (R 0).rep; let v₀ := (C 0).rep; let w := pInf.rep
  have huniq := existsUnique_inter_of_ne hL₀ hL₁ h01
  have hcu : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      x₁ • u₀ + y₁ • v₀ + z₁ • w = x₂ • u₀ + y₂ • v₀ + z₂ • w →
      x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := fun x₁ y₁ z₁ x₂ y₂ z₂ heq ↦ by
    have h0 : (x₁ - x₂) • u₀ + (y₁ - y₂) • v₀ + (z₁ - z₂) • w = 0 := by
      calc (x₁ - x₂) • u₀ + (y₁ - y₂) • v₀ + (z₁ - z₂) • w
          = (x₁ • u₀ + y₁ • v₀ + z₁ • w) - (x₂ • u₀ + y₂ • v₀ + z₂ • w) := by
              simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq
    have hy : y₁ - y₂ = 0 := by
      by_contra h1
      have hvL₀ : (-(y₁ - y₂)) • v₀ ∈ L₀.submodule := by
        have hadd : ((x₁ - x₂) • u₀ + (z₁ - z₂) • w) + (y₁ - y₂) • v₀ = 0 := by
          rw [show ((x₁ - x₂) • u₀ + (z₁ - z₂) • w) + (y₁ - y₂) • v₀ =
            (x₁ - x₂) • u₀ + (y₁ - y₂) • v₀ + (z₁ - z₂) • w by abel, h0]
        rw [neg_smul, (eq_neg_of_add_eq_zero_left hadd).symm]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (rep_mem_submodule (hR_mem 0)))
          (Submodule.smul_mem _ _ (rep_mem_submodule hp0))
      have hne0 : (-(y₁ - y₂)) • v₀ ≠ 0 := smul_ne_zero (neg_ne_zero.mpr h1) (C 0).rep_ne_zero
      have hmk := huniq.unique ⟨(Projectivization.Subspace.mem_submodule_iff L₀ hne0).mp hvL₀,
        (Projectivization.Subspace.mem_submodule_iff L₁ hne0).mp
          (Submodule.smul_mem _ _ (rep_mem_submodule (hC_mem 0)))⟩ ⟨hp0, hp1⟩
      have heqC : Projectivization.mk ℝ ((-(y₁ - y₂)) • v₀) hne0 = C 0 := by
        rw [← (C 0).mk_rep]
        exact (Projectivization.mk_eq_mk_iff' ℝ _ _ hne0 (C 0).rep_ne_zero).mpr ⟨-(y₁ - y₂), rfl⟩
      exact hC_ne 0 (heqC.symm.trans hmk)
    rw [hy, zero_smul, add_zero] at h0
    have hx : x₁ - x₂ = 0 := by
      by_contra h1
      have h1' : (x₁ - x₂) • u₀ = -((z₁ - z₂) • w) := eq_neg_of_add_eq_zero_left h0
      refine hR_ne 0 (mk_eq_of_smul_rep (c := -(x₁ - x₂)⁻¹ * (z₁ - z₂)) ?_)
      calc (-(x₁ - x₂)⁻¹ * (z₁ - z₂)) • w = (x₁ - x₂)⁻¹ • (-((z₁ - z₂) • w)) := by
            rw [neg_mul, neg_smul, smul_neg, smul_smul]
        _ = u₀ := by rw [← h1', smul_smul, inv_mul_cancel₀ h1, one_smul]
    rw [hx, zero_smul, zero_add] at h0
    exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy,
      sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right pInf.rep_ne_zero)⟩
  choose a cr hcr hRa using fun i ↦ show ∃ a c : ℝ, c ≠ 0 ∧ c • (u₀ + a • w) = (R i).rep by
    have hm : (R i).rep ∈ Submodule.span ℝ {u₀, w} :=
      submodule_eq_span_pair hL₀ (hR_ne 0) (hR_mem 0) hp0 ▸ rep_mem_submodule (hR_mem i)
    rcases Submodule.mem_span_pair.mp hm with ⟨c, d, hcd⟩
    have hc : c ≠ 0 := fun h0 ↦ hR_ne i (mk_eq_of_smul_rep (by simpa [h0] using hcd))
    exact ⟨d / c, c, hc, by rw [smul_add, smul_smul, mul_div_cancel₀ _ hc, hcd]⟩
  choose b cc hcc hCb using fun j ↦ show ∃ b c : ℝ, c ≠ 0 ∧ c • (v₀ + b • w) = (C j).rep by
    have hm : (C j).rep ∈ Submodule.span ℝ {v₀, w} :=
      submodule_eq_span_pair hL₁ (hC_ne 0) (hC_mem 0) hp1 ▸ rep_mem_submodule (hC_mem j)
    rcases Submodule.mem_span_pair.mp hm with ⟨c, d, hcd⟩
    have hc : c ≠ 0 := fun h0 ↦ hC_ne j (mk_eq_of_smul_rep (by simpa [h0] using hcd))
    exact ⟨d / c, c, hc, by rw [smul_add, smul_smul, mul_div_cancel₀ _ hc, hcd]⟩
  have ha0 : a 0 = 0 := (mul_eq_zero.mp (hcu (cr 0) 0 (cr 0 * a 0) 1 0 0
    (by simpa [u₀, smul_add, smul_smul] using hRa 0)).2.2).resolve_left (hcr 0)
  have hb0 : b 0 = 0 := (mul_eq_zero.mp (hcu 0 (cc 0) (cc 0 * b 0) 0 1 0
    (by simpa [v₀, smul_add, smul_smul] using hCb 0)).2.2).resolve_left (hcc 0)
  have ha1 : a 1 ≠ 0 := fun h0 ↦ hR_01 (mk_eq_of_smul_rep (by simpa [h0, u₀] using hRa 1))
  have hb1 : b 1 ≠ 0 := fun h0 ↦ hC_01 (mk_eq_of_smul_rep (by simpa [h0, v₀] using hCb 1))
  have hE_c : ∀ i j (p : ℙ ℝ (Fin 3 → ℝ)), p ∈ E i j →
      ∃ x y : ℝ, x • u₀ + y • v₀ + (x * a i + y * b j) • w = p.rep := fun i j p hp ↦ by
    have hRC : R i ≠ C j := fun h ↦ hR_ne i (huniq.unique ⟨hR_mem i, h ▸ hC_mem j⟩ ⟨hp0, hp1⟩)
    have hm : p.rep ∈ Submodule.span ℝ {(R i).rep, (C j).rep} :=
      submodule_eq_span_pair (hE_dim i j) hRC (hE_R i j) (hE_C i j) ▸ rep_mem_submodule hp
    rcases Submodule.mem_span_pair.mp hm with ⟨s, r, hsr⟩
    refine ⟨s * cr i, r * cc j, ?_⟩
    rw [← hsr, ← hRa i, ← hCb j]; simp only [smul_add, smul_smul, add_smul, mul_assoc]; abel
  choose x₁ y₁ h1 using fun i ↦ hE_c i i t₁ (ht₁ i)
  have h11 := hcu _ _ _ _ _ _ ((h1 1).trans (h1 0).symm)
  have h12 := hcu _ _ _ _ _ _ ((h1 2).trans (h1 0).symm)
  have heq11 : x₁ 0 * a 1 + y₁ 0 * b 1 = 0 := by rw [← h11.1, ← h11.2.1, h11.2.2, ha0, hb0]; ring
  have heq22 : x₁ 0 * a 2 + y₁ 0 * b 2 = 0 := by rw [← h12.1, ← h12.2.1, h12.2.2, ha0, hb0]; ring
  have hxy₁ : x₁ 0 ≠ 0 ∨ y₁ 0 ≠ 0 := by
    by_contra h; push Not at h
    exact t₁.rep_ne_zero (by have := h1 0; simp [h.1, h.2, ha0, hb0] at this; exact this.symm)
  have hdet : a 1 * b 2 = a 2 * b 1 := by
    rcases hxy₁ with h | h
    · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right h)
      calc (a 1 * b 2 - a 2 * b 1) * x₁ 0
        _ = b 2 * (x₁ 0 * a 1 + y₁ 0 * b 1) - b 1 * (x₁ 0 * a 2 + y₁ 0 * b 2) := by ring
        _ = 0 := by rw [heq11, heq22]; ring
    · refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right h)
      calc (a 1 * b 2 - a 2 * b 1) * y₁ 0
        _ = a 1 * (x₁ 0 * a 2 + y₁ 0 * b 2) - a 2 * (x₁ 0 * a 1 + y₁ 0 * b 1) := by ring
        _ = 0 := by rw [heq11, heq22]; ring
  let t : ℝ := a 2 / a 1
  have ha2 : a 2 = t * a 1 := by simp [t, div_mul_cancel₀ _ ha1]
  have hb2 : b 2 = t * b 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by rw [mul_sub, hdet, ha2]; ring : a 1 * (b 2 - t * b 1) = 0)).resolve_left ha1)
  choose x₂ y₂ h2 using fun i ↦ hE_c i (i + 1) t₂ (ht₂ i)
  have h21 := hcu _ _ _ _ _ _ ((h2 1).trans (h2 0).symm)
  have h22 := hcu _ _ _ _ _ _ ((h2 2).trans (h2 0).symm)
  have he21 : x₂ 0 * a 1 + y₂ 0 * b 2 = y₂ 0 * b 1 := by
    have := h21.2.2; rw [h21.1, h21.2.1, ha0] at this; simpa using this
  have he22 : x₂ 0 * a 2 = y₂ 0 * b 1 := by
    have := h22.2.2; rw [h22.1, h22.2.1, ha0] at this; simpa [hb0] using this
  have hquad : (t ^ 2 - t + 1) * (a 1 * x₂ 0) = 0 := calc
    (t ^ 2 - t + 1) * (a 1 * x₂ 0) = x₂ 0 * a 1 + (t - 1) * (x₂ 0 * (t * a 1)) := by ring
    _ = x₂ 0 * a 1 + (t - 1) * (y₂ 0 * b 1) := by rw [← ha2, he22]
    _ = x₂ 0 * a 1 + y₂ 0 * (t * b 1) - y₂ 0 * b 1 := by ring
    _ = 0 := by rw [← hb2, he21, sub_self]
  have hx₂ : x₂ 0 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left
    (by nlinarith [sq_nonneg (2 * t - 1)] : t ^ 2 - t + 1 ≠ 0))).resolve_left ha1
  have hy₂ : y₂ 0 = 0 :=
    (mul_eq_zero.mp (by rw [← he22, hx₂, zero_mul])).resolve_right hb1
  exact t₂.rep_ne_zero (by have := h2 0; simp [hx₂, hy₂, ha0] at this; exact this.symm)

end RealDeletionMelchior

end Papers.arxiv_2504_05872
