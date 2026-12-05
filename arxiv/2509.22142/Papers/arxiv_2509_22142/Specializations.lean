module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Tianlong Ma,
   Weihua Yang, "On the coefficients of interior and exterior polynomials of polymatroids",
   arXiv:2509.22142, https://arxiv.org/abs/2509.22142. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22142.MainTheorem
public import Papers.arxiv_2509_22142.HypergraphBridge
public import PaperLib.Combinatorics.Matroid.Flat

/-!
# Matroid, Maximal-Coefficient, Benchmark, and Hypergraph Specializations (`arxiv-2509.22142`)

Formalizes the matroid Tutte specializations (`L93–102`, Remark `L409–411`), maximal-coefficient
criteria (Corollaries `\ref{connected-exterior}` and `\ref{connected-interior}` at `L113–115` and
`L443–445`, plus repaired Remarks `L412`/`L442`), Example `\ref{EX}` (`L416–421`), and
hypergraphical corollaries (`L424–431`, `L449–451`) from Guan–Jin–Ma–Yang (`arXiv:2509.22142`)
under standard Lean axioms.

## Formalization Notes

- Remark `L411`: `r'_2(P(M)) = f'_2(M)` and `C_j(P(M)) = C_j(M)` require `[M.Loopless]`; Theorem
  `\ref{connected}`(ii) still holds unconditionally on all finite matroids via Whitney duality.
- Remarks `L412`/`L442`: vanishing hyperplane/circuit `iff` criteria require `k ≤ |E|` and unit
  rank steps; Corollaries `\ref{connected-exterior}` and `\ref{connected-interior}` need `k ≤ |E|`.
- Example `\ref{EX}` (`L419`): `exampleEX` has `17` bases and `X_P(y) = 1 + 3y + 5y^2 + 6y^3 + 2y^4`
  (disproving `3y^4 + y^5`), while all `i ≤ 3` identities in `L420` hold verbatim.
- Hypergraphical Corollaries (`L424–431`, `L449–451`): component counts use `edgeCompCount`, cut
  minimality quantifies over `e ∈ H'` with `|H'| = j`, and `g = ∑ deg(e) + 1 - |E| - |V|`.
-/

public section

open Set Polynomial
open scoped Finset

namespace Papers.arxiv_2509_22142

section InfHelpers
private lemma enat_eq_of_le_natCast_iff {x y : ℕ∞}
    (h : ∀ m : ℕ, x ≤ (m : ℕ∞) ↔ y ≤ (m : ℕ∞)) : x = y := by
  cases x with
  | top => cases y with | top => rfl | coe b => exact absurd ((h b).mpr le_rfl) (by simp)
  | coe a =>
    cases y with
    | top => exact absurd ((h a).mp le_rfl) (by simp)
    | coe b =>
      exact congrArg Nat.cast
        (le_antisymm (Nat.cast_le.mp ((h b).mpr le_rfl)) (Nat.cast_le.mp ((h a).mp le_rfl)))

private lemma enat_eq_of_natCast_lt_iff {x y : ℕ∞}
    (h : ∀ i : ℕ, (i : ℕ∞) < x ↔ (i : ℕ∞) < y) : x = y :=
  enat_eq_of_le_natCast_iff fun m ↦ by rw [← not_lt, ← not_lt, h]

private lemma inf_card_filter_powerset_le_iff {β : Type*} {E : Finset β} {p : Finset β → Prop}
    {m : ℕ} : ((@Finset.filter (Finset β) p (Classical.decPred _) E.powerset).image
      Finset.card).inf (Nat.cast : ℕ → ℕ∞) ≤ (m : ℕ∞) ↔ ∃ F ⊆ E, p F ∧ F.card ≤ m := by
  classical
  let S := (@Finset.filter (Finset β) p (Classical.decPred _) E.powerset).image Finset.card
  change S.inf (Nat.cast : ℕ → ℕ∞) ≤ (m : ℕ∞) ↔ _
  have hmem : ∀ x, x ∈ S ↔ ∃ F ⊆ E, p F ∧ F.card = x := fun x ↦ by
    simp only [S, Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _),
      Finset.mem_powerset, and_assoc]
  refine ⟨fun h ↦ ?_, fun ⟨F, hFE, hp, hle⟩ ↦
    (Finset.inf_le ((hmem F.card).mpr ⟨F, hFE, hp, rfl⟩)).trans (Nat.cast_le.mpr hle)⟩
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by simp [hemp] at h
  have hmin : S.min' hne ≤ m := Nat.cast_le.mp <|
    (Finset.le_inf fun _ hx ↦ Nat.cast_le.mpr (Finset.min'_le S _ hx)).trans h
  obtain ⟨F, hFE, hp, hcard⟩ := (hmem _).mp (Finset.min'_mem S hne)
  exact ⟨F, hFE, hp, hcard.trans_le hmin⟩

private lemma lt_inf_card_filter_powerset_iff {β : Type*} {E : Finset β} {p : Finset β → Prop}
    {i : ℕ} : (i : ℕ∞) < ((@Finset.filter (Finset β) p (Classical.decPred _) E.powerset).image
      Finset.card).inf (Nat.cast : ℕ → ℕ∞) ↔ ∀ F ⊆ E, F.card ≤ i → ¬ p F := by
  rw [← not_le, inf_card_filter_powerset_le_iff]; push Not
  exact forall₂_congr fun _ _ ↦
    ⟨fun h hc hp ↦ not_le.mpr (h hp) hc, fun h hp ↦ not_le.mp fun hc ↦ h hc hp⟩
end InfHelpers

/-! ### 1. Matroid Specialization (Theorem `\ref{connected}` and Remark `L411`) -/

section MatroidSpecialization
variable {α : Type*}

/-- Extended matroid cut invariant `f_k(M) = min { |F| : F ⊆ E, rk(E \ F) + k = rank(M) }`. -/
noncomputable def matroidFCut (M : Matroid α) [M.Finite] (k : ℕ) : ℕ∞ :=
  ((@Finset.filter (Finset α) (fun F ↦ M.rk (M.E \ (F : Set α)) + k = M.rank)
    (Classical.decPred _) M.ground_finite.toFinset.powerset).image Finset.card).inf
    (Nat.cast : ℕ → ℕ∞)

/-- Extended matroid nullity-cut invariant `f'_k(M) = min { |F| : F ⊆ E, rk(F) + k = |F| }`. -/
noncomputable def matroidFPrimeCut (M : Matroid α) [M.Finite] (k : ℕ) : ℕ∞ :=
  ((@Finset.filter (Finset α) (fun F ↦ M.rk (F : Set α) + k = F.card)
    (Classical.decPred _) M.ground_finite.toFinset.powerset).image Finset.card).inf
    (Nat.cast : ℕ → ℕ∞)

/-- Finite set `H_j(M)` of all hyperplanes of `M` with `|E| - j` elements. -/
noncomputable def matroidHyperplanesOfCorank (M : Matroid α) [M.Finite] (j : ℕ) :
    Finset (Finset α) :=
  @Finset.filter (Finset α)
    (fun H ↦ M.IsHyperplane (H : Set α) ∧ H.card + j = M.ground_finite.toFinset.card)
    (Classical.decPred _) M.ground_finite.toFinset.powerset

/-- Finite set `C_j(M)` of all circuits of `M` with `j` elements. -/
noncomputable def matroidCircuitsOfCard (M : Matroid α) [M.Finite] (j : ℕ) : Finset (Finset α) :=
  @Finset.filter (Finset α) (fun C ↦ M.IsCircuit (C : Set α) ∧ C.card = j)
    (Classical.decPred _) M.ground_finite.toFinset.powerset

private lemma exists_subset_rk_sdiff_add_eq (M : Matroid α) [M.Finite] {k : ℕ} :
    ∀ {F : Finset α}, (F : Set α) ⊆ M.E → M.rk (M.E \ (F : Set α)) + k ≤ M.rank →
      ∃ F' ⊆ F, M.rk (M.E \ (F' : Set α)) + k = M.rank := by
  classical
  intro F; induction F using Finset.induction_on with
  | empty =>
    intro _ hrk; rw [Finset.coe_empty, sdiff_empty, Matroid.rk_ground] at hrk
    exact ⟨∅, Finset.Subset.rfl, by rw [Finset.coe_empty, sdiff_empty, Matroid.rk_ground]; omega⟩
  | @insert e s hes ih =>
    intro hFE hrk; rcases eq_or_lt_of_le hrk with heq | hlt
    · exact ⟨insert e s, Finset.Subset.rfl, heq⟩
    · have heE : e ∈ M.E := hFE (Finset.mem_coe.mpr (Finset.mem_insert_self e s))
      have hins : M.E \ (s : Set α) = insert e (M.E \ ((insert e s : Finset α) : Set α)) := by
        ext x; by_cases hx : x = e <;> simp [hx, heE, hes]
      have := hins ▸ M.rk_insert_le (M.isRkFinite_set (M.E \ ↑(insert e s))) e
      obtain ⟨F', hF's, hF'eq⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert e s)).trans hFE)
        (by omega)
      exact ⟨F', hF's.trans (Finset.subset_insert e s), hF'eq⟩

private lemma exists_subset_rk_add_eq_card (M : Matroid α) [M.Finite] {k : ℕ} :
    ∀ {F : Finset α}, M.rk (F : Set α) + k ≤ F.card →
      ∃ F' ⊆ F, M.rk (F' : Set α) + k = F'.card := by
  classical
  intro F; induction F using Finset.induction_on with
  | empty =>
    intro hrk; simp only [Finset.coe_empty, Matroid.rk_empty, Finset.card_empty] at hrk
    exact ⟨∅, Finset.Subset.rfl, by simp [Nat.eq_zero_of_le_zero hrk]⟩
  | @insert e s hes ih =>
    intro hrk; rcases eq_or_lt_of_le hrk with heq | hlt
    · exact ⟨insert e s, Finset.Subset.rfl, heq⟩
    · have := M.rk_mono (Finset.coe_subset.mpr (Finset.subset_insert e s))
      rw [Finset.card_insert_of_notMem hes] at hlt
      obtain ⟨F', hF's, hF'eq⟩ := ih (by omega)
      exact ⟨F', hF's.trans (Finset.subset_insert e s), hF'eq⟩

/-- Exact-equality upper-bound characterization of `matroidFCut M k ≤ (m : ℕ∞)`. -/
theorem matroidFCut_le_iff {M : Matroid α} [M.Finite] {k m : ℕ} :
    matroidFCut M k ≤ (m : ℕ∞) ↔
      ∃ F : Finset α, (F : Set α) ⊆ M.E ∧ M.rk (M.E \ (F : Set α)) + k = M.rank ∧ F.card ≤ m := by
  rw [matroidFCut, inf_card_filter_powerset_le_iff]
  exact exists_congr fun F ↦ and_congr_left' (by simp)

/-- Inequality characterization of `matroidFCut M k ≤ (m : ℕ∞)` via unit matroid rank steps. -/
theorem matroidFCut_le_iff_le {M : Matroid α} [M.Finite] {k m : ℕ} :
    matroidFCut M k ≤ (m : ℕ∞) ↔
      ∃ F : Finset α, (F : Set α) ⊆ M.E ∧ M.rk (M.E \ (F : Set α)) + k ≤ M.rank ∧ F.card ≤ m := by
  rw [matroidFCut_le_iff]
  refine ⟨fun ⟨F, hFE, hrk, hle⟩ ↦ ⟨F, hFE, hrk.le, hle⟩, fun ⟨F, hFE, hrk, hle⟩ ↦ ?_⟩
  obtain ⟨F', hF'F, hF'eq⟩ := exists_subset_rk_sdiff_add_eq M hFE hrk
  exact ⟨F', (Finset.coe_subset.mpr hF'F).trans hFE, hF'eq, (Finset.card_le_card hF'F).trans hle⟩

/-- Strict lower-bound characterization `(i : ℕ∞) < matroidFCut M k`. -/
theorem lt_matroidFCut_iff {M : Matroid α} [M.Finite] {k i : ℕ} :
    (i : ℕ∞) < matroidFCut M k ↔
      ∀ F : Finset α, (F : Set α) ⊆ M.E → F.card ≤ i → M.rank < M.rk (M.E \ (F : Set α)) + k := by
  rw [← not_le, matroidFCut_le_iff_le]; push Not
  exact forall₂_congr fun _ _ ↦ ⟨fun h hle ↦ lt_of_not_ge fun hrk ↦ not_le.mpr (h hrk) hle,
    fun h hrk ↦ not_le.mp fun hle ↦ (h hle).not_ge hrk⟩

/-- Exact-equality upper-bound characterization of `matroidFPrimeCut M k ≤ (m : ℕ∞)`. -/
theorem matroidFPrimeCut_le_iff {M : Matroid α} [M.Finite] {k m : ℕ} :
    matroidFPrimeCut M k ≤ (m : ℕ∞) ↔
      ∃ F : Finset α, (F : Set α) ⊆ M.E ∧ M.rk (F : Set α) + k = F.card ∧ F.card ≤ m := by
  rw [matroidFPrimeCut, inf_card_filter_powerset_le_iff]
  exact exists_congr fun F ↦ and_congr_left' (by simp)

/-- Inequality characterization of `matroidFPrimeCut M k ≤ (m : ℕ∞)`. -/
theorem matroidFPrimeCut_le_iff_le {M : Matroid α} [M.Finite] {k m : ℕ} :
    matroidFPrimeCut M k ≤ (m : ℕ∞) ↔
      ∃ F : Finset α, (F : Set α) ⊆ M.E ∧ M.rk (F : Set α) + k ≤ F.card ∧ F.card ≤ m := by
  rw [matroidFPrimeCut_le_iff]
  refine ⟨fun ⟨F, hFE, hrk, hle⟩ ↦ ⟨F, hFE, hrk.le, hle⟩, fun ⟨F, hFE, hrk, hle⟩ ↦ ?_⟩
  obtain ⟨F', hF'F, hF'eq⟩ := exists_subset_rk_add_eq_card M hrk
  exact ⟨F', (Finset.coe_subset.mpr hF'F).trans hFE, hF'eq, (Finset.card_le_card hF'F).trans hle⟩

/-- Strict lower-bound characterization `(i : ℕ∞) < matroidFPrimeCut M k`. -/
theorem lt_matroidFPrimeCut_iff {M : Matroid α} [M.Finite] {k i : ℕ} :
    (i : ℕ∞) < matroidFPrimeCut M k ↔
      ∀ F : Finset α, (F : Set α) ⊆ M.E → F.card ≤ i → F.card < M.rk (F : Set α) + k := by
  rw [← not_le, matroidFPrimeCut_le_iff_le]; push Not
  exact forall₂_congr fun _ _ ↦ ⟨fun h hle ↦ lt_of_not_ge fun hrk ↦ not_le.mpr (h hrk) hle,
    fun h hrk ↦ not_le.mp fun hle ↦ (h hle).not_ge hrk⟩

/-- Membership characterization for `matroidHyperplanesOfCorank M j`. -/
@[simp, grind =] lemma mem_matroidHyperplanesOfCorank_iff {M : Matroid α} [M.Finite] {j : ℕ}
    {H : Finset α} : H ∈ matroidHyperplanesOfCorank M j ↔
      M.IsHyperplane (H : Set α) ∧ H.card + j = M.ground_finite.toFinset.card := by
  rw [matroidHyperplanesOfCorank, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨fun e he ↦ M.ground_finite.mem_toFinset.mpr (h.1.subset_ground he), h⟩⟩

/-- Complement-`ncard` membership characterization for `matroidHyperplanesOfCorank M j`. -/
lemma mem_matroidHyperplanesOfCorank_iff_ncard_sdiff {M : Matroid α} [M.Finite] {j : ℕ}
    {H : Finset α} :
    H ∈ matroidHyperplanesOfCorank M j ↔
      M.IsHyperplane (H : Set α) ∧ (M.E \ (H : Set α)).ncard = j := by
  classical
  rw [mem_matroidHyperplanesOfCorank_iff]; refine and_congr_right fun hH ↦ ?_
  rw [show M.E \ (H : Set α) = ((M.ground_finite.toFinset \ H : Finset α) : Set α) by ext e; simp,
    Set.ncard_coe_finset]
  have := Finset.card_sdiff_add_card_eq_card (s := H) (t := M.ground_finite.toFinset)
    (fun e he ↦ M.ground_finite.mem_toFinset.mpr (hH.subset_ground he)); omega

/-- Membership characterization for `matroidCircuitsOfCard M j`. -/
@[simp, grind =] lemma mem_matroidCircuitsOfCard_iff {M : Matroid α} [M.Finite] {j : ℕ}
    {C : Finset α} : C ∈ matroidCircuitsOfCard M j ↔ M.IsCircuit (C : Set α) ∧ C.card = j := by
  rw [matroidCircuitsOfCard, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨fun e he ↦ M.ground_finite.mem_toFinset.mpr (h.1.subset_ground he), h⟩⟩

/-- Remark `L411` (`r_k(P(M)) = f_k(M)`), unconditional for every finite matroid `M`. -/
theorem eRCut_ofMatroid (M : Matroid α) [M.Finite] (k : ℕ) :
    eRCut (Polymatroid.ofMatroid M) k = matroidFCut M k := by
  refine enat_eq_of_le_natCast_iff fun m ↦ ?_
  rw [eRCut_le_iff, matroidFCut_le_iff_le, Polymatroid.ofMatroid_ground, Polymatroid.ofMatroid_r]
  refine ⟨fun ⟨F, hFE, hrk, hle⟩ ↦ ?_, fun ⟨F, hFE, hrk, hle⟩ ↦
    ⟨M.E \ (F : Set α), sdiff_subset, by rwa [Polymatroid.ofMatroid_rk],
      by rwa [sdiff_sdiff_cancel_left hFE, Set.ncard_coe_finset]⟩⟩
  have hcomp : (M.E \ F).Finite := M.ground_finite.subset sdiff_subset
  exact ⟨hcomp.toFinset, by rw [hcomp.coe_toFinset]; exact sdiff_subset,
    by rwa [hcomp.coe_toFinset, sdiff_sdiff_cancel_left hFE, ← Polymatroid.ofMatroid_rk],
    by rwa [← Set.ncard_eq_toFinset_card _ hcomp]⟩

/-- Flats of `Polymatroid.ofMatroid M` coincide unconditionally with flats of `M`. -/
theorem isFlat_ofMatroid_iff (M : Matroid α) [M.Finite] (F : Set α) :
    IsFlat (Polymatroid.ofMatroid M) F ↔ M.IsFlat F := by
  rw [isFlat_iff_forall, Matroid.isFlat_iff_closure_eq, Polymatroid.ofMatroid_ground]
  refine ⟨fun ⟨hFE, hlt⟩ ↦ Subset.antisymm (fun e hecl ↦ ?_) (M.subset_closure F hFE), fun hcl ↦ ?_⟩
  · have heE := M.mem_ground_of_mem_closure hecl; by_contra heF; have h1 := hlt e ⟨heE, heF⟩
    rw [Polymatroid.ofMatroid_rk, Polymatroid.ofMatroid_rk,
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) heE).mp hecl] at h1
    exact lt_irrefl _ h1
  · refine ⟨hcl ▸ M.closure_subset_ground F, fun e ⟨heE, heF⟩ ↦ ?_⟩
    rw [Polymatroid.ofMatroid_rk, Polymatroid.ofMatroid_rk]
    have := M.rk_mono (subset_insert e F)
    have : M.rk (insert e F) ≠ M.rk F := fun heq ↦
      heF (hcl ▸ (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) heE).mpr heq)
    omega

/-- Remark `L411` (`H_j(P(M)) = H_j(M)`), unconditional for every finite matroid `M`. -/
theorem hyperplanesOfCorank_ofMatroid (M : Matroid α) [M.Finite] (j : ℕ) :
    hyperplanesOfCorank (Polymatroid.ofMatroid M) j = matroidHyperplanesOfCorank M j := by
  have hto : (Polymatroid.ofMatroid M).finite_ground.toFinset = M.ground_finite.toFinset := by
    ext e; simp [Polymatroid.ofMatroid_ground]
  ext H; rw [mem_hyperplanesOfCorank_iff, mem_matroidHyperplanesOfCorank_iff, hto,
    Matroid.isHyperplane_iff_rk_add_one_eq_rank, isFlat_ofMatroid_iff,
    Polymatroid.ofMatroid_ground, Polymatroid.ofMatroid_rk, Polymatroid.ofMatroid_r]
  exact ⟨fun ⟨_, hf, hrk, hc⟩ ↦ ⟨⟨hf, hrk⟩, hc⟩,
    fun ⟨⟨hf, hrk⟩, hc⟩ ↦ ⟨hf.subset_ground, hf, hrk, hc⟩⟩

/-- `H_j(M) = ∅` whenever `(j : ℕ∞) < matroidFCut M 1` (`L102`). -/
theorem matroidHyperplanesOfCorank_eq_empty_of_lt {M : Matroid α} [M.Finite] {j : ℕ}
    (hj : (j : ℕ∞) < matroidFCut M 1) : matroidHyperplanesOfCorank M j = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ ?_
  obtain ⟨hHyp, hnc⟩ := mem_matroidHyperplanesOfCorank_iff_ncard_sdiff.mp hH
  have hcomp : (M.E \ (H : Set α)).Finite := M.ground_finite.subset sdiff_subset
  refine hj.not_ge (matroidFCut_le_iff.mpr ⟨hcomp.toFinset,
    by rw [hcomp.coe_toFinset]; exact sdiff_subset, ?_,
    by rw [← Set.ncard_eq_toFinset_card _ hcomp, hnc]⟩)
  rw [hcomp.coe_toFinset, sdiff_sdiff_cancel_left hHyp.subset_ground]
  exact (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hHyp).2

private lemma sum_ofMatroid_rk_singleton (M : Matroid α) [M.Finite] [M.Loopless]
    {F : Finset α} (hFE : (F : Set α) ⊆ M.E) :
    ∑ e ∈ F, (Polymatroid.ofMatroid M).rk {e} = F.card := by
  rw [Finset.sum_congr rfl fun e he ↦ by
    rw [Polymatroid.ofMatroid_rk,
      (M.isNonloop_of_loopless (hFE (Finset.mem_coe.mpr he))).indep.rk_eq_ncard,
      Set.ncard_singleton], Finset.sum_const, smul_eq_mul, mul_one]

private lemma indep_finset_iff_rk_eq_card (M : Matroid α) {X : Finset α}
    (hXE : (X : Set α) ⊆ M.E) : M.Indep (X : Set α) ↔ M.rk (X : Set α) = X.card := by
  rw [← M.nullity_eq_zero_iff_indep hXE X.finite_toSet, Matroid.nullity_def,
    inter_eq_self_of_subset_left hXE, Set.ncard_coe_finset]
  have hle := M.rk_le_ncard X.finite_toSet; rw [Set.ncard_coe_finset] at hle; omega

/-- Repaired Remark `L411` (`excess (P(M)) = |E| - rank(M)` when `[M.Loopless]`). -/
theorem excess_ofMatroid (M : Matroid α) [M.Finite] [M.Loopless] :
    excess (Polymatroid.ofMatroid M) = M.E.ncard - M.rank := by
  have hto : (Polymatroid.ofMatroid M).finite_ground.toFinset = M.ground_finite.toFinset := by
    ext e; simp [Polymatroid.ofMatroid_ground]
  rw [excess_def, hto, Polymatroid.ofMatroid_r,
    sum_ofMatroid_rk_singleton M (by rw [M.ground_finite.coe_toFinset]),
    Set.ncard_eq_toFinset_card M.E M.ground_finite]

/-- Repaired Remark `L411` (`r'_k(P(M)) = f'_k(M)` when `[M.Loopless]`). -/
theorem eRPrimeCut_ofMatroid (M : Matroid α) [M.Finite] [M.Loopless] (k : ℕ) :
    eRPrimeCut (Polymatroid.ofMatroid M) k = matroidFPrimeCut M k := by
  refine enat_eq_of_le_natCast_iff fun m ↦ ?_
  rw [eRPrimeCut_le_iff, matroidFPrimeCut_le_iff_le, Polymatroid.ofMatroid_ground]
  exact exists_congr fun F ↦ and_congr_right fun hFE ↦ and_congr_left fun _ ↦ by
    rw [Polymatroid.ofMatroid_rk, sum_ofMatroid_rk_singleton M hFE]

private lemma isCircuit_ofMatroid_finset_iff (M : Matroid α) [M.Finite] [M.Loopless]
    (C : Finset α) : IsCircuit (Polymatroid.ofMatroid M) (C : Set α) ↔ M.IsCircuit (C : Set α) := by
  classical
  rw [isCircuit_finset_iff, Polymatroid.ofMatroid_ground,
    Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨fun ⟨hCE, hrkC, hmin⟩ ↦ ?_, fun ⟨hdep, hind⟩ ↦ ?_⟩
  · rw [Polymatroid.ofMatroid_rk, sum_ofMatroid_rk_singleton M hCE] at hrkC
    refine ⟨(Matroid.not_indep_iff hCE).mp fun hi ↦ ?_, fun e he ↦ ?_⟩
    · have := (indep_finset_iff_rk_eq_card M hCE).mp hi; omega
    · have herE := (Finset.coe_subset.mpr (Finset.erase_subset e C)).trans hCE
      have hm := hmin e (Finset.mem_coe.mp he)
      rw [Polymatroid.ofMatroid_rk, sum_ofMatroid_rk_singleton M herE,
        ← indep_finset_iff_rk_eq_card M herE, Finset.coe_erase] at hm; exact hm
  · have hCE : (C : Set α) ⊆ M.E := hdep.subset_ground
    obtain ⟨e, he⟩ : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [hemp, Finset.coe_empty] at hdep; exact hdep.not_indep M.empty_indep
    have := (indep_finset_iff_rk_eq_card M
      ((Finset.coe_subset.mpr (Finset.erase_subset e C)).trans hCE)).mp
      (by simpa [Finset.coe_erase] using hind e he)
    have := M.rk_mono (Finset.coe_subset.mpr (Finset.erase_subset e C))
    have hle := M.rk_le_ncard C.finite_toSet; rw [Set.ncard_coe_finset] at hle
    have : M.rk (C : Set α) ≠ C.card :=
      fun heq ↦ hdep.not_indep ((indep_finset_iff_rk_eq_card M hCE).mpr heq)
    have := Finset.card_erase_add_one he
    refine ⟨hCE, by rw [Polymatroid.ofMatroid_rk, sum_ofMatroid_rk_singleton M hCE]; omega,
      fun x hx ↦ ?_⟩
    have herE := (Finset.coe_subset.mpr (Finset.erase_subset x C)).trans hCE
    rw [Polymatroid.ofMatroid_rk, sum_ofMatroid_rk_singleton M herE,
      ← indep_finset_iff_rk_eq_card M herE, Finset.coe_erase]
    exact hind x hx

/-- Repaired Remark `L411` (`C_j(P(M)) = C_j(M)` when `[M.Loopless]`). -/
theorem circuitsOfCard_ofMatroid (M : Matroid α) [M.Finite] [M.Loopless] (j : ℕ) :
    circuitsOfCard (Polymatroid.ofMatroid M) j = matroidCircuitsOfCard M j := by
  ext C; rw [mem_circuitsOfCard_iff, mem_matroidCircuitsOfCard_iff, isCircuit_ofMatroid_finset_iff]

/-- Unconditional Whitney duality `f'_k(M) = f_k(M✶)` for every finite matroid `M`. -/
theorem matroidFPrimeCut_eq_matroidFCut_dual (M : Matroid α) [M.Finite] (k : ℕ) :
    matroidFPrimeCut M k = matroidFCut M✶ k := by
  refine enat_eq_of_le_natCast_iff fun m ↦ ?_
  rw [matroidFPrimeCut_le_iff, matroidFCut_le_iff, Matroid.dual_ground]
  refine exists_congr fun F ↦ and_congr_right fun hFE ↦ and_congr_left fun _ ↦ ?_
  have hdual := M.dual_rk_add_rank (sdiff_subset : M.E \ (F : Set α) ⊆ M.E)
  have := M.rank_add_dual_rank; have hnc := Set.ncard_sdiff_add_ncard_of_subset hFE M.ground_finite
  rw [Set.ncard_coe_finset] at hnc; rw [sdiff_sdiff_cancel_left hFE] at hdual; omega

/-- Unconditional Whitney duality `|C_j(M)| = |H_j(M✶)|` for every finite matroid `M`. -/
theorem card_matroidCircuitsOfCard_eq_dual (M : Matroid α) [M.Finite] (j : ℕ) :
    (matroidCircuitsOfCard M j).card = (matroidHyperplanesOfCorank M✶ j).card := by
  classical
  have hto : M✶.ground_finite.toFinset = M.ground_finite.toFinset := by
    ext e; simp [Matroid.dual_ground]
  refine Finset.card_bij (fun C _ ↦ M.ground_finite.toFinset \ C)
    (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ h ↦ ?_) (fun H hH ↦ ?_)
  · obtain ⟨hc, hj⟩ := mem_matroidCircuitsOfCard_iff.mp hC
    have hCsub : C ⊆ M.ground_finite.toFinset :=
      fun e he ↦ M.ground_finite.mem_toFinset.mpr (hc.subset_ground he)
    have hcocirc : M✶.IsCocircuit (C : Set α) := by rwa [Matroid.isCocircuit_def, Matroid.dual_dual]
    rw [mem_matroidHyperplanesOfCorank_iff, hto,
      show ((M.ground_finite.toFinset \ C : Finset α) : Set α) = M✶.E \ (C : Set α) by
        ext e; simp [Matroid.dual_ground]]
    exact ⟨(Matroid.isCocircuit_iff_compl_isHyperplane.mp hcocirc).1,
      by have := Finset.card_sdiff_add_card_eq_card hCsub; omega⟩
  · rw [← Finset.sdiff_sdiff_eq_self (fun e he ↦ M.ground_finite.mem_toFinset.mpr
        ((mem_matroidCircuitsOfCard_iff.mp hC₁).1.subset_ground he)),
      ← Finset.sdiff_sdiff_eq_self (fun e he ↦ M.ground_finite.mem_toFinset.mpr
        ((mem_matroidCircuitsOfCard_iff.mp hC₂).1.subset_ground he)), h]
  · obtain ⟨hHyp, hj⟩ := mem_matroidHyperplanesOfCorank_iff.mp hH
    have hHsub : H ⊆ M.ground_finite.toFinset := fun e he ↦
      M.ground_finite.mem_toFinset.mpr (M.dual_ground ▸ hHyp.subset_ground he)
    refine ⟨M.ground_finite.toFinset \ H, ?_, Finset.sdiff_sdiff_eq_self hHsub⟩
    have hcocirc := (Matroid.isHyperplane_iff_compl_isCocircuit.mp hHyp).1
    rw [Matroid.isCocircuit_def, Matroid.dual_dual] at hcocirc; rw [hto] at hj
    rw [mem_matroidCircuitsOfCard_iff,
      show ((M.ground_finite.toFinset \ H : Finset α) : Set α) = M✶.E \ (H : Set α) by
        ext e; simp [Matroid.dual_ground]]
    exact ⟨hcocirc, by have := Finset.card_sdiff_add_card_eq_card hHsub; omega⟩

/-- `C_j(M) = ∅` whenever `(j : ℕ∞) < matroidFPrimeCut M 1` (`L102`). -/
theorem matroidCircuitsOfCard_eq_empty_of_lt {M : Matroid α} [M.Finite] {j : ℕ}
    (hj : (j : ℕ∞) < matroidFPrimeCut M 1) : matroidCircuitsOfCard M j = ∅ := by
  rw [← Finset.card_eq_zero, card_matroidCircuitsOfCard_eq_dual, Finset.card_eq_zero]
  exact matroidHyperplanesOfCorank_eq_empty_of_lt (matroidFPrimeCut_eq_matroidFCut_dual M 1 ▸ hj)

/-- Theorem `\ref{connected}`(i) (`L96`, Laurent form, unconditional for `(i : ℕ∞) < f_2(M)`). -/
theorem toLaurent_aeval_one_X_tuttePoly_eq_of_lt (M : Matroid α) [M.Finite] {i : ℕ}
    (hi : (i : ℕ∞) < matroidFCut M 2) :
    (toLaurent (MvPolynomial.aeval ![(1 : Polynomial ℤ), X] M.tuttePoly)).coeff
        ((M.E.ncard : ℤ) - (M.rank : ℤ) - (i : ℤ)) =
      (Nat.choose (M.rank + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (M.rank + i - 1 - j) (i - j) : ℤ) *
          ((matroidHyperplanesOfCorank M j).card : ℤ) := by
  rw [M.toLaurent_aeval_one_X_tuttePoly_apply, Matroid.toBasePolymatroid_def,
    coeff_exteriorPoly_eq_of_lt_eRCut (Polymatroid.ofMatroid M) (by rwa [eRCut_ofMatroid]),
    Polymatroid.ofMatroid_r]; simp only [hyperplanesOfCorank_ofMatroid]

/-- Theorem `\ref{connected}`(i) (`L96`, `Polynomial.coeff` form when `i ≤ |E| - d`). -/
theorem coeff_aeval_one_X_tuttePoly_eq_of_lt (M : Matroid α) [M.Finite] {i : ℕ}
    (hi : (i : ℕ∞) < matroidFCut M 2) (hile : i ≤ M.E.ncard - M.rank) :
    (MvPolynomial.aeval ![(1 : Polynomial ℤ), X] M.tuttePoly).coeff (M.E.ncard - M.rank - i) =
      (Nat.choose (M.rank + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (M.rank + i - 1 - j) (i - j) : ℤ) *
          ((matroidHyperplanesOfCorank M j).card : ℤ) := by
  rw [M.coeff_aeval_one_X_tuttePoly_eq_coeff_exteriorPoly hile,
    ← M.toLaurent_aeval_one_X_tuttePoly_apply, toLaurent_aeval_one_X_tuttePoly_eq_of_lt M hi]

/-- Theorem `\ref{connected}`(ii) (`L97`, Laurent form, unconditional on finite matroids). -/
theorem toLaurent_aeval_X_one_tuttePoly_eq_of_lt (M : Matroid α) [M.Finite] {i : ℕ}
    (hi : (i : ℕ∞) < matroidFPrimeCut M 2) :
    (toLaurent (MvPolynomial.aeval ![X, (1 : Polynomial ℤ)] M.tuttePoly)).coeff
        ((M.rank : ℤ) - (i : ℤ)) =
      (Nat.choose (M.E.ncard - M.rank + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (M.E.ncard - M.rank + i - 1 - j) (i - j) : ℤ) *
          ((matroidCircuitsOfCard M j).card : ℤ) := by
  have hd_rank : M✶.rank = M.E.ncard - M.rank := by have := M.rank_add_dual_rank; omega
  rw [M.toLaurent_aeval_X_one_tuttePoly_apply, ← Matroid.dual_toBasePolymatroid_exteriorPoly,
    ← M✶.toLaurent_aeval_one_X_tuttePoly_apply,
    toLaurent_aeval_one_X_tuttePoly_eq_of_lt M✶
      (by rwa [← matroidFPrimeCut_eq_matroidFCut_dual]), hd_rank]
  simp only [card_matroidCircuitsOfCard_eq_dual]

/-- Theorem `\ref{connected}`(ii) (`L97`, `Polynomial.coeff` form when `i ≤ d`, unconditional). -/
theorem coeff_aeval_X_one_tuttePoly_eq_of_lt (M : Matroid α) [M.Finite] {i : ℕ}
    (hi : (i : ℕ∞) < matroidFPrimeCut M 2) (hile : i ≤ M.rank) :
    (MvPolynomial.aeval ![X, (1 : Polynomial ℤ)] M.tuttePoly).coeff (M.rank - i) =
      (Nat.choose (M.E.ncard - M.rank + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (M.E.ncard - M.rank + i - 1 - j) (i - j) : ℤ) *
          ((matroidCircuitsOfCard M j).card : ℤ) := by
  rw [M.coeff_aeval_X_one_tuttePoly_eq_coeff_interiorPoly hile,
    ← M.toLaurent_aeval_X_one_tuttePoly_apply, toLaurent_aeval_X_one_tuttePoly_eq_of_lt M hi]

/-- Direct `Polymatroid.ofMatroid M` proof of Theorem `\ref{connected}`(ii) under `[M.Loopless]`. -/
theorem toLaurent_aeval_X_one_tuttePoly_eq_of_lt_loopless (M : Matroid α) [M.Finite] [M.Loopless]
    {i : ℕ} (hi : (i : ℕ∞) < matroidFPrimeCut M 2) :
    (toLaurent (MvPolynomial.aeval ![X, (1 : Polynomial ℤ)] M.tuttePoly)).coeff
        ((M.rank : ℤ) - (i : ℤ)) =
      (Nat.choose (M.E.ncard - M.rank + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (M.E.ncard - M.rank + i - 1 - j) (i - j) : ℤ) *
          ((matroidCircuitsOfCard M j).card : ℤ) := by
  rw [M.toLaurent_aeval_X_one_tuttePoly_apply, Matroid.toBasePolymatroid_def,
    coeff_interiorPoly_eq_of_lt_eRPrimeCut (Polymatroid.ofMatroid M)
      (by rwa [eRPrimeCut_ofMatroid]), excess_ofMatroid]; simp only [circuitsOfCard_ofMatroid]
end MatroidSpecialization

/-! ### 2. Maximal-Coefficient Criteria (`L113–115`, `L412`, `L442–445`) -/

section MaximalCoefficientCriteria
variable {α : Type*}

private lemma ringChoose_nat_add_sub_one (d i : ℕ) :
    Ring.choose ((d : ℤ) + (i : ℤ) - 1) i = (Nat.choose (d + i - 1) i : ℤ) := by
  cases i with
  | zero => simp
  | succ m =>
    rw [show (d : ℤ) + ((m + 1 : ℕ) : ℤ) - 1 = ((d + m : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast]; rfl

/-- Corollary `\ref{connected-exterior}` (`L113–115`), unconditional for `k ≤ P.E.ncard`. -/
theorem forall_coeff_exteriorPoly_eq_choose_iff_of_le (P : Polymatroid α) {k : ℕ}
    (hk : k ≤ P.E.ncard) :
    (∀ i ≤ k, P.toBasePolymatroid.exteriorPoly.coeff i = (Nat.choose (P.r + i - 1) i : ℤ)) ↔
      ∀ J : Set α, J ⊆ P.E → J.ncard = k → P.rk (P.E \ J) = P.r := by
  simp_rw [← ringChoose_nat_add_sub_one]
  exact P.forall_coeff_exteriorPoly_toBasePolymatroid_eq_choose_iff_of_le hk

private lemma forall_hyperplanesOfCorank_eq_empty_of_rk_sdiff {P : Polymatroid α} {k : ℕ}
    (hk : k ≤ P.E.ncard) (hfull : ∀ J : Set α, J ⊆ P.E → J.ncard = k → P.rk (P.E \ J) = P.r) :
    ∀ j ≤ k, hyperplanesOfCorank P j = ∅ := by
  classical
  have hle := (P.forall_coeff_exteriorPoly_toBasePolymatroid_eq_choose_iff k).mp
    ((P.forall_coeff_exteriorPoly_toBasePolymatroid_eq_choose_iff_of_le hk).mpr hfull)
  intro j hj; refine Finset.eq_empty_iff_forall_notMem.mpr fun H hH ↦ ?_
  obtain ⟨hHE, _, hrk, hcard⟩ := mem_hyperplanesOfCorank_iff_sdiff_card.mp hH
  have hnc : (P.E \ (H : Set α)).ncard = j := by
    rw [show P.E \ (H : Set α) = ((P.finite_ground.toFinset \ H : Finset α) : Set α) by ext e; simp,
      Set.ncard_coe_finset, hcard]
  have heq := hle (P.E \ (H : Set α)) sdiff_subset (hnc.trans_le hj)
  rw [sdiff_sdiff_cancel_left hHE] at heq; omega

/-- Repaired Remark `L412` (`k ≤ P.E.ncard`, under unit drops on spanning sets). -/
theorem forall_hyperplanesOfCorank_eq_empty_iff_of_unit_drop {P : Polymatroid α} {k : ℕ}
    (hk : k ≤ P.E.ncard)
    (hdrop : ∀ ⦃I : Set α⦄, I ⊆ P.E → P.rk I = P.r → ∀ e ∈ I, P.r ≤ P.rk (I \ {e}) + 1) :
    (∀ j ≤ k, hyperplanesOfCorank P j = ∅) ↔
      ∀ J : Set α, J ⊆ P.E → J.ncard = k → P.rk (P.E \ J) = P.r := by
  classical
  refine ⟨fun hemp J hJE hJcard ↦ ?_, forall_hyperplanesOfCorank_eq_empty_of_rk_sdiff hk⟩
  suffices ∀ S : Finset α, (S : Set α) ⊆ P.E → S.card ≤ k → P.rk (P.E \ (S : Set α)) = P.r by
    have hJfin : J.Finite := P.finite_ground.subset hJE
    simpa [hJfin.coe_toFinset] using this hJfin.toFinset (by simp [hJE])
      ((Set.ncard_eq_toFinset_card J hJfin).symm.trans_le hJcard.le)
  intro S; induction S using Finset.induction_on with
  | empty => intro _ _; rw [Finset.coe_empty, sdiff_empty, P.rk_ground]
  | @insert e s hes ih =>
    intro hSE hScard
    have hsE : (s : Set α) ⊆ P.E := (Finset.coe_subset.mpr (Finset.subset_insert e s)).trans hSE
    have hprev := ih hsE ((Finset.card_le_card (Finset.subset_insert e s)).trans hScard)
    have he_mem : e ∈ P.E \ (s : Set α) :=
      ⟨hSE (Finset.mem_coe.mpr (Finset.mem_insert_self e s)), fun h ↦ hes (Finset.mem_coe.mp h)⟩
    have hsdiff_eq : (P.E \ (s : Set α)) \ {e} = P.E \ ((insert e s : Finset α) : Set α) := by
      ext x; by_cases hx : x = e <;> simp [hx, hes]
    have hstep := hsdiff_eq ▸ hdrop sdiff_subset hprev e he_mem
    rcases eq_or_lt_of_le (P.rk_le_r (P.E \ ↑(insert e s))) with heq | hlt
    · exact heq
    · have hcl_fin : (P.closure (P.E \ ↑(insert e s))).Finite :=
        P.finite_ground.subset (P.closure_subset_ground _)
      let Hf := hcl_fin.toFinset
      have hsub : P.finite_ground.toFinset \ Hf ⊆ insert e s := fun x hx ↦ by
        obtain ⟨hxE, hxHf⟩ := Finset.mem_sdiff.mp hx; by_contra hxS
        have hxPE : x ∈ P.E := P.finite_ground.mem_toFinset.mp hxE
        have hxmem : x ∈ P.E \ ((insert e s : Finset α) : Set α) := ⟨hxPE, by simpa using hxS⟩
        exact hxHf (hcl_fin.mem_toFinset.mpr ((P.mem_closure_iff _ x).mpr
          ⟨hxPE, by rw [insert_eq_of_mem hxmem]⟩))
      let q := (P.finite_ground.toFinset \ Hf).card
      have hmem : Hf ∈ hyperplanesOfCorank P q := by
        rw [mem_hyperplanesOfCorank_iff_sdiff_card, hcl_fin.coe_toFinset]
        exact ⟨P.closure_subset_ground _, (isFlat_def P _).mpr (P.closure_closure _),
          by rw [P.rk_closure]; omega, rfl⟩
      exact False.elim (Finset.notMem_empty Hf
        (hemp q ((Finset.card_le_card hsub).trans hScard) ▸ hmem))

/-- Repaired Remark `L412` at `k = 1` under `∀ t ∈ P.E, P.r ≤ P.rk (P.E \ {t}) + 1`. -/
theorem hyperplanesOfCorank_one_eq_empty_iff_of_rk_sdiff_le {P : Polymatroid α}
    (hE : 1 ≤ P.E.ncard) (hdrop : ∀ t ∈ P.E, P.r ≤ P.rk (P.E \ {t}) + 1) :
    (∀ j ≤ 1, hyperplanesOfCorank P j = ∅) ↔
      ∀ J : Set α, J ⊆ P.E → J.ncard = 1 → P.rk (P.E \ J) = P.r := by
  classical
  refine ⟨fun hemp J hJE hJ1 ↦ ?_, forall_hyperplanesOfCorank_eq_empty_of_rk_sdiff hE⟩
  obtain ⟨t, rfl⟩ := Set.ncard_eq_one.mp hJ1; have ht : t ∈ P.E := hJE (mem_singleton t)
  rcases eq_or_lt_of_le (P.rk_le_r (P.E \ {t})) with heq | hlt
  · exact heq
  · have hmem := (erase_mem_hyperplanesOfCorank_one_iff
      (P.finite_ground.mem_toFinset.mpr ht)).mpr (by have := hdrop t ht; omega)
    exact False.elim (Finset.notMem_empty _ (hemp 1 le_rfl ▸ hmem))

private lemma forall_dual_sdiff_rk_eq_r_iff (P : Polymatroid α) (k : ℕ) :
    (∀ J : Set α, J ⊆ P.dual.E → J.ncard = k → P.dual.rk (P.dual.E \ J) = P.dual.r) ↔
      ∀ J : Finset α, (J : Set α) ⊆ P.E → J.card = k → ∑ e ∈ J, P.rk {e} = P.rk (J : Set α) := by
  classical
  have hiff : ∀ {J : Finset α}, (J : Set α) ⊆ P.E →
      (P.dual.rk (P.dual.E \ (J : Set α)) = P.dual.r ↔ ∑ e ∈ J, P.rk {e} = P.rk (J : Set α)) :=
    fun {J} hJE ↦ by
      let S := P.finite_ground.toFinset \ J
      have hSco : (S : Set α) = P.E \ (J : Set α) := by ext e; simp [S]
      have h1 := P.dual_rk_finset_add_r (S := S) (hSco ▸ sdiff_subset)
      rw [hSco, sdiff_sdiff_cancel_left hJE] at h1; have := P.dual_r_add_r
      have : (∑ e ∈ J, P.rk {e}) + ∑ e ∈ S, P.rk {e} = ∑ e ∈ P.finite_ground.toFinset, P.rk {e} :=
        by rw [add_comm, Finset.sum_sdiff (fun e he ↦ P.finite_ground.mem_toFinset.mpr (hJE he))]
      rw [Polymatroid.dual_ground]; omega
  refine ⟨fun h J hJE hp ↦ (hiff hJE).mp
      (h (J : Set α) (Polymatroid.dual_ground P ▸ hJE) (by rwa [Set.ncard_coe_finset])),
    fun h J hJE hp ↦ ?_⟩
  rw [Polymatroid.dual_ground] at hJE; have hJfin : J.Finite := P.finite_ground.subset hJE
  simpa [hJfin.coe_toFinset] using (hiff (by simp [hJE])).mpr
    (h hJfin.toFinset (by simp [hJE]) (by rwa [← Set.ncard_eq_toFinset_card J hJfin]))

/-- Repaired Remark `L442` (`k ≤ P.E.ncard`, under `∀ e ∈ P.E, P.rk {e} ≤ 1`). -/
theorem forall_circuitsOfCard_eq_empty_iff_of_rk_singleton_le_one {P : Polymatroid α} {k : ℕ}
    (hk : k ≤ P.E.ncard) (hunit : ∀ e ∈ P.E, P.rk {e} ≤ 1) :
    (∀ j ≤ k, circuitsOfCard P j = ∅) ↔
      ∀ J : Finset α, (J : Set α) ⊆ P.E → J.card = k → ∑ e ∈ J, P.rk {e} = P.rk (J : Set α) := by
  classical
  have hk_d : k ≤ P.dual.E.ncard := by rwa [Polymatroid.dual_ground]
  have hdrop_d : ∀ ⦃I : Set α⦄, I ⊆ P.dual.E → P.dual.rk I = P.dual.r →
      ∀ e ∈ I, P.dual.r ≤ P.dual.rk (I \ {e}) + 1 := fun I hIE hIr e heI ↦ by
    rw [Polymatroid.dual_ground] at hIE; have hIfin : I.Finite := P.finite_ground.subset hIE
    let If := hIfin.toFinset; have hIcoe : (If : Set α) = I := hIfin.coe_toFinset
    have her_coe : ((If.erase e : Finset α) : Set α) = I \ {e} := by rw [Finset.coe_erase, hIcoe]
    have h1 := P.dual_rk_finset_add_r (S := If) (hIcoe.symm ▸ hIE)
    have h2 := P.dual_rk_finset_add_r (S := If.erase e)
      (her_coe.symm ▸ Set.sdiff_subset.trans hIE)
    rw [hIcoe, hIr] at h1; rw [her_coe] at h2
    have := P.rk_mono (sdiff_subset_sdiff_right (Set.sdiff_subset : I \ {e} ⊆ I) :
      P.E \ I ⊆ P.E \ (I \ {e}))
    have := Finset.add_sum_erase If (fun x ↦ P.rk {x}) (hIfin.mem_toFinset.mpr heI)
    have := hunit e (hIE heI); omega
  have heq : (∀ j ≤ k, circuitsOfCard P j = ∅) ↔ ∀ j ≤ k, hyperplanesOfCorank P.dual j = ∅ :=
    forall₂_congr fun j _ ↦ by
      rw [← Finset.card_eq_zero, ← Finset.card_eq_zero,
        card_circuitsOfCard_eq_card_hyperplanesOfCorank_dual]
  rw [heq, forall_hyperplanesOfCorank_eq_empty_iff_of_unit_drop hk_d hdrop_d,
    forall_dual_sdiff_rk_eq_r_iff P k]

/-- Corollary `\ref{connected-interior}` (`L443–445`), unconditional for `k ≤ P.E.ncard`. -/
theorem forall_coeff_interiorPoly_eq_choose_iff_of_le (P : Polymatroid α) {k : ℕ}
    (hk : k ≤ P.E.ncard) :
    (∀ i ≤ k, P.toBasePolymatroid.interiorPoly.coeff i =
        (Nat.choose (excess P + i - 1) i : ℤ)) ↔
      ∀ J : Finset α, (J : Set α) ⊆ P.E → J.card = k → ∑ e ∈ J, P.rk {e} = P.rk (J : Set α) := by
  rw [← dual_exteriorPoly_eq_interiorPoly, excess_eq_dual_r,
    forall_coeff_exteriorPoly_eq_choose_iff_of_le P.dual (by rwa [Polymatroid.dual_ground]),
    forall_dual_sdiff_rk_eq_r_iff P k]
end MaximalCoefficientCriteria

/-! ### 3. Worked Benchmark (Example `\ref{EX}`, `L416–421`) -/

section ExampleEX
/-- Subset rank table on `Fin 5` (`0..4` representing `1..5`) from Example `\ref{EX}` (`L417`). -/
def exampleEXFinsetRank (I : Finset (Fin 5)) : ℕ :=
  if I = ∅ then 0
  else if I ∈ ({({0} : Finset (Fin 5)), {2}} : Finset (Finset (Fin 5))) then 1
  else if I ∈ ({{1}, {3}, {4}, {0, 1}, {0, 2}, {1, 2}, {3, 4}, {0, 1, 2}} :
      Finset (Finset (Fin 5))) then 2
  else 3

private def exWeight1 : Fin 5 → ℕ | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0
private def exWeight2 : Fin 5 → ℕ | 3 => 2 | 4 => 2 | _ => 0

private lemma exampleEXFinsetRank_eq_min (I : Finset (Fin 5)) :
    exampleEXFinsetRank I =
      min 3 (min 2 (∑ x ∈ I, exWeight1 x) + min 2 (∑ x ∈ I, exWeight2 x)) := by revert I; decide

private lemma sum_mono_nat (f : Fin 5 → ℕ) {A B : Finset (Fin 5)} (hAB : A ⊆ B) :
    ∑ x ∈ A, f x ≤ ∑ x ∈ B, f x :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ Nat.zero_le _

/-- The `5`-element polymatroid `P` of Example `\ref{EX}` (`L417`). -/
noncomputable def exampleEX : Polymatroid (Fin 5) :=
  Polymatroid.ofSetRank Set.univ Set.finite_univ
    (fun S ↦ exampleEXFinsetRank (Set.toFinite S).toFinset) (by simp [exampleEXFinsetRank])
    (fun X Y hXY _ ↦ by
      rw [exampleEXFinsetRank_eq_min, exampleEXFinsetRank_eq_min]
      have hsub : (Set.toFinite X).toFinset ⊆ (Set.toFinite Y).toFinset := by simpa using hXY
      have := sum_mono_nat exWeight1 hsub; have := sum_mono_nat exWeight2 hsub; omega)
    (fun X Y _ _ ↦ by
      let A := (Set.toFinite X).toFinset; let B := (Set.toFinite Y).toFinset
      rw [show (Set.toFinite (X ∩ Y)).toFinset = A ∩ B by ext; simp [A, B],
        show (Set.toFinite (X ∪ Y)).toFinset = A ∪ B by ext; simp [A, B]]
      change exampleEXFinsetRank (A ∩ B) + exampleEXFinsetRank (A ∪ B) ≤
        exampleEXFinsetRank A + exampleEXFinsetRank B
      simp only [exampleEXFinsetRank_eq_min]
      have := sum_mono_nat exWeight1 (Finset.inter_subset_left : A ∩ B ⊆ A)
      have := sum_mono_nat exWeight1 (Finset.inter_subset_right : A ∩ B ⊆ B)
      have := sum_mono_nat exWeight2 (Finset.inter_subset_left : A ∩ B ⊆ A)
      have := sum_mono_nat exWeight2 (Finset.inter_subset_right : A ∩ B ⊆ B)
      have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := exWeight1)
      have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := exWeight2); omega)

/-- Ground set of `exampleEX` is `Set.univ : Set (Fin 5)`. -/
@[simp] lemma exampleEX_ground : exampleEX.E = Set.univ := by rfl

/-- Rank of any finset `I : Finset (Fin 5)` in `exampleEX` equals `exampleEXFinsetRank I`. -/
@[simp] lemma exampleEX_rk_finset (I : Finset (Fin 5)) :
    exampleEX.rk (I : Set (Fin 5)) = exampleEXFinsetRank I := by
  rw [exampleEX, Polymatroid.ofSetRank_rk, inter_univ]; congr 1; ext; simp

/-- Total rank `exampleEX.r = 3` (`L417`). -/
@[simp] theorem exampleEX_r : exampleEX.r = 3 := by
  rw [Polymatroid.r_def, exampleEX_ground, ← Finset.coe_univ, exampleEX_rk_finset]; decide

private lemma exampleEX_toFinset_ground :
    exampleEX.finite_ground.toFinset = (Finset.univ : Finset (Fin 5)) := by
  ext x; simp [exampleEX_ground]

/-- Cut invariant `eRCut exampleEX 2 = 4` (`r_2(P) = 4` in `L417`). -/
theorem exampleEX_eRCut_two : eRCut exampleEX 2 = 4 := by
  refine le_antisymm ?_ ((le_eRCut_iff (m := 4)).mpr fun F _ hrk ↦ ?_)
  · refine eRCut_le_iff.mpr ⟨(({0} : Finset (Fin 5)) : Set (Fin 5)), subset_univ _,
      by rw [exampleEX_rk_finset, exampleEX_r]; decide, ?_⟩
    rw [show exampleEX.E \ (({0} : Finset (Fin 5)) : Set (Fin 5)) =
        (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) by
        ext x; fin_cases x <;> simp [exampleEX_ground], Set.ncard_coe_finset]; decide
  · have hFfin : F.Finite := Set.toFinite F
    rw [← hFfin.coe_toFinset, exampleEX_rk_finset, exampleEX_r] at hrk
    have hcard : hFfin.toFinset.card ≤ 1 := by
      generalize hFfin.toFinset = S at hrk ⊢; revert S; decide
    have hs := Set.ncard_sdiff_add_ncard_of_subset (subset_univ F) Set.finite_univ
    rw [show (Set.univ : Set (Fin 5)).ncard = 5 by simp,
      Set.ncard_eq_toFinset_card F hFfin, ← exampleEX_ground] at hs; omega

/-- Natural-number cut invariant `rCut exampleEX 2 = 4` (`L417`). -/
theorem exampleEX_rCut_two : rCut exampleEX 2 = 4 :=
  Nat.cast_inj (R := ℕ∞).mp <|
    (coe_rCut_of_le (by rw [exampleEX_r]; decide)).trans exampleEX_eRCut_two

private lemma mem_hyperplanesOfCorank_exampleEX_iff (j : ℕ) (H : Finset (Fin 5)) :
    H ∈ hyperplanesOfCorank exampleEX j ↔
      (∀ e : Fin 5, e ∉ H → exampleEXFinsetRank H < exampleEXFinsetRank (insert e H)) ∧
        exampleEXFinsetRank H + 1 = 3 ∧ H.card + j = 5 := by
  rw [mem_hyperplanesOfCorank_iff, exampleEX_toFinset_ground, isFlat_iff_forall, exampleEX_ground,
    exampleEX_rk_finset, exampleEX_r, show (Finset.univ : Finset (Fin 5)).card = 5 by decide]
  refine ⟨fun ⟨_, ⟨_, hf⟩, hrk, hc⟩ ↦ ⟨fun e he ↦ ?_, hrk, hc⟩,
    fun ⟨hf, hrk, hc⟩ ↦ ⟨subset_univ _, ⟨subset_univ _, fun e he ↦ ?_⟩, hrk, hc⟩⟩
  · have h := hf e ⟨mem_univ e, he⟩; rwa [← Finset.coe_insert, exampleEX_rk_finset] at h
  · rw [← Finset.coe_insert, exampleEX_rk_finset]; exact hf e he.2

/-- `hyperplanesOfCorank exampleEX 0 = ∅` (`L417`). -/
theorem exampleEX_hyperplanesOfCorank_zero : hyperplanesOfCorank exampleEX 0 = ∅ :=
  hyperplanesOfCorank_zero exampleEX

/-- `hyperplanesOfCorank exampleEX 1 = ∅` (`L417`). -/
theorem exampleEX_hyperplanesOfCorank_one : hyperplanesOfCorank exampleEX 1 = ∅ := by
  ext H; rw [mem_hyperplanesOfCorank_exampleEX_iff]; simp only [Finset.notMem_empty, iff_false]
  revert H; decide

/-- `hyperplanesOfCorank exampleEX 2 = {{0, 1, 2}}` (`H_2(P) = {{1, 2, 3}}` in `L417`). -/
theorem exampleEX_hyperplanesOfCorank_two : hyperplanesOfCorank exampleEX 2 = {{0, 1, 2}} := by
  ext H; rw [mem_hyperplanesOfCorank_exampleEX_iff, Finset.mem_singleton]; revert H; decide

/-- `hyperplanesOfCorank exampleEX 3 = {{3, 4}}` (`H_3(P) = {{4, 5}}` in `L417`). -/
theorem exampleEX_hyperplanesOfCorank_three : hyperplanesOfCorank exampleEX 3 = {{3, 4}} := by
  ext H; rw [mem_hyperplanesOfCorank_exampleEX_iff, Finset.mem_singleton]; revert H; decide

private abbrev ExBox := Fin 2 × Fin 3 × Fin 2 × Fin 3 × Fin 3
private def exBoxToVec (b : ExBox) : Fin 5 → ℤ
  | 0 => b.1.1 | 1 => b.2.1.1 | 2 => b.2.2.1.1 | 3 => b.2.2.2.1.1 | 4 => b.2.2.2.2.1

private lemma exBoxToVec_injective : Function.Injective exBoxToVec := fun x y h ↦ by
  rcases x with ⟨a0, a1, a2, a3, a4⟩; rcases y with ⟨b0, b1, b2, b3, b4⟩
  exact Prod.ext (Fin.ext (Int.ofNat.inj (congrFun h 0)))
    (Prod.ext (Fin.ext (Int.ofNat.inj (congrFun h 1)))
      (Prod.ext (Fin.ext (Int.ofNat.inj (congrFun h 2)))
        (Prod.ext (Fin.ext (Int.ofNat.inj (congrFun h 3)))
          (Fin.ext (Int.ofNat.inj (congrFun h 4))))))

private def validExBoxes : Finset ExBox :=
  Finset.univ.filter fun b ↦ b.1.1 + b.2.1.1 + b.2.2.1.1 ≤ 2 ∧ b.2.2.2.1.1 + b.2.2.2.2.1 ≤ 2 ∧
    b.1.1 + b.2.1.1 + b.2.2.1.1 + b.2.2.2.1.1 + b.2.2.2.2.1 = 3

private lemma sum_inter_le_weight (a : Fin 5 → ℤ) (S T : Finset (Fin 5)) (w : Fin 5 → ℕ)
    (hle : ∀ e ∈ T, a e ≤ w e) : ∑ e ∈ S ∩ T, a e ≤ ((∑ e ∈ S, w e : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum fun e he ↦ hle e (Finset.mem_inter.mp he).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun _ _ _ ↦ Int.natCast_nonneg _)

private lemma isBase_exampleEX_iff (a : Fin 5 → ℤ) :
    exampleEX.toBasePolymatroid.IsBase a ↔
      0 ≤ a 0 ∧ 0 ≤ a 1 ∧ 0 ≤ a 2 ∧ 0 ≤ a 3 ∧ 0 ≤ a 4 ∧
        a 0 ≤ 1 ∧ a 2 ≤ 1 ∧ a 0 + a 1 + a 2 ≤ 2 ∧ a 3 + a 4 ≤ 2 ∧
        a 0 + a 1 + a 2 + a 3 + a 4 = 3 := by
  have hBE : exampleEX.toBasePolymatroid.E = Finset.univ := by
    rw [Polymatroid.toBasePolymatroid_E, exampleEX_toFinset_ground]
  refine ⟨fun ha ↦ ?_, fun ⟨h0, h1, h2, h3, h4, ha0, ha2, h123, h45, htot⟩ ↦ ?_⟩
  · have hnn := exampleEX.toBasePolymatroid_isBase_nonneg ha
    rw [BasePolymatroid.isBase_def, hBE] at ha; obtain ⟨_, hsub, hsumE⟩ := ha
    have hs0 := hsub {0} (Finset.subset_univ _); have hs2 := hsub {2} (Finset.subset_univ _)
    have hs123 := hsub {0, 1, 2} (Finset.subset_univ _)
    have hs45 := hsub {3, 4} (Finset.subset_univ _)
    simp only [Polymatroid.toBasePolymatroid_rk, exampleEX_rk_finset, Fin.sum_univ_five]
      at hs0 hs2 hs123 hs45 hsumE
    rw [Finset.sum_singleton, show exampleEXFinsetRank {0} = 1 by decide] at hs0
    rw [Finset.sum_singleton, show exampleEXFinsetRank {2} = 1 by decide] at hs2
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show exampleEXFinsetRank {0, 1, 2} = 2 by decide] at hs123
    rw [Finset.sum_pair (by decide), show exampleEXFinsetRank {3, 4} = 2 by decide] at hs45
    rw [show exampleEXFinsetRank Finset.univ = 3 by decide] at hsumE
    exact ⟨hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hs0, hs2, by omega, hs45, hsumE⟩
  · rw [BasePolymatroid.isBase_def, hBE]
    refine ⟨fun e he ↦ False.elim (he (Finset.mem_univ e)), fun S _ ↦ ?_,
      by rw [Polymatroid.toBasePolymatroid_rk, exampleEX_rk_finset, Fin.sum_univ_five,
        show exampleEXFinsetRank Finset.univ = 3 by decide]; omega⟩
    rw [Polymatroid.toBasePolymatroid_rk, exampleEX_rk_finset, exampleEXFinsetRank_eq_min]
    have hnn : ∀ i : Fin 5, 0 ≤ a i := fun i ↦ by fin_cases i <;> assumption
    have hle_tot : ∑ e ∈ S, a e ≤ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hnn i).trans
        (by rw [Fin.sum_univ_five]; omega)
    have hsplit : ∑ e ∈ S, a e = (∑ e ∈ S ∩ {0, 1, 2}, a e) + ∑ e ∈ S ∩ {3, 4}, a e := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          fin_cases x <;> simp at hx1 hx2),
        show (S ∩ {0, 1, 2}) ∪ (S ∩ {3, 4}) = S by ext x; fin_cases x <;> simp]
    have hle1_w := sum_inter_le_weight a S {0, 1, 2} exWeight1 fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he; · exact ha0
      rcases Finset.mem_insert.mp he with rfl | he; · change a 1 ≤ 2; omega
      rw [Finset.mem_singleton.mp he]; exact ha2
    have hle2_w := sum_inter_le_weight a S {3, 4} exWeight2 fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he; · change a 3 ≤ 2; omega
      rw [Finset.mem_singleton.mp he]; change a 4 ≤ 2; omega
    have hle1_2 : ∑ e ∈ S ∩ {0, 1, 2}, a e ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ ↦ hnn i).trans
        (by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; omega)
    have hle2_2 : ∑ e ∈ S ∩ {3, 4}, a e ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ ↦ hnn i).trans
        (by rw [Finset.sum_pair (by decide)]; omega)
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_min, Nat.cast_min]; omega

private lemma exampleEX_card_basesFinset : exampleEX.toBasePolymatroid.basesFinset.card = 17 := by
  have heq : exampleEX.toBasePolymatroid.basesFinset =
      validExBoxes.map ⟨exBoxToVec, exBoxToVec_injective⟩ := by
    ext a; rw [BasePolymatroid.mem_basesFinset_iff, isBase_exampleEX_iff, Finset.mem_map]
    refine ⟨fun ⟨h0, h1, h2, h3, h4, ha0, ha2, h123, h45, htot⟩ ↦
      ⟨(⟨(a 0).toNat, by omega⟩, ⟨(a 1).toNat, by omega⟩, ⟨(a 2).toNat, by omega⟩,
        ⟨(a 3).toNat, by omega⟩, ⟨(a 4).toNat, by omega⟩),
       by simp only [validExBoxes, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
       by ext i; fin_cases i <;> simp [exBoxToVec] <;> omega⟩, ?_⟩
    rintro ⟨⟨b0, b1, b2, b3, b4⟩, hb, rfl⟩
    simp only [validExBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have := b0.2; have := b1.2; have := b2.2; have := b3.2; have := b4.2
    dsimp only [Function.Embedding.coeFn_mk, exBoxToVec]; omega
  rw [heq, Finset.card_map]; decide

/-- Degree `< 4` coefficient identities of Example `\ref{EX}` (`L420`). -/
theorem exampleEX_coeff_identities :
    exampleEX.toBasePolymatroid.exteriorPoly.coeff 0 = 1 ∧
      exampleEX.toBasePolymatroid.exteriorPoly.coeff 1 = 3 ∧
      exampleEX.toBasePolymatroid.exteriorPoly.coeff 1 = (Nat.choose 3 1 : ℤ) ∧
      exampleEX.toBasePolymatroid.exteriorPoly.coeff 2 = 5 ∧
      exampleEX.toBasePolymatroid.exteriorPoly.coeff 2 =
        (Nat.choose 4 2 : ℤ) - ((hyperplanesOfCorank exampleEX 2).card : ℤ) ∧
      exampleEX.toBasePolymatroid.exteriorPoly.coeff 3 = 6 ∧
      exampleEX.toBasePolymatroid.exteriorPoly.coeff 3 =
        (Nat.choose 5 3 : ℤ) -
          (Nat.choose 3 1 : ℤ) * ((hyperplanesOfCorank exampleEX 2).card : ℤ) -
          ((hyperplanesOfCorank exampleEX 3).card : ℤ) := by
  have hc0 := coeff_zero_exteriorPoly_toBasePolymatroid exampleEX
  have hc1 := coeff_exteriorPoly_eq_of_lt_eRCut exampleEX (i := 1)
    (by rw [exampleEX_eRCut_two]; norm_num)
  have hc2 := coeff_exteriorPoly_eq_of_lt_eRCut exampleEX (i := 2)
    (by rw [exampleEX_eRCut_two]; norm_num)
  have hc3 := coeff_exteriorPoly_eq_of_lt_eRCut exampleEX (i := 3)
    (by rw [exampleEX_eRCut_two]; norm_num)
  simp only [exampleEX_r, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    exampleEX_hyperplanesOfCorank_zero, exampleEX_hyperplanesOfCorank_one,
    exampleEX_hyperplanesOfCorank_two, exampleEX_hyperplanesOfCorank_three,
    Finset.card_empty, Finset.card_singleton] at hc1 hc2 hc3 ⊢
  rw [hc0, hc1, hc2, hc3]; decide

/-- Exact exterior polynomial `X_P(y) = 1 + 3y + 5y^2 + 6y^3 + 2y^4` (`L419` repaired). -/
theorem exampleEX_exteriorPoly :
    exampleEX.toBasePolymatroid.exteriorPoly = 1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 2 * X ^ 4 := by
  obtain ⟨hc0, hc1, _, hc2, _, hc3, _⟩ := exampleEX_coeff_identities
  have hBE_card : exampleEX.toBasePolymatroid.E.card = 5 := by
    rw [Polymatroid.toBasePolymatroid_E, exampleEX_toFinset_ground]; decide
  have hdeg : exampleEX.toBasePolymatroid.exteriorPoly.natDegree ≤ 4 := by
    have := exampleEX.toBasePolymatroid.natDegree_exteriorPoly_le; omega
  have hev := exampleEX.toBasePolymatroid.eval_one_exteriorPoly
  rw [exampleEX_card_basesFinset, eval_eq_sum_range' (n := 5) (by omega)] at hev
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, one_pow, mul_one,
    hc0, hc1, hc2, hc3] at hev
  have hc4 : exampleEX.toBasePolymatroid.exteriorPoly.coeff 4 = 2 := by omega
  ext k; simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul]
  rcases k with _ | _ | _ | _ | _ | m
  · simpa using hc0
  · simpa using hc1
  · simpa using hc2
  · simpa using hc3
  · simpa using hc4
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- Tail erratum witness on `exampleEX`: `[y^4] X_P = 2`, `[y^5] X_P = 0` (`L419`). -/
theorem exampleEX_exteriorPoly_tail_erratum :
    exampleEX.toBasePolymatroid.exteriorPoly.coeff 4 = 2 ∧
      exampleEX.toBasePolymatroid.exteriorPoly.coeff 5 = 0 ∧
      exampleEX.toBasePolymatroid.exteriorPoly ≠
        1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4 + X ^ 5 := by
  have hc4 : exampleEX.toBasePolymatroid.exteriorPoly.coeff 4 = 2 := by
    rw [exampleEX_exteriorPoly]; simp [coeff_one, coeff_X, coeff_X_pow]
  have hc5 : exampleEX.toBasePolymatroid.exteriorPoly.coeff 5 = 0 := by
    rw [exampleEX_exteriorPoly]; simp [coeff_one, coeff_X, coeff_X_pow]
  exact ⟨hc4, hc5, fun heq ↦ by
    have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 5) heq
    rw [hc5] at h; simp [coeff_one, coeff_X, coeff_X_pow] at h⟩
end ExampleEX

/-! ### 4. Hypergraphical Polymatroid Corollaries (`L424–431` and `L449–451`) -/

section HypergraphicalCorollaries
variable {V E : Type*}

/-- Extended `3`-way edge-cut invariant `r_2(H)` (`L425`, repaired via `edgeCompCount`). -/
noncomputable def hypergraphER2 (H : MultiHypergraph V E) : ℕ∞ :=
  ((@Finset.filter (Finset E) (fun H' ↦ 3 ≤ H.edgeCompCount ((H.edges : Set E) \ (H' : Set E)))
    (Classical.decPred _) H.edges.powerset).image Finset.card).inf (Nat.cast : ℕ → ℕ∞)

/-- Extended two-cycle threshold `r'_2(H)` (`L425`), minimizing `|H'|` with `HasTwoCycles`. -/
noncomputable def hypergraphERPrime2 (H : MultiHypergraph V E) : ℕ∞ :=
  ((@Finset.filter (Finset E) (fun H' ↦ HasTwoCycles (leviSub H H'))
    (Classical.decPred _) H.edges.powerset).image Finset.card).inf (Nat.cast : ℕ → ℕ∞)

/-- Minimal `2`-component hyperedge cuts `H_j(H)` of cardinality `j` (`L425`, repaired). -/
noncomputable def hypergraphCutHyperplanes (H : MultiHypergraph V E) (j : ℕ) : Finset (Finset E) :=
  @Finset.filter (Finset E)
    (fun H' ↦ H.edgeCompCount ((H.edges : Set E) \ (H' : Set E)) = 2 ∧
      (∀ e ∈ H', H.edgeCompCount (((H.edges : Set E) \ (H' : Set E)) ∪ {e}) = 1) ∧ H'.card = j)
    (Classical.decPred _) H.edges.powerset

/-- Unicyclic hyperedge subsets `C_j(H)` of cardinality `j` with cycle length `2 * j` (`L425`). -/
noncomputable def hypergraphUnicyclicCircuits (H : MultiHypergraph V E) (j : ℕ) :
    Finset (Finset E) :=
  @Finset.filter (Finset E)
    (fun C ↦ C.card = j ∧ IsUnicyclicGraph (leviSub H C) ∧
      ∀ ⦃u : leviVertSet H C⦄ (c : (leviSub H C).Walk u u), c.IsCycle → c.length = 2 * j)
    (Classical.decPred _) H.edges.powerset

/-- Membership characterization for `hypergraphCutHyperplanes H j`. -/
@[simp, grind =] lemma mem_hypergraphCutHyperplanes_iff {H : MultiHypergraph V E} {j : ℕ}
    {H' : Finset E} : H' ∈ hypergraphCutHyperplanes H j ↔
      H' ⊆ H.edges ∧ H.edgeCompCount ((H.edges : Set E) \ (H' : Set E)) = 2 ∧
        (∀ e ∈ H', H.edgeCompCount (((H.edges : Set E) \ (H' : Set E)) ∪ {e}) = 1) ∧
        H'.card = j := by
  rw [hypergraphCutHyperplanes, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]

/-- Membership characterization for `hypergraphUnicyclicCircuits H j`. -/
@[simp, grind =] lemma mem_hypergraphUnicyclicCircuits_iff {H : MultiHypergraph V E} {j : ℕ}
    {C : Finset E} : C ∈ hypergraphUnicyclicCircuits H j ↔
      C ⊆ H.edges ∧ C.card = j ∧ IsUnicyclicGraph (leviSub H C) ∧
        ∀ ⦃u : leviVertSet H C⦄ (c : (leviSub H C).Walk u u), c.IsCycle → c.length = 2 * j := by
  rw [hypergraphUnicyclicCircuits, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_powerset]

/-- `hypergraphER2 H = eRCut H.toPolymatroid 2` for every connected hypergraph `H` (`L434`). -/
theorem hypergraphER2_eq_eRCut {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) :
    hypergraphER2 H = eRCut H.toPolymatroid 2 :=
  enat_eq_of_natCast_lt_iff fun i ↦ by
    rw [hypergraphER2, lt_inf_card_filter_powerset_iff, lt_eRCut_toPolymatroid_iff hconn]

/-- `hypergraphERPrime2 H = eRPrimeCut H.toPolymatroid 2` when hyperedges are nonempty (`L434`). -/
theorem hypergraphERPrime2_eq_eRPrimeCut {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    hypergraphERPrime2 H = eRPrimeCut H.toPolymatroid 2 :=
  enat_eq_of_natCast_lt_iff fun i ↦ by
    rw [hypergraphERPrime2, lt_inf_card_filter_powerset_iff, lt_eRPrimeCut_toPolymatroid_iff hinc]

/-- Cardinality bridge `|H_j(H)| = |H_j(P_H)|` via complementation `H' ↦ H.edges \ H'` (`L434`). -/
theorem card_hypergraphCutHyperplanes_eq {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) (j : ℕ) :
    (hypergraphCutHyperplanes H j).card = (hyperplanesOfCorank H.toPolymatroid j).card := by
  classical
  refine Finset.card_bij (fun H' _ ↦ H.edges \ H')
    (fun H' hH' ↦ ?_) (fun H₁ hH₁ H₂ hH₂ h ↦ ?_) (fun F hF ↦ ?_)
  · obtain ⟨hsub, h2, hmin, hj⟩ := mem_hypergraphCutHyperplanes_iff.mp hH'
    exact (sdiff_mem_hyperplanesOfCorank_toPolymatroid_iff hconn hsub).mpr ⟨h2, hmin, hj⟩
  · rw [← Finset.sdiff_sdiff_eq_self (mem_hypergraphCutHyperplanes_iff.mp hH₁).1,
      ← Finset.sdiff_sdiff_eq_self (mem_hypergraphCutHyperplanes_iff.mp hH₂).1, h]
  · have hFsub := (mem_hyperplanesOfCorank_toPolymatroid_iff hconn).mp hF |>.1
    obtain ⟨h2, hmin, hj⟩ :=
      (sdiff_mem_hyperplanesOfCorank_toPolymatroid_iff hconn Finset.sdiff_subset).mp
        (by rwa [Finset.sdiff_sdiff_eq_self hFsub])
    exact ⟨H.edges \ F, mem_hypergraphCutHyperplanes_iff.mpr ⟨Finset.sdiff_subset, h2, hmin, hj⟩,
      Finset.sdiff_sdiff_eq_self hFsub⟩

/-- Set equality `hypergraphUnicyclicCircuits H j = circuitsOfCard H.toPolymatroid j` (`L434`). -/
theorem hypergraphUnicyclicCircuits_eq_circuitsOfCard {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (j : ℕ) :
    hypergraphUnicyclicCircuits H j = circuitsOfCard H.toPolymatroid j := by
  ext C; rw [mem_hypergraphUnicyclicCircuits_iff, mem_circuitsOfCard_toPolymatroid_iff hinc]

/-- Repaired Hypergraph Corollary `L428` (part (i), order-free on `H.toPolymatroid`). -/
theorem coeff_exteriorPoly_toPolymatroid_eq_of_lt {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {i : ℕ} (hi : (i : ℕ∞) < hypergraphER2 H) :
    H.toPolymatroid.toBasePolymatroid.exteriorPoly.coeff i =
      (Nat.choose (#H.verts + i - 2) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (#H.verts + i - 2 - j) (i - j) : ℤ) *
          ((hypergraphCutHyperplanes H j).card : ℤ) := by
  have hr := toPolymatroid_r_add_one hconn
  have h1 : Nat.choose (H.toPolymatroid.r + i - 1) i = Nat.choose (#H.verts + i - 2) i := by
    cases i with | zero => simp | succ m => congr 1; omega
  rw [coeff_exteriorPoly_eq_of_lt_eRCut H.toPolymatroid (hypergraphER2_eq_eRCut hconn ▸ hi), h1]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [← card_hypergraphCutHyperplanes_eq hconn j]
  congr 2; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | _ <;> [simp; (congr 1; omega)]

/-- Repaired Hypergraph Corollary `L428` (part (i), on `H.exteriorPoly` under `[LinearOrder E]`). -/
theorem coeff_exteriorPoly_hypergraph_eq_of_lt [LinearOrder E] {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {i : ℕ} (hi : (i : ℕ∞) < hypergraphER2 H) :
    H.exteriorPoly.coeff i =
      (Nat.choose (#H.verts + i - 2) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (#H.verts + i - 2 - j) (i - j) : ℤ) *
          ((hypergraphCutHyperplanes H j).card : ℤ) := by
  rw [← exteriorPoly_toPolymatroid_eq hinc hconn]
  exact coeff_exteriorPoly_toPolymatroid_eq_of_lt hconn hi

/-- Repaired Hypergraph Corollary `L429` (part (ii), order-free on `H.toPolymatroid`). -/
theorem coeff_interiorPoly_toPolymatroid_eq_of_lt {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {i : ℕ}
    (hi : (i : ℕ∞) < hypergraphERPrime2 H) :
    let g := (∑ e ∈ H.edges, #(H.inc e)) + 1 - #H.edges - #H.verts
    H.toPolymatroid.toBasePolymatroid.interiorPoly.coeff i =
      (Nat.choose (g + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (g + i - 1 - j) (i - j) : ℤ) *
          ((hypergraphUnicyclicCircuits H j).card : ℤ) := by
  have hg : (∑ e ∈ H.edges, #(H.inc e)) + 1 - #H.edges - #H.verts = excess H.toPolymatroid := by
    have := excess_toPolymatroid_add hinc hconn; omega
  dsimp only; rw [hg, coeff_interiorPoly_eq_of_lt_eRPrimeCut H.toPolymatroid
      (hypergraphERPrime2_eq_eRPrimeCut hinc ▸ hi)]
  simp only [hypergraphUnicyclicCircuits_eq_circuitsOfCard hinc]

/-- Repaired Hypergraph Corollary `L429` (part (ii), on `H.interiorPoly`, `[LinearOrder E]`). -/
theorem coeff_interiorPoly_hypergraph_eq_of_lt [LinearOrder E] {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {i : ℕ}
    (hi : (i : ℕ∞) < hypergraphERPrime2 H) :
    let g := (∑ e ∈ H.edges, #(H.inc e)) + 1 - #H.edges - #H.verts
    H.interiorPoly.coeff i =
      (Nat.choose (g + i - 1) i : ℤ) - ∑ j ∈ Finset.range (i + 1),
        (Nat.choose (g + i - 1 - j) (i - j) : ℤ) *
          ((hypergraphUnicyclicCircuits H j).card : ℤ) := by
  dsimp only; rw [← interiorPoly_toPolymatroid_eq hinc hconn]
  exact coeff_interiorPoly_toPolymatroid_eq_of_lt hinc hconn hi

private lemma choose_excess_toPolymatroid_eq {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) (i : ℕ) :
    Nat.choose (excess H.toPolymatroid + i - 1) i =
      Nat.choose (((∑ e ∈ H.edges, #(H.inc e)) + i) - (#H.edges + #H.verts)) i := by
  have := excess_toPolymatroid_add hinc hconn
  cases i with | zero => simp | succ m => congr 1; omega

/-- Repaired Hypergraph Girth Corollary `L449–451` (order-free on `H.toPolymatroid`). -/
theorem forall_coeff_interiorPoly_toPolymatroid_eq_iff_egirth {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {k : ℕ} (hk : k ≤ #H.edges) :
    (∀ i ≤ k, H.toPolymatroid.toBasePolymatroid.interiorPoly.coeff i =
        (Nat.choose (((∑ e ∈ H.edges, #(H.inc e)) + i) - (#H.edges + #H.verts)) i : ℤ)) ↔
      (2 * k + 2 : ℕ∞) ≤ H.leviGraph.egirth := by
  have hk' : k ≤ H.toPolymatroid.E.ncard := by rwa [H.toPolymatroid_ground, Set.ncard_coe_finset]
  simp_rw [← choose_excess_toPolymatroid_eq hinc hconn]
  rw [forall_coeff_interiorPoly_eq_choose_iff_of_le H.toPolymatroid hk',
    two_mul_add_two_le_egirth_leviGraph_iff hinc hk, H.toPolymatroid_ground]
  simp only [Finset.coe_subset]

/-- Repaired Hypergraph Girth Corollary `L449–451` (on `H.interiorPoly` under `[LinearOrder E]`). -/
theorem forall_coeff_interiorPoly_hypergraph_eq_iff_egirth [LinearOrder E]
    {H : MultiHypergraph V E} (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {k : ℕ} (hk : k ≤ #H.edges) :
    (∀ i ≤ k, H.interiorPoly.coeff i =
        (Nat.choose (((∑ e ∈ H.edges, #(H.inc e)) + i) - (#H.edges + #H.verts)) i : ℤ)) ↔
      (2 * k + 2 : ℕ∞) ≤ H.leviGraph.egirth := by
  rw [← interiorPoly_toPolymatroid_eq hinc hconn]
  exact forall_coeff_interiorPoly_toPolymatroid_eq_iff_egirth hinc hconn hk
end HypergraphicalCorollaries

end Papers.arxiv_2509_22142
