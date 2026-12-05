module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Papers.arxiv_2510_20240.ChaosHierarchy
public import Papers.arxiv_2510_20240.HyperspaceSensitivity

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.MetricSpace.CantorScheme
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.MetricSpace.Perfect

/-!
# Cantor-Dense Li-Yorke Chaos and the Mycielski Characterization

This module formalizes Subsection 5.1 (`\label{Sec_5:Cantor}`, lines 1300–1316) of
*Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni López-Martínez
(`arXiv:2510.20240v2`): Cantor subsets homeomorphic to `cantorSet`, Cantor-dense Li-Yorke chaos,
implications to U-LYC and LYC, and the Jiang–Li characterization on completely metrizable metric
spaces via dense proximality and sensitivity using Mycielski-type Cantor schemes.

## Main declarations

- `IsCantorSubset`, `isCantorSubset_iff_homeomorph_cantorSpace`, `IsCantorSubset.not_countable`,
  `IsCantorSubset.nontrivial`, `IsCantorSubset.nonempty`
- `IsCantorDenseLiYorkeChaoticWith`, `IsCantorDenseLiYorkeChaotic`,
  `IsCantorDenseLiYorkeChaotic.isUniformLiYorkeChaotic`,
  `IsCantorDenseLiYorkeChaotic.isLiYorkeChaotic`,
  `IsCantorDenseLiYorkeChaotic.hasDenseProximalRelation_and_isSensitive`,
  `isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive`,
  `isCantorDenseLiYorkeChaotic_hyperMap_iff`

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Subsection 5.1 (`\label{Sec_5:Cantor}`, lines 1300–1316):
  `IsCantorSubset`, `IsCantorDenseLiYorkeChaotic`,
  `IsCantorDenseLiYorkeChaotic.isUniformLiYorkeChaotic`,
  `IsCantorDenseLiYorkeChaotic.isLiYorkeChaotic`,
  `IsCantorDenseLiYorkeChaotic.hasDenseProximalRelation_and_isSensitive`,
  `isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive`,
  `isCantorDenseLiYorkeChaotic_hyperMap_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2510_20240

section CantorDenseLiYorkeChaos

section CantorSubsets

/-- A subset $K \subseteq X$ of a topological space is a Cantor subset if its subspace is
homeomorphic to the classical ternary Cantor set `cantorSet`. -/
def IsCantorSubset {X : Type*} [TopologicalSpace X] (K : Set X) : Prop := Nonempty (K ≃ₜ cantorSet)
lemma isCantorSubset_def {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsCantorSubset K = Nonempty (K ≃ₜ cantorSet) := rfl
@[simp, grind =] lemma isCantorSubset_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    IsCantorSubset K ↔ Nonempty (K ≃ₜ cantorSet) := Iff.rfl
/-- `IsCantorSubset K` holds if and only if $K$ is homeomorphic to Cantor space `ℕ → Bool`. -/
theorem isCantorSubset_iff_homeomorph_cantorSpace {X : Type*} [TopologicalSpace X] {K : Set X} :
    IsCantorSubset K ↔ Nonempty (K ≃ₜ (ℕ → Bool)) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.trans cantorSetHomeomorphNatToBool⟩,
    fun ⟨e⟩ ↦ ⟨e.trans cantorSetHomeomorphNatToBool.symm⟩⟩
/-- Every Cantor subset is uncountable. -/
theorem IsCantorSubset.not_countable {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCantorSubset K) : ¬ K.Countable := by
  obtain ⟨e⟩ := isCantorSubset_iff_homeomorph_cantorSpace.mp hK; intro hcnt
  have : Countable K := hcnt.to_subtype
  have : Countable (ℕ → Bool) := e.symm.injective.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool); obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn := congrFun hn n; cases hgn : g n n <;> simp [hgn] at hnn
/-- Every Cantor subset contains at least two distinct points (`K.Nontrivial`). -/
theorem IsCantorSubset.nontrivial {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCantorSubset K) : K.Nontrivial := by
  by_contra h; exact hK.not_countable (Set.not_nontrivial_iff.mp h).countable
/-- Every Cantor subset is nonempty. -/
theorem IsCantorSubset.nonempty {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCantorSubset K) : K.Nonempty := hK.nontrivial.nonempty

end CantorSubsets

section MycielskiCantorFamily

private def FamilyNode (m : ℕ) : Type :=
  {p : ℕ × List Bool // p.1 ≤ m ∧ p.2.length = m - p.1}

private instance instFiniteFamilyNode (m : ℕ) : Finite (FamilyNode m) := by
  have : ∀ j : Fin (m + 1), Finite {l : List Bool // l.length = m - j.1} :=
    fun j ↦ (List.finite_length_eq Bool _).to_subtype
  refine Finite.of_injective
    (fun (p : FamilyNode m) ↦
      (⟨⟨p.1.1, Nat.lt_succ_of_le p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩ :
        Σ j : Fin (m + 1), {l : List Bool // l.length = m - j.1})) ?_
  rintro ⟨⟨j₁, l₁⟩, _, _⟩ ⟨⟨j₂, l₂⟩, _, _⟩ h
  have hj : j₁ = j₂ := congrArg (fun s ↦ s.1.1) h
  subst hj; have hl : l₁ = l₂ := by simpa using h
  subst hl; rfl

private theorem family_mycielski_step {Y : Type*} [EMetricSpace Y] [PerfectSpace Y]
    {G : ℕ → Set (Fin 2 → Y)} (hGo : ∀ r, IsOpen (G r)) (hGd : ∀ r, Dense (G r))
    {U : ℕ → Set Y} (hUo : ∀ j, IsOpen (U j)) (hUne : ∀ j, (U j).Nonempty)
    (m : ℕ) {S : ℕ × List Bool → Set Y}
    (hSo : ∀ j ≤ m, ∀ l : List Bool, l.length = m - j → IsOpen (S (j, l)))
    (hSne : ∀ j ≤ m, ∀ l : List Bool, l.length = m - j → (S (j, l)).Nonempty) :
    ∃ S' : ℕ × List Bool → Set Y,
      (∀ j ≤ m + 1, ∀ l : List Bool, l.length = m + 1 - j → IsOpen (S' (j, l))) ∧
      (∀ j ≤ m + 1, ∀ l : List Bool, l.length = m + 1 - j → (S' (j, l)).Nonempty) ∧
      S' (m + 1, []) ⊆ U (m + 1) ∧
      (∀ j ≤ m, ∀ (l : List Bool) (b : Bool), l.length = m - j →
        closure (S' (j, b :: l)) ⊆ S (j, l)) ∧
      (∀ j ≤ m, ∀ (l : List Bool) (b : Bool), l.length = m - j →
        Metric.ediam (S' (j, b :: l)) ≤ ((l.length : ℝ≥0∞) + 1)⁻¹) ∧
      (∀ j ≤ m, ∀ l : List Bool, l.length = m - j →
        Disjoint (S' (j, false :: l)) (S' (j, true :: l))) ∧
      ∀ r ≤ m, ∀ p₁ p₂ : ℕ × List Bool, p₁ ≠ p₂ → p₁.1 ≤ m + 1 →
        p₁.2.length = m + 1 - p₁.1 → p₂.1 ≤ m + 1 → p₂.2.length = m + 1 - p₂.1 →
        Set.univ.pi ![S' p₁, S' p₂] ⊆ G r := by
  classical
  choose! W hWo hWne hWcl hWd hWdisj using
    fun (j : ℕ) (hj : j ≤ m) (l : List Bool) (hl : l.length = m - j) ↦
      (hSo j hj l hl).exists_disjoint_closure_subset (hSne j hj l hl)
        (ε := ((l.length : ℝ≥0∞) + 1)⁻¹) (by simp)
  let V : FamilyNode (m + 1) → Set Y := fun p ↦
    if p.1.1 ≤ m then W p.1.1 p.1.2.tail p.1.2.headI else U (m + 1)
  have htail_len (p : FamilyNode (m + 1)) (hj : p.1.1 ≤ m) :
      p.1.2.tail.length = m - p.1.1 := by
    have hlen := p.2.2; simp [hlen, show m + 1 - p.1.1 - 1 = m - p.1.1 by omega]
  have hVo (p : FamilyNode (m + 1)) : IsOpen (V p) := by
    dsimp only [V]; split_ifs with hj
    · exact hWo p.1.1 hj p.1.2.tail (htail_len p hj) p.1.2.headI
    · exact hUo (m + 1)
  have hVne (p : FamilyNode (m + 1)) : (V p).Nonempty := by
    dsimp only [V]; split_ifs with hj
    · exact hWne p.1.1 hj p.1.2.tail (htail_len p hj) p.1.2.headI
    · exact hUne (m + 1)
  obtain ⟨W', hW'o, hW'ne, hW'V, hW'G⟩ := TauCeti.exists_forall_univ_pi_subset
    hVo hVne (κ := fun _ : Fin (m + 1) ↦ Fin 2) (U := fun r : Fin (m + 1) ↦ G r.1)
    (fun r ↦ hGo r.1) (fun r ↦ hGd r.1)
  let S' : ℕ × List Bool → Set Y := fun p ↦
    if hp : p.1 ≤ m + 1 ∧ p.2.length = m + 1 - p.1 then W' ⟨p, hp⟩ else ∅
  have hS'_eq (p : ℕ × List Bool) (hp : p.1 ≤ m + 1 ∧ p.2.length = m + 1 - p.1) :
      S' p = W' ⟨p, hp⟩ := by simp [S', hp]
  have hS'_cons_sub (j : ℕ) (hj : j ≤ m) (l : List Bool) (b : Bool) (hl : l.length = m - j) :
      S' (j, b :: l) ⊆ W j l b := by
    have hp : j ≤ m + 1 ∧ (b :: l).length = m + 1 - j := ⟨by omega, by simp [hl]; omega⟩
    rw [hS'_eq (j, b :: l) hp]; exact (hW'V ⟨(j, b :: l), hp⟩).trans (by simp [V, hj])
  refine ⟨S', fun j hj l hl ↦ hS'_eq (j, l) ⟨hj, hl⟩ ▸ hW'o _,
    fun j hj l hl ↦ hS'_eq (j, l) ⟨hj, hl⟩ ▸ hW'ne _, ?_,
    fun j hj l b hl ↦ (closure_mono (hS'_cons_sub j hj l b hl)).trans (hWcl j hj l hl b),
    fun j hj l b hl ↦ (Metric.ediam_mono (hS'_cons_sub j hj l b hl)).trans (hWd j hj l hl b),
    fun j hj l hl ↦ (hWdisj j hj l hl).mono
      (hS'_cons_sub j hj l false hl) (hS'_cons_sub j hj l true hl),
    fun r hr p₁ p₂ hne hj₁ hl₁ hj₂ hl₂ ↦ ?_⟩
  · have hp0 : m + 1 ≤ m + 1 ∧ ([] : List Bool).length = m + 1 - (m + 1) := ⟨le_rfl, by simp⟩
    rw [hS'_eq (m + 1, []) hp0]; exact (hW'V ⟨(m + 1, []), hp0⟩).trans (by simp [V])
  · let q₁ : FamilyNode (m + 1) := ⟨p₁, hj₁, hl₁⟩
    let q₂ : FamilyNode (m + 1) := ⟨p₂, hj₂, hl₂⟩
    have hinj : Function.Injective ![q₁, q₂] := fun i₁ i₂ hi ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> first
        | rfl | exact False.elim (hne (congrArg Subtype.val hi))
        | exact False.elim (hne (congrArg Subtype.val hi.symm))
    have hsub := hW'G ⟨r, by omega⟩ ![q₁, q₂] hinj
    intro v hv; refine hsub fun i hi ↦ ?_
    fin_cases i
    · simpa [q₁, hS'_eq p₁ ⟨hj₁, hl₁⟩] using hv 0 hi
    · simpa [q₂, hS'_eq p₂ ⟨hj₂, hl₂⟩] using hv 1 hi

private theorem exists_cantor_family_avoiding_of_dense_open {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.IsCompletelyMetrizableSpace Y] [PerfectSpace Y]
    (G : ℕ → Set (Fin 2 → Y)) (hGo : ∀ r, IsOpen (G r)) (hGd : ∀ r, Dense (G r))
    (U : ℕ → Set Y) (hUo : ∀ j, IsOpen (U j)) (hUne : ∀ j, (U j).Nonempty) :
    ∃ K : ℕ → Set Y, (∀ j, IsCantorSubset (K j) ∧ K j ⊆ U j) ∧
      (⋃ j, K j).Pairwise (fun x y ↦ ∀ r, ![x, y] ∈ G r) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  choose! next hnexto hnextne hnextU hnextcl hnextd hnextdisj hnextG using
    fun m (S : ℕ × List Bool → Set Y) ↦ family_mycielski_step hGo hGd hUo hUne m (S := S)
  let lvl : ℕ → ℕ × List Bool → Set Y := Nat.rec (fun _ ↦ U 0) next
  have hlvl_succ (m : ℕ) : lvl (m + 1) = next m (lvl m) := rfl
  have hgood (m : ℕ) :
      (∀ j ≤ m, ∀ l : List Bool, l.length = m - j → IsOpen (lvl m (j, l))) ∧
      (∀ j ≤ m, ∀ l : List Bool, l.length = m - j → (lvl m (j, l)).Nonempty) := by
    induction m with
    | zero => exact ⟨fun _ _ _ _ ↦ hUo 0, fun _ _ _ _ ↦ hUne 0⟩
    | succ m ih => exact ⟨hlvl_succ m ▸ hnexto m (lvl m) ih.1 ih.2,
        hlvl_succ m ▸ hnextne m (lvl m) ih.1 ih.2⟩
  let A : ℕ → List Bool → Set Y := fun j l ↦ lvl (j + l.length) (j, l)
  have hA_root_sub (j : ℕ) : A j [] ⊆ U j := by
    cases j with
    | zero => exact Subset.rfl
    | succ m => exact hnextU m (lvl m) (hgood m).1 (hgood m).2
  have hA_ne (j : ℕ) (l : List Bool) : (A j l).Nonempty :=
    (hgood (j + l.length)).2 j (Nat.le_add_right _ _) l (by omega)
  have hA_anti (j : ℕ) : CantorScheme.ClosureAntitone (A j) := fun l b ↦
    hnextcl (j + l.length) (lvl (j + l.length)) (hgood _).1 (hgood _).2
      j (Nat.le_add_right _ _) l b (by omega)
  have hA_diam (j : ℕ) : CantorScheme.VanishingDiam (A j) := fun α ↦ by
    have hle (l : List Bool) : Metric.ediam (A j l) ≤ (l.length : ℝ≥0∞)⁻¹ := by
      cases l with
      | nil => simp
      | cons b l =>
        rw [List.length_cons, Nat.cast_succ]
        exact hnextd (j + l.length) (lvl (j + l.length)) (hgood _).1 (hgood _).2
          j (Nat.le_add_right _ _) l b (by omega)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun n ↦ ?_
    simpa [PiNat.res_length] using hle (PiNat.res α n)
  have hA_disj (j : ℕ) : CantorScheme.Disjoint (A j) := by
    rintro l (_ | _) (_ | _) hab <;> try contradiction
    · exact hnextdisj (j + l.length) (lvl (j + l.length)) (hgood _).1 (hgood _).2
        j (Nat.le_add_right _ _) l (by omega)
    · exact (hnextdisj (j + l.length) (lvl (j + l.length)) (hgood _).1 (hgood _).2
        j (Nat.le_add_right _ _) l (by omega)).symm
  have hdom (j : ℕ) (α : ℕ → Bool) : α ∈ (CantorScheme.inducedMap (A j)).1 := by
    rw [(hA_anti j).map_of_vanishingDiam (hA_diam j) (hA_ne j)]; exact Set.mem_univ α
  let φ : ℕ → (ℕ → Bool) → Y := fun j α ↦ (CantorScheme.inducedMap (A j)).2 ⟨α, hdom j α⟩
  have hφ_cont (j : ℕ) : Continuous (φ j) := (hA_diam j).map_continuous.comp (by fun_prop)
  have hφ_inj (j : ℕ) : Function.Injective (φ j) :=
    fun _ _ hxy ↦ Subtype.mk.inj ((hA_disj j).map_injective hxy)
  refine ⟨fun j ↦ Set.range (φ j), fun j ↦ ⟨isCantorSubset_iff_homeomorph_cantorSpace.mpr
      ⟨((hφ_cont j).isClosedEmbedding (hφ_inj j)).isEmbedding.toHomeomorph.symm⟩, ?_⟩,
    fun x hx y hy hxy r ↦ ?_⟩
  · rintro _ ⟨α, rfl⟩; exact hA_root_sub j (CantorScheme.map_mem ⟨α, hdom j α⟩ 0)
  · rcases Set.mem_iUnion.mp hx with ⟨j₁, α₁, rfl⟩
    rcases Set.mem_iUnion.mp hy with ⟨j₂, α₂, rfl⟩
    obtain ⟨m, hrm, hj₁m, hj₂m, hpair_ne⟩ :
        ∃ m : ℕ, r ≤ m ∧ j₁ ≤ m + 1 ∧ j₂ ≤ m + 1 ∧
          ((j₁, PiNat.res α₁ (m + 1 - j₁)) : ℕ × List Bool) ≠
            (j₂, PiNat.res α₂ (m + 1 - j₂)) := by
      by_cases hj : j₁ = j₂
      · subst hj
        obtain ⟨q, hq⟩ := Function.ne_iff.mp (show α₁ ≠ α₂ from fun hα ↦ hxy (hα ▸ rfl))
        refine ⟨max r (j₁ + q), le_max_left _ _, by omega, by omega, fun heq ↦ ?_⟩
        exact hq (PiNat.res_eq_res.mp (congrArg Prod.snd heq) (by omega))
      · exact ⟨max r (max j₁ j₂), le_max_left _ _, by omega, by omega,
          fun heq ↦ hj (congrArg Prod.fst heq)⟩
    have hsub := hnextG m (lvl m) (hgood m).1 (hgood m).2 r hrm
      (j₁, PiNat.res α₁ (m + 1 - j₁)) (j₂, PiNat.res α₂ (m + 1 - j₂)) hpair_ne
      hj₁m (PiNat.res_length _ _) hj₂m (PiNat.res_length _ _)
    have hm_of (j : ℕ) (α : ℕ → Bool) (hjm : j ≤ m + 1) :
        φ j α ∈ next m (lvl m) (j, PiNat.res α (m + 1 - j)) := by
      have hmem := CantorScheme.map_mem ⟨α, hdom j α⟩ (m + 1 - j)
      change φ j α ∈ lvl (j + (PiNat.res α (m + 1 - j)).length) _ at hmem
      rwa [PiNat.res_length, show j + (m + 1 - j) = m + 1 by omega, hlvl_succ] at hmem
    refine hsub fun i _ ↦ ?_
    fin_cases i
    · exact hm_of j₁ α₁ hj₁m
    · exact hm_of j₂ α₂ hj₂m

end MycielskiCantorFamily

section CantorDenseDefsAndCharacterization

variable {X : Type*} [MetricSpace X]

/-- Cantor-dense Li-Yorke chaos with modulus $\varepsilon > 0$: for every sequence `U : ℕ → Set X`
of nonempty open subsets of $X$, there exists a sequence `K : ℕ → Set X` of Cantor subsets
$K_j \subseteq U_j$ whose union $\bigcup_{j \in \mathbb{N}} K_j$ is a uniform Li-Yorke
$\varepsilon$-scrambled set for $f$. -/
def IsCantorDenseLiYorkeChaoticWith (f : X → X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ U : ℕ → Set X, (∀ j, IsOpen (U j) ∧ (U j).Nonempty) →
    ∃ K : ℕ → Set X, (∀ j, IsCantorSubset (K j) ∧ K j ⊆ U j) ∧
      IsUniformLiYorkeScrambledSet f ε (⋃ j, K j)
lemma isCantorDenseLiYorkeChaoticWith_def (f : X → X) (ε : ℝ) :
    IsCantorDenseLiYorkeChaoticWith f ε =
      (0 < ε ∧ ∀ U : ℕ → Set X, (∀ j, IsOpen (U j) ∧ (U j).Nonempty) →
        ∃ K : ℕ → Set X, (∀ j, IsCantorSubset (K j) ∧ K j ⊆ U j) ∧
          IsUniformLiYorkeScrambledSet f ε (⋃ j, K j)) := rfl
@[simp, grind =] lemma isCantorDenseLiYorkeChaoticWith_iff {f : X → X} {ε : ℝ} :
    IsCantorDenseLiYorkeChaoticWith f ε ↔
      0 < ε ∧ ∀ U : ℕ → Set X, (∀ j, IsOpen (U j) ∧ (U j).Nonempty) →
        ∃ K : ℕ → Set X, (∀ j, IsCantorSubset (K j) ∧ K j ⊆ U j) ∧
          IsUniformLiYorkeScrambledSet f ε (⋃ j, K j) := Iff.rfl
/-- Monotonicity of `IsCantorDenseLiYorkeChaoticWith` in the modulus $\varepsilon > 0$. -/
theorem IsCantorDenseLiYorkeChaoticWith.mono {f : X → X} {ε₁ ε₂ : ℝ}
    (h : IsCantorDenseLiYorkeChaoticWith f ε₂) (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    IsCantorDenseLiYorkeChaoticWith f ε₁ := by
  refine ⟨hε₁, fun U hU ↦ ?_⟩; obtain ⟨K, hK, hscr⟩ := h.2 U hU
  refine ⟨K, hK, hε₁, fun x hx y hy hne ↦ ?_⟩
  obtain ⟨_, hprox, hsup⟩ := isLiYorkeModulusPair_iff.mp (hscr.2 hx hy hne)
  exact isLiYorkeModulusPair_iff.mpr ⟨hε₁, hprox, (ENNReal.ofReal_le_ofReal hle).trans hsup⟩
/-- Cantor-dense Li-Yorke chaos (CD-LYC): `IsCantorDenseLiYorkeChaoticWith f ε` for some
$\varepsilon > 0$. -/
def IsCantorDenseLiYorkeChaotic (f : X → X) : Prop := ∃ ε, IsCantorDenseLiYorkeChaoticWith f ε
lemma isCantorDenseLiYorkeChaotic_def (f : X → X) :
    IsCantorDenseLiYorkeChaotic f = ∃ ε, IsCantorDenseLiYorkeChaoticWith f ε := rfl
@[simp, grind =] lemma isCantorDenseLiYorkeChaotic_iff {f : X → X} :
    IsCantorDenseLiYorkeChaotic f ↔ ∃ ε, IsCantorDenseLiYorkeChaoticWith f ε := Iff.rfl
/-- On a nonempty metric space, Cantor-dense Li-Yorke chaos implies uniform Li-Yorke chaos. -/
theorem IsCantorDenseLiYorkeChaotic.isUniformLiYorkeChaotic [Nonempty X] {f : X → X}
    (h : IsCantorDenseLiYorkeChaotic f) : IsUniformLiYorkeChaotic f := by
  obtain ⟨ε, _, hCD⟩ := h
  obtain ⟨K, hK, hscr⟩ := hCD (fun _ ↦ Set.univ) (fun _ ↦ ⟨isOpen_univ, Set.univ_nonempty⟩)
  exact ⟨ε, ⋃ j, K j, fun hcnt ↦ (hK 0).1.not_countable (hcnt.mono (Set.subset_iUnion K 0)), hscr⟩
/-- On a nonempty metric space, Cantor-dense Li-Yorke chaos implies Li-Yorke chaos. -/
theorem IsCantorDenseLiYorkeChaotic.isLiYorkeChaotic [Nonempty X] {f : X → X}
    (h : IsCantorDenseLiYorkeChaotic f) : IsLiYorkeChaotic f :=
  h.isUniformLiYorkeChaotic.isLiYorkeChaotic
/-- Every Cantor-densely Li-Yorke chaotic continuous map has a dense proximal relation and is
sensitive. -/
theorem IsCantorDenseLiYorkeChaotic.hasDenseProximalRelation_and_isSensitive (f : C(X, X))
    (h : IsCantorDenseLiYorkeChaotic f) : HasDenseProximalRelation f ∧ IsSensitive f := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨hasDenseProximalRelation_iff_forall_pos.mpr fun x ↦ isEmptyElim x,
      ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩⟩
  obtain ⟨ε, hε, hCD⟩ := h; constructor
  · refine hasDenseProximalRelation_iff_forall_pos.mpr fun x y δ hδ ↦ ?_
    let U : ℕ → Set X := fun j ↦ if j = 0 then Metric.ball x δ else Metric.ball y δ
    have hU : ∀ j, IsOpen (U j) ∧ (U j).Nonempty := fun j ↦ by
      dsimp only [U]; split_ifs
      · exact ⟨Metric.isOpen_ball, x, Metric.mem_ball_self hδ⟩
      · exact ⟨Metric.isOpen_ball, y, Metric.mem_ball_self hδ⟩
    obtain ⟨K, hK, hscr⟩ := hCD U hU
    obtain ⟨x', hx'K⟩ := (hK 0).1.nonempty
    obtain ⟨y', hy'K, hyx'⟩ := (hK 1).1.nontrivial.exists_ne x'
    have hx'd : dist x x' < δ := by simpa [U, Metric.mem_ball, dist_comm] using (hK 0).2 hx'K
    have hy'd : dist y y' < δ := by simpa [U, Metric.mem_ball, dist_comm] using (hK 1).2 hy'K
    have hmod := hscr.2 (Set.mem_iUnion.mpr ⟨0, hx'K⟩) (Set.mem_iUnion.mpr ⟨1, hy'K⟩) hyx'.symm
    exact ⟨x', y', max_lt hx'd hy'd, (isLiYorkeModulusPair_iff.mp hmod).2.1⟩
  · refine ⟨ε / 3, by positivity, fun x δ hδ ↦ ?_⟩
    obtain ⟨K, hK, hscr⟩ := hCD (fun _ ↦ Metric.ball x δ)
      (fun _ ↦ ⟨Metric.isOpen_ball, x, Metric.mem_ball_self hδ⟩)
    obtain ⟨y₁, hy₁K, y₂, hy₂K, hy₁₂⟩ := (hK 0).1.nontrivial
    have hy₁d : dist x y₁ < δ := by simpa [Metric.mem_ball, dist_comm] using (hK 0).2 hy₁K
    have hy₂d : dist x y₂ < δ := by simpa [Metric.mem_ball, dist_comm] using (hK 0).2 hy₂K
    have hmod := hscr.2 (Set.mem_iUnion.mpr ⟨0, hy₁K⟩) (Set.mem_iUnion.mpr ⟨0, hy₂K⟩) hy₁₂
    obtain ⟨n, hn, hgt⟩ := Filter.frequently_atTop.mp
      ((ofReal_le_asymptoticLimSup_iff hε.le).mp (isLiYorkeModulusPair_iff.mp hmod).2.2
        (2 * ε / 3) (by linarith)) 1
    have htri := dist_triangle ((⇑f)^[n] y₁) ((⇑f)^[n] x) ((⇑f)^[n] y₂)
    rw [dist_comm ((⇑f)^[n] y₁) ((⇑f)^[n] x)] at htri
    by_cases h1 : ε / 3 < dist ((⇑f)^[n] x) ((⇑f)^[n] y₁)
    · exact ⟨y₁, n, hn, hy₁d, h1⟩
    · exact ⟨y₂, n, hn, hy₂d, by linarith⟩

/-- On a completely metrizable metric space $X$, a continuous map $f : C(X, X)$ is Cantor-densely
Li-Yorke chaotic if and only if $f$ has a dense proximal relation and is sensitive. -/
theorem isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive
    [TopologicalSpace.IsCompletelyMetrizableSpace X] (f : C(X, X)) :
    IsCantorDenseLiYorkeChaotic f ↔ HasDenseProximalRelation f ∧ IsSensitive f := by
  refine ⟨fun h ↦ h.hasDenseProximalRelation_and_isSensitive f, ?_⟩
  rintro ⟨hprox, hsens⟩
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨1, zero_lt_one, fun U hU ↦ let ⟨x, _⟩ := (hU 0).2; isEmptyElim x⟩
  have : PerfectSpace X := hsens.perfectSpace
  obtain ⟨ε, hsens_w⟩ := hsens
  have hε : 0 < ε := hsens_w.1
  let G₁ : ℕ → Set (Fin 2 → X) := fun r ↦
    {v : Fin 2 → X | ∃ n ≥ r, dist ((⇑f)^[n] (v 0)) ((⇑f)^[n] (v 1)) < 1 / ((r : ℝ) + 1)}
  let G₂ : ℕ → Set (Fin 2 → X) := fun r ↦
    {v : Fin 2 → X | ∃ n ≥ r, ε / 2 < dist ((⇑f)^[n] (v 0)) ((⇑f)^[n] (v 1))}
  have hcont_iter (n : ℕ) :
      Continuous (fun v : Fin 2 → X ↦ dist ((⇑f)^[n] (v 0)) ((⇑f)^[n] (v 1))) :=
    ((f.continuous.iterate n).comp (continuous_apply 0)).dist
      ((f.continuous.iterate n).comp (continuous_apply 1))
  have hG₁o (r : ℕ) : IsOpen (G₁ r) := by
    rw [show G₁ r = ⋃ n ∈ Set.Ici r,
      {v : Fin 2 → X | dist ((⇑f)^[n] (v 0)) ((⇑f)^[n] (v 1)) < 1 / ((r : ℝ) + 1)} by
      ext v; simp [G₁]]
    exact isOpen_biUnion fun n _ ↦ isOpen_lt (hcont_iter n) continuous_const
  have hG₂o (r : ℕ) : IsOpen (G₂ r) := by
    rw [show G₂ r = ⋃ n ∈ Set.Ici r,
      {v : Fin 2 → X | ε / 2 < dist ((⇑f)^[n] (v 0)) ((⇑f)^[n] (v 1))} by ext v; simp [G₂]]
    exact isOpen_biUnion fun n _ ↦ isOpen_lt continuous_const (hcont_iter n)
  have hG₁d (r : ℕ) : Dense (G₁ r) := Metric.dense_iff.mpr fun v δ hδ ↦ by
    obtain ⟨x', y', hmax, hpr⟩ :=
      hasDenseProximalRelation_iff_forall_pos.mp hprox (v 0) (v 1) δ hδ
    obtain ⟨n, hn, hlt⟩ := Filter.frequently_atTop.mp
      (isProximalPair_iff_frequently.mp hpr (1 / ((r : ℝ) + 1)) (by positivity)) r
    refine ⟨![x', y'], Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i ↦ ?_), n, hn, hlt⟩
    fin_cases i
    · simpa [dist_comm] using (max_lt_iff.mp hmax).1
    · simpa [dist_comm] using (max_lt_iff.mp hmax).2
  have hG₂d (r : ℕ) : Dense (G₂ r) := Metric.dense_iff.mpr fun v δ hδ ↦ by
    obtain ⟨n, hn, y, hxy, hgt⟩ := Filter.frequently_atTop.mp
      (((isSensitiveWith_iff_frequently f).mp hsens_w).2 (v 0) δ hδ) r
    have htri := dist_triangle ((⇑f)^[n] (v 0)) ((⇑f)^[n] (v 1)) ((⇑f)^[n] y)
    rw [dist_comm ((⇑f)^[n] (v 1)) ((⇑f)^[n] y)] at htri
    by_cases h01 : ε / 2 < dist ((⇑f)^[n] (v 0)) ((⇑f)^[n] (v 1))
    · exact ⟨v, Metric.mem_ball_self hδ, n, hn, h01⟩
    · refine ⟨![y, v 1], Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i ↦ ?_), n, hn, ?_⟩
      · fin_cases i
        · simpa [dist_comm] using hxy
        · simpa using hδ
      · change ε / 2 < dist ((⇑f)^[n] y) ((⇑f)^[n] (v 1)); linarith
  have hGd (r : ℕ) : Dense (G₁ r ∩ G₂ r) := dense_iff_inter_open.mpr fun W hWo hWne ↦ by
    obtain ⟨z₁, hz₁W, hz₁G⟩ := (hG₁d r).inter_open_nonempty W hWo hWne
    obtain ⟨z₂, ⟨hz₂W, hz₂G₁⟩, hz₂G₂⟩ :=
      (hG₂d r).inter_open_nonempty (W ∩ G₁ r) (hWo.inter (hG₁o r)) ⟨z₁, hz₁W, hz₁G⟩
    exact ⟨z₂, hz₂W, hz₂G₁, hz₂G₂⟩
  refine ⟨ε / 2, half_pos hε, fun U hU ↦ ?_⟩
  obtain ⟨K, hK, hpair⟩ := exists_cantor_family_avoiding_of_dense_open
    (fun r ↦ G₁ r ∩ G₂ r) (fun r ↦ (hG₁o r).inter (hG₂o r)) hGd U
    (fun j ↦ (hU j).1) (fun j ↦ (hU j).2)
  refine ⟨K, hK, half_pos hε, fun x hx y hy hne ↦ ?_⟩
  have hxy := hpair hx hy hne
  refine isLiYorkeModulusPair_iff.mpr ⟨half_pos hε,
    proximalLimInf_eq_zero_iff.mpr fun δ hδ ↦ Filter.frequently_atTop.mpr fun N ↦ ?_,
    (ofReal_le_asymptoticLimSup_iff (half_pos hε).le).mpr fun δ hδε ↦
      Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨n, hn, hlt⟩ := (hxy (max N k)).1
    have hle_div : 1 / (((max N k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right N k) 1)
    exact ⟨n, (le_max_left N k).trans hn, lt_trans (lt_of_lt_of_le hlt hle_div) hk⟩
  · obtain ⟨n, hn, hgt⟩ := (hxy N).2
    exact ⟨n, hn, hδε.trans hgt⟩

/-- On a complete metric space $X$, the compact hyperextension $\overline{f}$ is Cantor-densely
Li-Yorke chaotic on $\mathcal{K}(X)$ if and only if $\overline{f}$ has a dense proximal relation
and $f$ is collectively sensitive on $X$. -/
theorem isCantorDenseLiYorkeChaotic_hyperMap_iff [CompleteSpace X] (f : C(X, X)) :
    IsCantorDenseLiYorkeChaotic (hyperMap f) ↔
      HasDenseProximalRelation (hyperMap f) ∧ IsCollectivelySensitive f := by
  rw [isCantorDenseLiYorkeChaotic_iff_hasDenseProximalRelation_and_isSensitive,
    isSensitive_hyperMap_iff_isCollectivelySensitive]

end CantorDenseDefsAndCharacterization

end CantorDenseLiYorkeChaos


end Papers.arxiv_2510_20240
