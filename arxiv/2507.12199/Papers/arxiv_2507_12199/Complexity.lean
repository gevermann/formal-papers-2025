module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.SubgraphIsomorphism
public import Papers.arxiv_2507_12199.ComplexityBase
public import Papers.arxiv_2507_12199.ComplexityNP

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Computational Complexity and $\mathrm{NP}$-Completeness of the Token Meeting Problem

Formalizes isolated-node padding (`padIsolated`), universal-apex extension (`addApex`), and the
polynomial-time Karp reduction `subgraphIsoToTMP` from `Computability.subgraphIsoLanguage` to prove
unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of `ptmpLanguage`,
`stmpLanguage`, `connectedPTMPLanguage`, and `connectedSTMPLanguage` under standard Lean axioms,
building on `ComplexityBase` and `ComplexityNP`.

## Main declarations

- `padIsolated`, `addApex`, `addApex_connected`, `padIsolated_isContained_iff`,
  `addApex_isContained_iff`
- `subgraphIsoToTMP`, `computableInPolyTime_subgraphIsoToTMP`, `subgraphIsoToTMP_mem_iff`,
  `ptmpLanguage_isNPHard`, `stmpLanguage_isNPHard`,
  `connectedPTMPLanguage_isNPHard`, `connectedSTMPLanguage_isNPHard`,
  `ptmpLanguage_isNPComplete`, `stmpLanguage_isNPComplete`,
  `connectedPTMPLanguage_isNPComplete`, `connectedSTMPLanguage_isNPComplete`,
  `yesWitnessTMPDecision`, `noWitnessTMPDecision`, `yes_and_no_witness_tmpDecision`

## Source correspondence

- `thm:NPcompleteness` and Appendix A (`content.tex` lines 621–623, 1281–1307): `padIsolated`,
  `addApex`, `padIsolated_isContained_iff`, `addApex_isContained_iff`, `subgraphIsoToTMP`,
  `computableInPolyTime_subgraphIsoToTMP`, `ptmpLanguage_isNPComplete`, `stmpLanguage_isNPComplete`,
  `connectedPTMPLanguage_isNPComplete`, `connectedSTMPLanguage_isNPComplete`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

/-! ### Section 4: Isolated-Node Padding, Universal Apex Extension, and $\mathrm{NP}$-Completeness
-/

/-- Pad a simple graph `G : SimpleGraph (Fin m)` to `Fin N` by adding isolated vertices on indices
`≥ m` (and truncating if `N < m`). -/
def padIsolated {m : ℕ} (G : SimpleGraph (Fin m)) (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := ∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ G.ne_of_adj hadj rfl⟩

theorem padIsolated_def {m : ℕ} (G : SimpleGraph (Fin m)) (N : ℕ) :
    (padIsolated G N).Adj =
      fun u v ↦ ∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by rfl

@[simp, grind =]
theorem padIsolated_adj {m N : ℕ} (G : SimpleGraph (Fin m)) (u v : Fin N) :
    (padIsolated G N).Adj u v ↔ ∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  rfl

@[simp, grind =]
theorem padIsolated_self {m : ℕ} (G : SimpleGraph (Fin m)) : padIsolated G m = G := by
  ext u v; simp [u.2, v.2]

/-- Extend `G : SimpleGraph (Fin N)` to `Fin (N + 1)` by adjoining a universal apex vertex at
`Fin.last N` adjacent to every vertex `0, ..., N - 1`. -/
def addApex {N : ℕ} (G : SimpleGraph (Fin N)) : SimpleGraph (Fin (N + 1)) where
  Adj u v :=
    (u.1 = N ∧ v.1 < N) ∨ (u.1 < N ∧ v.1 = N) ∨
      ∃ (hu : u.1 < N) (hv : v.1 < N), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3⟩
    · omega
    · omega
    · exact G.ne_of_adj h3 rfl⟩

theorem addApex_def {N : ℕ} (G : SimpleGraph (Fin N)) :
    (addApex G).Adj = fun u v ↦
      (u.1 = N ∧ v.1 < N) ∨ (u.1 < N ∧ v.1 = N) ∨
        ∃ (hu : u.1 < N) (hv : v.1 < N), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by rfl

@[simp, grind =]
theorem addApex_adj {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin (N + 1)) :
    (addApex G).Adj u v ↔
      (u.1 = N ∧ v.1 < N) ∨ (u.1 < N ∧ v.1 = N) ∨
        ∃ (hu : u.1 < N) (hv : v.1 < N), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by rfl

/-- `addApex G` is connected for every `N : ℕ` and `G : SimpleGraph (Fin N)` via its universal apex
`Fin.last N`. -/
theorem addApex_connected {N : ℕ} (G : SimpleGraph (Fin N)) : (addApex G).Connected := by
  have hreach : ∀ u : Fin (N + 1), (addApex G).Reachable (Fin.last N) u := fun u ↦ by
    by_cases hu : u.1 = N
    · have : u = Fin.last N := Fin.ext hu
      subst this; exact Reachable.rfl
    · exact Adj.reachable (Or.inl ⟨rfl, by omega⟩)
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Padding with isolated nodes to a common order `n ≥ m` preserves subgraph containment. -/
theorem padIsolated_isContained_iff {m n : ℕ} (G₁ : SimpleGraph (Fin n))
    (G₂ : SimpleGraph (Fin m)) (hmn : m ≤ n) :
    padIsolated G₂ n ⊑ padIsolated G₁ n ↔ G₂ ⊑ G₁ := by
  rw [padIsolated_self]
  constructor
  · rintro ⟨c⟩
    refine ⟨⟨⟨fun i ↦ c ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩, fun {i j} hij ↦ ?_⟩,
      fun i j h ↦ ?_⟩⟩
    · exact c.toHom.map_adj ⟨i.2, j.2, hij⟩
    · exact Fin.ext (Fin.mk.inj (c.injective h))
  · rintro ⟨c⟩
    classical
    let Sin : Finset (Fin n) := Finset.univ.map ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
    let Sout : Finset (Fin n) := Finset.univ.map ⟨c, c.injective⟩
    have hcard_compl : Fintype.card {x : Fin n // x ∉ Sin} =
        Fintype.card {y : Fin n // y ∉ Sout} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_coe]
      simp [Sin, Sout]
    let ec := Fintype.equivOfCardEq hcard_compl
    have hnot_in : ∀ {x : Fin n}, ¬ x.1 < m → x ∉ Sin := fun hx hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩; exact hx i.2
    let f (x : Fin n) : Fin n :=
      if hx : x.1 < m then c ⟨x.1, hx⟩ else (ec ⟨x, hnot_in hx⟩).1
    have hinj : Function.Injective f := fun x₁ x₂ heq ↦ by
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (Fin.mk.inj (c.injective heq))
      · exact absurd (heq ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)) (ec ⟨x₂, hnot_in h2⟩).2
      · exact absurd (heq.symm ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))
          (ec ⟨x₁, hnot_in h1⟩).2
      · exact congrArg Subtype.val (ec.injective (Subtype.ext heq))
    refine ⟨⟨⟨f, fun {u v} ⟨hu, hv, hadj⟩ ↦ ?_⟩, hinj⟩⟩
    simp only [f, hu, hv, ↓reduceDIte]
    exact c.toHom.map_adj hadj

/-- Adjoining universal apex vertices preserves subgraph containment on graphs of equal order. -/
theorem addApex_isContained_iff {N : ℕ} (H₁ H₂ : SimpleGraph (Fin N)) :
    addApex H₂ ⊑ addApex H₁ ↔ H₂ ⊑ H₁ := by
  constructor
  · rintro ⟨c⟩
    let σ : Fin (N + 1) ≃ Fin (N + 1) :=
      Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, rfl⟩)
    have hmap : ∀ {i j}, (addApex H₂).Adj i j → (addApex H₁).Adj (σ i) (σ j) :=
      fun hij ↦ c.toHom.map_adj hij
    let vS : Fin (N + 1) := Fin.last N
    have huniv_σ : ∀ x : Fin (N + 1), x ≠ σ vS → (addApex H₁).Adj (σ vS) x := fun x hx ↦ by
      have hne : σ.symm x ≠ vS := fun h ↦ hx (by rw [← h, σ.apply_symm_apply])
      have hval : (σ.symm x).1 < N := by
        have := Fin.val_ne_of_ne hne; simp only [vS, Fin.val_last] at this; omega
      simpa using hmap (Or.inl ⟨rfl, hval⟩)
    let σ' : Fin (N + 1) ≃ Fin (N + 1) := σ.trans (Equiv.swap (σ vS) vS)
    have hσ'_vS : σ' vS = vS := by simp [σ']
    have hlt_cast : ∀ u : Fin N, (σ' u.castSucc).1 < N := fun u ↦ by
      have hne : σ' u.castSucc ≠ vS := fun h ↦ by
        have := congrArg Fin.val (σ'.injective (h.trans hσ'_vS.symm))
        simp only [vS, Fin.val_last, Fin.val_castSucc] at this; omega
      have := Fin.val_ne_of_ne hne; simp only [vS, Fin.val_last] at this; omega
    refine ⟨⟨⟨fun u ↦ ⟨(σ' u.castSucc).1, hlt_cast u⟩, fun {u v} huv ↦ ?_⟩, fun u v h ↦ ?_⟩⟩
    · have hadj₂ : (addApex H₂).Adj u.castSucc v.castSucc := Or.inr (Or.inr ⟨u.2, v.2, huv⟩)
      have hne' : σ' u.castSucc ≠ σ' v.castSucc :=
        σ'.injective.ne ((Fin.castSucc_injective N).ne (H₂.ne_of_adj huv))
      have hadj₁ : (addApex H₁).Adj (σ' u.castSucc) (σ' v.castSucc) := by
        by_cases hu_eq : σ' u.castSucc = σ vS
        · rw [hu_eq]; exact huniv_σ _ (hu_eq ▸ hne'.symm)
        · by_cases hv_eq : σ' v.castSucc = σ vS
          · rw [hv_eq]; exact (huniv_σ _ (hv_eq ▸ hne')).symm
          · have hfix : ∀ w : Fin N, σ' w.castSucc ≠ σ vS → σ' w.castSucc = σ w.castSucc :=
              fun w hw ↦ Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ absurd (congrArg Fin.val (σ.injective h))
                  (by simp [vS]; omega))
                (fun h ↦ hw (by simp [σ', h]))
            rw [hfix u hu_eq, hfix v hv_eq]; exact hmap hadj₂
      rcases hadj₁ with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, hH₁⟩
      · exact absurd h1 (Nat.ne_of_lt (hlt_cast u))
      · exact absurd h2 (Nat.ne_of_lt (hlt_cast v))
      · exact hH₁
    · exact Fin.castSucc_injective N (σ'.injective (Fin.ext (Fin.mk.inj h)))
  · rintro ⟨c⟩
    let f (x : Fin (N + 1)) : Fin (N + 1) :=
      if hx : x.1 < N then (c ⟨x.1, hx⟩).castSucc else Fin.last N
    have hinj : Function.Injective f := fun x₁ x₂ heq ↦ by
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (Fin.mk.inj (c.injective (Fin.castSucc_injective N heq)))
      · exact absurd (congrArg Fin.val heq) (by simp [(c ⟨x₁.1, h1⟩).isLt.ne])
      · exact absurd (congrArg Fin.val heq) (by simp [(c ⟨x₂.1, h2⟩).isLt.ne.symm])
      · exact Fin.ext (by omega)
    refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hinj⟩⟩
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, hadj⟩
    · have hun : ¬ u.1 < N := by omega
      simp only [f, hun, hv, ↓reduceDIte]; exact Or.inl ⟨rfl, (c ⟨v.1, hv⟩).2⟩
    · have hvn : ¬ v.1 < N := by omega
      simp only [f, hu, hvn, ↓reduceDIte]; exact Or.inr (Or.inl ⟨(c ⟨u.1, hu⟩).2, rfl⟩)
    · simp only [f, hu, hv, ↓reduceDIte]
      exact Or.inr (Or.inr ⟨(c ⟨u.1, hu⟩).2, (c ⟨v.1, hv⟩).2, c.toHom.map_adj hadj⟩)

/-- Karp reduction from `Computability.SubgraphIsoInstance` to `TMPDecisionInstance`. -/
def subgraphIsoToTMP (I : Computability.SubgraphIsoInstance) : TMPDecisionInstance :=
  if I.2.1 ≤ I.1.1 then
    ((⟨I.1.1 + 1, addApex I.1.2⟩, ⟨I.1.1 + 1, addApex (padIsolated I.2.2 I.1.1)⟩), 0)
  else
    ((⟨3, SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩), 0)

theorem subgraphIsoToTMP_def (I : Computability.SubgraphIsoInstance) :
    subgraphIsoToTMP I =
      if I.2.1 ≤ I.1.1 then
        ((⟨I.1.1 + 1, addApex I.1.2⟩, ⟨I.1.1 + 1, addApex (padIsolated I.2.2 I.1.1)⟩), 0)
      else
        ((⟨3, SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩), 0) := by rfl

@[simp, grind =]
theorem subgraphIsoToTMP_of_le {I : Computability.SubgraphIsoInstance} (h : I.2.1 ≤ I.1.1) :
    subgraphIsoToTMP I =
      ((⟨I.1.1 + 1, addApex I.1.2⟩, ⟨I.1.1 + 1, addApex (padIsolated I.2.2 I.1.1)⟩), 0) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

@[simp, grind =]
theorem subgraphIsoToTMP_of_not_le {I : Computability.SubgraphIsoInstance} (h : ¬ I.2.1 ≤ I.1.1) :
    subgraphIsoToTMP I = ((⟨3, SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩), 0) :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

@[simp, grind =]
theorem subgraphIsoToTMP_budget (I : Computability.SubgraphIsoInstance) :
    (subgraphIsoToTMP I).2 = 0 := by
  rw [subgraphIsoToTMP_def]; split_ifs <;> rfl

theorem subgraphIsoToTMP_card_eq (I : Computability.SubgraphIsoInstance) :
    (subgraphIsoToTMP I).1.1.1 = (subgraphIsoToTMP I).1.2.1 := by
  rw [subgraphIsoToTMP_def]; split_ifs <;> rfl

theorem subgraphIsoToTMP_connected (I : Computability.SubgraphIsoInstance) :
    (subgraphIsoToTMP I).1.1.2.Connected := by
  by_cases h : I.2.1 ≤ I.1.1
  · rw [subgraphIsoToTMP_of_le h]; exact addApex_connected I.1.2
  · rw [subgraphIsoToTMP_of_not_le h]
    have h1 : ∀ v : Fin 3, (SimpleGraph.pathGraph 3).Reachable 1 v := fun v ↦ by
      fin_cases v
      · exact Adj.reachable (by simp [SimpleGraph.pathGraph_adj])
      · exact Reachable.rfl
      · exact Adj.reachable (by simp [SimpleGraph.pathGraph_adj])
    exact ⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩

private theorem not_top_isContained_pathGraph3 :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ SimpleGraph.pathGraph 3) := by
  rintro ⟨c⟩
  have hbij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, rfl⟩
  obtain ⟨u, hu⟩ := hbij.2 0
  obtain ⟨v, hv⟩ := hbij.2 2
  have huv : u ≠ v := fun h ↦ by rw [h, hv] at hu; exact absurd hu (by decide)
  have hadj := c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj u v from huv)
  change (SimpleGraph.pathGraph 3).Adj (c u) (c v) at hadj
  rw [hu, hv, SimpleGraph.pathGraph_adj] at hadj
  omega

/-- Exact soundness and completeness of `subgraphIsoToTMP` across all four TMP languages. -/
theorem subgraphIsoToTMP_mem_iff (I : Computability.SubgraphIsoInstance) :
    (subgraphIsoToTMP I ∈ connectedPTMPLanguage ↔ I ∈ Computability.subgraphIsoLanguage) ∧
    (subgraphIsoToTMP I ∈ ptmpLanguage ↔ I ∈ Computability.subgraphIsoLanguage) ∧
    (subgraphIsoToTMP I ∈ connectedSTMPLanguage ↔ I ∈ Computability.subgraphIsoLanguage) ∧
    (subgraphIsoToTMP I ∈ stmpLanguage ↔ I ∈ Computability.subgraphIsoLanguage) := by
  have hcard := subgraphIsoToTMP_card_eq I
  have hconn := subgraphIsoToTMP_connected I
  have hbud := subgraphIsoToTMP_budget I
  have hcore : (subgraphIsoToTMP I).1.2.2 ⊑ (subgraphIsoToTMP I).1.1.2 ↔
      I ∈ Computability.subgraphIsoLanguage := by
    by_cases hle : I.2.1 ≤ I.1.1
    · rw [subgraphIsoToTMP_of_le hle, Computability.mem_subgraphIsoLanguage_iff]
      dsimp only
      rw [addApex_isContained_iff, ← padIsolated_self I.1.2,
        padIsolated_isContained_iff I.1.2 I.2.2 hle, padIsolated_self]
    · rw [subgraphIsoToTMP_of_not_le hle,
        Computability.mem_subgraphIsoLanguage_iff_exists_injective]
      dsimp only
      refine ⟨fun h ↦ False.elim (not_top_isContained_pathGraph3 h), fun ⟨f, hinj, _⟩ ↦ ?_⟩
      exact absurd (Fintype.card_le_of_injective f hinj) (by simpa using hle)
  have hcard_fin : Fintype.card (Fin (subgraphIsoToTMP I).1.2.1) =
      Fintype.card (Fin (subgraphIsoToTMP I).1.1.1) := by simp [hcard]
  have hptmp : subgraphIsoToTMP I ∈ ptmpLanguage ↔ I ∈ Computability.subgraphIsoLanguage := by
    rw [mem_ptmpLanguage_iff_minSteps_le, hbud, Nat.cast_zero, nonpos_iff_eq_zero,
      minSteps_eq_zero_iff_isContained _ _ hcard_fin]
    exact hcore
  have hstmp : subgraphIsoToTMP I ∈ stmpLanguage ↔ I ∈ Computability.subgraphIsoLanguage := by
    rw [mem_stmpLanguage_iff_minSwaps_le, hbud, Nat.cast_zero, nonpos_iff_eq_zero,
      minSwaps_eq_zero_iff_isContained _ _ hcard_fin]
    exact hcore
  refine ⟨?_, hptmp, ?_, hstmp⟩
  · rw [mem_connectedPTMPLanguage_iff, ← mem_ptmpLanguage_iff_minSteps_le]
    exact ⟨fun h ↦ hptmp.mp h.2.2, fun h ↦ ⟨hcard, hconn, hptmp.mpr h⟩⟩
  · rw [mem_connectedSTMPLanguage_iff, ← mem_stmpLanguage_iff_minSwaps_le]
    exact ⟨fun h ↦ hstmp.mp h.2.2, fun h ↦ ⟨hcard, hconn, hstmp.mpr h⟩⟩

section ReductionPolyTime

open Computability

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private theorem pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private theorem psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private theorem pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private theorem padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private theorem pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private theorem ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private theorem plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private theorem peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private theorem pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end PolyCombinators

private theorem flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private theorem map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- `subgraphIsoToTMP` is computable in polynomial time from `Computability.encodeSubgraphIso` to
`encodeTMPDecision`. -/
theorem computableInPolyTime_subgraphIsoToTMP :
    ComputableInPolyTime encodeSubgraphIso encodeTMPDecision subgraphIsoToTMP := by
  let enc1 := encodeProdList encodeSubgraphIso unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn1 := computableInPolyTime_numVertices1_subgraphIso
  have hn2 := computableInPolyTime_numVertices2_subgraphIso
  have hg1 := computableInPolyTime_fst_subgraphIso.comp hbits0
  have hg2 := computableInPolyTime_snd_subgraphIso.comp hbits0
  have hn1_succ := padd hn1 (pconst 1)
  have hI2 : ComputableInPolyTime enc2 encodeSubgraphIso (fun q ↦ q.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hapex2 := ((peq hu2 (hI2.comp hn1)).and (plt hv2 (hI2.comp hn1))).or
    ((plt hu2 (hI2.comp hn1)).and (peq hv2 (hI2.comp hn1)))
  have hin1_2 := (plt hu2 (hI2.comp hn1)).and (plt hv2 (hI2.comp hn1))
  have hin2_2 := (plt hu2 (hI2.comp hn2)).and (plt hv2 (hI2.comp hn2))
  have hentry1 := hapex2.or
    (hin1_2.and (pgetD (hI2.comp hg1) (padd (pmul hu2 (hI2.comp hn1)) hv2)))
  have hentry2 := hapex2.or ((hin1_2.and hin2_2).and
    (pgetD (hI2.comp hg2) (padd (pmul hu2 (hI2.comp hn2)) hv2)))
  have hH_bits := hn1_succ.build_flatMap_bool ((pfst.comp hn1_succ).build_bool_list hentry1)
  have hA_bits := hn1_succ.build_flatMap_bool ((pfst.comp hn1_succ).build_bool_list hentry2)
  have hpair := (hH_bits.prodMk hA_bits).prodMk
    (pconst ([] : List Bool) (ea := encodeSubgraphIso) (eb := (id : List Bool → List Bool)))
  have hraw : ComputableInPolyTime encodeSubgraphIso
      (id : List ((Bool ⊕ Bool) ⊕ Bool) → List ((Bool ⊕ Bool) ⊕ Bool))
      (fun I ↦
        (((List.range (I.1.1 + 1)).flatMap fun u ↦ (List.range (I.1.1 + 1)).map fun v ↦
            ((decide (u = I.1.1) && decide (v < I.1.1)) ||
              (decide (u < I.1.1) && decide (v = I.1.1))) ||
            ((decide (u < I.1.1) && decide (v < I.1.1)) &&
              (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false)).map Sum.inl ++
          ((List.range (I.1.1 + 1)).flatMap fun u ↦ (List.range (I.1.1 + 1)).map fun v ↦
            ((decide (u = I.1.1) && decide (v < I.1.1)) ||
              (decide (u < I.1.1) && decide (v = I.1.1))) ||
            (((decide (u < I.1.1) && decide (v < I.1.1)) &&
              (decide (u < I.2.1) && decide (v < I.2.1))) &&
              (SimpleGraph.encodeFinGraph I.2).getD (u * I.2.1 + v) false)).map Sum.inr).map
          Sum.inl ++ ([] : List Bool).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp hpair with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun I ↦ by
           simpa [encodeProdList_apply] using M.outputsFun I }⟩
  let fThen (I : SubgraphIsoInstance) : TMPDecisionInstance :=
    ((⟨I.1.1 + 1, addApex I.1.2⟩, ⟨I.1.1 + 1, addApex (padIsolated I.2.2 I.1.1)⟩), 0)
  have hfThen : ComputableInPolyTime encodeSubgraphIso encodeTMPDecision fThen := by
    refine hraw.of_encode_eq fun I ↦ ?_
    simp only [fThen, encodeTMPDecision_apply, encodeSubgraphIso_apply, encodeBinaryNat_zero,
      List.map_nil, List.append_nil]
    refine congrArg (List.map Sum.inl)
      (congrArg₂ (· ++ ·) (congrArg (List.map Sum.inl) ?_) (congrArg (List.map Sum.inr) ?_))
    · rw [SimpleGraph.encodeFinGraph_def]
      refine flatMap_finRange_eq_range (I.1.1 + 1) _ _ fun u ↦ ?_
      refine map_finRange_eq_range (I.1.1 + 1) _ _ fun v ↦ ?_
      classical
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, addApex_adj, Bool.or_eq_true, Bool.and_eq_true]
      by_cases hu : u.1 < I.1.1 <;> by_cases hv : v.1 < I.1.1
      · have hbit := encodeFinGraph_getD_entry I.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩
        change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = _ at hbit
        rw [hbit]; simp [hu, hv, show u.1 ≠ I.1.1 by omega, show v.1 ≠ I.1.1 by omega]
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv]
    · rw [SimpleGraph.encodeFinGraph_def]
      refine flatMap_finRange_eq_range (I.1.1 + 1) _ _ fun u ↦ ?_
      refine map_finRange_eq_range (I.1.1 + 1) _ _ fun v ↦ ?_
      classical
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, addApex_adj, padIsolated_adj, Bool.or_eq_true, Bool.and_eq_true]
      by_cases hu1 : u.1 < I.1.1 <;> by_cases hv1 : v.1 < I.1.1
      · by_cases hu2 : u.1 < I.2.1 <;> by_cases hv2 : v.1 < I.2.1
        · have hbit := encodeFinGraph_getD_entry I.2 ⟨u.1, hu2⟩ ⟨v.1, hv2⟩
          change (SimpleGraph.encodeFinGraph I.2).getD (u.1 * I.2.1 + v.1) false = _ at hbit
          rw [hbit]
          simp [hu1, hv1, hu2, hv2, show u.1 ≠ I.1.1 by omega, show v.1 ≠ I.1.1 by omega]
        · simp [hu1, hv1, hu2, hv2, show u.1 ≠ I.1.1 by omega, show v.1 ≠ I.1.1 by omega]
        · simp [hu1, hv1, hu2, hv2, show u.1 ≠ I.1.1 by omega, show v.1 ≠ I.1.1 by omega]
        · simp [hu1, hv1, hu2, hv2, show u.1 ≠ I.1.1 by omega, show v.1 ≠ I.1.1 by omega]
      · simp [hu1, hv1]
      · simp [hu1, hv1]
      · simp [hu1, hv1]
  exact (ComputableInPolyTime.ite (ple hn2 hn1) hfThen
    (pconst (((⟨3, SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩), 0) : TMPDecisionInstance))).of_eq fun I ↦ by
      by_cases h : I.2.1 ≤ I.1.1 <;> simp [fThen, h]

/-- Polynomial-time many-one reduction from `subgraphIsoLanguage` to `ptmpLanguage`. -/
theorem polyTimeManyOneReducible_subgraphIso_ptmp :
    PolyTimeManyOneReducible encodeSubgraphIso encodeTMPDecision
      subgraphIsoLanguage ptmpLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨subgraphIsoToTMP, computableInPolyTime_subgraphIsoToTMP,
      fun I ↦ (subgraphIsoToTMP_mem_iff I).2.1.symm⟩

/-- Polynomial-time many-one reduction from `subgraphIsoLanguage` to `stmpLanguage`. -/
theorem polyTimeManyOneReducible_subgraphIso_stmp :
    PolyTimeManyOneReducible encodeSubgraphIso encodeTMPDecision
      subgraphIsoLanguage stmpLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨subgraphIsoToTMP, computableInPolyTime_subgraphIsoToTMP,
      fun I ↦ (subgraphIsoToTMP_mem_iff I).2.2.2.symm⟩

/-- Polynomial-time many-one reduction from `subgraphIsoLanguage` to `connectedPTMPLanguage`. -/
theorem polyTimeManyOneReducible_subgraphIso_connectedPTMP :
    PolyTimeManyOneReducible encodeSubgraphIso encodeTMPDecision
      subgraphIsoLanguage connectedPTMPLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨subgraphIsoToTMP, computableInPolyTime_subgraphIsoToTMP,
      fun I ↦ (subgraphIsoToTMP_mem_iff I).1.symm⟩

/-- Polynomial-time many-one reduction from `subgraphIsoLanguage` to `connectedSTMPLanguage`. -/
theorem polyTimeManyOneReducible_subgraphIso_connectedSTMP :
    PolyTimeManyOneReducible encodeSubgraphIso encodeTMPDecision
      subgraphIsoLanguage connectedSTMPLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨subgraphIsoToTMP, computableInPolyTime_subgraphIsoToTMP,
      fun I ↦ (subgraphIsoToTMP_mem_iff I).2.2.1.symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `ptmpLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_ptmp :
    PolyTimeManyOneReducible encodeThreeSAT encodeTMPDecision threeSATLanguage ptmpLanguage :=
  polyTimeManyOneReducible_threeSAT_subgraphIso.trans polyTimeManyOneReducible_subgraphIso_ptmp

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `stmpLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_stmp :
    PolyTimeManyOneReducible encodeThreeSAT encodeTMPDecision threeSATLanguage stmpLanguage :=
  polyTimeManyOneReducible_threeSAT_subgraphIso.trans polyTimeManyOneReducible_subgraphIso_stmp

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `connectedPTMPLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_connectedPTMP :
    PolyTimeManyOneReducible encodeThreeSAT encodeTMPDecision
      threeSATLanguage connectedPTMPLanguage :=
  polyTimeManyOneReducible_threeSAT_subgraphIso.trans
    polyTimeManyOneReducible_subgraphIso_connectedPTMP

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `connectedSTMPLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_connectedSTMP :
    PolyTimeManyOneReducible encodeThreeSAT encodeTMPDecision
      threeSATLanguage connectedSTMPLanguage :=
  polyTimeManyOneReducible_threeSAT_subgraphIso.trans
    polyTimeManyOneReducible_subgraphIso_connectedSTMP

/-- `ptmpLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem ptmpLanguage_isNPHard : IsNPHard encodeTMPDecision ptmpLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_ptmp

/-- `stmpLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem stmpLanguage_isNPHard : IsNPHard encodeTMPDecision stmpLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_stmp

/-- `connectedPTMPLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem connectedPTMPLanguage_isNPHard : IsNPHard encodeTMPDecision connectedPTMPLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_connectedPTMP

/-- `connectedSTMPLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem connectedSTMPLanguage_isNPHard : IsNPHard encodeTMPDecision connectedSTMPLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_connectedSTMP

/-- `ptmpLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem ptmpLanguage_isNPComplete : IsNPComplete encodeTMPDecision ptmpLanguage :=
  IsNPComplete.of_threeSAT_reducible ptmpLanguage_inNP polyTimeManyOneReducible_threeSAT_ptmp

/-- `stmpLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem stmpLanguage_isNPComplete : IsNPComplete encodeTMPDecision stmpLanguage :=
  IsNPComplete.of_threeSAT_reducible stmpLanguage_inNP polyTimeManyOneReducible_threeSAT_stmp

/-- `connectedPTMPLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem connectedPTMPLanguage_isNPComplete :
    IsNPComplete encodeTMPDecision connectedPTMPLanguage :=
  IsNPComplete.of_threeSAT_reducible connectedPTMPLanguage_inNP
    polyTimeManyOneReducible_threeSAT_connectedPTMP

/-- `connectedSTMPLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem connectedSTMPLanguage_isNPComplete :
    IsNPComplete encodeTMPDecision connectedSTMPLanguage :=
  IsNPComplete.of_threeSAT_reducible connectedSTMPLanguage_inNP
    polyTimeManyOneReducible_threeSAT_connectedSTMP

/-- Concrete positive witness for connected and general PTMP and STMP. -/
def yesWitnessTMPDecision : TMPDecisionInstance := subgraphIsoToTMP yesWitnessSubgraphIso

/-- Concrete negative witness for connected and general PTMP and STMP. -/
def noWitnessTMPDecision : TMPDecisionInstance := subgraphIsoToTMP noWitnessSubgraphIso

/-- Non-vacuity witness: `yesWitnessTMPDecision` belongs to all four decision languages while
`noWitnessTMPDecision` belongs to none of them. -/
theorem yes_and_no_witness_tmpDecision :
    (yesWitnessTMPDecision ∈ connectedPTMPLanguage ∧ yesWitnessTMPDecision ∈ ptmpLanguage ∧
      yesWitnessTMPDecision ∈ connectedSTMPLanguage ∧ yesWitnessTMPDecision ∈ stmpLanguage) ∧
    (noWitnessTMPDecision ∉ connectedPTMPLanguage ∧ noWitnessTMPDecision ∉ ptmpLanguage ∧
      noWitnessTMPDecision ∉ connectedSTMPLanguage ∧ noWitnessTMPDecision ∉ stmpLanguage) := by
  have hy := subgraphIsoToTMP_mem_iff yesWitnessSubgraphIso
  have hn := subgraphIsoToTMP_mem_iff noWitnessSubgraphIso
  exact ⟨⟨hy.1.mpr yesWitnessSubgraphIso_mem, hy.2.1.mpr yesWitnessSubgraphIso_mem,
      hy.2.2.1.mpr yesWitnessSubgraphIso_mem, hy.2.2.2.mpr yesWitnessSubgraphIso_mem⟩,
    ⟨fun h ↦ noWitnessSubgraphIso_not_mem (hn.1.mp h),
      fun h ↦ noWitnessSubgraphIso_not_mem (hn.2.1.mp h),
      fun h ↦ noWitnessSubgraphIso_not_mem (hn.2.2.1.mp h),
      fun h ↦ noWitnessSubgraphIso_not_mem (hn.2.2.2.mp h)⟩⟩

end ReductionPolyTime

end Papers.arxiv_2507_12199
