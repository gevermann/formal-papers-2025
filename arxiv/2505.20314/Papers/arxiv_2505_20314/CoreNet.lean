module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2505_20314.LocalRewrite

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Core $\Delta$-Nets Interaction System and Perfect Confluence (`arXiv:2505.20314`)

This module formalizes the seven core interaction rules of $\Delta$-Nets (Section 2,
`main.tex:444-451`) and proves perfect confluence (the one-step diamond property), confluence,
Church-Rosser, and equal-length normalization (`main.tex:337-339, 357`) for all four subsystems
$\Delta L, \Delta A, \Delta I, \Delta K$.

## Main definitions

- `CoreRuleKind`, `coreSpec`, `coreSpecFreshCount`, `CoreStep`, `CoreStepQ`.

## Main results

- `inSystem_of_coreStep`, `inSystemQ_of_coreStepQ`: closure of $\Delta_S$ under core
  $\Delta_S$-interactions (`main.tex:857`).
- `coreSpec_iso`: isomorphism congruence of core interaction steps.
- `coreStepQ_perfectConfluent`: one-step diamond property of core $\Delta_S$-Nets
  (`main.tex:337, 357`).
- `coreStepQ_confluent`, `coreStepQ_churchRosser`, `coreStepQ_uniform_normalization`: every
  normalizing interaction order reaches the same normal form in the exact same number of
  interactions (`main.tex:338`).
-/

public section

namespace Papers.arxiv_2505_20314

universe u

/-! ### The Seven Core Interaction Rules (`CoreRuleKind`, `coreSpec`, `CoreStep`) -/

/-- The seven core interaction rule kinds (`main.tex:444-450`). -/
inductive CoreRuleKind : Type
  /-- Fan–fan annihilation (expresses $\beta$-reduction). -/
  | fanAnn
  /-- Eraser–eraser annihilation. -/
  | eraAnn
  /-- Equal replicator–replicator annihilation. -/
  | repAnn
  /-- Fan–eraser erasure. -/
  | fanEra
  /-- Replicator–eraser erasure. -/
  | repEra
  /-- Fan–replicator commutation (duplication). -/
  | fanRep
  /-- Distinct-level replicator–replicator interaction (lower replicates higher, higher duplicates
  lower). -/
  | repRep
  deriving DecidableEq, Repr

/-- Exact `LocalSpec` for each of the seven core interaction rules on ordered active pair `(a, b)`
with fresh node IDs starting at `base`. -/
@[expose] def coreSpec {Var : Type u} (N : DeltaNet Var) (a b base : ℕ) :
    Option (CoreRuleKind × LocalSpec Var) :=
  match N.kind a, N.kind b with
  | .fan, .fan =>
    some (.fanAnn, annSpec a b 2)
  | .eraser, .eraser =>
    some (.eraAnn, annSpec a b 0)
  | .replicator l₁ d₁, .replicator l₂ d₂ =>
    if l₁ = l₂ ∧ d₁ = d₂ then
      some (.repAnn, annSpec a b d₁.length)
    else if l₁ < l₂ ∧ ∀ d ∈ d₁, 0 ≤ (l₂ : ℤ) + d then
      some (.repRep, bipartiteCommSpec a b base d₁.length d₂.length
        (fun i ↦ .replicator ((l₂ : ℤ) + d₁.getD i 0).toNat d₂)
        (fun _ ↦ .replicator l₁ d₁))
    else
      none
  | .fan, .eraser =>
    some (.fanEra, bipartiteCommSpec a b base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan))
  | .replicator l d, .eraser =>
    some (.repEra, bipartiteCommSpec a b base d.length 0
      (fun _ ↦ .eraser) (fun _ ↦ .replicator l d))
  | .fan, .replicator l d =>
    some (.fanRep, bipartiteCommSpec a b base 2 d.length
      (fun _ ↦ .replicator l d) (fun _ ↦ .fan))
  | _, _ => none

/-- Number of fresh nodes allocated by `coreSpec`. -/
@[expose] def coreSpecFreshCount {Var : Type u} (N : DeltaNet Var) (a b : ℕ) : ℕ :=
  match N.kind a, N.kind b with
  | .fan, .eraser => 2
  | .replicator _ d, .eraser => d.length
  | .fan, .replicator _ d => 2 + d.length
  | .replicator l₁ d₁, .replicator l₂ d₂ =>
    if l₁ = l₂ ∧ d₁ = d₂ then 0 else d₁.length + d₂.length
  | _, _ => 0

theorem validSpec_coreSpec {Var : Type u} {N : DeltaNet Var} {a b base : ℕ}
    {rk : CoreRuleKind} {sp : LocalSpec Var}
    (hap : IsActivePair N a b)
    (hfresh : ∀ k, k < coreSpecFreshCount N a b → base + k ∉ N.nodes)
    (hspec : coreSpec N a b base = some (rk, sp)) : ValidSpec N sp := by
  unfold coreSpec at hspec
  unfold coreSpecFreshCount at hfresh
  cases hka : N.kind a <;> cases hkb : N.kind b <;>
    simp only [hka, hkb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hspec hfresh
  · rcases hspec with ⟨rfl, rfl⟩
    exact validSpec_annSpec hap (by simp [hka]) (by simp [hkb])
  · rcases hspec with ⟨rfl, rfl⟩
    exact validSpec_bipartiteCommSpec hap hfresh
      (by simp [hka]) (by simp [hkb])
      (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
  · rcases hspec with ⟨rfl, rfl⟩
    exact validSpec_bipartiteCommSpec hap hfresh
      (by simp [hka]) (by simp [hkb])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rcases hspec with ⟨rfl, rfl⟩
    exact validSpec_annSpec hap (by simp [hka]) (by simp [hkb])
  · rcases hspec with ⟨rfl, rfl⟩
    exact validSpec_bipartiteCommSpec hap hfresh
      (by simp [hka]) (by simp [hkb])
      (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
  · rename_i l₁ d₁ l₂ d₂
    split_ifs at hspec with heq hlt
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩
      exact validSpec_annSpec hap (by simp [hka]) (by simp [hkb])
    · simp only [heq, ↓reduceIte] at hfresh
      simp only [Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩
      exact validSpec_bipartiteCommSpec hap hfresh
        (by simp [hka]) (by simp [hkb])
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Single core interaction step on concrete nets (choosing any sufficiently fresh base ID). -/
@[expose] def CoreStep {Var : Type u} (S : Calculus) (N N' : DeltaNet Var) : Prop :=
  InSystem S N ∧
  ∃ (a b base : ℕ) (rk : CoreRuleKind) (sp : LocalSpec Var)
    (hap : IsActivePair N a b)
    (hfresh : ∀ k, k < coreSpecFreshCount N a b → base + k ∉ N.nodes)
    (hspec : coreSpec N a b base = some (rk, sp)),
    N' = applySpec N sp (validSpec_coreSpec hap hfresh hspec)

/-- $\Delta_S$ is closed under every core $\Delta_S$-interaction (`main.tex:857`). -/
theorem inSystem_of_coreStep {Var : Type u} {S : Calculus} {N N' : DeltaNet Var}
    (hstep : CoreStep S N N') : InSystem S N' := by
  obtain ⟨hS, a, b, base, rk, sp, hap, hfresh, hspec, rfl⟩ := hstep
  have haS : InSystemKind S (N.kind a) := hS a hap.1
  have hbS : InSystemKind S (N.kind b) := hS b hap.2.1
  refine inSystem_applySpec _ hS ?_
  unfold coreSpec at hspec
  cases hka : N.kind a <;> cases hkb : N.kind b <;>
    simp only [hka, hkb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hspec
  · rcases hspec with ⟨rfl, rfl⟩; intro _ h; cases h
  · rcases hspec with ⟨rfl, rfl⟩
    intro p hp
    simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, h, _⟩
    · simpa [hkb] using hbS
    · omega
  · rcases hspec with ⟨rfl, rfl⟩
    intro p hp
    simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simpa [hkb] using hbS
    · simp
  · rcases hspec with ⟨rfl, rfl⟩; intro _ h; cases h
  · rcases hspec with ⟨rfl, rfl⟩
    intro p hp
    simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, h, _⟩
    · simpa [hkb] using hbS
    · omega
  · rename_i l₁ d₁ l₂ d₂
    split_ifs at hspec with heq hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; intro _ h; cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩
      intro p hp
      simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        simpa [hka, inSystemKind_replicator_iff] using haS

/-! ### Isomorphism Congruence and Strict Commutation of Disjoint Rewrites -/

/-- Lift a `NetIso e : N₁ ≃ N₂` across `applySpec` for matching `annSpec` or `bipartiteCommSpec`
rewrites (independent of fresh node allocation `base₁`, `base₂`). -/
private def mapPort (f : ℕ → ℕ) (p : Port) : Port := (f p.1, p.2)

private theorem exists_perm_extending_iso {Var : Type u} {N₁ N₂ : DeltaNet Var}
    (e : NetIso N₁ N₂) (base₁ base₂ m : ℕ)
    (hf₁ : ∀ k, k < m → base₁ + k ∉ N₁.nodes)
    (hf₂ : ∀ k, k < m → base₂ + k ∉ N₂.nodes) :
    ∃ (σ : Equiv.Perm ℕ),
      (∀ v ∈ N₁.nodes, σ v = e.toFun v) ∧
      (∀ v ∈ N₂.nodes, σ.symm v = e.invFun v) ∧
      (∀ k, k < m → σ (base₁ + k) = base₂ + k) := by
  classical
  -- Extend finite bijection on `N₁.nodes ∪ {base₁ + k | k < m}` to a bijection on `ℕ`.
  let S₁ : Finset ℕ := N₁.nodes ∪ (Finset.range m).image (fun k ↦ base₁ + k)
  let S₂ : Finset ℕ := N₂.nodes ∪ (Finset.range m).image (fun k ↦ base₂ + k)
  let f : ℕ → ℕ := fun v ↦
    if v ∈ N₁.nodes then e.toFun v
    else if base₁ ≤ v ∧ v - base₁ < m then base₂ + (v - base₁)
    else v
  let g : ℕ → ℕ := fun v ↦
    if v ∈ N₂.nodes then e.invFun v
    else if base₂ ≤ v ∧ v - base₂ < m then base₁ + (v - base₂)
    else v
  have hfk : ∀ k < m, f (base₁ + k) = base₂ + k := by
    intro k hk
    have hnot : base₁ + k ∉ N₁.nodes := hf₁ k hk
    simp only [f, hnot, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left, hk, and_self]
  have hgk : ∀ k < m, g (base₂ + k) = base₁ + k := by
    intro k hk
    have hnot : base₂ + k ∉ N₂.nodes := hf₂ k hk
    simp only [g, hnot, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left, hk, and_self]
  have hf_mem : ∀ v ∈ S₁, f v ∈ S₂ := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv1 | hv2
    · simp only [f, hv1, ↓reduceIte]
      exact Finset.mem_union_left _ (e.map_mem v hv1)
    · simp only [Finset.mem_image, Finset.mem_range] at hv2
      obtain ⟨k, hk, rfl⟩ := hv2
      rw [hfk k hk]
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
  have hg_mem : ∀ v ∈ S₂, g v ∈ S₁ := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv1 | hv2
    · simp only [g, hv1, ↓reduceIte]
      exact Finset.mem_union_left _ (e.inv_mem v hv1)
    · simp only [Finset.mem_image, Finset.mem_range] at hv2
      obtain ⟨k, hk, rfl⟩ := hv2
      rw [hgk k hk]
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
  have hgf : ∀ v ∈ S₁, g (f v) = v := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv1 | hv2
    · simp only [f, hv1, ↓reduceIte, g, e.map_mem v hv1, e.left_inv v hv1]
    · simp only [Finset.mem_image, Finset.mem_range] at hv2
      obtain ⟨k, hk, rfl⟩ := hv2
      rw [hfk k hk, hgk k hk]
  have hfg : ∀ v ∈ S₂, f (g v) = v := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv1 | hv2
    · simp only [g, hv1, ↓reduceIte, f, e.inv_mem v hv1, e.right_inv v hv1]
    · simp only [Finset.mem_image, Finset.mem_range] at hv2
      obtain ⟨k, hk, rfl⟩ := hv2
      rw [hgk k hk, hfk k hk]
  -- Build a bijection on `S₁ ∪ S₂` via finite-set cardinality equality, then extend by `id`
  -- outside.
  let U : Finset ℕ := S₁ ∪ S₂
  have hcard : S₁.card = S₂.card :=
    Finset.card_bij (fun v _ ↦ f v) hf_mem
      (fun u hu v hv h ↦ by have := congrArg g h; rwa [hgf u hu, hgf v hv] at this)
      (fun w hw ↦ ⟨g w, hg_mem w hw, hfg w hw⟩)
  have hcomp_card : (U \ S₁).card = (U \ S₂).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff,
      Finset.inter_eq_left.2 (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂)),
      Finset.inter_eq_left.2 (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂)), hcard]
  let eComp : (U \ S₁ : Finset ℕ) ≃ (U \ S₂ : Finset ℕ) := Finset.equivOfCardEq hcomp_card
  let toU : ℕ → ℕ := fun v ↦
    if hv : v ∈ S₁ then f v
    else if hvU : v ∈ U then (eComp ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1
    else v
  let invU : ℕ → ℕ := fun v ↦
    if hv : v ∈ S₂ then g v
    else if hvU : v ∈ U then (eComp.symm ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1
    else v
  have hli : Function.LeftInverse invU toU := by
    intro v
    by_cases hv : v ∈ S₁
    · simp only [toU, hv, ↓reduceDIte, invU, hf_mem v hv, hgf v hv]
    · by_cases hvU : v ∈ U
      · have hmem2 : (eComp ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1 ∈ U \ S₂ :=
          (eComp ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).2
        have hnot2 : (eComp ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1 ∉ S₂ :=
          (Finset.mem_sdiff.1 hmem2).2
        have hinU : (eComp ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1 ∈ U :=
          (Finset.mem_sdiff.1 hmem2).1
        simp only [toU, hv, hvU, ↓reduceDIte, invU, hnot2, hinU, Subtype.coe_eta,
          Equiv.symm_apply_apply]
      · have hnot2 : v ∉ S₂ := fun hc ↦ hvU (Finset.mem_union_right _ hc)
        simp only [toU, hv, hvU, ↓reduceDIte, invU, hnot2]
  have hri : Function.RightInverse invU toU := by
    intro v
    by_cases hv : v ∈ S₂
    · simp only [invU, hv, ↓reduceDIte, toU, hg_mem v hv, hfg v hv]
    · by_cases hvU : v ∈ U
      · have hmem1 : (eComp.symm ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1 ∈ U \ S₁ :=
          (eComp.symm ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).2
        have hnot1 : (eComp.symm ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1 ∉ S₁ :=
          (Finset.mem_sdiff.1 hmem1).2
        have hinU : (eComp.symm ⟨v, Finset.mem_sdiff.2 ⟨hvU, hv⟩⟩).1 ∈ U :=
          (Finset.mem_sdiff.1 hmem1).1
        simp only [invU, hv, hvU, ↓reduceDIte, toU, hnot1, hinU, Subtype.coe_eta,
          Equiv.apply_symm_apply]
      · have hnot1 : v ∉ S₁ := fun hc ↦ hvU (Finset.mem_union_left _ hc)
        simp only [invU, hv, hvU, ↓reduceDIte, toU, hnot1]
  refine ⟨⟨toU, invU, hli, hri⟩, ?_, ?_, ?_⟩
  · intro v hv
    have hvS : v ∈ S₁ := Finset.mem_union_left _ hv
    simp [toU, hvS, f, hv]
  · intro v hv
    have hvS : v ∈ S₂ := Finset.mem_union_left _ hv
    simp [invU, hvS, g, hv]
  · intro k hk
    have hvS : base₁ + k ∈ S₁ :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
    simp only [Equiv.coe_fn_mk, toU, hvS, ↓reduceDIte]
    exact hfk k hk

/-- Applying `coreSpec` to isomorphic nets at isomorphic active pairs (with arbitrary fresh bases)
produces isomorphic nets. -/
theorem coreSpec_iso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
    {a₁ b₁ base₁ base₂ : ℕ} {rk₁ rk₂ : CoreRuleKind} {sp₁ sp₂ : LocalSpec Var}
    (hap₁ : IsActivePair N₁ a₁ b₁)
    (hf₁ : ∀ k, k < coreSpecFreshCount N₁ a₁ b₁ → base₁ + k ∉ N₁.nodes)
    (hf₂ : ∀ k, k < coreSpecFreshCount N₂ (e.toFun a₁) (e.toFun b₁) → base₂ + k ∉ N₂.nodes)
    (hs₁ : coreSpec N₁ a₁ b₁ base₁ = some (rk₁, sp₁))
    (hs₂ : coreSpec N₂ (e.toFun a₁) (e.toFun b₁) base₂ = some (rk₂, sp₂)) :
    NetEquiv (applySpec N₁ sp₁ (validSpec_coreSpec hap₁ hf₁ hs₁))
      (applySpec N₂ sp₂ (validSpec_coreSpec
        ⟨e.map_mem _ hap₁.1, e.map_mem _ hap₁.2.1,
          fun h ↦ hap₁.2.2.1 (e.injOn hap₁.1 hap₁.2.1 h),
          by rw [e.map_kind _ hap₁.1]; exact hap₁.2.2.2.1,
          by rw [e.map_kind _ hap₁.2.1]; exact hap₁.2.2.2.2.1,
          by have hm := e.map_mate (a₁, 0) ⟨hap₁.1,
            by cases N₁.kind a₁ <;> simp⟩
             simpa [hap₁.2.2.2.2.2] using hm⟩
        hf₂ hs₂)) := by
  have ha_eq : N₂.kind (e.toFun a₁) = N₁.kind a₁ := e.map_kind a₁ hap₁.1
  have hb_eq : N₂.kind (e.toFun b₁) = N₁.kind b₁ := e.map_kind b₁ hap₁.2.1
  have hfc_eq : coreSpecFreshCount N₂ (e.toFun a₁) (e.toFun b₁) = coreSpecFreshCount N₁ a₁ b₁ := by
    simp [coreSpecFreshCount, ha_eq, hb_eq]
  set m := coreSpecFreshCount N₁ a₁ b₁
  obtain ⟨σ, hσ1, hσ2, hσf⟩ := exists_perm_extending_iso e base₁ base₂ m hf₁ (hfc_eq ▸ hf₂)
  let π : Equiv.Perm Port := Equiv.prodCongr σ (Equiv.refl ℕ)
  have hπ_def : ∀ p : Port, π p = (σ p.1, p.2) := fun _ ↦ rfl
  have hπ_symm : ∀ p : Port, π.symm p = (σ.symm p.1, p.2) := fun _ ↦ rfl
  have hπ_mate : ∀ p : Port, N₂.mate p = π (N₁.mate (π.symm p)) := by
    intro p
    by_cases hp : N₂.livePort p
    · have hp1 : N₁.livePort (π.symm p) := by
        refine ⟨by rw [hπ_symm, hσ2 p.1 hp.1]; exact e.inv_mem p.1 hp.1, ?_⟩
        rw [hπ_symm, hσ2 p.1 hp.1]
        have hk := e.map_kind (e.invFun p.1) (e.inv_mem p.1 hp.1)
        rw [e.right_inv p.1 hp.1] at hk
        rw [← hk]; exact hp.2
      have hm := e.map_mate (π.symm p) hp1
      have h1 : e.toFun (π.symm p).1 = p.1 := by
        rw [hπ_symm, hσ2 p.1 hp.1, e.right_inv p.1 hp.1]
      rw [h1] at hm
      have hml : (N₁.mate (π.symm p)).1 ∈ N₁.nodes := (N₁.mate_live _ hp1.1 hp1.2).1
      rw [← hσ1 _ hml] at hm
      cases p
      exact hm
    · have hp1 : ¬ N₁.livePort (π.symm p) := by
        intro hc
        have h2 : N₂.livePort p := by
          have hmem : p.1 ∈ N₂.nodes := by
            have := e.map_mem _ hc.1
            have hsym : e.toFun (π.symm p).1 = p.1 := by
              rw [← hσ1 _ hc.1, hπ_symm]; exact σ.apply_symm_apply p.1
            rwa [hsym] at this
          refine ⟨hmem, ?_⟩
          have hk := e.map_kind _ hc.1
          have hsym : e.toFun (π.symm p).1 = p.1 := by
            rw [← hσ1 _ hc.1, hπ_symm]; exact σ.apply_symm_apply p.1
          rw [hsym] at hk
          rw [hk]; exact hc.2
        exact hp h2
      rw [N₂.mate_dead p hp, N₁.mate_dead (π.symm p) hp1, Equiv.apply_symm_apply]
  -- Helper: mapping a `LocalSpec` by `σ` matches `sp₂` identically.
  have hπ_raw :
      let hv₁ := validSpec_coreSpec hap₁ hf₁ hs₁
      let hap₂ : IsActivePair N₂ (e.toFun a₁) (e.toFun b₁) :=
        ⟨e.map_mem _ hap₁.1, e.map_mem _ hap₁.2.1,
          fun h ↦ hap₁.2.2.1 (e.injOn hap₁.1 hap₁.2.1 h),
          by rw [ha_eq]; exact hap₁.2.2.2.1,
          by rw [hb_eq]; exact hap₁.2.2.2.2.1,
          by have hm := e.map_mate (a₁, 0) ⟨hap₁.1,
            by cases N₁.kind a₁ <;> simp⟩
             simpa [hap₁.2.2.2.2.2] using hm⟩
      let hv₂ := validSpec_coreSpec hap₂ hf₂ hs₂
      let M₁ := applySpec N₁ sp₁ hv₁
      let M₂ := applySpec N₂ sp₂ hv₂
      (∀ v, v ∈ M₁.nodes ↔ σ v ∈ M₂.nodes) ∧
      (∀ v ∈ M₁.nodes, M₂.kind (σ v) = M₁.kind v) ∧
      (∀ p, M₂.mate (π p) = π (M₁.mate p)) ∧
      M₁.loops = M₂.loops := by
    -- Verify sp₂ is the σ-image of sp₁!
    have hsp :
        sp₂.removed = sp₁.removed.image σ ∧
        sp₂.unwireEdges = sp₁.unwireEdges.map (fun (p, q) ↦ (π p, π q)) ∧
        sp₂.gluePairs = sp₁.gluePairs.map (fun (p, q) ↦ (π p, π q)) ∧
        sp₂.addedNodes = sp₁.addedNodes.map (fun (v, k) ↦ (σ v, k)) ∧
        sp₂.boundaryMap = sp₁.boundaryMap.map (fun (p, q) ↦ (π p, π q)) ∧
        sp₂.internalWires = sp₁.internalWires.map (fun (p, q) ↦ (π p, π q)) := by
      have hσa : σ a₁ = e.toFun a₁ := hσ1 a₁ hap₁.1
      have hσb : σ b₁ = e.toFun b₁ := hσ1 b₁ hap₁.2.1
      have hann : ∀ n,
          (annSpec (e.toFun a₁) (e.toFun b₁) n : LocalSpec Var).removed =
            (annSpec a₁ b₁ n : LocalSpec Var).removed.image σ ∧
          (annSpec (e.toFun a₁) (e.toFun b₁) n : LocalSpec Var).unwireEdges =
            (annSpec a₁ b₁ n : LocalSpec Var).unwireEdges.map (fun (p, q) ↦ (π p, π q)) ∧
          (annSpec (e.toFun a₁) (e.toFun b₁) n : LocalSpec Var).gluePairs =
            (annSpec a₁ b₁ n : LocalSpec Var).gluePairs.map (fun (p, q) ↦ (π p, π q)) ∧
          (annSpec (e.toFun a₁) (e.toFun b₁) n : LocalSpec Var).addedNodes =
            (annSpec a₁ b₁ n : LocalSpec Var).addedNodes.map (fun (v, k) ↦ (σ v, k)) ∧
          (annSpec (e.toFun a₁) (e.toFun b₁) n : LocalSpec Var).boundaryMap =
            (annSpec a₁ b₁ n : LocalSpec Var).boundaryMap.map (fun (p, q) ↦ (π p, π q)) ∧
          (annSpec (e.toFun a₁) (e.toFun b₁) n : LocalSpec Var).internalWires =
            (annSpec a₁ b₁ n : LocalSpec Var).internalWires.map (fun (p, q) ↦ (π p, π q)) := by
        intro n
        refine ⟨by simp [hσa, hσb], by simp [hπ_def, hσa, hσb], ?_, rfl, rfl, rfl⟩
        simp [hπ_def, hσa, hσb]
      have hbip : ∀ (n₁ n₂ : ℕ) (kB kA : ℕ → AgentKind Var), n₁ + n₂ ≤ m →
          (bipartiteCommSpec (e.toFun a₁) (e.toFun b₁) base₂ n₁ n₂ kB kA).removed =
            (bipartiteCommSpec a₁ b₁ base₁ n₁ n₂ kB kA).removed.image σ ∧
          (bipartiteCommSpec (e.toFun a₁) (e.toFun b₁) base₂ n₁ n₂ kB kA).unwireEdges =
            (bipartiteCommSpec a₁ b₁ base₁ n₁ n₂ kB kA).unwireEdges.map
              (fun (p, q) ↦ (π p, π q)) ∧
          (bipartiteCommSpec (e.toFun a₁) (e.toFun b₁) base₂ n₁ n₂ kB kA).gluePairs =
            (bipartiteCommSpec a₁ b₁ base₁ n₁ n₂ kB kA).gluePairs.map
              (fun (p, q) ↦ (π p, π q)) ∧
          (bipartiteCommSpec (e.toFun a₁) (e.toFun b₁) base₂ n₁ n₂ kB kA).addedNodes =
            (bipartiteCommSpec a₁ b₁ base₁ n₁ n₂ kB kA).addedNodes.map
              (fun (v, k) ↦ (σ v, k)) ∧
          (bipartiteCommSpec (e.toFun a₁) (e.toFun b₁) base₂ n₁ n₂ kB kA).boundaryMap =
            (bipartiteCommSpec a₁ b₁ base₁ n₁ n₂ kB kA).boundaryMap.map
              (fun (p, q) ↦ (π p, π q)) ∧
          (bipartiteCommSpec (e.toFun a₁) (e.toFun b₁) base₂ n₁ n₂ kB kA).internalWires =
            (bipartiteCommSpec a₁ b₁ base₁ n₁ n₂ kB kA).internalWires.map
              (fun (p, q) ↦ (π p, π q)) := by
        intro n₁ n₂ kB kA hle
        refine ⟨by simp [hσa, hσb], by simp [hπ_def, hσa, hσb], rfl, ?_, ?_, ?_⟩
        · simp only [bipartiteCommSpec_addedNodes, List.map_append, List.map_map, Function.comp_def]
          congr 1
          · apply List.map_congr_left
            intro i hi; simp only [List.mem_range] at hi
            rw [hσf i (by omega)]
          · apply List.map_congr_left
            intro j hj; simp only [List.mem_range] at hj
            rw [Nat.add_assoc base₁, Nat.add_assoc base₂, hσf (n₁ + j) (by omega)]
        · simp only [bipartiteCommSpec_boundaryMap, List.map_append, List.map_map,
            Function.comp_def]
          congr 1
          · apply List.map_congr_left
            intro i hi; simp only [List.mem_range] at hi
            simp [hπ_def, hσa, hσf i (by omega)]
          · apply List.map_congr_left
            intro j hj; simp only [List.mem_range] at hj
            simp only [hπ_def, hσb]
            rw [Nat.add_assoc base₁, Nat.add_assoc base₂, hσf (n₁ + j) (by omega)]
        · simp only [bipartiteCommSpec_internalWires, List.map_flatMap, List.map_map,
            Function.comp_def]
          apply List.flatMap_congr
          intro i hi; simp only [List.mem_range] at hi
          apply List.map_congr_left
          intro j hj; simp only [List.mem_range] at hj
          simp only [hπ_def]
          rw [hσf i (by omega), Nat.add_assoc base₁, Nat.add_assoc base₂, hσf (n₁ + j) (by omega)]
      unfold coreSpec at hs₁ hs₂
      rw [ha_eq, hb_eq] at hs₂
      have hm_def : m = coreSpecFreshCount N₁ a₁ b₁ := rfl
      unfold coreSpecFreshCount at hm_def
      cases hka : N₁.kind a₁ <;> cases hkb : N₁.kind b₁ <;>
        simp only [hka, hkb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs₁ hs₂ hm_def
      · rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩; exact hann 2
      · rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩
        exact hbip 2 0 _ _ (by omega)
      · rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩
        exact hbip 2 _ _ _ (by omega)
      · rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩; exact hann 0
      · rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩
        exact hbip _ 0 _ _ (by omega)
      · rename_i l₁ d₁ l₂ d₂
        split_ifs at hs₁ hs₂ hm_def with heq hlt
        · obtain ⟨rfl, rfl⟩ := heq
          simp only [Option.some.injEq, Prod.mk.injEq] at hs₁ hs₂
          rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩; exact hann d₁.length
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs₁ hs₂
          rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩
          exact hbip d₁.length d₂.length _ _ (by omega)
    obtain ⟨hrem, hunw, hglue, hadd, hbmap, hint⟩ := hsp
    let hv₁ := validSpec_coreSpec hap₁ hf₁ hs₁
    let hap₂ : IsActivePair N₂ (e.toFun a₁) (e.toFun b₁) :=
      ⟨e.map_mem _ hap₁.1, e.map_mem _ hap₁.2.1,
        fun h ↦ hap₁.2.2.1 (e.injOn hap₁.1 hap₁.2.1 h),
        by rw [ha_eq]; exact hap₁.2.2.2.1,
        by rw [hb_eq]; exact hap₁.2.2.2.2.1,
        by have hm := e.map_mate (a₁, 0) ⟨hap₁.1, by cases N₁.kind a₁ <;> simp⟩
           simpa [hap₁.2.2.2.2.2] using hm⟩
    let hv₂ := validSpec_coreSpec hap₂ hf₂ hs₂
    let M₁ := applySpec N₁ sp₁ hv₁
    let M₂ := applySpec N₂ sp₂ hv₂
    have hnodes : ∀ v, v ∈ M₁.nodes ↔ σ v ∈ M₂.nodes := by
      intro v
      simp only [M₁, M₂, applySpec_nodes, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
        List.mem_map, hrem, hadd, Finset.mem_image]
      constructor
      · rintro (⟨hvN, hvnr⟩ | ⟨⟨w, k⟩, hwk, rfl⟩)
        · refine Or.inl ⟨by rw [hσ1 v hvN]; exact e.map_mem v hvN, ?_⟩
          rintro ⟨u, hur, hsu⟩
          exact hvnr (σ.injective hsu ▸ hur)
        · exact Or.inr ⟨(σ w, k), ⟨(w, k), hwk, rfl⟩, rfl⟩
      · rintro (⟨hvN, hvnr⟩ | ⟨⟨w, k⟩, hwk, hwv⟩)
        · have hv1 : v ∈ N₁.nodes := by
            have := e.inv_mem _ hvN
            rwa [← hσ2 _ hvN, Equiv.symm_apply_apply] at this
          exact Or.inl ⟨hv1, fun hr ↦ hvnr ⟨v, hr, rfl⟩⟩
        · simp only [Prod.mk.injEq] at hwk
          obtain ⟨⟨u, ku⟩, huk, hsu, rfl⟩ := hwk
          have huv : u = v := σ.injective (hsu.trans hwv)
          subst huv
          exact Or.inr ⟨(u, ku), huk, rfl⟩
    have hkind : ∀ v ∈ M₁.nodes, M₂.kind (σ v) = M₁.kind v := by
      intro v hv
      have hfind : ∀ (xs : List (ℕ × AgentKind Var)),
          (xs.map (fun (w, k) ↦ (σ w, k))).find? (fun p ↦ p.1 = σ v) =
            (xs.find? (fun p ↦ p.1 = v)).map (fun (w, k) ↦ (σ w, k)) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨w, kw⟩
          by_cases hwv : w = v
          · subst hwv; simp [List.find?]
          · have hne : σ w ≠ σ v := fun h ↦ hwv (σ.injective h)
            simp [List.find?, hwv, hne, ih]
      simp only [M₁, M₂, applySpec_kind, hadd, hfind]
      cases hf : sp₁.addedNodes.find? (fun p ↦ p.1 = v) with
      | some wk => rfl
      | none =>
        have hvn : v ∈ N₁.nodes := by
          simp only [M₁, applySpec_nodes, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
            List.mem_map] at hv
          rcases hv with ⟨h1, _⟩ | ⟨⟨w, kw⟩, hwk, hweq⟩
          · exact h1
          · dsimp at hweq; subst hweq
            rw [find?_eq_some_of_mem_nodup hv₁.added_nodup hwk] at hf
            cases hf
        simp only [Option.map_none]
        rw [hσ1 v hvn, e.map_kind v hvn]
    -- Show `applySpec` wiring commutes with `conjWiring π`!
    have hmate_loops : (M₂.mate, M₂.loops) = conjWiring π (M₁.mate, M₁.loops) := by
      have hm0 : sp₂.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N₂.mate =
          (conjWiring π (sp₁.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N₁.mate,
            N₁.loops)).1 := by
        obtain ⟨u, v, hu1, _, _, _, _⟩ := hv₁.unwire_single
        rw [hunw, hu1]
        funext x
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, conjWiring_fst]
        rw [congrFun (conjWiring_unwireOne π u v N₁.mate) x]
        have hm : N₂.mate = fun y ↦ π (N₁.mate (π.symm y)) := funext hπ_mate
        rw [hm]
      have hm1 : glueList sp₂.gluePairs
            (sp₂.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N₂.mate, N₂.loops) =
          conjWiring π (glueList sp₁.gluePairs
            (sp₁.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N₁.mate, N₁.loops)) := by
        rw [hm0, ← e.map_loops, hglue, conjWiring_glueList]
        rfl
      have hswap_conj : ∀ (ps : List (Port × Port)) (x : Port),
          swapList (ps.map fun (p, q) ↦ (π p, π q)) x = π (swapList ps (π.symm x)) := by
        intro ps
        induction ps with
        | nil => intro x; simp
        | cons hd tl ih =>
          rcases hd with ⟨p, q⟩
          intro x
          simp only [List.map_cons, swapList_cons, Equiv.trans_apply, ih]
          congr 1
          by_cases hxp : x = π p
          · subst hxp; simp
          · by_cases hxq : x = π q
            · subst hxq; simp
            · have hp' : π.symm x ≠ p := fun h ↦ hxp (by rw [← h, Equiv.apply_symm_apply])
              have hq' : π.symm x ≠ q := fun h ↦ hxq (by rw [← h, Equiv.apply_symm_apply])
              simp [Equiv.swap_apply_of_ne_of_ne hxp hxq, Equiv.swap_apply_of_ne_of_ne hp' hq']
      have hswap_symm : ∀ (ps : List (Port × Port)) (x : Port),
          (swapList (ps.map fun (p, q) ↦ (π p, π q))).symm x =
            π ((swapList ps).symm (π.symm x)) := by
        intro ps x
        rw [Equiv.symm_apply_eq, hswap_conj, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      have hm2 : conjWiring (swapList sp₂.boundaryMap)
            (glueList sp₂.gluePairs
              (sp₂.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N₂.mate, N₂.loops)) =
          conjWiring π (conjWiring (swapList sp₁.boundaryMap)
            (glueList sp₁.gluePairs
              (sp₁.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N₁.mate, N₁.loops))) := by
        rw [hm1, hbmap]
        refine Prod.ext (funext fun x ↦ ?_) (by simp)
        simp only [conjWiring_fst]
        rw [hswap_conj, hswap_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hlw_conj : ∀ (ws : List (Port × Port)) (x : Port),
          listWiring (ws.map fun (p, q) ↦ (π p, π q)) x = π (listWiring ws (π.symm x)) := by
        intro ws
        induction ws with
        | nil => intro x; simp
        | cons hd tl ih =>
          rcases hd with ⟨p, q⟩
          intro x
          simp only [List.map_cons, listWiring_cons]
          by_cases hxp : x = π p
          · subst hxp; simp
          · by_cases hxq : x = π q
            · subst hxq
              have hqp : q ≠ p := fun h ↦ hxp (by rw [h])
              simp [hqp]
            · have hp' : π.symm x ≠ p := fun h ↦ hxp (by rw [← h, Equiv.apply_symm_apply])
              have hq' : π.symm x ≠ q := fun h ↦ hxq (by rw [← h, Equiv.apply_symm_apply])
              simp [hxp, hxq, hp', hq', ih]
      have hpp_map : ∀ (ws : List (Port × Port)),
          pairPorts (ws.map fun (p, q) ↦ (π p, π q)) = (pairPorts ws).map π := by
        intro ws
        induction ws with
        | nil => rfl
        | cons hd tl ih => rcases hd with ⟨p, q⟩; simp [ih]
      refine Prod.ext (funext fun x ↦ ?_) ?_
      · simp only [M₁, M₂, applySpec_mate, conjWiring_fst]
        rw [hm2, hint]
        simp only [conjWiring_fst, unionWiring_eval, hpp_map, List.mem_toFinset, List.mem_map]
        by_cases hx : π.symm x ∈ pairPorts sp₁.internalWires
        · have hx' : ∃ a ∈ pairPorts sp₁.internalWires, π a = x := ⟨π.symm x, hx, by simp⟩
          simp [hx, hx', hlw_conj]
        · have hx' : ¬ ∃ a ∈ pairPorts sp₁.internalWires, π a = x := by
            rintro ⟨a, ha, rfl⟩; exact hx (by simpa using ha)
          simp [hx, hx']
      · simp only [M₁, M₂, applySpec_loops, conjWiring_snd]
        simpa [conjWiring_snd] using congrArg Prod.snd hm1
    refine ⟨hnodes, hkind, ?_, (congrArg Prod.snd hmate_loops).symm⟩
    intro p
    have h := congrFun (congrArg Prod.fst hmate_loops) (π p)
    simpa [conjWiring_fst] using h
  refine ⟨{
    toFun := σ
    invFun := σ.symm
    map_mem := fun v hv ↦ (hπ_raw.1 v).1 hv
    inv_mem := fun v hv ↦ (hπ_raw.1 (σ.symm v)).2 (by simpa using hv)
    left_inv := fun v _ ↦ σ.symm_apply_apply v
    right_inv := fun v _ ↦ σ.apply_symm_apply v
    map_kind := hπ_raw.2.1
    map_mate := fun p _ ↦ hπ_raw.2.2.1 p
    map_loops := hπ_raw.2.2.2
  }⟩


/-! ### Quotient Core Reduction (`CoreStepQ`) and Perfect Confluence -/

/-- Single core interaction step on $\Delta$-nets modulo isomorphism. -/
@[expose] def CoreStepQ {Var : Type u} (S : Calculus) (q₁ q₂ : DeltaNetQ Var) : Prop :=
  ∃ N₁ N₂, q₁ = toNetQ N₁ ∧ q₂ = toNetQ N₂ ∧ CoreStep S N₁ N₂

/-- `CoreStepQ` preserves subsystem membership $\Delta_S$. -/
theorem inSystemQ_of_coreStepQ {Var : Type u} {S : Calculus} {q₁ q₂ : DeltaNetQ Var}
    (h : CoreStepQ S q₁ q₂) : InSystemQ S q₂ := by
  obtain ⟨N₁, N₂, rfl, rfl, hstep⟩ := h
  exact inSystem_of_coreStep hstep

/-- Symmetry of `annSpec` under swapping `(a, b)` to `(b, a)`. -/
private theorem applySpec_annSpec_swap {Var : Type u} {N : DeltaNet Var} {a b n : ℕ}
    (hap : IsActivePair N a b)
    (ha_p : (N.kind a).numPorts = n + 1) (hb_p : (N.kind b).numPorts = n + 1) :
    let hap' : IsActivePair N b a :=
      ⟨hap.2.1, hap.1, hap.2.2.1.symm, hap.2.2.2.2.1, hap.2.2.2.1,
        by rw [← hap.2.2.2.2.2, N.mate_involutive]⟩
    applySpec N (annSpec b a n) (validSpec_annSpec hap' hb_p ha_p) =
      applySpec N (annSpec a b n) (validSpec_annSpec hap ha_p hb_p) := by
  intro hap'
  have hv1 := validSpec_annSpec hap ha_p hb_p
  have hv2 := validSpec_annSpec hap' hb_p ha_p
  have hwN : IsWiring N.portSet N.mate :=
    ⟨N.mate_involutive,
      fun p hp ↦
        let h := (N.mem_portSet_iff p).1 hp
        ⟨N.mate_ne_self p h.1 h.2, (N.mem_portSet_iff _).2 (N.mate_live p h.1 h.2)⟩,
      fun p hp ↦ N.mate_dead p (fun h ↦ hp ((N.mem_portSet_iff p).2 h))⟩
  have hw0 : IsWiring ((N.portSet.erase (a, 0)).erase (b, 0)) (unwireOne (a, 0) (b, 0) N.mate) :=
    isWiring_unwireOne hwN ((N.mem_portSet_iff _).2 ⟨hap.1, by simp [ha_p]⟩) hap.2.2.2.2.2
  have hmem : ∀ x ∈ pairPorts (annSpec (Var := Var) a b n).gluePairs,
      x ∈ (N.portSet.erase (a, 0)).erase (b, 0) := by
    intro x hx
    obtain ⟨_, hxL, hxne⟩ := hv1.glue_live x hx
    have hne := hxne ((a, 0), (b, 0)) (by simp)
    exact Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, (N.mem_portSet_iff x).2 hxL⟩⟩
  have hmap : (annSpec (Var := Var) b a n).gluePairs =
      (annSpec (Var := Var) a b n).gluePairs.map (fun (p, q) ↦ (q, p)) := by
    simp [List.map_map, Function.comp_def]
  have hgl := glueList_map_swap (annSpec (Var := Var) a b n).gluePairs hw0 hv1.glue_nodup hmem
    (l := N.loops)
  apply DeltaNet.ext
  · change (N.nodes \ {b, a}) ∪ ∅ = (N.nodes \ {a, b}) ∪ ∅
    rw [Finset.pair_comm]
  · rfl
  · change (glueList (annSpec (Var := Var) b a n).gluePairs
        (unwireOne (b, 0) (a, 0) N.mate, N.loops)).1 =
      (glueList (annSpec (Var := Var) a b n).gluePairs
        (unwireOne (a, 0) (b, 0) N.mate, N.loops)).1
    rw [hmap, unwireOne_swap, hgl]
  · change (glueList (annSpec (Var := Var) b a n).gluePairs
        (unwireOne (b, 0) (a, 0) N.mate, N.loops)).2 =
      (glueList (annSpec (Var := Var) a b n).gluePairs
        (unwireOne (a, 0) (b, 0) N.mate, N.loops)).2
    rw [hmap, unwireOne_swap, hgl]

/-- Same-active-pair determinism modulo isomorphism: reducing the same active pair `{a, b}`
in either orientation or with different fresh bases yields isomorphic nets. -/
private theorem coreSpec_same_pair_equiv {Var : Type u} {N : DeltaNet Var}
    {a₁ b₁ a₂ b₂ base₁ base₂ : ℕ} {rk₁ rk₂ : CoreRuleKind} {sp₁ sp₂ : LocalSpec Var}
    (hap₁ : IsActivePair N a₁ b₁) (hap₂ : IsActivePair N a₂ b₂)
    (hf₁ : ∀ k, k < coreSpecFreshCount N a₁ b₁ → base₁ + k ∉ N.nodes)
    (hf₂ : ∀ k, k < coreSpecFreshCount N a₂ b₂ → base₂ + k ∉ N.nodes)
    (hs₁ : coreSpec N a₁ b₁ base₁ = some (rk₁, sp₁))
    (hs₂ : coreSpec N a₂ b₂ base₂ = some (rk₂, sp₂))
    (hsame : (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂)) :
    NetEquiv (applySpec N sp₁ (validSpec_coreSpec hap₁ hf₁ hs₁))
      (applySpec N sp₂ (validSpec_coreSpec hap₂ hf₂ hs₂)) := by
  rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact coreSpec_iso (NetIso.refl N) hap₁ hf₁ hf₂ hs₁ hs₂
  · -- Swapped orientation: only symmetric annihilation rules (`fanAnn`/`eraAnn`/`repAnn`) match!
    have hsw_ann : ∀ n, (N.kind a₁).numPorts = n + 1 → (N.kind b₁).numPorts = n + 1 →
        sp₁ = annSpec a₁ b₁ n → sp₂ = annSpec b₁ a₁ n →
        NetEquiv (applySpec N sp₁ (validSpec_coreSpec hap₁ hf₁ hs₁))
          (applySpec N sp₂ (validSpec_coreSpec hap₂ hf₂ hs₂)) := by
      intro n ha_p hb_p h1 h2
      subst h1; subst h2
      have heq := applySpec_annSpec_swap hap₁ ha_p hb_p
      rw [heq]
      exact ⟨NetIso.refl _⟩
    unfold coreSpec at hs₁ hs₂
    cases hka : N.kind a₁ <;> cases hkb : N.kind b₁ <;>
      simp only [hka, hkb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs₁ hs₂
    · rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩
      exact hsw_ann 2 (by simp [hka]) (by simp [hkb]) rfl rfl
    · rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩
      exact hsw_ann 0 (by simp [hka]) (by simp [hkb]) rfl rfl
    · rename_i l₁ d₁ l₂ d₂
      split_ifs at hs₁ with heq1 hlt1
      · obtain ⟨rfl, rfl⟩ := heq1
        simp only [and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs₁ hs₂
        rcases hs₁ with ⟨rfl, rfl⟩; rcases hs₂ with ⟨rfl, rfl⟩
        exact hsw_ann d₁.length (by simp [hka]) (by simp [hkb]) rfl rfl
      · split_ifs at hs₂ with heq2 hlt2
        · exact absurd ⟨heq2.1.symm, heq2.2.symm⟩ heq1
        · omega

/-- **Perfect Confluence of Core $\Delta$-Nets** (`main.tex:337, 357`): for every subsystem
$S \in \{L, A, I, K\}$, the core $\Delta_S$-Nets interaction relation on nets modulo isomorphism
satisfies the one-step diamond property. -/
theorem coreStepQ_perfectConfluent {Var : Type u} (S : Calculus) :
    PerfectConfluent (CoreStepQ S (Var := Var)) := by
  intro q q₁ q₂ hq₁ hq₂
  obtain ⟨N₁, M₁, hq_eq1, rfl, hS₁, a₁, b₁, base₁, rk₁, sp₁, hap₁, hf₁, hs₁, rfl⟩ := hq₁
  obtain ⟨N₂, M₂, hq_eq2, rfl, hS₂, a₂, b₂, base₂, rk₂, sp₂, hap₂, hf₂, hs₂, rfl⟩ := hq₂
  have hN_equiv : NetEquiv N₂ N₁ := toNetQ_eq_iff.1 (hq_eq2.symm.trans hq_eq1)
  obtain ⟨e⟩ := hN_equiv
  -- Transport the second step along `e : NetIso N₂ N₁` to act on the same concrete net `N₁`.
  let a₂' := e.toFun a₂
  let b₂' := e.toFun b₂
  have hap₂' : IsActivePair N₁ a₂' b₂' :=
    ⟨e.map_mem _ hap₂.1, e.map_mem _ hap₂.2.1,
      fun h ↦ hap₂.2.2.1 (e.injOn hap₂.1 hap₂.2.1 h),
      by rw [e.map_kind _ hap₂.1]; exact hap₂.2.2.2.1,
      by rw [e.map_kind _ hap₂.2.1]; exact hap₂.2.2.2.2.1,
      by have hm := e.map_mate (a₂, 0) ⟨hap₂.1, by cases N₂.kind a₂ <;> simp⟩
         simpa [hap₂.2.2.2.2.2] using hm⟩
  have hfc₂ : coreSpecFreshCount N₁ a₂' b₂' = coreSpecFreshCount N₂ a₂ b₂ := by
    simp [coreSpecFreshCount, a₂', b₂', e.map_kind _ hap₂.1, e.map_kind _ hap₂.2.1]
  -- Choose strictly disjoint fresh bases `B₁` and `B₂` above all nodes of `N₁`!
  let B₁ := N₁.freshId
  let c₁ := coreSpecFreshCount N₁ a₁ b₁
  let B₂ := B₁ + c₁
  let c₂ := coreSpecFreshCount N₁ a₂' b₂'
  have hB₁_fresh : ∀ k, k < c₁ → B₁ + k ∉ N₁.nodes := fun k _ ↦ N₁.freshId_add_not_mem k
  have hB₂_fresh : ∀ k, k < c₂ → B₂ + k ∉ N₁.nodes := fun k _ ↦ by
    change N₁.freshId + c₁ + k ∉ N₁.nodes
    rw [Nat.add_assoc]; exact N₁.freshId_add_not_mem (c₁ + k)
  -- Re-instantiate `coreSpec` on `N₁` at fresh bases `B₁` and `B₂`.
  have hex_B : ∀ {a b base B : ℕ} {rk : CoreRuleKind} {sp : LocalSpec Var},
      coreSpec N₁ a b base = some (rk, sp) → ∃ spB, coreSpec N₁ a b B = some (rk, spB) := by
    intro a b base B rk sp h
    unfold coreSpec at h ⊢
    cases hka : N₁.kind a <;> cases hkb : N₁.kind b <;>
      simp only [hka, hkb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
    · exact ⟨_, h.1, rfl⟩
    · exact ⟨_, h.1, rfl⟩
    · exact ⟨_, h.1, rfl⟩
    · exact ⟨_, h.1, rfl⟩
    · exact ⟨_, h.1, rfl⟩
    · rename_i l₁ d₁ l₂ d₂
      split_ifs at h ⊢ with heq hlt
      · simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
        exact ⟨_, h.1, rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
        exact ⟨_, h.1, rfl⟩
  have hs₁_B₁ : ∃ sp₁', coreSpec N₁ a₁ b₁ B₁ = some (rk₁, sp₁') := hex_B hs₁
  have hs₂_B₂ : ∃ sp₂', coreSpec N₁ a₂' b₂' B₂ = some (rk₂, sp₂') := by
    have hka : N₁.kind a₂' = N₂.kind a₂ := e.map_kind _ hap₂.1
    have hkb : N₁.kind b₂' = N₂.kind b₂ := e.map_kind _ hap₂.2.1
    unfold coreSpec at hs₂ ⊢
    rw [hka, hkb]
    cases hk1 : N₂.kind a₂ <;> cases hk2 : N₂.kind b₂ <;>
      simp only [hk1, hk2, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hs₂ ⊢
    · exact ⟨_, hs₂.1, rfl⟩
    · exact ⟨_, hs₂.1, rfl⟩
    · exact ⟨_, hs₂.1, rfl⟩
    · exact ⟨_, hs₂.1, rfl⟩
    · exact ⟨_, hs₂.1, rfl⟩
    · rename_i l₁ d₁ l₂ d₂
      split_ifs at hs₂ ⊢ with heq hlt
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs₂ ⊢
        exact ⟨_, hs₂.1, rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs₂ ⊢
        exact ⟨_, hs₂.1, rfl⟩
  obtain ⟨sp₁', hsp₁'⟩ := hs₁_B₁
  obtain ⟨sp₂', hsp₂'⟩ := hs₂_B₂
  let hv₁' := validSpec_coreSpec hap₁ hB₁_fresh hsp₁'
  let hv₂' := validSpec_coreSpec hap₂' hB₂_fresh hsp₂'
  let M₁' := applySpec N₁ sp₁' hv₁'
  let M₂' := applySpec N₁ sp₂' hv₂'
  have hM₁_eq : toNetQ (applySpec N₁ sp₁ (validSpec_coreSpec hap₁ hf₁ hs₁)) = toNetQ M₁' :=
    toNetQ_eq_iff.2 (coreSpec_iso (NetIso.refl N₁) hap₁ hf₁ hB₁_fresh hs₁ hsp₁')
  have hM₂_eq : toNetQ (applySpec N₂ sp₂ (validSpec_coreSpec hap₂ hf₂ hs₂)) = toNetQ M₂' :=
    toNetQ_eq_iff.2 (coreSpec_iso e hap₂ hf₂ hB₂_fresh hs₂ hsp₂')
  -- Helper: bounds on added node IDs of `coreSpec`.
  have hadd_range : ∀ {a b base : ℕ} {rk : CoreRuleKind} {sp : LocalSpec Var},
      coreSpec N₁ a b base = some (rk, sp) →
      sp.removed = {a, b} ∧
      ∀ p ∈ sp.addedNodes, ∃ k, k < coreSpecFreshCount N₁ a b ∧ p.1 = base + k := by
    intro a b base rk sp h
    unfold coreSpec at h
    unfold coreSpecFreshCount
    cases hka : N₁.kind a <;> cases hkb : N₁.kind b <;>
      simp only [hka, hkb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
    · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ hp ↦ by cases hp⟩
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, fun p hp ↦ ?_⟩
      simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, _⟩
      · exact ⟨i, hi, rfl⟩
      · omega
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, fun p hp ↦ ?_⟩
      simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨2 + j, by omega, by omega⟩
    · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ hp ↦ by cases hp⟩
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, fun p hp ↦ ?_⟩
      simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, _⟩
      · exact ⟨i, hi, rfl⟩
      · omega
    · rename_i l₁ d₁ l₂ d₂
      split_ifs at h ⊢ with heq hlt
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ hp ↦ by cases hp⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨rfl, fun p hp ↦ ?_⟩
        simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map,
          List.mem_range] at hp
        rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨d₁.length + j, by omega, by omega⟩
  -- Split on whether active pairs `{a₁, b₁}` and `{a₂', b₂'}` overlap or are disjoint.
  by_cases hov : a₁ = a₂' ∨ a₁ = b₂' ∨ b₁ = a₂' ∨ b₁ = b₂'
  · left
    have hsame : (a₁ = a₂' ∧ b₁ = b₂') ∨ (a₁ = b₂' ∧ b₁ = a₂') := by
      have hm1 := hap₁.2.2.2.2.2
      have hm2 := hap₂'.2.2.2.2.2
      have hm2' : N₁.mate (b₂', 0) = (a₂', 0) := by rw [← hm2, N₁.mate_involutive]
      rcases hov with rfl | rfl | rfl | rfl
      · left; exact ⟨rfl, congrArg Prod.fst (hm1.symm.trans hm2)⟩
      · right; exact ⟨rfl, congrArg Prod.fst (hm1.symm.trans hm2')⟩
      · right
        have h1 : N₁.mate (a₂', 0) = (a₁, 0) := by rw [← hm1, N₁.mate_involutive]
        exact ⟨congrArg Prod.fst (h1.symm.trans hm2), rfl⟩
      · left
        have h1 : N₁.mate (b₂', 0) = (a₁, 0) := by rw [← hm1, N₁.mate_involutive]
        exact ⟨congrArg Prod.fst (h1.symm.trans hm2'), rfl⟩
    rw [hM₁_eq, hM₂_eq]
    exact toNetQ_eq_iff.2
      (coreSpec_same_pair_equiv hap₁ hap₂' hB₁_fresh hB₂_fresh hsp₁' hsp₂' hsame)
  · right
    push Not at hov
    obtain ⟨h11, h12, h21, h22⟩ := hov
    obtain ⟨hrem1, hadd1⟩ := hadd_range hsp₁'
    obtain ⟨hrem2, hadd2⟩ := hadd_range hsp₂'
    have hrem_disj : Disjoint sp₁'.removed sp₂'.removed := by
      rw [hrem1, hrem2, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> contradiction
    have hadd_disj : ∀ p ∈ sp₁'.addedNodes, ∀ q ∈ sp₂'.addedNodes, p.1 ≠ q.1 := by
      intro p hp q hq
      obtain ⟨k1, hk1, hp1⟩ := hadd1 p hp
      obtain ⟨k2, hk2, hq1⟩ := hadd2 q hq
      omega
    -- Show active pair 2 survives in `M₁'` with the exact same kinds and fresh `B₂`, and vice
    -- versa.
    have hsurv : ∀ {a b a' b' baseA baseB : ℕ} {rkA rkB : CoreRuleKind} {spA spB : LocalSpec Var}
        (hapA : IsActivePair N₁ a b) (hapB : IsActivePair N₁ a' b')
        (hfA : ∀ k, k < coreSpecFreshCount N₁ a b → baseA + k ∉ N₁.nodes)
        (hfB : ∀ k, k < coreSpecFreshCount N₁ a' b' → baseB + k ∉ N₁.nodes)
        (hsA : coreSpec N₁ a b baseA = some (rkA, spA))
        (hsB : coreSpec N₁ a' b' baseB = some (rkB, spB)),
        Disjoint spA.removed spB.removed →
        (∀ p ∈ spA.addedNodes, ∀ k, k < coreSpecFreshCount N₁ a' b' → p.1 ≠ baseB + k) →
        spA.removed = {a, b} → spB.removed = {a', b'} →
        (let M := applySpec N₁ spA (validSpec_coreSpec hapA hfA hsA)
         IsActivePair M a' b' ∧
         M.kind a' = N₁.kind a' ∧ M.kind b' = N₁.kind b' ∧
         (∀ k, k < coreSpecFreshCount M a' b' → baseB + k ∉ M.nodes) ∧
         coreSpec M a' b' baseB = some (rkB, spB)) := by
      intro a b a' b' baseA baseB rkA rkB spA spB hapA hapB hfA hfB hsA hsB
        hdisjAB hadd_nb hremA hremB
      let hvA := validSpec_coreSpec hapA hfA hsA
      let M := applySpec N₁ spA hvA
      have ha'_nr : a' ∉ spA.removed := Finset.disjoint_right.1 hdisjAB (by rw [hremB]; simp)
      have hb'_nr : b' ∉ spA.removed := Finset.disjoint_right.1 hdisjAB (by rw [hremB]; simp)
      have ha'_in : a' ∈ M.nodes :=
        Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hapB.1, ha'_nr⟩)
      have hb'_in : b' ∈ M.nodes :=
        Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hapB.2.1, hb'_nr⟩)
      have hkind_old : ∀ v ∈ N₁.nodes, M.kind v = N₁.kind v := by
        intro v hv
        have hnot : v ∉ spA.addedNodes.map Prod.fst := by
          intro hm; rcases List.mem_map.1 hm with ⟨⟨w, kw⟩, hwk, rfl⟩
          exact hvA.added_fresh (w, kw) hwk hv
        change (match spA.addedNodes.find? (fun p ↦ p.1 = v) with
          | some (_, k) => k | none => N₁.kind v) = N₁.kind v
        rw [find?_eq_none_of_not_mem hnot]
      have hka' : M.kind a' = N₁.kind a' := hkind_old a' hapB.1
      have hkb' : M.kind b' = N₁.kind b' := hkind_old b' hapB.2.1
      -- Show `M.mate (a', 0) = (b', 0)` because `(a', 0)` and `(b', 0)` are untouched by `spA`.
      have hmate' : M.mate (a', 0) = (b', 0) := by
        obtain ⟨uA, vA, hunwA, huAR, hvAR, huAL, hmuA⟩ := hvA.unwire_single
        have ha'_notI : (a', 0) ∉ (pairPorts spA.internalWires).toFinset := by
          intro h
          obtain ⟨⟨k, hka, _⟩, _⟩ := hvA.int_sides (a', 0) (List.mem_toFinset.1 h)
          exact hvA.added_fresh (a', k) hka hapB.1
        have ha'_notB : (a', 0) ∉ pairPorts spA.boundaryMap := by
          intro h
          rcases mem_pairPorts_iff.1 h with ⟨y, hxy⟩ | ⟨y, hyx⟩
          · exact ha'_nr (hvA.bmap_sides ((a', 0), y) hxy).1
          · obtain ⟨_, _, _, k, hka, _⟩ := hvA.bmap_sides (y, (a', 0)) hyx
            exact hvA.added_fresh (a', k) hka hapB.1
        have hb'_notB : (b', 0) ∉ pairPorts spA.boundaryMap := by
          intro h
          rcases mem_pairPorts_iff.1 h with ⟨y, hxy⟩ | ⟨y, hyx⟩
          · exact hb'_nr (hvA.bmap_sides ((b', 0), y) hxy).1
          · obtain ⟨_, _, _, k, hkb, _⟩ := hvA.bmap_sides (y, (b', 0)) hyx
            exact hvA.added_fresh (b', k) hkb hapB.2.1
        have hgl_fix : ∀ (ps : List (Port × Port)) (S' : Finset Port) (m : Port → Port) (l : ℕ),
            IsWiring S' m → (pairPorts ps).Nodup → (∀ x ∈ pairPorts ps, x ∈ S') →
            (∀ x ∈ pairPorts ps, x.1 ∈ spA.removed) →
            m (a', 0) = (b', 0) →
            (glueList ps (m, l)).1 (a', 0) = (b', 0) := by
          intro ps
          induction ps with
          | nil => intro _ _ _ _ _ _ _ hm; exact hm
          | cons hd tl ih =>
            intro S' m l hw hnd hmemS hrem hm
            rcases hd with ⟨p, q⟩
            simp only [pairPorts_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
            obtain ⟨⟨hpq, hp_r⟩, hq_r, hnd_r⟩ := hnd
            have hpR : p.1 ∈ spA.removed := hrem p (by simp)
            have hqR : q.1 ∈ spA.removed := hrem q (by simp)
            have hp_ne_a : p ≠ (a', 0) := fun h ↦ ha'_nr (by subst h; exact hpR)
            have hq_ne_a : q ≠ (a', 0) := fun h ↦ ha'_nr (by subst h; exact hqR)
            have hp_ne_b : p ≠ (b', 0) := fun h ↦ hb'_nr (by subst h; exact hpR)
            have hq_ne_b : q ≠ (b', 0) := fun h ↦ hb'_nr (by subst h; exact hqR)
            have hmp_ne_a : m p ≠ (a', 0) := fun h ↦
              hp_ne_b (by rw [← hw.1 p, h, hm])
            have hmq_ne_a : m q ≠ (a', 0) := fun h ↦
              hq_ne_b (by rw [← hw.1 q, h, hm])
            have hm1 : (glueOne p q (m, l)).1 (a', 0) = (b', 0) := by
              by_cases hmq : m p = q
              · simp [glueOne_fst_eval, hmq, hp_ne_a.symm, hq_ne_a.symm, hm]
              · simp [glueOne_fst_eval, hmq, hp_ne_a.symm, hq_ne_a.symm, hmp_ne_a.symm,
                  hmq_ne_a.symm, hm]
            have hw1 := isWiring_glueOne hw (hmemS p (by simp))
              (hmemS q (by simp)) hpq (l := l)
            have hmemS' : ∀ x ∈ pairPorts tl, x ∈ (S'.erase p).erase q := fun x hx ↦
              Finset.mem_erase.2 ⟨fun h ↦ hq_r (h ▸ hx),
                Finset.mem_erase.2 ⟨fun h ↦ hp_r (h ▸ hx), hmemS x (by simp [hx])⟩⟩
            exact ih _ _ _ hw1 hnd_r hmemS' (fun x hx ↦ hrem x (by simp [hx])) hm1
        have hwN : IsWiring N₁.portSet N₁.mate :=
          ⟨N₁.mate_involutive,
            fun p hp ↦ ⟨N₁.mate_ne_self p ((N₁.mem_portSet_iff p).1 hp).1
              ((N₁.mem_portSet_iff p).1 hp).2,
              (N₁.mem_portSet_iff _).2 (N₁.mate_live p ((N₁.mem_portSet_iff p).1 hp).1
                ((N₁.mem_portSet_iff p).1 hp).2)⟩,
            fun p hp ↦ N₁.mate_dead p (fun h ↦ hp ((N₁.mem_portSet_iff p).2 h))⟩
        have hw0 : IsWiring ((N₁.portSet.erase uA).erase vA) (unwireOne uA vA N₁.mate) :=
          isWiring_unwireOne hwN ((N₁.mem_portSet_iff uA).2 huAL) hmuA
        have hmem0 : ∀ x ∈ pairPorts spA.gluePairs, x ∈ (N₁.portSet.erase uA).erase vA := by
          intro x hx
          obtain ⟨_, hxL, hxne⟩ := hvA.glue_live x hx
          have hne := hxne (uA, vA) (by rw [hunwA]; simp)
          exact Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, (N₁.mem_portSet_iff x).2 hxL⟩⟩
        have ha'_ne_u : (a', 0) ≠ uA := fun h ↦ ha'_nr (by subst h; exact huAR)
        have ha'_ne_v : (a', 0) ≠ vA := fun h ↦ ha'_nr (by subst h; exact hvAR)
        have hm0 : unwireOne uA vA N₁.mate (a', 0) = (b', 0) := by
          simp [unwireOne_eval, ha'_ne_u, ha'_ne_v, hapB.2.2.2.2.2]
        have hm1 : (glueList spA.gluePairs (unwireOne uA vA N₁.mate, N₁.loops)).1 (a', 0) =
          (b', 0) :=
          hgl_fix spA.gluePairs _ _ _ hw0 hvA.glue_nodup hmem0
            (fun x hx ↦ (hvA.glue_live x hx).1) hm0
        change unionWiring (pairPorts spA.internalWires).toFinset (listWiring spA.internalWires)
          (conjWiring (swapList spA.boundaryMap)
            (glueList spA.gluePairs
              (spA.unwireEdges.foldl (fun m e ↦ unwireOne e.1 e.2 m) N₁.mate, N₁.loops))).1
          (a', 0) = (b', 0)
        simp only [unionWiring_eval, ha'_notI, ↓reduceIte, conjWiring_fst, hunwA, List.foldl_cons,
          List.foldl_nil, swapList_symm_of_not_mem ha'_notB, hm1,
          swapList_apply_of_not_mem spA.boundaryMap hb'_notB]
      have hfc_eq : coreSpecFreshCount M a' b' = coreSpecFreshCount N₁ a' b' := by
        simp [coreSpecFreshCount, hka', hkb']
      refine ⟨⟨ha'_in, hb'_in, hapB.2.2.1, by rw [hka']; exact hapB.2.2.2.1,
        by rw [hkb']; exact hapB.2.2.2.2.1, hmate'⟩, hka', hkb', ?_, ?_⟩
      · intro k hk
        rw [hfc_eq] at hk
        change baseB + k ∉ (N₁.nodes \ spA.removed) ∪ (spA.addedNodes.map Prod.fst).toFinset
        simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map, not_or]
        refine ⟨fun h ↦ hfB k hk h.1, ?_⟩
        rintro ⟨p, hp, hpk⟩
        exact hadd_nb p hp k hk hpk
      · unfold coreSpec at hsB ⊢
        rw [hka', hkb']
        exact hsB
    have hsurv2 := hsurv hap₁ hap₂' hB₁_fresh hB₂_fresh hsp₁' hsp₂' hrem_disj
      (fun p hp k hk ↦ by obtain ⟨k1, hk1, hp1⟩ := hadd1 p hp; omega) hrem1 hrem2
    have hsurv1 := hsurv hap₂' hap₁ hB₂_fresh hB₁_fresh hsp₂' hsp₁' hrem_disj.symm
      (fun p hp k hk ↦ by obtain ⟨k2, hk2, hp2⟩ := hadd2 p hp; omega) hrem2 hrem1
    obtain ⟨hap₂_in1, _, _, hf₂_in1, hs₂_in1⟩ := hsurv2
    obtain ⟨hap₁_in2, _, _, hf₁_in2, hs₁_in2⟩ := hsurv1
    let hv₂_in1 := validSpec_coreSpec hap₂_in1 hf₂_in1 hs₂_in1
    let hv₁_in2 := validSpec_coreSpec hap₁_in2 hf₁_in2 hs₁_in2
    have hcomm := applySpec_comm hv₁' hv₂' hrem_disj hadd_disj hv₂_in1 hv₁_in2
    refine ⟨toNetQ (applySpec M₁' sp₂' hv₂_in1), ?_, ?_⟩
    · refine ⟨M₁', applySpec M₁' sp₂' hv₂_in1, hM₁_eq, rfl, ?_, a₂', b₂', B₂, rk₂, sp₂',
        hap₂_in1, hf₂_in1, hs₂_in1, rfl⟩
      exact inSystem_of_coreStep ⟨hS₁, a₁, b₁, B₁, rk₁, sp₁', hap₁, hB₁_fresh, hsp₁', rfl⟩
    · rw [hcomm]
      refine ⟨M₂', applySpec M₂' sp₁' hv₁_in2, hM₂_eq, rfl, ?_, a₁, b₁, B₁, rk₁, sp₁',
        hap₁_in2, hf₁_in2, hs₁_in2, rfl⟩
      exact inSystem_of_coreStep ⟨hS₁, a₂', b₂', B₂, rk₂, sp₂', hap₂', hB₂_fresh, hsp₂', rfl⟩

/-- Confluence of the core $\Delta_S$-Nets interaction system (`main.tex:337, 357`). -/
theorem coreStepQ_confluent {Var : Type u} (S : Calculus) :
    Relation.Confluent (CoreStepQ S (Var := Var)) :=
  (coreStepQ_perfectConfluent S).to_confluent

/-- Church-Rosser property of the core $\Delta_S$-Nets interaction system. -/
theorem coreStepQ_churchRosser {Var : Type u} (S : Calculus) :
    Relation.ChurchRosser (CoreStepQ S (Var := Var)) :=
  (coreStepQ_perfectConfluent S).to_churchRosser

/-- Equal-length normalization for core $\Delta_S$-Nets (`main.tex:338, 357`): every normalizing
core interaction sequence from `q` produces the same normal form in the exact same number of
interactions. -/
theorem coreStepQ_uniform_normalization {Var : Type u} {S : Calculus}
    {q u v : DeltaNetQ Var} {m n : ℕ}
    (hqu : Relation.RelatesInSteps (CoreStepQ S) q u m)
    (hqv : Relation.RelatesInSteps (CoreStepQ S) q v n)
    (hu : Relation.Normal (CoreStepQ S) u) (hv : Relation.Normal (CoreStepQ S) v) :
    u = v ∧ m = n :=
  (coreStepQ_perfectConfluent S).uniform_normalization hqu hqv hu hv

section CoreNetAPI

variable {Var : Type u}

/-- `coreSpec` on a fan–fan pair. -/
theorem coreSpec_fan_fan {N : DeltaNet Var} {a b base : ℕ}
    (ha : N.kind a = .fan) (hb : N.kind b = .fan) :
    coreSpec N a b base = some (.fanAnn, annSpec a b 2) := by
  simp [coreSpec, ha, hb]

/-- `coreSpec` on an eraser–eraser pair. -/
theorem coreSpec_era_era {N : DeltaNet Var} {a b base : ℕ}
    (ha : N.kind a = .eraser) (hb : N.kind b = .eraser) :
    coreSpec N a b base = some (.eraAnn, annSpec a b 0) := by
  simp [coreSpec, ha, hb]

/-- `coreSpec` on a fan–eraser pair. -/
theorem coreSpec_fan_era {N : DeltaNet Var} {a b base : ℕ}
    (ha : N.kind a = .fan) (hb : N.kind b = .eraser) :
    coreSpec N a b base =
      some (.fanEra, bipartiteCommSpec a b base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) := by
  simp [coreSpec, ha, hb]

/-- `coreSpec` on a replicator–eraser pair. -/
theorem coreSpec_rep_era {N : DeltaNet Var} {a b base l : ℕ} {d : List ℤ}
    (ha : N.kind a = .replicator l d) (hb : N.kind b = .eraser) :
    coreSpec N a b base =
      some (.repEra,
        bipartiteCommSpec a b base d.length 0 (fun _ ↦ .eraser) (fun _ ↦ .replicator l d)) := by
  simp [coreSpec, ha, hb]

/-- `coreSpec` on a fan–replicator pair. -/
theorem coreSpec_fan_rep {N : DeltaNet Var} {a b base l : ℕ} {d : List ℤ}
    (ha : N.kind a = .fan) (hb : N.kind b = .replicator l d) :
    coreSpec N a b base =
      some (.fanRep,
        bipartiteCommSpec a b base 2 d.length (fun _ ↦ .replicator l d) (fun _ ↦ .fan)) := by
  simp [coreSpec, ha, hb]

/-- `coreSpec` on two identical replicators. -/
theorem coreSpec_rep_rep_eq {N : DeltaNet Var} {a b base l : ℕ} {d : List ℤ}
    (ha : N.kind a = .replicator l d) (hb : N.kind b = .replicator l d) :
    coreSpec N a b base = some (.repAnn, annSpec a b d.length) := by
  simp [coreSpec, ha, hb]

/-- `coreSpec` on two replicators with strictly ordered levels. -/
theorem coreSpec_rep_rep_lt {N : DeltaNet Var} {a b base l₁ l₂ : ℕ} {d₁ d₂ : List ℤ}
    (ha : N.kind a = .replicator l₁ d₁) (hb : N.kind b = .replicator l₂ d₂)
    (hlt : l₁ < l₂) (hnonneg : ∀ d ∈ d₁, 0 ≤ (l₂ : ℤ) + d) :
    coreSpec N a b base =
      some (.repRep, bipartiteCommSpec a b base d₁.length d₂.length
        (fun i ↦ .replicator ((l₂ : ℤ) + d₁.getD i 0).toNat d₂)
        (fun _ ↦ .replicator l₁ d₁)) := by
  simp only [coreSpec, ha, hb]
  split_ifs with h1 h2
  · exact absurd h1.1 (Nat.ne_of_lt hlt)
  · rfl
  · exact absurd ⟨hlt, hnonneg⟩ h2

/-- `coreSpecFreshCount` on a fan–fan pair. -/
theorem coreSpecFreshCount_fan_fan {N : DeltaNet Var} {a b : ℕ}
    (ha : N.kind a = .fan) (hb : N.kind b = .fan) :
    coreSpecFreshCount N a b = 0 := by
  simp [coreSpecFreshCount, ha, hb]

/-- `coreSpecFreshCount` on an eraser–eraser pair. -/
theorem coreSpecFreshCount_era_era {N : DeltaNet Var} {a b : ℕ}
    (ha : N.kind a = .eraser) (hb : N.kind b = .eraser) :
    coreSpecFreshCount N a b = 0 := by
  simp [coreSpecFreshCount, ha, hb]

/-- `coreSpecFreshCount` on a fan–eraser pair. -/
theorem coreSpecFreshCount_fan_era {N : DeltaNet Var} {a b : ℕ}
    (ha : N.kind a = .fan) (hb : N.kind b = .eraser) :
    coreSpecFreshCount N a b = 2 := by
  simp [coreSpecFreshCount, ha, hb]

/-- `coreSpecFreshCount` on a replicator–eraser pair. -/
theorem coreSpecFreshCount_rep_era {N : DeltaNet Var} {a b l : ℕ} {d : List ℤ}
    (ha : N.kind a = .replicator l d) (hb : N.kind b = .eraser) :
    coreSpecFreshCount N a b = d.length := by
  simp [coreSpecFreshCount, ha, hb]

/-- `coreSpecFreshCount` on a fan–replicator pair. -/
theorem coreSpecFreshCount_fan_rep {N : DeltaNet Var} {a b l : ℕ} {d : List ℤ}
    (ha : N.kind a = .fan) (hb : N.kind b = .replicator l d) :
    coreSpecFreshCount N a b = 2 + d.length := by
  simp [coreSpecFreshCount, ha, hb]

/-- `coreSpecFreshCount` on two identical replicators. -/
theorem coreSpecFreshCount_rep_rep_eq {N : DeltaNet Var} {a b l : ℕ} {d : List ℤ}
    (ha : N.kind a = .replicator l d) (hb : N.kind b = .replicator l d) :
    coreSpecFreshCount N a b = 0 := by
  simp [coreSpecFreshCount, ha, hb]

/-- `coreSpecFreshCount` on two replicators with distinct levels. -/
theorem coreSpecFreshCount_rep_rep_ne {N : DeltaNet Var} {a b l₁ l₂ : ℕ} {d₁ d₂ : List ℤ}
    (ha : N.kind a = .replicator l₁ d₁) (hb : N.kind b = .replicator l₂ d₂)
    (hne : ¬ (l₁ = l₂ ∧ d₁ = d₂)) :
    coreSpecFreshCount N a b = d₁.length + d₂.length := by
  simp [coreSpecFreshCount, ha, hb, hne]

/-- Exhaustive case decomposition of `coreSpec N a b base = some (rk, sp)`. -/
theorem coreSpec_eq_some_cases {N : DeltaNet Var} {a b base : ℕ}
    {rk : CoreRuleKind} {sp : LocalSpec Var}
    (h : coreSpec N a b base = some (rk, sp)) :
    (N.kind a = .fan ∧ N.kind b = .fan ∧ rk = .fanAnn ∧ sp = annSpec a b 2) ∨
    (N.kind a = .eraser ∧ N.kind b = .eraser ∧ rk = .eraAnn ∧ sp = annSpec a b 0) ∨
    (N.kind a = .fan ∧ N.kind b = .eraser ∧ rk = .fanEra ∧
      sp = bipartiteCommSpec a b base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) ∨
    (∃ l d, N.kind a = .replicator l d ∧ N.kind b = .eraser ∧ rk = .repEra ∧
      sp = bipartiteCommSpec a b base d.length 0 (fun _ ↦ .eraser) (fun _ ↦ .replicator l d)) ∨
    (∃ l d, N.kind a = .fan ∧ N.kind b = .replicator l d ∧ rk = .fanRep ∧
      sp = bipartiteCommSpec a b base 2 d.length (fun _ ↦ .replicator l d) (fun _ ↦ .fan)) ∨
    (∃ l d, N.kind a = .replicator l d ∧ N.kind b = .replicator l d ∧ rk = .repAnn ∧
      sp = annSpec a b d.length) ∨
    (∃ l₁ d₁ l₂ d₂, N.kind a = .replicator l₁ d₁ ∧ N.kind b = .replicator l₂ d₂ ∧
      l₁ < l₂ ∧ (∀ d ∈ d₁, 0 ≤ (l₂ : ℤ) + d) ∧ rk = .repRep ∧
      sp = bipartiteCommSpec a b base d₁.length d₂.length
        (fun i ↦ .replicator ((l₂ : ℤ) + d₁.getD i 0).toNat d₂)
        (fun _ ↦ .replicator l₁ d₁)) := by
  unfold coreSpec at h
  cases hka : N.kind a <;> cases hkb : N.kind b <;>
    simp only [hka, hkb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact Or.inl ⟨rfl, rfl, h.1.symm, h.2.symm⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h.1.symm, h.2.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, h.1.symm, h.2.symm⟩))))
  · exact Or.inr (Or.inl ⟨rfl, rfl, h.1.symm, h.2.symm⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, h.1.symm, h.2.symm⟩)))
  · rename_i l₁ d₁ l₂ d₂
    split_ifs at h with heq hlt
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, h.1.symm, h.2.symm⟩)))))
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, _, _, rfl, rfl, hlt.1, hlt.2, h.1.symm, h.2.symm⟩)))))

end CoreNetAPI

end Papers.arxiv_2505_20314
