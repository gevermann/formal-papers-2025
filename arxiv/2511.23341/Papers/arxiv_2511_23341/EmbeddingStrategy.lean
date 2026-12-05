module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23341.ModelProps

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Deterministic Embedding Strategy for Hypergraph Universality (`arXiv:2511.23341`)

This module formalizes **Definition 4.3** (`def:embedding_strat`, `main.tex:281-285`) and the
deterministic embedding half of the proof of **Theorem 1.1** (`main.tex:320-399`) from Allen,
Böttcher, and Katz, *Bounds for Hypergraph Universality* (`arXiv:2511.23341`):

- `IsPseudorandom`: the deterministic pseudorandomness property of **Lemma 4.5** (`eq:lem` /
  `eq:pseudorandom`, `main.tex:308-315, 326-327`).
- `targetBlock`, `embeddedBackLink`, `IsCandidate`, `IsAvailableCandidate`, `embeddingStep`, and
  `embeddingStrategy`: the iterative greedy embedding strategy of **Definition 4.3**, together
  with `isEmbed_of_embeddingStrategy_some` and `embeds_of_embeddingStrategy_some`.
- `subBlockLimit`: the sub-block occupancy caps `L_{k, j}` (`main.tex:348-354`).
- `isUniversalFor_of_isPseudorandom`: for `D, r ≥ 2` and sufficiently large `n`, every
  `IsPseudorandom` host hypergraph `Γ` on `BlockVertex r n D` is universal for
  `DegenerateClass r n D`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset Filter

/-! ### Deterministic Pseudorandomness Property (Lemma 4.5 / `eq:pseudorandom`) -/

/-- The deterministic pseudorandomness property of **Lemma 4.5** (`eq:lem`, `main.tex:308-315`):
for every `1 ≤ t ≤ n`, every well-behaved multi-set `ℬ` of size `t`, and every block `k` and
sub-block `j`, at least `min (1/16) ((t/4) (log₂ n)² (log₂ log₂ n)^D n^(D^(-k) - 1)) * |W_{k,j}|`
vertices `u ∈ W_{k,j}` have `ℬ i ⊆ link Γ u` for some `i`. -/
def IsPseudorandom (r n D : ℕ)
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) : Prop :=
  ∀ (t : ℕ), 1 ≤ t → t ≤ n →
    ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ →
      ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
        min (1 / 16 : ℝ)
          ((t : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
            (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) *
          ((subBlockSet r n D k j).card : ℝ) ≤
        (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)

/-- Definitional unfolding of `IsPseudorandom`. -/
lemma isPseudorandom_def (r n D : ℕ)
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) :
    IsPseudorandom r n D Γ =
      (∀ (t : ℕ), 1 ≤ t → t ≤ n →
        ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ →
          ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
            min (1 / 16 : ℝ)
              ((t : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
                (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) *
              ((subBlockSet r n D k j).card : ℝ) ≤
            (((subBlockSet r n D k j).filter
              fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)) := by
  rfl

/-! ### Definition 4.3: Embedding Strategy -/

/-- Target block `k ∈ Fin (numBlocks n D)` for vertex `v` (**Definition 4.3**, `main.tex:284`):
the minimal `k` with `Δ_{k+1} < H.degree v`, or the final block `numBlocks n D - 1` if none
exists. -/
noncomputable def targetBlock (r n D : ℕ) {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (v : V) : Fin (numBlocks n D) := by
  classical
  let S := (univ : Finset (Fin (numBlocks n D))).filter
    fun k => delta n D (k.1 + 1) < (H.degree v : ℝ)
  exact if hS : S.Nonempty then S.min' hS
    else ⟨numBlocks n D - 1, by have := one_le_numBlocks n D; omega⟩

/-- If `targetBlock r n D H v` is not the final block, then `Δ_{k+1} < H.degree v`. -/
lemma delta_lt_degree_of_targetBlock_lt {r n D : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {v : V}
    (hk : (targetBlock r n D H v).1 + 1 < numBlocks n D) :
    delta n D ((targetBlock r n D H v).1 + 1) < (H.degree v : ℝ) := by
  classical
  unfold targetBlock at hk ⊢
  dsimp only at hk ⊢
  split_ifs at hk ⊢ with hS
  · exact (mem_filter.mp (min'_mem _ hS)).2
  · dsimp only at hk; have := one_le_numBlocks n D; omega

/-- Every vertex `v` with `H.degree v ≤ D * n` satisfies `H.degree v ≤ Δ_k` for
`k = targetBlock r n D H v`. -/
lemma degree_le_delta_targetBlock {r n D : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {v : V} (hdeg : H.degree v ≤ D * n) :
    (H.degree v : ℝ) ≤ delta n D (targetBlock r n D H v).1 := by
  classical
  set k := targetBlock r n D H v
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · rw [hk0, delta_zero]; exact_mod_cast hdeg
  · let k' : Fin (numBlocks n D) := ⟨k.1 - 1, by omega⟩
    have hnot : ¬ (delta n D (k'.1 + 1) < (H.degree v : ℝ)) := by
      intro hlt
      let S := (univ : Finset (Fin (numBlocks n D))).filter
        fun m => delta n D (m.1 + 1) < (H.degree v : ℝ)
      have hk'_mem : k' ∈ S := mem_filter.mpr ⟨mem_univ _, hlt⟩
      have hS : S.Nonempty := ⟨k', hk'_mem⟩
      have hk_eq : k = S.min' hS := by
        change targetBlock r n D H v = S.min' hS
        unfold targetBlock; dsimp only
        split_ifs with hS'
        · rfl
        · exact absurd hS hS'
      have hle : k ≤ k' := hk_eq ▸ min'_le S k' hk'_mem
      exact absurd hle (not_le_of_gt (show k' < k from by change k.1 - 1 < k.1; omega))
    have heq : k'.1 + 1 = k.1 := by dsimp [k']; omega
    rw [heq] at hnot
    exact not_lt.mp hnot

/-- The **embedded back-link** `ψ(L⁻(v_i))` of vertex `ord i` under a partial embedding
`ψ : Fin t → W` (`main.tex:289`), defined whenever `i.1 ≤ t`. -/
def embeddedBackLink {r n t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V) (ψ : Fin t → W)
    (i : Fin n) (hi : i.1 ≤ t) : Finset (Finset W) :=
  (backLink H ord i).attach.image fun b =>
    b.1.attach.image fun u =>
      ψ ⟨(ord.symm u.1).1, lt_of_lt_of_le ((mem_backLink_iff.mp b.2).2 u.1 u.2) hi⟩

/-- Definitional unfolding of `embeddedBackLink`. -/
lemma embeddedBackLink_def {r n t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V) (ψ : Fin t → W)
    (i : Fin n) (hi : i.1 ≤ t) :
    embeddedBackLink H ord ψ i hi =
      (backLink H ord i).attach.image fun b =>
        b.1.attach.image fun u =>
          ψ ⟨(ord.symm u.1).1, lt_of_lt_of_le ((mem_backLink_iff.mp b.2).2 u.1 u.2) hi⟩ := by
  rfl

private lemma card_of_mem_embeddedBackLink {r n t : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {ψ : Fin t → W} (hψ : Function.Injective ψ) {i : Fin n} {hi : i.1 ≤ t} {c : Finset W}
    (hc : c ∈ embeddedBackLink H ord ψ i hi) : c.card = r - 1 := by
  rcases mem_image.mp hc with ⟨⟨b, hb⟩, _, rfl⟩
  dsimp only
  rw [card_image_of_injective, card_attach]
  · exact card_of_mem_link (mem_backLink_iff.mp hb).1
  · intro ⟨u₁, _⟩ ⟨u₂, _⟩ hEq
    have hval : (ord.symm u₁).1 = (ord.symm u₂).1 := congrArg (fun x : Fin t => x.1) (hψ hEq)
    exact Subtype.ext (ord.symm.injective (Fin.ext hval))

private lemma embeddedBackLink_congr_prefix {r n t₁ t₂ : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {ψ₁ : Fin t₁ → W} {ψ₂ : Fin t₂ → W} {i : Fin n} (hi₁ : i.1 ≤ t₁) (hi₂ : i.1 ≤ t₂)
    (hagree : ∀ s : ℕ, (h₁ : s < t₁) → (h₂ : s < t₂) → s < i.1 → ψ₁ ⟨s, h₁⟩ = ψ₂ ⟨s, h₂⟩) :
    embeddedBackLink H ord ψ₁ i hi₁ = embeddedBackLink H ord ψ₂ i hi₂ := by
  unfold embeddedBackLink
  refine image_congr fun b _ => ?_
  ext w
  simp only [mem_image, mem_attach, true_and, Subtype.exists]
  constructor <;> rintro ⟨u, hu, rfl⟩
  · exact ⟨u, hu, (hagree _ _ _ ((mem_backLink_iff.mp b.2).2 u hu)).symm⟩
  · exact ⟨u, hu, hagree _ _ _ ((mem_backLink_iff.mp b.2).2 u hu)⟩

/-- A vertex `u` is a **candidate** for an embedded back-link `B` in `Γ` (**Definition 4.3**,
`main.tex:284`) if `B ⊆ link Γ u`. -/
def IsCandidate {r : ℕ} {V : Type*} [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph r V) (B : Finset (Finset V)) (u : V) : Prop :=
  B ⊆ link Γ u

/-- Definitional unfolding of `IsCandidate`. -/
lemma isCandidate_def {r : ℕ} {V : Type*} [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph r V) (B : Finset (Finset V)) (u : V) :
    IsCandidate Γ B u = (B ⊆ link Γ u) := by
  rfl

/-- A vertex `u` is an **available candidate** for `B` relative to already-used vertices `used`
(**Definition 4.3**, `main.tex:284`) if `B ⊆ link Γ u` and `u ∉ used`. -/
def IsAvailableCandidate {r : ℕ} {V : Type*} [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph r V) (B : Finset (Finset V)) (used : Finset V)
    (u : V) : Prop :=
  IsCandidate Γ B u ∧ u ∉ used

/-- Definitional unfolding of `IsAvailableCandidate`. -/
lemma isAvailableCandidate_def {r : ℕ} {V : Type*} [DecidableEq V]
    (Γ : TauCeti.UniformHypergraph r V) (B : Finset (Finset V)) (used : Finset V)
    (u : V) :
    IsAvailableCandidate Γ B used u = (IsCandidate Γ B u ∧ u ∉ used) := by
  rfl

/-- Single extension step of **Definition 4.3** (`main.tex:284`): given a partial embedding
`ψ : Fin t → BlockVertex r n D` (`t < n`), embeds `ord ⟨t, ht⟩` into the minimal sub-block
`W_{k, j}` of `k = targetBlock r n D H (ord ⟨t, ht⟩)` containing an available candidate, or
returns `none` if none exists. -/
noncomputable def embeddingStep {r n D t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V)
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D))
    (ht : t < n) (ψ : Fin t → BlockVertex r n D) : Option (Fin (t + 1) → BlockVertex r n D) := by
  classical
  let k := targetBlock r n D H (ord ⟨t, ht⟩)
  let B := embeddedBackLink H ord ψ ⟨t, ht⟩ le_rfl
  let used := (univ : Finset (Fin t)).image ψ
  let J := (univ : Finset (Fin (numSubBlocks n))).filter
    fun j => ∃ u ∈ subBlockSet r n D k j, IsAvailableCandidate Γ B used u
  exact if hJ : J.Nonempty then
    let j := J.min' hJ
    let hu : ∃ u ∈ subBlockSet r n D k j, IsAvailableCandidate Γ B used u :=
      (mem_filter.mp (min'_mem J hJ)).2
    some (Fin.snoc ψ hu.choose)
  else none

/-- **Definition 4.3** (`def:embedding_strat`, `main.tex:281-285`): iterative partial embedding
`ψ_t : Option (Fin t → BlockVertex r n D)` for `t ≤ n`. Returns `none` once the strategy fails. -/
noncomputable def embeddingStrategy {r n D : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V)
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) :
    (t : ℕ) → t ≤ n → Option (Fin t → BlockVertex r n D)
  | 0, _ => some Fin.elim0
  | t + 1, ht =>
    match embeddingStrategy H ord Γ t (Nat.le_of_succ_le ht) with
    | none => none
    | some ψ => embeddingStep H ord Γ (Nat.lt_of_succ_le ht) ψ

/-- Structural invariants maintained by `embeddingStrategy H ord Γ t ht = some ψ`:
injectivity, target-block placement, candidate validity, and sub-block minimality. -/
private structure PartialEmbedSpec {r n D t : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (ord : Fin n ≃ V)
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D))
    (ht : t ≤ n) (ψ : Fin t → BlockVertex r n D) : Prop where
  inj : Function.Injective ψ
  block : ∀ s : Fin t, (ψ s).1 = targetBlock r n D H (ord ⟨s.1, lt_of_lt_of_le s.2 ht⟩)
  cand : ∀ s : Fin t,
    IsCandidate Γ (embeddedBackLink H ord ψ ⟨s.1, lt_of_lt_of_le s.2 ht⟩ (le_of_lt s.2)) (ψ s)
  minSub : ∀ (s : Fin t) (j : Fin (numSubBlocks n)),
    j < subBlockIdx r n D (ψ s) →
    ∀ u ∈ subBlockSet r n D (targetBlock r n D H (ord ⟨s.1, lt_of_lt_of_le s.2 ht⟩)) j,
      IsCandidate Γ (embeddedBackLink H ord ψ ⟨s.1, lt_of_lt_of_le s.2 ht⟩ (le_of_lt s.2)) u →
      u ∈ (univ : Finset (Fin t)).image ψ

private lemma embeddingStep_some_spec {r n D t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)}
    {ht : t < n} {ψ : Fin t → BlockVertex r n D} {ψ' : Fin (t + 1) → BlockVertex r n D}
    (hstep : embeddingStep H ord Γ ht ψ = some ψ') :
    ∃ u : BlockVertex r n D,
      ψ' = Fin.snoc ψ u ∧
      u.1 = targetBlock r n D H (ord ⟨t, ht⟩) ∧
      IsAvailableCandidate Γ (embeddedBackLink H ord ψ ⟨t, ht⟩ le_rfl) (univ.image ψ) u ∧
      ∀ j : Fin (numSubBlocks n), j < subBlockIdx r n D u →
        ∀ w ∈ subBlockSet r n D (targetBlock r n D H (ord ⟨t, ht⟩)) j,
          IsCandidate Γ (embeddedBackLink H ord ψ ⟨t, ht⟩ le_rfl) w →
          w ∈ (univ : Finset (Fin t)).image ψ := by
  classical
  unfold embeddingStep at hstep
  dsimp only at hstep
  split_ifs at hstep with hJ
  injection hstep with hψ'
  set k := targetBlock r n D H (ord ⟨t, ht⟩)
  set B := embeddedBackLink H ord ψ ⟨t, ht⟩ le_rfl
  set used := (univ : Finset (Fin t)).image ψ
  set J := (univ : Finset (Fin (numSubBlocks n))).filter
    fun j => ∃ u ∈ subBlockSet r n D k j, IsAvailableCandidate Γ B used u
  set j₀ := J.min' hJ
  have hu : ∃ u ∈ subBlockSet r n D k j₀, IsAvailableCandidate Γ B used u :=
    (mem_filter.mp (min'_mem J hJ)).2
  set u := hu.choose
  have hsub := mem_subBlockSet_iff.mp hu.choose_spec.1
  refine ⟨u, hψ'.symm, hsub.1, hu.choose_spec.2, fun j hj w hw hcand => ?_⟩
  rw [hsub.2] at hj
  by_contra hnot
  exact absurd (min'_le J j (mem_filter.mpr ⟨mem_univ _, w, hw, hcand, hnot⟩)) (not_le_of_gt hj)

private lemma embeddingStep_none_spec {r n D t : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)}
    {ht : t < n} {ψ : Fin t → BlockVertex r n D}
    (hstep : embeddingStep H ord Γ ht ψ = none) :
    ∀ (j : Fin (numSubBlocks n)) (u : BlockVertex r n D),
      u ∈ subBlockSet r n D (targetBlock r n D H (ord ⟨t, ht⟩)) j →
      IsCandidate Γ (embeddedBackLink H ord ψ ⟨t, ht⟩ le_rfl) u →
      u ∈ (univ : Finset (Fin t)).image ψ := by
  classical
  unfold embeddingStep at hstep
  dsimp only at hstep
  split_ifs at hstep with hJ
  intro j u hu hcand
  by_contra hnot
  exact hJ ⟨j, mem_filter.mpr ⟨mem_univ _, u, hu, hcand, hnot⟩⟩

private lemma partialEmbedSpec_of_some {r n D : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)} :
    ∀ (t : ℕ) (ht : t ≤ n) (ψ : Fin t → BlockVertex r n D),
      embeddingStrategy H ord Γ t ht = some ψ → PartialEmbedSpec H ord Γ ht ψ := by
  intro t
  induction t with
  | zero =>
    intro ht ψ hsome
    cases hsome
    exact ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ t ih =>
    intro ht ψ' hsome
    unfold embeddingStrategy at hsome
    cases hprev : embeddingStrategy H ord Γ t (Nat.le_of_succ_le ht) with
    | none => simp [hprev] at hsome
    | some ψ =>
      simp only [hprev] at hsome
      have hspec := ih (Nat.le_of_succ_le ht) ψ hprev
      rcases embeddingStep_some_spec hsome with ⟨u, rfl, hu_blk, ⟨hu_cand, hu_not⟩, hu_min⟩
      have hagree : ∀ (i : Fin n) (hi₁ : i.1 ≤ t) (hi₂ : i.1 ≤ t + 1),
          embeddedBackLink H ord (Fin.snoc ψ u) i hi₂ = embeddedBackLink H ord ψ i hi₁ := by
        intro i hi₁ hi₂
        exact embeddedBackLink_congr_prefix hi₂ hi₁ fun s _ hs₁ _ =>
          Fin.snoc_castSucc (α := fun _ => BlockVertex r n D) u ψ ⟨s, hs₁⟩
      have hsub_im : (univ : Finset (Fin t)).image ψ ⊆
          (univ : Finset (Fin (t + 1))).image (Fin.snoc ψ u) := by
        intro w hw
        rcases mem_image.mp hw with ⟨a, _, rfl⟩
        exact mem_image.mpr ⟨a.castSucc, mem_univ _, by simp [Fin.snoc_castSucc]⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · refine Fin.lastCases (fun _ => rfl) (fun b' h => ?_) b
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd (mem_image.mpr ⟨b', mem_univ _, h.symm⟩) hu_not
        · refine Fin.lastCases (fun h => ?_) (fun b' h => ?_) b
          · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
            exact absurd (mem_image.mpr ⟨a', mem_univ _, h⟩) hu_not
          · simp only [Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (hspec.inj h)
      · intro s
        refine Fin.lastCases ?_ (fun s' => ?_) s
        · simpa [Fin.snoc_last] using hu_blk
        · simpa [Fin.snoc_castSucc] using hspec.block s'
      · intro s
        refine Fin.lastCases ?_ (fun s' => ?_) s
        · rw [Fin.snoc_last, hagree _ le_rfl (le_of_lt (Fin.last t).2)]
          exact hu_cand
        · rw [Fin.snoc_castSucc, hagree _ (le_of_lt s'.2) (le_of_lt s'.castSucc.2)]
          exact hspec.cand s'
      · intro s j hj w hw hcand
        refine Fin.lastCases ?_ (fun s' => ?_) s hj hw hcand
        · intro hj hw hcand
          rw [Fin.snoc_last] at hj
          rw [hagree _ le_rfl (le_of_lt (Fin.last t).2)] at hcand
          exact hsub_im (hu_min j hj w hw hcand)
        · intro hj hw hcand
          rw [Fin.snoc_castSucc] at hj
          rw [hagree _ (le_of_lt s'.2) (le_of_lt s'.castSucc.2)] at hcand
          exact hsub_im (hspec.minSub s' j hj w hw hcand)

/-- Whenever `embeddingStrategy` succeeds at `t = n` (returning `some ψ`), the induced map
`ψ ∘ ord.symm` is an embedding of `H` into `Γ` (**Definition 4.3**, `main.tex:284`). -/
theorem isEmbed_of_embeddingStrategy_some {r n D : ℕ} {V : Type*} [DecidableEq V]
    (hr : 1 ≤ r) {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)}
    {ψ : Fin n → BlockVertex r n D}
    (hsome : embeddingStrategy H ord Γ n le_rfl = some ψ) :
    H.IsEmbed Γ (ψ ∘ ord.symm) := by
  classical
  have hspec := partialEmbedSpec_of_some n le_rfl ψ hsome
  rw [TauCeti.UniformHypergraph.isEmbed_iff, TauCeti.UniformHypergraph.isHom_iff]
  refine ⟨hspec.inj.comp ord.symm.injective, fun e he => ?_⟩
  have hne : e.Nonempty := card_pos.mp (by rw [H.edge_card e he]; omega)
  set i : Fin n := (e.image ord.symm).max' (hne.image ord.symm) with hi_eq
  have hi_mem : ord i ∈ e := by
    rcases mem_image.mp (max'_mem (e.image ord.symm) (hne.image ord.symm)) with ⟨v, hv, hvEq⟩
    rw [hi_eq, ← hvEq, Equiv.apply_symm_apply]
    exact hv
  have hle_i : ∀ u ∈ e, ord.symm u ≤ i := fun u hu =>
    le_max' _ _ (mem_image_of_mem ord.symm hu)
  let b : Finset V := e.erase (ord i)
  have hb_back : b ∈ backLink H ord i := by
    rw [mem_backLink_iff, mem_link_iff]
    refine ⟨⟨notMem_erase _ _, by rwa [insert_erase hi_mem]⟩, fun u hu => ?_⟩
    have hne_u : u ≠ ord i := (mem_erase.mp hu).1
    refine lt_of_le_of_ne (hle_i u (mem_erase.mp hu).2) fun hEq => hne_u ?_
    simpa using congrArg ord hEq
  let c : Finset (BlockVertex r n D) :=
    b.attach.image fun u =>
      ψ ⟨(ord.symm u.1).1, lt_of_lt_of_le ((mem_backLink_iff.mp hb_back).2 u.1 u.2) (le_of_lt i.2)⟩
  have hmem_emb : c ∈ embeddedBackLink H ord ψ i (le_of_lt i.2) :=
    mem_image.mpr ⟨⟨b, hb_back⟩, mem_attach _ _, rfl⟩
  have hins := (mem_link_iff.mp (hspec.cand i hmem_emb)).2
  have heq : insert (ψ i) c = e.image (ψ ∘ ord.symm) := by
    ext w
    simp only [c, mem_insert, mem_image, mem_attach, true_and, Subtype.exists, Function.comp_apply]
    constructor
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨ord i, hi_mem, by simp⟩
      · exact ⟨u, (mem_erase.mp hu).2, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases hEq : u = ord i
      · left; simp [hEq]
      · right; exact ⟨u, mem_erase.mpr ⟨hEq, hu⟩, by simp⟩
  rwa [← heq]

/-- Whenever `embeddingStrategy` succeeds at `t = n`, `H` embeds into `Γ`. -/
theorem embeds_of_embeddingStrategy_some {r n D : ℕ} {V : Type*} [DecidableEq V]
    (hr : 1 ≤ r) {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)}
    {ψ : Fin n → BlockVertex r n D}
    (hsome : embeddingStrategy H ord Γ n le_rfl = some ψ) :
    H.Embeds Γ :=
  (isEmbed_of_embeddingStrategy_some hr hsome).embeds

/-! ### Sub-Block Occupancy Caps `L_{k, j}` and Analytic Bounds -/

/-- The sub-block occupancy limit `L_{k, j}` (`main.tex:348-354`):
`(1 / (4 log₂ n)^j) * (r n D / Δ_{k+1})` for `k + 1 < N`, and `(1 / (4 log₂ n)^j) * n` for
`k + 1 = N`. -/
noncomputable def subBlockLimit (r n D : ℕ) (k : Fin (numBlocks n D))
    (j : Fin (numSubBlocks n)) : ℝ :=
  (1 / (4 * log2 (n : ℝ)) ^ j.1) *
    if k.1 + 1 < numBlocks n D then
      (r : ℝ) * (n : ℝ) * (D : ℝ) / delta n D (k.1 + 1)
    else (n : ℝ)

/-- Definitional unfolding of `subBlockLimit`. -/
lemma subBlockLimit_def (r n D : ℕ) (k : Fin (numBlocks n D))
    (j : Fin (numSubBlocks n)) :
    subBlockLimit r n D k j =
      (1 / (4 * log2 (n : ℝ)) ^ j.1) *
        if k.1 + 1 < numBlocks n D then
          (r : ℝ) * (n : ℝ) * (D : ℝ) / delta n D (k.1 + 1)
        else (n : ℝ) := by
  rfl

private lemma log2_ge_of_pow_le {n m : ℕ} (h : 2 ^ m ≤ n) : (m : ℝ) ≤ log2 (n : ℝ) := by
  rw [log2_def]
  have hcast : (2 : ℝ) ^ (m : ℝ) ≤ (n : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast h
  calc
    (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ (m : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast

private lemma one_le_log2_log2 {n : ℕ} (hn : 16 ≤ n) : (1 : ℝ) ≤ log2 (log2 (n : ℝ)) := by
  have hlog4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 4) (by omega)
  rw [log2_def]
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ log2 (n : ℝ) := by norm_num; linarith
  calc
    (1 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    _ ≤ Real.logb 2 (log2 (n : ℝ)) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2

private lemma subBlockLimit_pos {r n D : ℕ} (hr : 1 ≤ r) (hn : 4 ≤ n) (hD : 1 ≤ D)
    (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)) :
    0 < subBlockLimit r n D k j := by
  rw [subBlockLimit_def]
  have hlog : 0 < log2 (n : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < n))
  have hd : 0 < delta n D (k.1 + 1) := delta_pos (by omega) hD _
  split_ifs <;> positivity

private lemma subBlockLimit_succ_eq {r n D : ℕ} (k : Fin (numBlocks n D))
    {j : Fin (numSubBlocks n)} (hj : 0 < j.1) :
    subBlockLimit r n D k j =
      subBlockLimit r n D k ⟨j.1 - 1, by omega⟩ / (4 * log2 (n : ℝ)) := by
  rw [subBlockLimit_def, subBlockLimit_def]
  have hpow : (4 * log2 (n : ℝ)) ^ j.1 = (4 * log2 (n : ℝ)) ^ (j.1 - 1) * (4 * log2 (n : ℝ)) := by
    conv_lhs => rw [show j.1 = (j.1 - 1) + 1 by omega, pow_succ]
  rw [hpow]; ring

private lemma rpow_D_neg_sub_one_eq {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (k : ℕ) :
    (n : ℝ) ^ ((D : ℝ) ^ (-(k : ℤ)) - 1) = (delta n D (k + 1)) ^ D / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  rw [delta_of_ne_zero (Nat.succ_ne_zero k), ← Real.rpow_natCast,
    ← Real.rpow_mul hn_pos.le, Real.rpow_sub hn_pos, Real.rpow_one]
  congr 2
  rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub_one₀ hD_ne,
    mul_assoc, inv_mul_cancel₀ hD_ne, mul_one]

private lemma three_mul_le_three_pow {D : ℕ} (hD : 2 ≤ D) : 3 * D ≤ 3 ^ D := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

private lemma subBlockLimit_last_lt_one {r n D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D)
    (hn4 : 4 ≤ n) (hn_big : 16 * r * D < n) (k : Fin (numBlocks n D)) :
    subBlockLimit r n D k ⟨numSubBlocks n - 1, by have := two_le_numSubBlocks n; omega⟩ < 1 := by
  rw [subBlockLimit_def]
  set m := numSubBlocks n - 1
  have hlog2 : (2 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 2) (by omega)
  have hnum_le : (if k.1 + 1 < numBlocks n D then
      (r : ℝ) * (n : ℝ) * (D : ℝ) / delta n D (k.1 + 1) else (n : ℝ)) ≤
      (r : ℝ) * (D : ℝ) * (n : ℝ) := by
    split_ifs
    · exact (div_le_self (by positivity)
        (one_le_delta (n := n) (D := D) (by omega) (by omega) (k.1 + 1))).trans_eq (by ring)
    · have hrD : (1 : ℝ) ≤ (r : ℝ) * (D : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ r * D)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  have hm_gt : log2 (n : ℝ) - 2 < (m : ℝ) := by
    have hm2 := two_le_numSubBlocks n
    have hcast : (m : ℝ) = (numSubBlocks n : ℝ) - 1 := by
      dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [log2_sub_one_lt_numSubBlocks n]
  have hpow_ge : (n : ℝ) ^ 2 / 16 ≤ (4 * log2 (n : ℝ)) ^ m := by
    have h2log : (2 : ℝ) ^ (log2 (n : ℝ)) = (n : ℝ) := by
      rw [log2_def]; exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have h4log : (4 : ℝ) ^ (log2 (n : ℝ)) = (n : ℝ) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), h2log]; norm_num
    have h4sub : (4 : ℝ) ^ (log2 (n : ℝ) - 2) = (n : ℝ) ^ 2 / 16 := by
      rw [Real.rpow_sub (by norm_num), h4log]; norm_num
    calc
      (n : ℝ) ^ 2 / 16 = (4 : ℝ) ^ (log2 (n : ℝ) - 2) := h4sub.symm
      _ ≤ (4 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hm_gt)
      _ = (4 : ℝ) ^ m := Real.rpow_natCast 4 m
      _ ≤ (4 * log2 (n : ℝ)) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  rw [one_div_mul_eq_div, div_lt_one (by positivity)]
  have hlt_real : 16 * (r : ℝ) * (D : ℝ) < (n : ℝ) := by exact_mod_cast hn_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  nlinarith

/-- Shared candidate lower bound from `IsPseudorandom`: if `0 < c`, `c / (4 log₂ n) ≤ m`, and
`c < |W_{k, j}| / 16`, then strictly more than `c` vertices in `W_{k, j}` are candidates for some
member of a well-behaved family `ℬ` of size `m`. -/
private lemma card_cands_gt_of_isPseudorandom {r n D m : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D)
    (hn16 : 16 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)} (hpseudo : IsPseudorandom r n D Γ)
    {ℬ : Fin m → Finset (Finset (BlockVertex r n D))} (hWB : IsWellBehaved r n D ℬ)
    {k : Fin (numBlocks n D)} {j : Fin (numSubBlocks n)}
    (hWkj : (blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ)) ≤
      ((subBlockSet r n D k j).card : ℝ))
    {c : ℝ} (hc_pos : 0 < c) (hcm : c / (4 * log2 (n : ℝ)) ≤ (m : ℝ))
    (hc_br1 : c < (1 / 16 : ℝ) * ((subBlockSet r n D k j).card : ℝ)) :
    c < (((subBlockSet r n D k j).filter fun u => ∃ i : Fin m, ℬ i ⊆ link Γ u).card : ℝ) := by
  have hlog4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 4) (by omega)
  have hll_ge1 : (1 : ℝ) ≤ log2 (log2 (n : ℝ)) := one_le_log2_log2 hn16
  have hd_pos : 0 < delta n D (k.1 + 1) := delta_pos (by omega) (by omega) _
  have hW_lb : 50 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / (delta n D (k.1 + 1) * log2 (n : ℝ)) ≤
      ((subBlockSet r n D k j).card : ℝ) := by
    have h1 := (div_le_div_of_nonneg_right (le_blockSize r n D (k.1 + 1))
      (by linarith : 0 ≤ 2 * log2 (n : ℝ))).trans hWkj
    linarith [show 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) /
        (2 * log2 (n : ℝ)) =
      50 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / (delta n D (k.1 + 1) * log2 (n : ℝ)) by ring]
  have hbr2 : c < ((m : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
      (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) * ((subBlockSet r n D k j).card : ℝ) := by
    rw [rpow_D_neg_sub_one_eq (by omega) (by omega) k.1]
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hcm (by norm_num : (0 : ℝ) ≤ 4))
        (show 0 ≤ (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
          ((delta n D (k.1 + 1)) ^ D / (n : ℝ)) by positivity))
      hW_lb (by positivity) (by positivity)
    have hsimp : c / (4 * log2 (n : ℝ)) / 4 *
        ((log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
          ((delta n D (k.1 + 1)) ^ D / (n : ℝ))) *
        (50 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / (delta n D (k.1 + 1) * log2 (n : ℝ))) =
        c * ((50 / 16 : ℝ) * (3 : ℝ) ^ D * (r : ℝ) * (log2 (log2 (n : ℝ))) ^ D *
          (delta n D (k.1 + 1)) ^ (D - 1)) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hlog_ne : log2 (n : ℝ) ≠ 0 := by linarith
      have hd_pow : (delta n D (k.1 + 1)) ^ D =
          (delta n D (k.1 + 1)) ^ (D - 1) * delta n D (k.1 + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hd_pow]
      field_simp [hn_ne, hlog_ne, hd_pos.ne']
      ring
    have hprod : (1 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) * (log2 (log2 (n : ℝ))) ^ D *
        (delta n D (k.1 + 1)) ^ (D - 1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
            (by exact_mod_cast (by omega : 1 ≤ r)))
          (one_le_pow₀ hll_ge1))
        (one_le_pow₀ (one_le_delta (by omega) (by omega) _))
    rw [hsimp] at hmul
    have hreg : (m : ℝ) / 4 * ((log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
        ((delta n D (k.1 + 1)) ^ D / (n : ℝ))) * ((subBlockSet r n D k j).card : ℝ) =
        (m : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
          ((delta n D (k.1 + 1)) ^ D / (n : ℝ)) * ((subBlockSet r n D k j).card : ℝ) := by ring
    nlinarith
  have hmin : c < min (1 / 16 : ℝ)
      ((m : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
        (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) * ((subBlockSet r n D k j).card : ℝ) := by
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact lt_min hc_br1 hbr2
  exact hmin.trans_le (hpseudo m hm1 hmn ℬ hWB k j)

/-- Eventual analytic bounds needed by the deterministic embedding proof:
large sub-block sizes and `L_{k, j} + 1 ≤ |W_{k, j}| / 16` for all `k, j`. -/
private lemma eventually_embedding_bounds {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧ 16 * r * D < n ∧
      (∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
        (blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ)) ≤
          ((subBlockSet r n D k j).card : ℝ)) ∧
      (∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
        (2 * D * r + 32 : ℝ) ≤ ((subBlockSet r n D k j).card : ℝ)) ∧
      (∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
        subBlockLimit r n D k j + 1 ≤
          (1 / 16 : ℝ) * ((subBlockSet r n D k j).card : ℝ)) := by
  have hratio : ∀ᶠ n : ℕ in atTop,
      log2 (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / (2 * (D : ℝ) * (r : ℝ) + 32) := by
    have htend : Tendsto (fun n : ℕ => log2 (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
      have h0 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      have h1 := (h0.div_const (Real.log 2)).comp tendsto_natCast_atTop_atTop
      rw [zero_div] at h1
      exact h1.congr fun n => by simp [log2_eq_div, div_div, mul_comm]
    exact htend.eventually (ge_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (max 16 (16 * r * D + 1)), modelprops_b (r := r) hD,
    subBlockSet_card_ge_eventually hr hD, subBlockSet_zero_card_ge_eventually hr hD, hratio] with
      n hn ⟨hWN_lb, _⟩ hWkj hWk0 hrat
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnbig : 16 * r * D < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
  have hlog4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 4) (by omega)
  have hW_large : ∀ k j, (2 * D * r + 32 : ℝ) ≤ ((subBlockSet r n D k j).card : ℝ) := by
    intro k j
    have hsqrt_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hd_pos : 0 < delta n D (k.1 + 1) := delta_pos (by omega) (by omega) _
    have hd_le_sqrt : delta n D (k.1 + 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := delta_antitone (n := n) (D := D) (k₁ := 1) (k₂ := k.1 + 1)
        (by omega) (by omega) le_rfl (Nat.succ_pos k.1)
      rw [delta_of_ne_zero one_ne_zero, Nat.cast_one, zpow_neg_one] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_)
      rw [one_div]; exact inv_anti₀ (by norm_num) (show (2 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)
    have hn_sqrt : (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff hsqrt_pos.ne', ← Real.rpow_add (by positivity)]; norm_num
    have hbs : 100 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (blockSize r n D (k.1 + 1) : ℝ) := by
      have h3r : (1 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (by exact_mod_cast (by omega : 1 ≤ r))
      have hnum : 100 * (n : ℝ) ≤ 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      have hfrac := (div_le_div_of_nonneg_right hnum hsqrt_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hd_pos hd_le_sqrt)
      rw [mul_div_assoc, hn_sqrt] at hfrac
      exact hfrac.trans (le_blockSize r n D (k.1 + 1))
    have hinv : 2 * (D : ℝ) * (r : ℝ) + 32 ≤ (n : ℝ) ^ (1 / 2 : ℝ) / log2 (n : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      rw [div_le_div_iff₀ hsqrt_pos (by positivity), one_mul] at hrat; linarith
    have hstep : 50 * (2 * (D : ℝ) * (r : ℝ) + 32) ≤
        (blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ)) := by
      calc
        50 * (2 * (D : ℝ) * (r : ℝ) + 32) ≤ 50 * ((n : ℝ) ^ (1 / 2 : ℝ) / log2 (n : ℝ)) := by
          gcongr
        _ = 100 * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * log2 (n : ℝ)) := by ring
        _ ≤ (blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ)) := by gcongr
    have hnn : (0 : ℝ) ≤ 2 * (D : ℝ) * (r : ℝ) + 32 := by positivity
    have hkj := hWkj k j
    linarith
  have hL_bound : ∀ k j, subBlockLimit r n D k j + 1 ≤
      (1 / 16 : ℝ) * ((subBlockSet r n D k j).card : ℝ) := by
    intro k j
    have h3D : 3 * (D : ℝ) ≤ (3 : ℝ) ^ D := by exact_mod_cast three_mul_le_three_pow hD
    have hd_pos : 0 < delta n D (k.1 + 1) := delta_pos (by omega) (by omega) _
    have hd_le_n : delta n D (k.1 + 1) ≤ (n : ℝ) := by
      have h1 := delta_antitone (n := n) (D := D) (k₁ := 1) (k₂ := k.1 + 1)
        (by omega) (by omega) le_rfl (Nat.succ_pos k.1)
      rw [delta_of_ne_zero one_ne_zero, Nat.cast_one, zpow_neg_one] at h1
      have h2 : (n : ℝ) ^ ((D : ℝ)⁻¹) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
          (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ D)))
      rw [Real.rpow_one] at h2; exact h1.trans h2
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [show j = ⟨0, by have := two_le_numSubBlocks n; omega⟩ from Fin.ext hj0,
        subBlockLimit_def]
      simp only [pow_zero, div_one, one_mul]
      split_ifs with hlt
      · set X := (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1)
        have hX1 : 1 ≤ X := by
          rw [le_div_iff₀ hd_pos, one_mul]
          have h3r : (1 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
              (by exact_mod_cast (by omega : 1 ≤ r))
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
        have hL_le : (r : ℝ) * (n : ℝ) * (D : ℝ) / delta n D (k.1 + 1) ≤ X / 3 := by
          dsimp [X]; rw [div_div, div_le_div_iff₀ hd_pos (by positivity)]
          have hnn : (0 : ℝ) ≤ (r : ℝ) * (n : ℝ) * delta n D (k.1 + 1) := by positivity
          nlinarith
        have hW0 := hWk0 k
        have h49 : 49 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) = 49 * X := by
          dsimp [X]; ring
        linarith
      · have hkN : k.1 + 1 = numBlocks n D := by omega
        rw [card_subBlockSet_zero, hkN]
        have hdiv_nat : 50 * r * n ≤ blockSize r n D (numBlocks n D) / 2 :=
          (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
        have hdiv : 50 * (r : ℝ) * (n : ℝ) ≤
            ((blockSize r n D (numBlocks n D) / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
    · have hL0_le_bs : subBlockLimit r n D k ⟨0, by have := two_le_numSubBlocks n; omega⟩ ≤
          (blockSize r n D (k.1 + 1) : ℝ) / 100 := by
        rw [subBlockLimit_def]; simp only [pow_zero, div_one, one_mul]
        split_ifs with hlt
        · have hnum : (r : ℝ) * (n : ℝ) * (D : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) := by
            have hnn : (0 : ℝ) ≤ (r : ℝ) * (n : ℝ) := by positivity
            nlinarith
          have h1 := div_le_div_of_nonneg_right hnum hd_pos.le
          have h2 := le_blockSize r n D (k.1 + 1)
          linarith [show 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) / 100 =
            (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) by ring]
        · have hkN : k.1 + 1 = numBlocks n D := by omega
          rw [hkN]
          have hcast : 100 * (r : ℝ) * (n : ℝ) ≤ (blockSize r n D (numBlocks n D) : ℝ) := by
            exact_mod_cast hWN_lb
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      have hpow : 4 * log2 (n : ℝ) ≤ (4 * log2 (n : ℝ)) ^ j.1 := by
        conv_lhs => rw [← pow_one (4 * log2 (n : ℝ))]
        exact pow_le_pow_right₀ (by linarith) hjpos
      have hLj_le : subBlockLimit r n D k j ≤
          subBlockLimit r n D k ⟨0, by have := two_le_numSubBlocks n; omega⟩ /
            (4 * log2 (n : ℝ)) := by
        rw [subBlockLimit_def, subBlockLimit_def]
        simp only [pow_zero, div_one, one_mul, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (by split_ifs <;> positivity) (by linarith) hpow
      have h200 : subBlockLimit r n D k j ≤ ((subBlockSet r n D k j).card : ℝ) / 200 := by
        calc
          subBlockLimit r n D k j
              ≤ ((blockSize r n D (k.1 + 1) : ℝ) / 100) / (4 * log2 (n : ℝ)) :=
            hLj_le.trans (div_le_div_of_nonneg_right hL0_le_bs (by linarith))
          _ = ((blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ))) / 200 := by ring
          _ ≤ ((subBlockSet r n D k j).card : ℝ) / 200 :=
            div_le_div_of_nonneg_right (hWkj k j) (by norm_num)
      have h32 : (32 : ℝ) ≤ ((subBlockSet r n D k j).card : ℝ) := by
        have := hW_large k j
        have hnn : (0 : ℝ) ≤ 2 * (D : ℝ) * (r : ℝ) := by positivity
        linarith
      linarith
  exact ⟨hn16, hnbig, hWkj, hW_large, hL_bound⟩

/-! ### Main Deterministic Embedding Theorem (`main.tex:332-399`) -/

/-- `(WB2)` bound for any injective subfamily of embedded back-links from a valid partial
embedding `ψ`: each vertex `u ∈ W_k` belongs to at most `Δ_{k-1}` embedded back-links. -/
private lemma card_filter_mem_linkVertices_le_delta {r n D t m : ℕ} {V : Type*} [DecidableEq V]
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hD : 1 ≤ D) {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)}
    (hord : IsDegenerateOrdering H D ord) {ht : t ≤ n}
    {ψ : Fin t → BlockVertex r n D} (hspec : PartialEmbedSpec H ord Γ ht ψ)
    {f : Fin m → Fin t} (hf : Function.Injective f)
    (k : Fin (numBlocks n D)) (u : BlockVertex r n D) (hu : u.1 = k) :
    ((univ.filter fun a : Fin m =>
      u ∈ linkVertices (embeddedBackLink H ord ψ
        ⟨(f a).1, lt_of_lt_of_le (f a).2 ht⟩ (le_of_lt (f a).2))).card : ℝ) ≤
      delta n D k.1 := by
  classical
  let ℬ : Fin m → Finset (Finset (BlockVertex r n D)) := fun a =>
    embeddedBackLink H ord ψ ⟨(f a).1, lt_of_lt_of_le (f a).2 ht⟩ (le_of_lt (f a).2)
  change ((univ.filter fun a : Fin m => u ∈ linkVertices (ℬ a)).card : ℝ) ≤ delta n D k.1
  by_cases him : u ∈ (univ : Finset (Fin t)).image ψ
  · rcases mem_image.mp him with ⟨s₀, _, hs₀⟩
    let v₀ : V := ord ⟨s₀.1, lt_of_lt_of_le s₀.2 ht⟩
    have hk_eq : k = targetBlock r n D H v₀ := hu.symm.trans (hs₀ ▸ hspec.block s₀)
    have hdeg_le : H.degree v₀ ≤ D * n := by
      rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
      exact (card_le_card (filter_subset _ _)).trans
        (card_edges_le_of_isDegenerateOrdering hr hord)
    have hdeg_delta : (H.degree v₀ : ℝ) ≤ delta n D k.1 := by
      rw [hk_eq]; exact degree_le_delta_targetBlock hdeg_le
    have hcard_le : (univ.filter fun a : Fin m => u ∈ linkVertices (ℬ a)).card ≤ H.degree v₀ := by
      rw [TauCeti.UniformHypergraph.degree_def]
      have hex : ∀ a ∈ univ.filter (fun a : Fin m => u ∈ linkVertices (ℬ a)),
          ∃ b ∈ backLink H ord ⟨(f a).1, lt_of_lt_of_le (f a).2 ht⟩, v₀ ∈ b := by
        intro a ha
        rcases mem_linkVertices_iff.mp (mem_filter.mp ha).2 with ⟨c, hc, huc⟩
        rcases mem_image.mp hc with ⟨⟨b, hb⟩, _, rfl⟩
        rcases mem_image.mp huc with ⟨⟨v, hv⟩, _, hvEq⟩
        have hsEq : (ord.symm v).1 = s₀.1 := congrArg Fin.val (hspec.inj (hvEq.trans hs₀.symm))
        have hv_eq : v = v₀ := by
          have : ord.symm v = ⟨s₀.1, lt_of_lt_of_le s₀.2 ht⟩ := Fin.ext hsEq
          simpa [v₀] using congrArg ord this
        exact ⟨b, hb, hv_eq ▸ hv⟩
      let g : Fin m → Finset V := fun a =>
        if ha : a ∈ univ.filter (fun a : Fin m => u ∈ linkVertices (ℬ a)) then
          insert (ord ⟨(f a).1, lt_of_lt_of_le (f a).2 ht⟩) (hex a ha).choose
        else ∅
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro a ha
        rw [mem_coe] at ha ⊢
        rw [TauCeti.UniformHypergraph.mem_incEdges_iff]
        dsimp [g]; simp only [ha, ↓reduceDIte]
        have hb := (hex a ha).choose_spec
        exact ⟨(mem_link_iff.mp (mem_backLink_iff.mp hb.1).1).2, mem_insert_of_mem hb.2⟩
      · intro a₁ ha₁ a₂ ha₂ hEq
        rw [mem_coe] at ha₁ ha₂
        dsimp [g] at hEq; simp only [ha₁, ha₂, ↓reduceDIte] at hEq
        have hb₁ := (hex a₁ ha₁).choose_spec.1
        have hb₂ := (hex a₂ ha₂).choose_spec.1
        set i₁ : Fin n := ⟨(f a₁).1, lt_of_lt_of_le (f a₁).2 ht⟩
        set i₂ : Fin n := ⟨(f a₂).1, lt_of_lt_of_le (f a₂).2 ht⟩
        have hle12 : i₁ ≤ i₂ := by
          have hmem : ord i₁ ∈ insert (ord i₂) (hex a₂ ha₂).choose :=
            hEq ▸ mem_insert_self (ord i₁) _
          rcases mem_insert.mp hmem with heq | hmem'
          · exact le_of_eq (ord.injective heq)
          · simpa using le_of_lt ((mem_backLink_iff.mp hb₂).2 (ord i₁) hmem')
        have hle21 : i₂ ≤ i₁ := by
          have hmem : ord i₂ ∈ insert (ord i₁) (hex a₁ ha₁).choose :=
            hEq.symm ▸ mem_insert_self (ord i₂) _
          rcases mem_insert.mp hmem with heq | hmem'
          · exact le_of_eq (ord.injective heq)
          · simpa using le_of_lt ((mem_backLink_iff.mp hb₁).2 (ord i₂) hmem')
        exact hf (Fin.ext (congrArg Fin.val (le_antisymm hle12 hle21)))
    exact (Nat.cast_le.mpr hcard_le).trans hdeg_delta
  · have hempty : (univ.filter fun a : Fin m => u ∈ linkVertices (ℬ a)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro a ha
      rcases mem_linkVertices_iff.mp (mem_filter.mp ha).2 with ⟨c, hc, huc⟩
      rcases mem_image.mp hc with ⟨⟨b, hb⟩, _, rfl⟩
      rcases mem_image.mp huc with ⟨⟨v, hv⟩, _, hvEq⟩
      exact him (mem_image.mpr ⟨_, mem_univ _, hvEq⟩)
    rw [hempty, card_empty, Nat.cast_zero]
    exact le_of_lt (delta_pos hn hD _)

/-- Inductive sub-block occupancy bound (`main.tex:355-398`): for every `t ≤ n`, whenever
`embeddingStrategy H ord Γ t ht = some ψ`, every sub-block contains at most `subBlockLimit`
embedded vertices. -/
private lemma card_im_inter_subBlock_le {r n D : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hD : 2 ≤ D) (hcardV : Fintype.card V = n) (hn16 : 16 ≤ n)
    (hWkj : ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
      (blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ)) ≤
        ((subBlockSet r n D k j).card : ℝ))
    (hL_bound : ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
      subBlockLimit r n D k j + 1 ≤ (1 / 16 : ℝ) * ((subBlockSet r n D k j).card : ℝ))
    {H : TauCeti.UniformHypergraph r V} {ord : Fin n ≃ V}
    (hord : IsDegenerateOrdering H D ord)
    {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)}
    (hpseudo : IsPseudorandom r n D Γ) :
    ∀ (t : ℕ) (ht : t ≤ n) (ψ : Fin t → BlockVertex r n D),
      embeddingStrategy H ord Γ t ht = some ψ →
      ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
        (((univ.image ψ) ∩ subBlockSet r n D k j).card : ℝ) ≤ subBlockLimit r n D k j := by
  intro t
  induction t with
  | zero =>
    intro ht ψ hsome k j
    cases hsome
    simp only [Finset.univ_eq_empty, image_empty, empty_inter, card_empty, Nat.cast_zero]
    exact le_of_lt (subBlockLimit_pos (by omega) (by omega) (by omega) k j)
  | succ t ih =>
    intro ht ψ' hsome k' j'
    have hspec' := partialEmbedSpec_of_some (t + 1) ht ψ' hsome
    unfold embeddingStrategy at hsome
    cases hprev : embeddingStrategy H ord Γ t (Nat.le_of_succ_le ht) with
    | none => simp [hprev] at hsome
    | some ψ =>
      simp only [hprev] at hsome
      have hIH := ih (Nat.le_of_succ_le ht) ψ hprev
      rcases embeddingStep_some_spec hsome with ⟨u₀, hψ'_eq, _, _, _⟩
      by_contra hgt
      push Not at hgt
      have him_eq : (univ : Finset (Fin (t + 1))).image ψ' =
          insert u₀ ((univ : Finset (Fin t)).image ψ) := by
        rw [hψ'_eq]
        ext w
        simp only [mem_image, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨a, rfl⟩
          exact Fin.lastCases (Or.inl (by simp [Fin.snoc_last]))
            (fun a' => Or.inr ⟨a', by simp [Fin.snoc_castSucc]⟩) a
        · rintro (rfl | ⟨a, rfl⟩)
          · exact ⟨Fin.last t, by simp [Fin.snoc_last]⟩
          · exact ⟨a.castSucc, by simp [Fin.snoc_castSucc]⟩
      have hu₀_in : u₀ ∈ subBlockSet r n D k' j' := by
        by_contra hnot
        have hinter : (univ.image ψ') ∩ subBlockSet r n D k' j' =
            (univ.image ψ) ∩ subBlockSet r n D k' j' := by
          rw [him_eq]; ext w; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hw, hs⟩ => ⟨hw.resolve_left fun hEq => hnot (hEq ▸ hs), hs⟩,
            fun ⟨hw, hs⟩ => ⟨Or.inr hw, hs⟩⟩
        linarith [hIH k' j', congrArg (fun s : Finset (BlockVertex r n D) => (s.card : ℝ)) hinter]
      let S := (univ : Finset (Fin (t + 1))).filter fun s => ψ' s ∈ subBlockSet r n D k' j'
      have hScard : S.card = ((univ.image ψ') ∩ subBlockSet r n D k' j').card := by
        have h1 : (univ.image ψ') ∩ subBlockSet r n D k' j' = S.image ψ' := by
          ext w
          simp only [mem_inter, mem_image, mem_univ, true_and, S, mem_filter]
          constructor
          · rintro ⟨⟨s, rfl⟩, hs⟩; exact ⟨s, hs, rfl⟩
          · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, rfl⟩, hs⟩
        rw [h1, card_image_of_injective _ hspec'.inj]
      rcases Nat.eq_zero_or_pos j'.1 with hj0 | hjpos
      · rw [subBlockLimit_def, hj0] at hgt
        simp only [pow_zero, div_one, one_mul] at hgt
        split_ifs at hgt with hlt
        · let U := S.image fun s => ord ⟨s.1, lt_of_lt_of_le s.2 ht⟩
          have hcard_eq : S.card = U.card := by
            rw [card_image_of_injective]
            intro s₁ s₂ hEq
            exact Fin.ext (congrArg (fun x : Fin n => x.1) (ord.injective hEq))
          have hdeg : H.IsDegenerate D := isDegenerate_of_isDegenerateOrdering hord
          have hU_deg : ∀ v ∈ U, delta n D (k'.1 + 1) < (H.degree v : ℝ) := by
            intro v hv
            rcases mem_image.mp hv with ⟨s, hs, rfl⟩
            have hblk : targetBlock r n D H (ord ⟨s.1, lt_of_lt_of_le s.2 ht⟩) = k' :=
              (hspec'.block s).symm.trans (mem_subBlockSet_iff.mp (mem_filter.mp hs).2).1
            rw [← hblk] at hlt ⊢; exact delta_lt_degree_of_targetBlock_lt hlt
          have hobs := card_filter_gt_degree_le (by omega : 1 ≤ r) hdeg
            (delta_pos (by omega) (by omega) (k'.1 + 1)) hU_deg
          rw [hcardV, ← hcard_eq, hScard] at hobs
          linarith [show (r : ℝ) * (D : ℝ) * (n : ℝ) / delta n D (k'.1 + 1) =
            (r : ℝ) * (n : ℝ) * (D : ℝ) / delta n D (k'.1 + 1) by ring]
        · have hcard : ((univ.image ψ') ∩ subBlockSet r n D k' j').card ≤ n :=
            (card_le_card inter_subset_left).trans ((card_image_le.trans (by simp)).trans ht)
          have : (((univ.image ψ') ∩ subBlockSet r n D k' j').card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast hcard
          linarith
      · set jprev : Fin (numSubBlocks n) := ⟨j'.1 - 1, by omega⟩
        have hjprev_ne : jprev ≠ j' := by
          intro hEq; have := congrArg Fin.val hEq; dsimp [jprev] at this; omega
        have hprev_cap : (((univ.image ψ') ∩ subBlockSet r n D k' jprev).card : ℝ) ≤
            subBlockLimit r n D k' jprev := by
          have hu₀_not : u₀ ∉ subBlockSet r n D k' jprev :=
            Finset.disjoint_left.mp (disjoint_subBlockSet hjprev_ne.symm) hu₀_in
          have hinter : (univ.image ψ') ∩ subBlockSet r n D k' jprev =
              (univ.image ψ) ∩ subBlockSet r n D k' jprev := by
            rw [him_eq]; ext w; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨hw, hs⟩ => ⟨hw.resolve_left fun hEq => hu₀_not (hEq ▸ hs), hs⟩,
              fun ⟨hw, hs⟩ => ⟨Or.inr hw, hs⟩⟩
          rw [hinter]; exact hIH k' jprev
        have hm_pos : 1 ≤ S.card := by
          have hLpos := subBlockLimit_pos (by omega : 1 ≤ r) (by omega) (by omega) k' j'
          have hgt' : (0 : ℝ) < (S.card : ℝ) := by rw [hScard]; linarith
          exact_mod_cast (by exact_mod_cast hgt' : 0 < S.card)
        have hm_le : S.card ≤ n := (card_filter_le _ _).trans (by simpa using ht)
        let eS : Fin S.card ≃ S := S.equivFin.symm
        let f : Fin S.card → Fin (t + 1) := fun a => (eS a).1
        have hf_inj : Function.Injective f := fun a₁ a₂ hEq =>
          eS.injective (Subtype.ext hEq)
        let ℬ : Fin S.card → Finset (Finset (BlockVertex r n D)) := fun a =>
          embeddedBackLink H ord ψ' ⟨(f a).1, lt_of_lt_of_le (f a).2 ht⟩ (le_of_lt (f a).2)
        have hWB : IsWellBehaved r n D ℬ := by
          rw [isWellBehaved_def]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro a c hc
            exact card_of_mem_embeddedBackLink hspec'.inj hc
          · intro a
            have hord_a := (isDegenerateOrdering_def H D ord ▸ hord)
              ⟨(f a).1, lt_of_lt_of_le (f a).2 ht⟩
            exact card_image_le.trans (by rw [card_attach]; exact hord_a)
          · intro k u hu
            exact card_filter_mem_linkVertices_le_delta (by omega) (by omega) (by omega)
              hord hspec' hf_inj k u hu
          · intro k j
            have hsub_fam : familyVertices ℬ ⊆ (univ : Finset (Fin t)).image ψ := by
              intro w hw
              rcases mem_familyVertices_iff.mp hw with ⟨a, ha⟩
              rcases mem_linkVertices_iff.mp ha with ⟨c, hc, hwc⟩
              rcases mem_image.mp hc with ⟨⟨b, hb⟩, _, rfl⟩
              rcases mem_image.mp hwc with ⟨⟨v, hv⟩, _, rfl⟩
              have hv_lt : (ord.symm v).1 < t :=
                Nat.lt_of_lt_of_le ((mem_backLink_iff.mp hb).2 v hv) (Nat.lt_succ_iff.mp (f a).2)
              refine mem_image.mpr ⟨⟨(ord.symm v).1, hv_lt⟩, mem_univ _, ?_⟩
              rw [hψ'_eq]
              exact (Fin.snoc_castSucc (α := fun _ => BlockVertex r n D) u₀ ψ ⟨_, hv_lt⟩).symm
            have hinter_sub : familyVertices ℬ ∩ subBlockSet r n D k j ⊆
                (univ.image ψ) ∩ subBlockSet r n D k j := fun w hw =>
              mem_inter.mpr ⟨hsub_fam (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩
            have hle1 : ((familyVertices ℬ ∩ subBlockSet r n D k j).card : ℝ) ≤
                subBlockLimit r n D k j :=
              (Nat.cast_le.mpr (card_le_card hinter_sub)).trans (hIH k j)
            have hle2 := hL_bound k j
            have hnn : (0 : ℝ) ≤ ((subBlockSet r n D k j).card : ℝ) := Nat.cast_nonneg _
            linarith
        have hcm : subBlockLimit r n D k' jprev / (4 * log2 (n : ℝ)) ≤ (S.card : ℝ) := by
          rw [← subBlockLimit_succ_eq k' hjpos, hScard]; exact le_of_lt hgt
        have hlt_cands := card_cands_gt_of_isPseudorandom hr hD hn16 hm_pos hm_le hpseudo hWB
          (hWkj k' jprev) (subBlockLimit_pos (by omega) (by omega) (by omega) k' jprev) hcm
          (by linarith [hL_bound k' jprev])
        have hcard_lt : ((univ.image ψ') ∩ subBlockSet r n D k' jprev).card <
            ((subBlockSet r n D k' jprev).filter fun u => ∃ a : Fin S.card, ℬ a ⊆ link Γ u).card :=
          by exact_mod_cast hprev_cap.trans_lt hlt_cands
        have hex_u : ∃ u ∈ (subBlockSet r n D k' jprev).filter
            (fun u => ∃ a : Fin S.card, ℬ a ⊆ link Γ u),
            u ∉ (univ.image ψ') ∩ subBlockSet r n D k' jprev := by
          by_contra hall; push Not at hall
          exact absurd (card_le_card hall) (not_le_of_gt hcard_lt)
        rcases hex_u with ⟨u, hu_filt, hu_not_inter⟩
        rcases mem_filter.mp hu_filt with ⟨hu_sub, a, ha_cand⟩
        have hu_not_im : u ∉ univ.image ψ' := fun h =>
          hu_not_inter (mem_inter.mpr ⟨h, hu_sub⟩)
        have hfa_mem := mem_subBlockSet_iff.mp (mem_filter.mp (eS a).2).2
        have hblk : targetBlock r n D H (ord ⟨(f a).1, lt_of_lt_of_le (f a).2 ht⟩) = k' :=
          (hspec'.block (f a)).symm.trans hfa_mem.1
        have hjlt : jprev < subBlockIdx r n D (ψ' (f a)) := by
          rw [hfa_mem.2]; change j'.1 - 1 < j'.1; omega
        exact hu_not_im (hspec'.minSub (f a) jprev hjlt u (hblk ▸ hu_sub) ha_cand)

/-- Deterministic embedding theorem (`main.tex:332-399`): for `D, r ≥ 2` and sufficiently large `n`,
every `r`-uniform hypergraph `Γ` on `BlockVertex r n D` satisfying `IsPseudorandom r n D Γ` is
universal for `DegenerateClass r n D`. -/
theorem isUniversalFor_of_isPseudorandom {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Γ : TauCeti.UniformHypergraph r (BlockVertex r n D),
        IsPseudorandom r n D Γ → IsUniversalFor (DegenerateClass r n D) Γ := by
  filter_upwards [eventually_embedding_bounds hr hD] with
    n ⟨hn16, hnbig, hWkj, hW_large, hL_bound⟩
  intro Γ hpseudo
  rw [isUniversalFor_def]
  intro H hH
  rw [mem_degenerateClass_iff] at hH
  rcases isDegenerate_iff_exists_backLink_ordering_fin.mp hH with ⟨ord, hord⟩
  cases hres : embeddingStrategy H ord Γ n le_rfl with
  | some ψ => exact embeds_of_embeddingStrategy_some (by omega) hres
  | none =>
    exfalso
    have hex_fail : ∃ t : ℕ, ∃ ht : t ≤ n, embeddingStrategy H ord Γ t ht = none :=
      ⟨n, le_rfl, hres⟩
    have hfail_spec := @Nat.find_spec _ (Classical.decPred _) hex_fail
    have hfail_min := fun {m} hm => @Nat.find_min _ (Classical.decPred _) hex_fail m hm
    generalize ht_fail_eq : @Nat.find _ (Classical.decPred _) hex_fail = t_fail
        at hfail_spec hfail_min
    rcases hfail_spec with ⟨ht_le, ht_none⟩
    cases t_fail with
    | zero => simp [embeddingStrategy] at ht_none
    | succ t =>
      have ht_lt : t < n := by omega
      have hprev_ne : embeddingStrategy H ord Γ t (le_of_lt ht_lt) ≠ none := fun hnone =>
        hfail_min (Nat.lt_succ_self t) ⟨le_of_lt ht_lt, hnone⟩
      cases hprev : embeddingStrategy H ord Γ t (le_of_lt ht_lt) with
      | none => exact hprev_ne hprev
      | some ψ =>
        have hstep_none : embeddingStep H ord Γ ht_lt ψ = none := by
          unfold embeddingStrategy at ht_none
          simpa [hprev] using ht_none
        have hspec := partialEmbedSpec_of_some t (le_of_lt ht_lt) ψ hprev
        have hcap := card_im_inter_subBlock_le hr hD (Fintype.card_fin n) hn16 hWkj hL_bound
          hord hpseudo t (le_of_lt ht_lt) ψ hprev
        set kstar := targetBlock r n D H (ord ⟨t, ht_lt⟩)
        set jlast : Fin (numSubBlocks n) :=
          ⟨numSubBlocks n - 1, by have := two_le_numSubBlocks n; omega⟩
        let B := embeddedBackLink H ord ψ ⟨t, ht_lt⟩ le_rfl
        let ℬ : Fin 1 → Finset (Finset (BlockVertex r n D)) := fun _ => B
        have hB_card : B.card ≤ D :=
          card_image_le.trans (by
            rw [card_attach]; exact (isDegenerateOrdering_def H D ord ▸ hord) _)
        have hWB : IsWellBehaved r n D ℬ := by
          rw [isWellBehaved_def]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro _ c hc; exact card_of_mem_embeddedBackLink hspec.inj hc
          · intro _; exact hB_card
          · intro k u _
            have h1 : ((univ.filter fun i : Fin 1 => u ∈ linkVertices (ℬ i)).card : ℝ) ≤ 1 := by
              exact_mod_cast (card_filter_le _ _).trans (by simp)
            exact h1.trans (one_le_delta (by omega) (by omega) k.1)
          · intro k j
            have hcard_v : (familyVertices ℬ).card ≤ D * r := by
              have hfam : familyVertices ℬ = linkVertices B := by ext w; simp [ℬ]
              rw [hfam, linkVertices_def]
              refine card_biUnion_le.trans ?_
              calc
                ∑ b ∈ B, b.card ≤ ∑ _b ∈ B, r := by
                  refine sum_le_sum fun c hc => ?_
                  have := card_of_mem_embeddedBackLink hspec.inj hc
                  omega
                _ = B.card * r := by rw [sum_const, smul_eq_mul]
                _ ≤ D * r := Nat.mul_le_mul_right r hB_card
            have h1 : ((familyVertices ℬ ∩ subBlockSet r n D k j).card : ℝ) ≤
                (D : ℝ) * (r : ℝ) := by
              exact_mod_cast (card_le_card inter_subset_left).trans hcard_v
            linarith [hW_large k j]
        have hlog4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 4) (by omega)
        have hcands_gt := card_cands_gt_of_isPseudorandom hr hD hn16 le_rfl (by omega) hpseudo hWB
          (hWkj kstar jlast) zero_lt_one
          (by rw [Nat.cast_one]; exact (div_le_one (by linarith)).mpr (by linarith))
          (by
            have := hW_large kstar jlast
            have hnn : (0 : ℝ) ≤ 2 * (D : ℝ) * (r : ℝ) := by positivity
            linarith)
        have hcap_lt : (((univ.image ψ) ∩ subBlockSet r n D kstar jlast).card : ℝ) < 1 :=
          (hcap kstar jlast).trans_lt (subBlockLimit_last_lt_one hr hD (by omega) hnbig kstar)
        have hcard_lt : ((univ.image ψ) ∩ subBlockSet r n D kstar jlast).card <
            ((subBlockSet r n D kstar jlast).filter fun u => ∃ i : Fin 1, ℬ i ⊆ link Γ u).card :=
          by exact_mod_cast hcap_lt.trans hcands_gt
        have hex_u : ∃ u ∈ (subBlockSet r n D kstar jlast).filter
            (fun u => ∃ i : Fin 1, ℬ i ⊆ link Γ u),
            u ∉ (univ.image ψ) ∩ subBlockSet r n D kstar jlast := by
          by_contra hall; push Not at hall
          exact absurd (card_le_card hall) (not_le_of_gt hcard_lt)
        rcases hex_u with ⟨u, hu_filt, hu_not⟩
        rcases mem_filter.mp hu_filt with ⟨hu_sub, _, hcand⟩
        exact hu_not
          (mem_inter.mpr ⟨embeddingStep_none_spec hstep_none jlast u hu_sub hcand, hu_sub⟩)

end Papers.arxiv_2511_23341
