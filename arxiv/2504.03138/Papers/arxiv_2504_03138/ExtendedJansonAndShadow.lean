module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03138.ShadowDefs
public import PaperLib.Probability.Combinatorics.SetBernoulli.HeterogeneousJanson
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extended Janson Inequality and the $k$-Shadow Homomorphism Upper Bound

This module formalizes Section 4 (`section:shadow homomorphic`, L271–L327) and Theorem 1.5
(`theorem:shadow-homomorphic`) of He and Nie (`arXiv:2504.03138` / `arXiv:2504.03138v1`,
*Generalized Erdős–Rogers problems for hypergraphs*):

- **Theorem 4.1 (repaired Extended Janson)** & **missing-`1/2` counterexample**:
  `extended_janson_inequality`, `exists_extended_janson_without_half_counterexample`.
- **Random $k$-shadow gluing hypergraph** (`LocalChoice`, `ShadowSample`, `randomShadowHypergraph`)
  and deterministic $G$-freeness (`not_embeds_randomShadowHypergraph`).
- **Claim 4.2**: `transversal_shadow_avoidance_prob_le` via finite pushforward to
  `ProbabilityTheory.bernoulliProdMeasure` and `extended_janson_inequality`.
- **Theorem 1.5**: `erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic`.

## Main declarations

- `Papers.arxiv_2504_03138.extended_janson_inequality`
- `Papers.arxiv_2504_03138.exists_extended_janson_without_half_counterexample`
- `Papers.arxiv_2504_03138.LocalChoice`, `Papers.arxiv_2504_03138.ShadowSample`,
  `Papers.arxiv_2504_03138.randomShadowHypergraph`,
  `Papers.arxiv_2504_03138.not_embeds_randomShadowHypergraph`,
  `Papers.arxiv_2504_03138.shadowAvoidanceProb`
- `Papers.arxiv_2504_03138.transversal_shadow_avoidance_prob_le`
- `Papers.arxiv_2504_03138.erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic`

## Source correspondence

- `main.tex`:
  - Theorem 4.1 (`theorem:Extended Janson`, L277–L290): `extended_janson_inequality`,
    `exists_extended_janson_without_half_counterexample`.
  - Claim 4.2 (`claim:F-free`, L296–L320): `transversal_shadow_avoidance_prob_le`.
  - Theorem 1.5 (`theorem:shadow-homomorphic`, L175–L180, L292–L327):
    `erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic`.

## Formalization Notes

- Theorem 4.1 (`main.tex:288`) omits `1/2` in the exponent, writing $\exp(-\mu^2/\Delta)$ instead
  of $\exp(-\mu^2/(2\Delta))$ (`main.tex:317` already writes $\exp(-\mu^2/(2\Delta))$).
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

/-- Repaired heterogeneous Janson lower-tail inequality (Alon–Spencer):
if `0 < Δ` and `μ ≤ Δ`, the probability that none of `{ω | ∀ x ∈ B i, ω x = true}` (`i ∈ s`)
occurs is at most `Real.exp (-μ ^ 2 / (2 * Δ))`. -/
theorem extended_janson_inequality {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι)
    (hΔ_pos : 0 < ProbabilityTheory.prodJansonDelta p s B)
    (hμ_le : ProbabilityTheory.prodJansonMean p s B ≤ ProbabilityTheory.prodJansonDelta p s B) :
    (ProbabilityTheory.bernoulliProdMeasure p).real
        (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) ≤
      Real.exp (-(ProbabilityTheory.prodJansonMean p s B) ^ 2 /
        (2 * ProbabilityTheory.prodJansonDelta p s B)) :=
  ProbabilityTheory.prodJanson_exp_sq_div_two_delta_le p s B hΔ_pos hμ_le

/-- Explicit counterexample showing that the factor of `1/2` in the exponent of
`extended_janson_inequality` cannot be dropped (even when `μ ≤ Δ` and `0 < Δ`). -/
theorem exists_extended_janson_without_half_counterexample :
    ∃ (p : Fin 4 → unitInterval) (B : Fin 3 → Finset (Fin 4)),
      ProbabilityTheory.prodJansonMean p Finset.univ B ≤
        ProbabilityTheory.prodJansonDelta p Finset.univ B ∧
      0 < ProbabilityTheory.prodJansonDelta p Finset.univ B ∧
      Real.exp (-(ProbabilityTheory.prodJansonMean p Finset.univ B) ^ 2 /
        ProbabilityTheory.prodJansonDelta p Finset.univ B) <
        (ProbabilityTheory.bernoulliProdMeasure p).real
          (⋂ i : Fin 3, {ω : Fin 4 → Bool | ∀ x ∈ B i, ω x = true}ᶜ) := by
  obtain ⟨p, B, _, hΔ, hle, hlt⟩ :=
    ProbabilityTheory.exists_nontrivial_heterogeneous_prodJanson_counterexample
  exact ⟨p, B, hle, by linarith, hlt⟩

/-- Local choice at a `k`-subset `S` of `Fin n`: a target `k`-set `T ∈ (shadowK k F).edges`
together with a bijection `↥S ≃ ↥T`. -/
abbrev LocalChoice {r n : ℕ} {U_F : Type*} (k : ℕ) (F : UniformHypergraph r U_F)
    (S : Finset (Fin n)) : Type _ := (T : ↥(shadowK k F).edges) × (↥S ≃ ↥T.1)

/-- Sample space of independent local choices `LocalChoice k F S` over all `k`-subsets of `Fin n`.
-/
abbrev ShadowSample (k n : ℕ) {r : ℕ} {U_F : Type*} (F : UniformHypergraph r U_F) : Type _ :=
  ∀ S : ↥((Finset.univ : Finset (Fin n)).powersetCard k), LocalChoice k F S.1

/-- The random $r$-uniform hypergraph on `Fin n` determined by `ω : ShadowSample k n F`: an
`r`-subset `X` is an edge iff there exist `e ∈ F.edges` and `g : ↥X ≃ ↥e` compatible with `ω` on
every `k`-subset `S ⊆ X`. -/
noncomputable def randomShadowHypergraph {r k n : ℕ} {U_F : Type*}
    {F : UniformHypergraph r U_F} (ω : ShadowSample k n F) : UniformHypergraph r (Fin n) where
  edges := by
    classical
    exact ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun X : Finset (Fin n) ↦
      ∃ e ∈ F.edges, ∃ g : ↥X ≃ ↥e, ∀ (S : Finset (Fin n)) (hSX : S ⊆ X) (hSk : #S = k),
        let c := ω ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩⟩
        ∀ x : ↥S, (c.2 x).1 = (g ⟨x.1, hSX x.2⟩).1
  edge_card _ hX := by classical exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2

/-- Edge membership characterization for `randomShadowHypergraph ω`. -/
@[simp]
theorem mem_edges_randomShadowHypergraph_iff {r k n : ℕ} {U_F : Type*}
    {F : UniformHypergraph r U_F} {ω : ShadowSample k n F} {X : Finset (Fin n)} :
    X ∈ (randomShadowHypergraph ω).edges ↔ #X = r ∧ ∃ e ∈ F.edges, ∃ g : ↥X ≃ ↥e,
      ∀ (S : Finset (Fin n)) (hSX : S ⊆ X) (hSk : #S = k),
        let c := ω ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩⟩
        ∀ x : ↥S, (c.2 x).1 = (g ⟨x.1, hSX x.2⟩).1 := by
  classical
  have h1 : X ∈ (randomShadowHypergraph ω).edges ↔
      X ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun X : Finset (Fin n) ↦
        ∃ e ∈ F.edges, ∃ g : ↥X ≃ ↥e, ∀ (S : Finset (Fin n)) (hSX : S ⊆ X) (hSk : #S = k),
          let c := ω ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩⟩
          ∀ x : ↥S, (c.2 x).1 = (g ⟨x.1, hSX x.2⟩).1 := Iff.rfl
  rw [h1, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨_, hXr⟩, h⟩ ↦ ⟨hXr, h⟩, fun ⟨hXr, h⟩ ↦ ⟨⟨Finset.subset_univ X, hXr⟩, h⟩⟩

private noncomputable def finsetImageEquivOfInjective {α β : Type*} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : Finset α) : ↥s ≃ ↥(s.image f) :=
  Equiv.ofBijective (fun x ↦ ⟨f x.1, Finset.mem_image_of_mem f x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun y ↦ by
      rcases Finset.mem_image.mp y.2 with ⟨x, hx, hfx⟩; exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩

/-- Whenever `G` is not `k`-shadow-homomorphic to `F`, every realization
`randomShadowHypergraph ω` is deterministically `G`-free. -/
theorem not_embeds_randomShadowHypergraph {r k n : ℕ} {U_F U_G : Type*}
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hnot : ¬ IsShadowHomomorphic k G F) (ω : ShadowSample k n F) :
    ¬ G.Embeds (randomShadowHypergraph ω) := by
  classical
  intro hemb; rcases embeds_iff.mp hemb with ⟨f, hfemb⟩
  rcases isEmbed_iff.mp hfemb with ⟨hfinj, hfhom⟩
  have hS_idx : ∀ S : ↥(shadowK k G).edges,
      S.1.image f ∈ (Finset.univ : Finset (Fin n)).powersetCard k := fun S ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ hfinj, (mem_shadowK_edges_iff.mp S.2).1]⟩
  refine hnot (isShadowHomomorphic_iff.mpr ⟨{
    target := fun S ↦ (ω ⟨S.1.image f, hS_idx S⟩).1.1
    target_mem := fun S ↦ (ω ⟨S.1.image f, hS_idx S⟩).1.2
    bij := fun S ↦ (finsetImageEquivOfInjective f hfinj S.1).trans (ω ⟨S.1.image f, hS_idx S⟩).2
    glues := fun e he ↦ by
      obtain ⟨_, e_F, he_F, g', hg'⟩ := mem_edges_randomShadowHypergraph_iff.mp (hfhom.image_mem he)
      refine ⟨e_F, he_F, (finsetImageEquivOfInjective f hfinj e).trans g', fun S hSe hS x ↦ ?_⟩
      have hcard : #(S.image f) = k := by
        rw [Finset.card_image_of_injective _ hfinj, (mem_shadowK_edges_iff.mp hS).1]
      exact (hg' (S.image f) (Finset.image_subset_image hSe) hcard
        ⟨f x.1, Finset.mem_image_of_mem f x.2⟩).symm }⟩)

/-- Probability in the uniform finite sample space `ShadowSample k n F` that the induced
subhypergraph on `W` does not embed `F`. -/
noncomputable def shadowAvoidanceProb {r k n : ℕ} {U_F : Type*}
    (F : UniformHypergraph r U_F) (W : Finset (Fin n)) : ℝ :=
  (Nat.card {ω : ShadowSample k n F // ¬ F.Embeds ((randomShadowHypergraph ω).restrict W)} : ℝ) /
    (Nat.card (ShadowSample k n F) : ℝ)

/-- Definitional expansion of `shadowAvoidanceProb`. -/
theorem shadowAvoidanceProb_def {r k n : ℕ} {U_F : Type*}
    (F : UniformHypergraph r U_F) (W : Finset (Fin n)) :
    shadowAvoidanceProb (k := k) F W =
      (Nat.card {ω : ShadowSample k n F //
          ¬ F.Embeds ((randomShadowHypergraph ω).restrict W)} : ℝ) /
        (Nat.card (ShadowSample k n F) : ℝ) := by rfl

private lemma card_localChoice_eq {r k n : ℕ} {U_F : Type*} [DecidableEq U_F]
    (F : UniformHypergraph r U_F) (S : ↥((Finset.univ : Finset (Fin n)).powersetCard k)) :
    Fintype.card (LocalChoice k F S.1) = #(shadowK k F).edges * k.factorial := by
  classical
  have hS : Fintype.card ↥S.1 = k := (Fintype.card_coe _).trans (Finset.mem_powersetCard.mp S.2).2
  have hterm : ∀ T : ↥(shadowK k F).edges, Fintype.card (↥S.1 ≃ ↥T.1) = k.factorial := fun T ↦ by
    let e₀ : ↥S.1 ≃ ↥T.1 := Fintype.equivOfCardEq
      (hS.trans ((Fintype.card_coe _).trans (mem_shadowK_edges_iff.mp T.2).1).symm)
    rw [Fintype.card_congr ⟨(·.trans e₀.symm), (·.trans e₀),
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩, Fintype.card_perm, hS]
  rw [Fintype.card_sigma]; simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul]

private lemma natCard_shadowSample_pos (k n : ℕ) {r : ℕ} {U_F : Type*}
    (F : UniformHypergraph r U_F) (hSk : (shadowK k F).edges.Nonempty) :
    0 < Nat.card (ShadowSample k n F) := by
  classical
  let _ : DecidableEq U_F := Classical.decEq U_F
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_pos fun S _ ↦ (card_localChoice_eq F S).symm ▸
    Nat.mul_pos (Finset.card_pos.mpr hSk) (Nat.factorial_pos k)

private lemma shadowSample_pushforward_eq {r k n : ℕ} {U_F : Type*}
    (F : UniformHypergraph r U_F) (hSk : (shadowK k F).edges.Nonempty)
    (GIdx : Finset ↥((Finset.univ : Finset (Fin n)).powersetCard k))
    (choice₀ : ∀ S : ↥GIdx, LocalChoice k F S.1.1) (A : Finset (↥GIdx → Bool)) :
    let M : ℕ := (by classical exact #(shadowK k F).edges) * k.factorial
    let p₀ : unitInterval := ⟨1 / (M : ℝ), by positivity, div_le_one_of_le₀
      (by classical exact_mod_cast Nat.mul_pos (Finset.card_pos.mpr hSk) (Nat.factorial_pos k))
      (by positivity)⟩
    (Nat.card {ω : ShadowSample k n F //
          (by classical exact fun S : ↥GIdx ↦ decide (ω S.1 = choice₀ S)) ∈ A} : ℝ) /
        (Nat.card (ShadowSample k n F) : ℝ) =
      (ProbabilityTheory.bernoulliProdMeasure (fun _ : ↥GIdx ↦ p₀)).real
        (A : Set (↥GIdx → Bool)) := by
  classical
  let _ : DecidableEq U_F := Classical.decEq U_F
  intro M p₀; let φ : ShadowSample k n F → ↥GIdx → Bool := fun ω S ↦ decide (ω S.1 = choice₀ S)
  have hMpos : 0 < M := Nat.mul_pos (Finset.card_pos.mpr hSk) (Nat.factorial_pos k)
  let Idx := ↥((Finset.univ : Finset (Fin n)).powersetCard k)
  let T : (↥GIdx → Bool) → ∀ S : Idx, Finset (LocalChoice k F S.1) := fun b S ↦
    if h : S ∈ GIdx then if b ⟨S, h⟩ then {choice₀ ⟨S, h⟩} else Finset.univ.erase (choice₀ ⟨S, h⟩)
    else Finset.univ
  have hmem_pi : ∀ (b : ↥GIdx → Bool) (ω : ShadowSample k n F),
      ω ∈ Fintype.piFinset (T b) ↔ φ ω = b := fun b ω ↦ by
    rw [Fintype.mem_piFinset]; refine ⟨fun hω ↦ funext fun S ↦ ?_, fun hφ S ↦ ?_⟩
    · have hS := hω S.1; dsimp only [T] at hS; rw [dite_eq_left S.2] at hS; dsimp only [φ]
      cases hb : b S <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_univ, and_true] at hS ⊢
      · exact decide_eq_false hS
      · exact decide_eq_true hS
    · dsimp only [T]; by_cases h : S ∈ GIdx
      · rw [dite_eq_left h]
        have hval : decide (ω S = choice₀ ⟨S, h⟩) = b ⟨S, h⟩ := congrFun hφ ⟨S, h⟩
        cases hb : b ⟨S, h⟩ <;> rw [hb] at hval
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
          exact of_decide_eq_false hval
        · simp only [↓reduceIte, Finset.mem_singleton]; exact of_decide_eq_true hval
      · rw [dite_eq_right h]; exact Finset.mem_univ _
  have hfilter_eq : (Finset.univ.filter fun ω : ShadowSample k n F ↦ φ ω ∈ A) =
      A.biUnion (fun b ↦ Fintype.piFinset (T b)) := by
    ext ω; rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨φ ω, h, (hmem_pi (φ ω) ω).mpr rfl⟩,
      fun ⟨b, hb, hω⟩ ↦ ⟨Finset.mem_univ _, ((hmem_pi b ω).mp hω).symm ▸ hb⟩⟩
  have hdisj : Set.PairwiseDisjoint (A : Set (↥GIdx → Bool)) (fun b ↦ Fintype.piFinset (T b)) :=
    fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun ω h1 h2 ↦
      hne (((hmem_pi b₁ ω).mp h1).symm.trans ((hmem_pi b₂ ω).mp h2))
  have hcard_denom : (Nat.card (ShadowSample k n F) : ℝ) = ∏ _S : Idx, (M : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
    exact Finset.prod_congr rfl fun S _ ↦ by rw [card_localChoice_eq F S]
  change (Nat.card {ω : ShadowSample k n F // φ ω ∈ A} : ℝ) / _ = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter_eq, Finset.card_biUnion hdisj,
    Nat.cast_sum, Finset.sum_div, ProbabilityTheory.bernoulliProdMeasure_real_apply_finset]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.card_piFinset, Nat.cast_prod, hcard_denom, ← Finset.prod_div_distrib]
  have hprod_sub : ∏ S : Idx, ((T b S).card : ℝ) / (M : ℝ) =
      ∏ S ∈ GIdx, ((T b S).card : ℝ) / (M : ℝ) := by
    symm; refine Finset.prod_subset (Finset.subset_univ GIdx) fun S _ hS ↦ ?_
    dsimp only [T]; rw [dite_eq_right hS, Finset.card_univ, card_localChoice_eq F S]
    exact div_self (Nat.cast_ne_zero.mpr hMpos.ne')
  rw [hprod_sub, ← Finset.prod_coe_sort GIdx]; refine Finset.prod_congr rfl fun S _ ↦ ?_
  dsimp only [T]; rw [dite_eq_left S.2]; cases b S
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, pow_zero, Nat.sub_zero,
      pow_one, one_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [card_localChoice_eq F S.1, Nat.cast_sub hMpos, Nat.cast_one]; dsimp only [p₀]; field_simp
  · simp only [↓reduceIte, Finset.card_singleton, Nat.cast_one, Bool.toNat_true, pow_one,
      Nat.sub_self, pow_zero, mul_one]; rfl

private lemma embeds_of_faithful_transversal {r k n q : ℕ} {U_F : Type*}
    [DecidableEq U_F] {F : UniformHypergraph r U_F} {W : Finset (Fin n)}
    (ψ : U_F × Fin q ≃ ↥W) (ω : ShadowSample k n F)
    (GIdx : Finset ↥((Finset.univ : Finset (Fin n)).powersetCard k))
    (hGIdx : ∀ S, S ∈ GIdx ↔ ∃ hSW : S.1 ⊆ W,
      (S.1.attach.image fun x ↦ (ψ.symm ⟨x.1, hSW x.2⟩).1) ∈ (shadowK k F).edges)
    (choice₀ : ∀ S : ↥GIdx, LocalChoice k F S.1.1)
    (hchoice₀ : ∀ (S : ↥GIdx) (hSW : S.1.1 ⊆ W) (x : ↥S.1.1),
      ((choice₀ S).2 x).1 = (ψ.symm ⟨x.1, hSW x.2⟩).1)
    (X : U_F → Fin q) (hX : ∀ S : ↥GIdx, (∀ x ∈ S.1.1, ∃ u : U_F, x = (ψ (u, X u)).1) →
      ω S.1 = choice₀ S) :
    F.Embeds ((randomShadowHypergraph ω).restrict W) := by
  classical
  let f : U_F → ↥W := fun u ↦ ψ (u, X u)
  have hfinj : Function.Injective f := fun _ _ h ↦ (Prod.ext_iff.mp (ψ.injective h)).1
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [mem_edges_restrict_iff]
  let eW : Finset (Fin n) := (e.image f).map (Function.Embedding.subtype _)
  have heW_card : #eW = r := by
    rw [Finset.card_map, Finset.card_image_of_injective _ hfinj, F.edge_card e he]
  have heW_sub : eW ⊆ W := fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hmem_eW : ∀ {z : Fin n}, z ∈ eW → ∃ u ∈ e, (ψ (u, X u)).1 = z := fun hz ↦ by
    rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  have hpart_mem : ∀ x : ↥eW, (ψ.symm ⟨x.1, heW_sub x.2⟩).1 ∈ e := fun x ↦ by
    obtain ⟨u, hu, hux⟩ := hmem_eW x.2
    have hx' : (⟨x.1, heW_sub x.2⟩ : ↥W) = ψ (u, X u) := Subtype.ext hux.symm
    simpa [hx'] using hu
  let g : ↥eW ≃ ↥e :=
    ⟨fun x ↦ ⟨(ψ.symm ⟨x.1, heW_sub x.2⟩).1, hpart_mem x⟩,
     fun u ↦ ⟨(ψ (u.1, X u.1)).1, Finset.mem_map.mpr ⟨f u.1, Finset.mem_image_of_mem f u.2, rfl⟩⟩,
     fun x ↦ by
       obtain ⟨u, _, hux⟩ := hmem_eW x.2
       have hx' : (⟨x.1, heW_sub x.2⟩ : ↥W) = ψ (u, X u) := Subtype.ext hux.symm
       exact Subtype.ext (by dsimp only; rw [hx', Equiv.symm_apply_apply]; exact hux),
     fun u ↦ by simp⟩
  refine mem_edges_randomShadowHypergraph_iff.mpr ⟨heW_card, e, he, g, fun S hSeW hSk ↦ ?_⟩
  let S_idx : ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩⟩
  have hSW : S ⊆ W := hSeW.trans heW_sub
  have hlabel_inj : Set.InjOn (fun y : ↥S ↦ (ψ.symm ⟨y.1, hSW y.2⟩).1) (S.attach : Set ↥S) :=
    fun x₁ _ x₂ _ hEq ↦ by
      obtain ⟨u₁, _, hux₁⟩ := hmem_eW (hSeW x₁.2); obtain ⟨u₂, _, hux₂⟩ := hmem_eW (hSeW x₂.2)
      have h1 : (⟨x₁.1, hSW x₁.2⟩ : ↥W) = ψ (u₁, X u₁) := Subtype.ext hux₁.symm
      have h2 : (⟨x₂.1, hSW x₂.2⟩ : ↥W) = ψ (u₂, X u₂) := Subtype.ext hux₂.symm
      dsimp only at hEq; rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hEq
      subst hEq; exact Subtype.ext (hux₁.symm.trans hux₂)
  have hsub_e : (S.attach.image fun y ↦ (ψ.symm ⟨y.1, hSW y.2⟩).1) ⊆ e := fun _ hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨y, _, rfl⟩; exact hpart_mem ⟨y.1, hSeW y.2⟩
  have hSG : S_idx ∈ GIdx := (hGIdx S_idx).mpr ⟨hSW, mem_shadowK_edges_iff.mpr
    ⟨by rw [Finset.card_image_of_injOn hlabel_inj, Finset.card_attach, hSk], e, he, hsub_e⟩⟩
  have hωS := hX ⟨S_idx, hSG⟩ fun y hy ↦ by
    obtain ⟨u, _, huy⟩ := hmem_eW (hSeW hy); exact ⟨u, huy.symm⟩
  dsimp only; intro x; change ((ω S_idx).2 x).1 = (g ⟨x.1, hSeW x.2⟩).1
  rw [hωS]; exact hchoice₀ ⟨S_idx, hSG⟩ hSW x

private lemma prodJansonDelta_transversal_bounds {k M m : ℕ} {U_F : Type*} [Fintype U_F]
    [DecidableEq U_F] (ht : k ≤ Fintype.card U_F) (hM : 1 ≤ M) (q : ℕ) (hq : 1 ≤ q)
    {ι : Type*} (B : (U_F → Fin q) → Finset ι) (hm : ∀ X, #(B X) = m)
    (hB_share : ∃ u₀ : U_F, ∀ X₁ X₂ : U_F → Fin q,
      (∀ u, u ≠ u₀ → X₁ u = X₂ u) → ¬ Disjoint (B X₁) (B X₂))
    (hB_inter : ∀ X₁ X₂ : U_F → Fin q, ¬ Disjoint (B X₁) (B X₂) →
      k ≤ #(Finset.univ.filter fun u : U_F ↦ X₁ u = X₂ u)) :
    let p : ι → unitInterval := fun _ ↦ ⟨1 / (M : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity)⟩
    (q : ℝ) ^ Fintype.card U_F * ((q : ℝ) - 1) * ((1 / (M : ℝ)) ^ (2 * m)) ≤
        ProbabilityTheory.prodJansonDelta p Finset.univ B ∧
      ProbabilityTheory.prodJansonDelta p Finset.univ B ≤
        ((Fintype.card U_F).choose k : ℝ) * (q : ℝ) ^ (2 * Fintype.card U_F - k) := by
  classical
  intro p; let pairSet : Finset ((U_F → Fin q) × (U_F → Fin q)) :=
    Finset.univ.filter fun P ↦ P.2 ≠ P.1 ∧ ¬ Disjoint (B P.1) (B P.2)
  have hΔ_eq : ProbabilityTheory.prodJansonDelta p Finset.univ B =
      ∑ P ∈ pairSet, ∏ x ∈ B P.1 ∪ B P.2, (p x : ℝ) := by
    rw [ProbabilityTheory.prodJansonDelta_eq_sum_prod, ← Finset.sum_product',
      Finset.univ_product_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hP : P.2 ≠ P.1 ∧ ¬ Disjoint (B P.1) (B P.2) <;> simp [hP]
  have hp1 : (1 / (M : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM) (by positivity)
  constructor
  · obtain ⟨u₀, hu₀⟩ := hB_share; let q0 : Fin q := ⟨0, hq⟩
    let goodPair : (U_F → Fin q) × {a : Fin q // a ≠ q0} → (U_F → Fin q) × (U_F → Fin q) :=
      fun ⟨X₁, a⟩ ↦ (X₁, Function.update X₁ u₀ (if X₁ u₀ = a.1 then q0 else a.1))
    have hgood_inj : Function.Injective goodPair := by
      intro ⟨X₁, a₁⟩ ⟨X₂, a₂⟩ hEq; cases congrArg Prod.fst hEq
      have hY := congrFun (congrArg Prod.snd hEq) u₀
      dsimp only [goodPair] at hY; rw [Function.update_self, Function.update_self] at hY
      split_ifs at hY with h1 h2
      · exact Prod.ext rfl (Subtype.ext (h1.symm.trans h2))
      · exact (a₂.2 hY.symm).elim
      · exact (a₁.2 hY).elim
      · exact Prod.ext rfl (Subtype.ext hY)
    have hsub : Finset.univ.image goodPair ⊆ pairSet := fun P hP ↦ by
      rcases Finset.mem_image.mp hP with ⟨⟨X₁, a⟩, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦ ?_, hu₀ X₁ _ fun u hu ↦ by
        dsimp only [goodPair]; rw [Function.update_of_ne hu]⟩
      have h0 := congrFun hEq u₀; dsimp only [goodPair] at h0; rw [Function.update_self] at h0
      split_ifs at h0 with h1
      · exact a.2 (h1.symm.trans h0.symm)
      · exact h1 h0.symm
    have hsum_le : (Finset.univ.image goodPair).card • (1 / (M : ℝ)) ^ (2 * m) ≤
        ProbabilityTheory.prodJansonDelta p Finset.univ B := by
      rw [hΔ_eq]
      have hle1 : ∑ _P ∈ Finset.univ.image goodPair, (1 / (M : ℝ)) ^ (2 * m) ≤
          ∑ P ∈ Finset.univ.image goodPair, ∏ x ∈ B P.1 ∪ B P.2, (p x : ℝ) :=
        Finset.sum_le_sum fun P _ ↦ by
          rw [Finset.prod_const]
          exact pow_le_pow_of_le_one (by positivity) hp1
            ((Finset.card_union_le _ _).trans (by rw [hm P.1, hm P.2, two_mul]))
      have hle2 : ∑ P ∈ Finset.univ.image goodPair, ∏ x ∈ B P.1 ∪ B P.2, (p x : ℝ) ≤
          ∑ P ∈ pairSet, ∏ x ∈ B P.1 ∪ B P.2, (p x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun x _ ↦ unitInterval.nonneg (p x)
      simpa [Finset.sum_const] using hle1.trans hle2
    have heqv : {a : Fin q // a ≠ q0} ≃ ↥(Finset.univ.erase q0) :=
      ⟨fun a ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩⟩,
       fun a ↦ ⟨a.1, (Finset.mem_erase.mp a.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard_img : ((Finset.univ.image goodPair).card : ℝ) =
        (q : ℝ) ^ Fintype.card U_F * ((q : ℝ) - 1) := by
      rw [Finset.card_image_of_injective _ hgood_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_congr heqv, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ q0), Finset.card_fin, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_sub hq, Nat.cast_one]
    simpa [nsmul_eq_mul, hcard_img] using hsum_le
  · have hΔ_le : ProbabilityTheory.prodJansonDelta p Finset.univ B ≤ (pairSet.card : ℝ) := by
      rw [hΔ_eq]
      have hsum : ∑ P ∈ pairSet, ∏ x ∈ B P.1 ∪ B P.2, (p x : ℝ) ≤ ∑ _P ∈ pairSet, (1 : ℝ) :=
        Finset.sum_le_sum fun P _ ↦ by rw [Finset.prod_const]; exact pow_le_one₀ (by positivity) hp1
      simpa [Finset.sum_const] using hsum
    let CoverIdx := Σ (X₁ : U_F → Fin q) (K : ↥((Finset.univ : Finset U_F).powersetCard k)),
      ({u : U_F // u ∉ K.1} → Fin q)
    let rebuild : CoverIdx → (U_F → Fin q) × (U_F → Fin q) := fun ⟨X₁, K, Y⟩ ↦
      (X₁, fun u ↦ if h : u ∈ K.1 then X₁ u else Y ⟨u, h⟩)
    have hsub : pairSet ⊆ Finset.univ.image rebuild := by
      rintro ⟨X₁, X₂⟩ hP
      obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq
        (hB_inter X₁ X₂ (Finset.mem_filter.mp hP).2.2)
      have hK_mem := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hKcard⟩
      refine Finset.mem_image.mpr ⟨⟨X₁, ⟨K, hK_mem⟩, fun u ↦ X₂ u.1⟩, Finset.mem_univ _,
        Prod.ext rfl (funext fun u ↦ ?_)⟩
      dsimp only [rebuild]; by_cases hu : u ∈ K
      · rw [dite_eq_left hu]; exact (Finset.mem_filter.mp (hKsub hu)).2
      · rw [dite_eq_right hu]
    have hcard_cov : Fintype.card CoverIdx =
        (Fintype.card U_F).choose k * q ^ (2 * Fintype.card U_F - k) := by
      have hK_card : ∀ K : ↥((Finset.univ : Finset U_F).powersetCard k),
          Fintype.card ({u : U_F // u ∉ K.1} → Fin q) = q ^ (Fintype.card U_F - k) := fun K ↦ by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
          (Finset.mem_powersetCard.mp K.2).2]
      dsimp only [CoverIdx]; rw [Fintype.card_sigma]
      simp_rw [Fintype.card_sigma, hK_card, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      rw [← mul_assoc, mul_comm (q ^ Fintype.card U_F) ((Fintype.card U_F).choose k), mul_assoc,
        ← pow_add, show Fintype.card U_F + (Fintype.card U_F - k) = 2 * Fintype.card U_F - k by
          omega]
    exact hΔ_le.trans
      (by exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq hcard_cov)

private lemma transversal_good_family_props {r k n q : ℕ} {U_F : Type*} [Fintype U_F]
    (hkt : k < Fintype.card U_F) (F : UniformHypergraph r U_F)
    (hSk : (shadowK k F).edges.Nonempty) {W : Finset (Fin n)} (ψ : U_F × Fin q ≃ ↥W) :
    ∃ (GIdx : Finset ↥((Finset.univ : Finset (Fin n)).powersetCard k))
      (choice₀ : ∀ S : ↥GIdx, LocalChoice k F S.1.1) (B : (U_F → Fin q) → Finset ↥GIdx),
      (∀ (X : U_F → Fin q) (ω : ShadowSample k n F),
        (∀ S ∈ B X, ω S.1 = choice₀ S) → F.Embeds ((randomShadowHypergraph ω).restrict W)) ∧
      (∀ X, #(B X) = #(shadowK k F).edges) ∧
      (∃ u₀ : U_F, ∀ X₁ X₂ : U_F → Fin q,
        (∀ u, u ≠ u₀ → X₁ u = X₂ u) → ¬ Disjoint (B X₁) (B X₂)) ∧
      (∀ X₁ X₂ : U_F → Fin q, ¬ Disjoint (B X₁) (B X₂) →
        k ≤ #(by classical exact Finset.univ.filter fun u : U_F ↦ X₁ u = X₂ u)) := by
  classical
  let _ : DecidableEq U_F := Classical.decEq U_F
  let Idx := ↥((Finset.univ : Finset (Fin n)).powersetCard k)
  let GIdx : Finset Idx := Finset.univ.filter fun S ↦
    ∃ hSW : S.1 ⊆ W, (S.1.attach.image fun x ↦ (ψ.symm ⟨x.1, hSW x.2⟩).1) ∈ (shadowK k F).edges
  have hGIdx : ∀ S : Idx, S ∈ GIdx ↔ ∃ hSW : S.1 ⊆ W,
      (S.1.attach.image fun x ↦ (ψ.symm ⟨x.1, hSW x.2⟩).1) ∈ (shadowK k F).edges := by simp [GIdx]
  have hmap_mem : ∀ (X : U_F → Fin q) {T : Finset U_F} (hT : T ∈ (shadowK k F).edges),
      let vX : U_F ↪ Fin n :=
        ⟨fun u ↦ (ψ (u, X u)).1, fun _ _ h ↦ (Prod.ext_iff.mp (ψ.injective (Subtype.ext h))).1⟩
      (⟨T.map vX, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map]; exact (mem_shadowK_edges_iff.mp hT).1⟩⟩ : Idx) ∈ GIdx := by
    intro X T hT vX
    have hSW : T.map vX ⊆ W := fun _ hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact (ψ (u, X u)).2
    have hlab : ((T.map vX).attach.image fun x ↦ (ψ.symm ⟨x.1, hSW x.2⟩).1) = T := by
      ext u; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨x, hx, hux⟩ ↦ by
        rcases Finset.mem_map.mp hx with ⟨u', hu', hu'x⟩
        have hx' : (⟨x, hSW hx⟩ : ↥W) = ψ (u', X u') := Subtype.ext hu'x.symm
        simpa [← hux, hx'] using hu',
        fun hu ↦ ⟨(ψ (u, X u)).1, Finset.mem_map.mpr ⟨u, hu, rfl⟩, by simp⟩⟩
    refine (hGIdx _).mpr ⟨hSW, ?_⟩; rw [hlab]; exact hT
  have hchoice : ∀ S : ↥GIdx, ∃ c : LocalChoice k F S.1.1,
      ∀ (hSW : S.1.1 ⊆ W) (x : ↥S.1.1), (c.2 x).1 = (ψ.symm ⟨x.1, hSW x.2⟩).1 := fun S ↦ by
    obtain ⟨hSW, hlab⟩ := (hGIdx S.1).mp S.2
    let T_S := S.1.1.attach.image fun x ↦ (ψ.symm ⟨x.1, hSW x.2⟩).1
    let b : ↥S.1.1 ≃ ↥T_S := Equiv.ofBijective
      (fun x : ↥S.1.1 ↦ ⟨(ψ.symm ⟨x.1, hSW x.2⟩).1,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ x)⟩)
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun y ↦ by
        rcases Finset.mem_image.mp y.2 with ⟨x, _, hx⟩; exact ⟨x, Subtype.ext hx⟩,
        by rw [Fintype.card_coe, Fintype.card_coe, (Finset.mem_powersetCard.mp S.1.2).2,
          (mem_shadowK_edges_iff.mp hlab).1]⟩)
    exact ⟨⟨⟨T_S, hlab⟩, b⟩, fun hSW' x ↦ by
      have hSub : (⟨x.1, hSW x.2⟩ : ↥W) = ⟨x.1, hSW' x.2⟩ := Subtype.ext rfl; simp [b, hSub]⟩
  let choice₀ : ∀ S : ↥GIdx, LocalChoice k F S.1.1 := fun S ↦ (hchoice S).choose
  let B : (U_F → Fin q) → Finset ↥GIdx := fun X ↦
    Finset.univ.filter fun S : ↥GIdx ↦ ∀ x ∈ S.1.1, ∃ u : U_F, x = (ψ (u, X u)).1
  refine ⟨GIdx, choice₀, B, fun X ω hω ↦ embeds_of_faithful_transversal ψ ω GIdx hGIdx choice₀
      (fun S ↦ (hchoice S).choose_spec) X
      (fun S hS ↦ hω S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)),
    fun X ↦ ?_, ?_, fun X₁ X₂ hdisj ↦ ?_⟩
  · let vX : U_F ↪ Fin n :=
      ⟨fun u ↦ (ψ (u, X u)).1, fun _ _ h ↦ (Prod.ext_iff.mp (ψ.injective (Subtype.ext h))).1⟩
    symm; refine Finset.card_bij
      (fun T hT ↦ ⟨⟨T.map vX, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map]; exact (mem_shadowK_edges_iff.mp hT).1⟩⟩, hmap_mem X hT⟩)
      (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩⟩)
      (fun T₁ _ T₂ _ hEq ↦ Finset.ext fun u ↦ by
        have hmap_eq : T₁.map vX = T₂.map vX := congrArg (fun z : ↥GIdx ↦ z.1.1) hEq
        have hu : vX u ∈ T₁.map vX ↔ vX u ∈ T₂.map vX := by rw [hmap_eq]
        simpa using hu)
      (fun S hS ↦ ?_)
    obtain ⟨hSW, hlab⟩ := (hGIdx S.1).mp S.2; have hSX := (Finset.mem_filter.mp hS).2
    refine ⟨S.1.1.attach.image fun x ↦ (ψ.symm ⟨x.1, hSW x.2⟩).1, hlab,
      Subtype.ext (Subtype.ext (Finset.ext fun x ↦ ?_))⟩
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
    · rcases h with ⟨u, ⟨y, hy, rfl⟩, hux⟩; obtain ⟨u₀, hyu⟩ := hSX y hy
      have hy' : (⟨y, hSW hy⟩ : ↥W) = ψ (u₀, X u₀) := Subtype.ext hyu
      have hu₀ : (ψ.symm ⟨y, hSW hy⟩).1 = u₀ := by simp [hy']
      exact ((hux.symm.trans (congrArg vX hu₀)).trans hyu.symm) ▸ hy
    · obtain ⟨u, hxu⟩ := hSX x hx; have hx' : (⟨x, hSW hx⟩ : ↥W) = ψ (u, X u) := Subtype.ext hxu
      exact ⟨u, ⟨x, hx, by simp [hx']⟩, hxu.symm⟩
  · obtain ⟨T₀, hT₀⟩ := hSk; have hT₀_card : #T₀ = k := (mem_shadowK_edges_iff.mp hT₀).1
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ \ T₀) by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T₀), Finset.card_univ,
        hT₀_card]; exact Nat.sub_pos_of_lt hkt)
    have hu₀_not : u₀ ∉ T₀ := (Finset.mem_sdiff.mp hu₀).2
    refine ⟨u₀, fun X₁ X₂ hagree ↦ ?_⟩
    let vX₁ : U_F ↪ Fin n :=
      ⟨fun u ↦ (ψ (u, X₁ u)).1, fun _ _ h ↦ (Prod.ext_iff.mp (ψ.injective (Subtype.ext h))).1⟩
    refine Finset.not_disjoint_iff.mpr
      ⟨⟨⟨T₀.map vX₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_map, hT₀_card]⟩⟩, hmap_mem X₁ hT₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ ?_⟩⟩
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact ⟨u, by change (ψ (u, X₁ u)).1 = (ψ (u, X₂ u)).1; rw [hagree u (fun h ↦ hu₀_not (h ▸ hu))]⟩
  · obtain ⟨S, hS1, hS2⟩ := Finset.not_disjoint_iff.mp hdisj
    obtain ⟨hSW, hlab⟩ := (hGIdx S.1).mp S.2
    refine (mem_shadowK_edges_iff.mp hlab).1 ▸ Finset.card_le_card fun u hu ↦ ?_
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    obtain ⟨u₁, hx1⟩ := (Finset.mem_filter.mp hS1).2 x.1 x.2
    obtain ⟨u₂, hx2⟩ := (Finset.mem_filter.mp hS2).2 x.1 x.2
    have h1 : (⟨x.1, hSW x.2⟩ : ↥W) = ψ (u₁, X₁ u₁) := Subtype.ext hx1
    have h2 : (⟨x.1, hSW x.2⟩ : ↥W) = ψ (u₂, X₂ u₂) := Subtype.ext hx2
    obtain ⟨hu12, hX12⟩ := Prod.ext_iff.mp (ψ.injective (h1.symm.trans h2))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hpart : (ψ.symm ⟨x.1, hSW x.2⟩).1 = u₁ := by simp [h1]
      rw [hpart]; exact hX12.trans (congrArg X₂ hu12.symm)⟩

/-- Transversal $F$-free upper tail for `randomShadowHypergraph`: for `2 ≤ k < r` and `F` with at
least one edge, there exist `q₀ : ℕ` and `c₁ > 0` (depending only on `k` and `F`) such that for
any `q ≥ q₀` and `W : Finset (Fin n)` of size `Fintype.card U_F * q`, the probability that
`(randomShadowHypergraph ω).restrict W` is `F`-free is at most `Real.exp (-(1 / c₁) * (#W) ^ k)`.
-/
theorem transversal_shadow_avoidance_prob_le
    {r k : ℕ} (hk : 2 ≤ k) (hkr : k < r) {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph r U_F) (hF : F.edges.Nonempty) :
    ∃ (q₀ : ℕ) (c₁ : ℝ), 0 < c₁ ∧
      ∀ {n q : ℕ} (W : Finset (Fin n)), q₀ ≤ q → #W = Fintype.card U_F * q →
        shadowAvoidanceProb (k := k) F W ≤ Real.exp (-(1 / c₁) * (#W : ℝ) ^ k) := by
  classical
  let _ : DecidableEq U_F := Classical.decEq U_F
  let t : ℕ := Fintype.card U_F; obtain ⟨e₀, he₀⟩ := hF
  have hkt : k < t := hkr.trans_le (by simpa [t, F.edge_card e₀ he₀] using Finset.card_le_univ e₀)
  have hSk : (shadowK k F).edges.Nonempty := by
    obtain ⟨S₀, hS₀e, hS₀k⟩ := Finset.exists_subset_card_eq ((F.edge_card e₀ he₀).symm ▸ hkr.le)
    exact ⟨S₀, mem_shadowK_edges_iff.mpr ⟨hS₀k, e₀, he₀, hS₀e⟩⟩
  let mShadow : ℕ := #(shadowK k F).edges
  have hM_pos : 0 < mShadow * k.factorial :=
    Nat.mul_pos (Finset.card_pos.mpr hSk) (Nat.factorial_pos k)
  let M : ℕ := mShadow * k.factorial; let cμ : ℝ := (1 / (M : ℝ)) ^ mShadow
  have hcμ_pos : 0 < cμ := by positivity
  let c₁ : ℝ := 2 * ((t.choose k : ℝ) * (t : ℝ) ^ k) / cμ ^ 2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (lt_trans (by omega) hkt)
  have hchoose_pos : (0 : ℝ) < (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkt.le
  refine ⟨M ^ mShadow + 1, c₁, by positivity, fun {n q} W hq₀ hW ↦ ?_⟩
  have hq1 : 1 ≤ q := le_trans (by omega) hq₀
  let ψ : U_F × Fin q ≃ ↥W := ((Fintype.equivFin U_F).prodCongr (Equiv.refl (Fin q))).trans
    (finProdFinEquiv.trans (Fintype.equivFinOfCardEq (by simp [hW])).symm)
  obtain ⟨GIdx, choice₀, B, hemb, hB_card, hB_share, hB_inter⟩ :=
    transversal_good_family_props hkt F hSk ψ
  let p : ↥GIdx → unitInterval := fun _ ↦ ⟨1 / (M : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hM_pos) (by positivity)⟩
  have hμ_eq : ProbabilityTheory.prodJansonMean p Finset.univ B = (q : ℝ) ^ t * cμ := by
    rw [ProbabilityTheory.prodJansonMean_eq_sum_prod]
    have hterm : ∀ X : U_F → Fin q, (∏ S ∈ B X, (p S : ℝ)) = cμ := fun X ↦ by
      simp_rw [p]; rw [Finset.prod_const, hB_card X]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]; rfl
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hμ_pos : 0 < ProbabilityTheory.prodJansonMean p Finset.univ B := by rw [hμ_eq]; positivity
  obtain ⟨hΔ_ge, hΔ_le⟩ :=
    prodJansonDelta_transversal_bounds hkt.le hM_pos q hq1 B hB_card hB_share hB_inter
  have hμ_le_Δ : ProbabilityTheory.prodJansonMean p Finset.univ B ≤
      ProbabilityTheory.prodJansonDelta p Finset.univ B := by
    have hq_sub : (M : ℝ) ^ mShadow ≤ (q : ℝ) - 1 := by
      have hle : M ^ mShadow ≤ q - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hq₀)
      simpa [Nat.cast_sub hq1] using (by exact_mod_cast hle : ((M ^ mShadow : ℕ) : ℝ) ≤ (q - 1 : ℕ))
    have h1_le : 1 ≤ ((q : ℝ) - 1) * cμ := by
      rw [show cμ = ((M : ℝ) ^ mShadow)⁻¹ by dsimp [cμ]; rw [one_div, inv_pow], ← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr hq_sub
    calc
      ProbabilityTheory.prodJansonMean p Finset.univ B = (q : ℝ) ^ t * (1 * cμ) := by
        rw [hμ_eq]; ring
      _ ≤ (q : ℝ) ^ t * (((q : ℝ) - 1) * cμ * cμ) := by gcongr
      _ = (q : ℝ) ^ t * ((q : ℝ) - 1) * (1 / (M : ℝ)) ^ (2 * mShadow) := by
        dsimp [cμ]; rw [two_mul, pow_add]; ring
      _ ≤ ProbabilityTheory.prodJansonDelta p Finset.univ B := hΔ_ge
  have hjanson := extended_janson_inequality p Finset.univ B (hμ_pos.trans_le hμ_le_Δ) hμ_le_Δ
  let A : Finset (↥GIdx → Bool) := Finset.univ.filter fun b ↦
    ∀ X : U_F → Fin q, ¬ ∀ S ∈ B X, b S = true
  have hsub_ev : ∀ ω : ShadowSample k n F,
      ¬ F.Embeds ((randomShadowHypergraph ω).restrict W) →
        (fun S : ↥GIdx ↦ decide (ω S.1 = choice₀ S)) ∈ A := fun ω hnot ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun X hX ↦ hnot (hemb X ω fun S hS ↦ of_decide_eq_true (hX S hS))⟩
  have hprob_le : shadowAvoidanceProb (k := k) F W ≤
      (ProbabilityTheory.bernoulliProdMeasure p).real (A : Set (↥GIdx → Bool)) := by
    rw [shadowAvoidanceProb_def, ← shadowSample_pushforward_eq F hSk GIdx choice₀ A]
    let incl : {ω : ShadowSample k n F // ¬ F.Embeds ((randomShadowHypergraph ω).restrict W)} →
        {ω : ShadowSample k n F //
          (by classical exact fun S : ↥GIdx ↦ decide (ω S.1 = choice₀ S)) ∈ A} :=
      fun z ↦ ⟨z.1, by convert hsub_ev z.1 z.2⟩
    have hinj : Function.Injective incl := fun _ _ h ↦ Subtype.ext (congrArg (fun w ↦ w.1) h)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective incl hinj)
      (by positivity)
  rw [show (A : Set (↥GIdx → Bool)) = ⋂ X ∈ (Finset.univ : Finset (U_F → Fin q)),
      {b : ↥GIdx → Bool | ∀ S ∈ B X, b S = true}ᶜ by ext b; simp [A]] at hprob_le
  refine hprob_le.trans (hjanson.trans (Real.exp_le_exp.mpr ?_))
  rw [neg_div, show -(1 / c₁) * (#W : ℝ) ^ k = -((1 / c₁) * (#W : ℝ) ^ k) by ring, neg_le_neg_iff]
  have hexp_mul : (q : ℝ) ^ k * (q : ℝ) ^ (2 * t - k) = ((q : ℝ) ^ t) ^ 2 := by
    rw [← pow_add, ← pow_mul, show k + (2 * t - k) = t * 2 by omega]
  have hlhs_eq : (1 / c₁) * (#W : ℝ) ^ k =
      ((q : ℝ) ^ t * cμ) ^ 2 / (2 * ((t.choose k : ℝ) * (q : ℝ) ^ (2 * t - k))) := by
    rw [hW, show Fintype.card U_F = t from rfl, Nat.cast_mul, mul_pow]; dsimp only [c₁]
    have hq_pow_ne : (q : ℝ) ^ (2 * t - k) ≠ 0 := pow_ne_zero _ hq_pos.ne'
    have hcμ_ne : cμ ≠ 0 := hcμ_pos.ne'; have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
    have hch_ne : (t.choose k : ℝ) ≠ 0 := hchoose_pos.ne'; field_simp; rw [hexp_mul]
  rw [hlhs_eq, hμ_eq]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos zero_lt_two (hμ_pos.trans_le hμ_le_Δ))
    (mul_le_mul_of_nonneg_left hΔ_le (by norm_num))

private lemma not_embeds_empty_of_not_isShadowHomomorphic {r k n : ℕ} {U_F U_G : Type*}
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hnot : ¬ IsShadowHomomorphic k G F) : ¬ G.Embeds (UniformHypergraph.empty r (Fin n)) := by
  have hG : G.edges.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hno : ∀ S : ↥(shadowK k G).edges, False := fun S ↦ by
      rcases mem_shadowK_edges_iff.mp S.2 with ⟨_, e, he, _⟩; simp [hempty] at he
    exact hnot (isShadowHomomorphic_iff.mpr ⟨{
      target := fun S ↦ (hno S).elim, target_mem := fun S ↦ (hno S).elim
      bij := fun S ↦ (hno S).elim, glues := fun e he ↦ by simp [hempty] at he }⟩)
  intro hemb; rcases embeds_iff.mp hemb with ⟨_, hfemb⟩; obtain ⟨e, he⟩ := hG
  simpa [UniformHypergraph.edges_empty] using (isEmbed_iff.mp hfemb).2.image_mem he

private lemma exists_good_shadowSample {r k n w : ℕ} {U_F : Type*}
    (hk : 2 ≤ k) (hkr : k < r) (F : UniformHypergraph r U_F) (hF : F.edges.Nonempty)
    {c₁ : ℝ} (hc₁_pos : 0 < c₁)
    (hclaim : ∀ W : Finset (Fin n), #W = w →
      shadowAvoidanceProb (k := k) F W ≤ Real.exp (-(1 / c₁) * (w : ℝ) ^ k))
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_pos : 0 < Real.log n) (hw_pos : 0 < w)
    (hpow_w : 2 * c₁ * Real.log n ≤ (w : ℝ) ^ (k - 1)) :
    ∃ ω : ShadowSample k n F, ∀ W : Finset (Fin n), #W = w →
      F.Embeds ((randomShadowHypergraph ω).restrict W) := by
  classical
  let _ : DecidableEq U_F := Classical.decEq U_F
  obtain ⟨e₀, he₀⟩ := hF
  obtain ⟨S₀, hS₀e, hS₀k⟩ := Finset.exists_subset_card_eq ((F.edge_card e₀ he₀).symm ▸ hkr.le)
  have hSk : (shadowK k F).edges.Nonempty := ⟨S₀, mem_shadowK_edges_iff.mpr ⟨hS₀k, e₀, he₀, hS₀e⟩⟩
  have hΩ_pos : (0 : ℝ) < (Nat.card (ShadowSample k n F) : ℝ) :=
    by exact_mod_cast natCard_shadowSample_pos k n F hSk
  let badW : Finset (Fin n) → Finset (ShadowSample k n F) := fun W ↦
    Finset.univ.filter fun ω ↦ ¬ F.Embeds ((randomShadowHypergraph ω).restrict W)
  let badAll := ((Finset.univ : Finset (Fin n)).powersetCard w).biUnion badW
  have hunion_prob : (badAll.card : ℝ) / (Nat.card (ShadowSample k n F) : ℝ) ≤
      (n.choose w : ℝ) * Real.exp (-(1 / c₁) * (w : ℝ) ^ k) := by
    have h1 : (badAll.card : ℝ) ≤
        ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w, ((badW W).card : ℝ) :=
      by exact_mod_cast Finset.card_biUnion_le
    have h2 := (Finset.sum_div _ _ (Nat.card (ShadowSample k n F) : ℝ)).symm ▸
      div_le_div_of_nonneg_right h1 hΩ_pos.le
    have h3 := Finset.sum_le_sum fun W (hW : W ∈ (Finset.univ : Finset (Fin n)).powersetCard w) ↦ by
      have hc := hclaim W (Finset.mem_powersetCard.mp hW).2
      rwa [shadowAvoidanceProb_def, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    simpa [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using h2.trans h3
  have hchoose_exp : (n.choose w : ℝ) ≤ Real.exp ((w : ℝ) * Real.log n) :=
    (by exact_mod_cast Nat.choose_le_pow n w : (n.choose w : ℝ) ≤ (n : ℝ) ^ w).trans_eq
      (by rw [Real.exp_nat_mul, Real.exp_log hn_pos])
  have hexp_neg : (w : ℝ) * Real.log n - (1 / c₁) * (w : ℝ) ^ k < 0 := by
    have hdiv : 2 * Real.log n ≤ (1 / c₁) * (w : ℝ) ^ (k - 1) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc₁_pos]; linarith
    have hw0 : (0 : ℝ) < w := by exact_mod_cast hw_pos
    conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    nlinarith [mul_pos hw0 hlog_pos]
  have hprob_lt_one : (badAll.card : ℝ) / (Nat.card (ShadowSample k n F) : ℝ) < 1 := calc
    (badAll.card : ℝ) / (Nat.card (ShadowSample k n F) : ℝ)
        ≤ Real.exp ((w : ℝ) * Real.log n) * Real.exp (-(1 / c₁) * (w : ℝ) ^ k) :=
      hunion_prob.trans (by gcongr)
    _ = Real.exp ((w : ℝ) * Real.log n - (1 / c₁) * (w : ℝ) ^ k) := by
      rw [← Real.exp_add]; congr 1; ring
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
    _ = 1 := Real.exp_zero
  have hbad_lt : badAll.card < Fintype.card (ShadowSample k n F) := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast (div_lt_one hΩ_pos).mp hprob_lt_one
  by_contra hnone; push Not at hnone
  have hle := Finset.card_le_card (show Finset.univ ⊆ badAll from fun ω _ ↦ by
    obtain ⟨W, hW, hn⟩ := hnone ω
    exact Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W, hW⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩)
  rw [Finset.card_univ] at hle; omega

/-- Polylogarithmic Erdős–Rogers upper bound for targets not $k$-shadow-homomorphic to `F`: for
`r > k ≥ 2` and any finite `r`-graph `F`, there exists a constant `c > 0` depending only on `F`
(and `k`) such that for every finite `r`-graph `G` that is not `k`-shadow-homomorphic to `F` and
every sufficiently large `n`, $f_{F, G}(n) \le c (\log n)^{1/(k-1)}$. -/
theorem erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic
    {r k : ℕ} (hk : 2 ≤ k) (hkr : k < r) {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) :
    ∃ c : ℝ, 0 < c ∧ ∀ {U_G : Type*} [Finite U_G] (G : UniformHypergraph r U_G),
      ¬ IsShadowHomomorphic k G F → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (erdosRogersNumber F G n : ℝ) ≤ c * (Real.log n) ^ ((1 : ℝ) / (k - 1 : ℝ)) := by
  classical
  let _ : Fintype U_F := Fintype.ofFinite U_F
  let t : ℕ := Fintype.card U_F
  by_cases hF : F.edges.Nonempty
  · obtain ⟨q₀, c₁, hc₁_pos, hclaim⟩ := transversal_shadow_avoidance_prob_le hk hkr F hF
    have ht_pos : 0 < t := by
      obtain ⟨e₀, he₀⟩ := hF
      exact (by omega : 0 < r).trans_le (by simpa [t, F.edge_card e₀ he₀] using card_le_univ e₀)
    let C : ℝ := max (2 * c₁) 1; have hC1 : 1 ≤ C := le_max_right _ _
    refine ⟨(t : ℝ) * (C + 1), by positivity, fun G hnot ↦
      ⟨max ⌈Real.exp 1⌉₊ ⌈Real.exp ((max q₀ 1 : ℝ) ^ (k - 1))⌉₊, fun n hn ↦ ?_⟩⟩
    have hn_exp1 : Real.exp 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos 1).trans_le hn_exp1
    have hlog1 : 1 ≤ Real.log n := (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hn_exp1
    have hlog_pos : 0 < Real.log n := zero_lt_one.trans_le hlog1
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    let L : ℝ := (Real.log n) ^ ((1 : ℝ) / ((k : ℝ) - 1))
    have hL_pos : 0 < L := Real.rpow_pos_of_pos hlog_pos _
    have hL1 : 1 ≤ L := Real.one_le_rpow hlog1 (by positivity)
    have hL_pow : L ^ (k - 1) = Real.log n := by
      rw [← Real.rpow_natCast L (k - 1), ← Real.rpow_mul hlog_pos.le,
        show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
        one_div_mul_cancel hk1_pos.ne', Real.rpow_one]
    have hlog_q₀ : (max q₀ 1 : ℝ) ^ (k - 1) ≤ Real.log n :=
      (Real.log_exp ((max q₀ 1 : ℝ) ^ (k - 1))).symm ▸ Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn))
    have hq₀_L : (max q₀ 1 : ℝ) ≤ L := by
      rw [← hL_pow] at hlog_q₀; by_contra hlt; push Not at hlt
      linarith [pow_lt_pow_left₀ hlt hL_pos.le (show k - 1 ≠ 0 by omega)]
    let q : ℕ := ⌈C * L⌉₊
    have hLq : L ≤ (q : ℝ) := (le_mul_of_one_le_left hL_pos.le hC1).trans (Nat.le_ceil _)
    have hq_ge : q₀ ≤ q := by exact_mod_cast (le_max_left _ _).trans (hq₀_L.trans hLq)
    have hq1 : 1 ≤ q := by exact_mod_cast (le_max_right _ _).trans (hq₀_L.trans hLq)
    have hCL_le_w : C * L ≤ ((t * q : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_mul_of_pos_left q ht_pos)
    have hpow_w : 2 * c₁ * Real.log n ≤ ((t * q : ℕ) : ℝ) ^ (k - 1) := calc
      2 * c₁ * Real.log n ≤ C * Real.log n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
      _ ≤ C ^ (k - 1) * Real.log n := by gcongr; exact le_self_pow₀ hC1 (by omega)
      _ = (C * L) ^ (k - 1) := by rw [mul_pow, hL_pow]
      _ ≤ ((t * q : ℕ) : ℝ) ^ (k - 1) := by gcongr
    obtain ⟨ω, hω⟩ := exists_good_shadowSample hk hkr F hF hc₁_pos
      (fun W hW ↦ hW ▸ hclaim W hq_ge hW) hn_pos hlog_pos (Nat.mul_pos ht_pos hq1) hpow_w
    have her_le : erdosRogersNumber F G n ≤ t * q := erdosRogersNumber_le_of_exists F G
      ⟨randomShadowHypergraph ω, not_embeds_randomShadowHypergraph hnot ω, hω⟩
    have hq_lt : (q : ℝ) < C * L + 1 := Nat.ceil_lt_add_one (by positivity)
    refine (by exact_mod_cast her_le : (erdosRogersNumber F G n : ℝ) ≤ (t * q : ℕ)).trans ?_
    rw [Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    refine ⟨(t : ℝ) + 1, by positivity, fun G hnot ↦ ⟨max t ⌈Real.exp 1⌉₊, fun n hn ↦ ?_⟩⟩
    have hlog1 : 1 ≤ Real.log n := (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn))
    have hk1_pos : 0 ≤ (1 : ℝ) / (k - 1 : ℝ) :=
      div_nonneg zero_le_one (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
    have her_le : erdosRogersNumber F G n ≤ t := erdosRogersNumber_le_of_exists F G
      ⟨UniformHypergraph.empty r (Fin n), not_embeds_empty_of_not_isShadowHomomorphic hnot,
        fun W hW ↦ by
          let f : U_F ≃ ↥W := Fintype.equivOfCardEq (by simp [t, hW])
          exact embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨f.injective, isHom_iff.mpr fun e he ↦ by
            simp [hF] at he⟩⟩⟩
    exact (by exact_mod_cast her_le : (erdosRogersNumber F G n : ℝ) ≤ (t : ℝ)).trans
      ((by linarith : (t : ℝ) ≤ (t : ℝ) + 1).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog1 hk1_pos)))

end Papers.arxiv_2504_03138
