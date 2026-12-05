module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.Defs

import Mathlib.Data.Nat.Find

/-!
# Onion Decomposition and Minimax Threshold Duality (`arxiv-2503.15723`)

Formalizes Section `sec:duality` (`appendix_iz.tex:59-132`, `dual_pf` `81-121`, `254-310`) and
Section `sec:non-sparse` (`non-sparse_iz.tex:158-198`):

1. **Density-cut inequalities**: modularity (`lem:density-inequality-modularity`), balanced
   subgraph cuts (`lem:balanced-density-inequality`), union monotonicity under balancedness
   (`lem:maximizer-union`), and monotonicity along consecutive maximizers (`lem:monoton_onion`).
2. **Onion decomposition (`dfn:onion`)**: unique maximal densest-cut peeling chain
   `onionLayer H 0 < onionLayer H 1 < ⋯ < onionLayer H (onionLength H) = H`, uniqueness
   (`lem:onion-universality`(a)), edge-inducedness of layers, and strict anti-monotonicity of
   layer cut densities.
3. **Characterization of $\rho_q$ / $\varphi_q$ and minimax duality**: exact representation
   `rhoThresh_eq_onionLayer` and `phiThresh_eq_onionLayer` (`lem:onion-universality`(b)), together
   with `rhoTildeThresh_eq_rhoThresh`, `phiTildeThresh_eq_phiThresh`, and
   `exists_minimax_pair_ge_mul` (`th:min-max-duality`(a)(b) and `lem:minimax`).

## Main declarations

- `Papers.«arxiv-2503.15723».IsBalancedGraphCut`, `IsRhoMaximizer`, `IsMaximalRhoMaximizer`
- `Papers.«arxiv-2503.15723».density_modularity` (`lem:density-inequality-modularity`)
- `Papers.«arxiv-2503.15723».balanced_density_ineq` (`lem:balanced-density-inequality`)
- `Papers.«arxiv-2503.15723».rhoCut_sup_ge_min` (`lem:maximizer-union`)
- `Papers.«arxiv-2503.15723».rhoCut_le_of_isRhoMaximizer` (`lem:monoton_onion`)
- `Papers.«arxiv-2503.15723».onionLayer`, `onionLength`, `onionLayer_unique`
  (`dfn:onion`, `lem:onion-universality`(a))
- `Papers.«arxiv-2503.15723».rhoThresh_eq_onionLayer`, `phiThresh_eq_onionLayer`
  (`lem:onion-universality`(b))
- `Papers.«arxiv-2503.15723».rhoTildeThresh_eq_rhoThresh`, `phiTildeThresh_eq_phiThresh`,
  `exists_minimax_pair_ge_mul` (`th:min-max-duality`, `lem:minimax`)

## Source correspondence

- `non-sparse_iz.tex:161-196` (`dfn:onion`, `lem:onion-universality`(a)(b)).
- `appendix_iz.tex:77-131` (`lem:density-inequality-modularity`, `lem:balanced-density-inequality`,
  `lem:maximizer-union`, `lem:monoton_onion`, proof of `lem:onion-universality`(a)(b)).
- `appendix_iz.tex:84-121` (second half: `th:min-max-duality`(a)(b)), `248-250` (`lem:minimax`),
  `258-309` (proofs of `rho` lemmas).
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open SimpleGraph
open scoped ENNReal Finset

/-! ### 1. Basic Edge, Support, and `ENNReal` Ratio Identities for Graph-Cuts -/

section GraphCutHelpers

lemma support_sup_eq {V' : Type*} (A B : SimpleGraph V') :
    (A ⊔ B).support = A.support ∪ B.support := by
  ext v
  simp only [SimpleGraph.mem_support, SimpleGraph.sup_adj, Set.mem_union]
  exact ⟨fun ⟨w, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨w, h⟩) (fun h ↦ Or.inr ⟨w, h⟩),
    fun h ↦ h.elim (fun ⟨w, h⟩ ↦ ⟨w, Or.inl h⟩) (fun ⟨w, h⟩ ↦ ⟨w, Or.inr h⟩)⟩

private lemma support_inf_subset {V' : Type*} (A B : SimpleGraph V') :
    (A ⊓ B).support ⊆ A.support ∩ B.support :=
  Set.subset_inter (SimpleGraph.support_mono inf_le_left) (SimpleGraph.support_mono inf_le_right)

lemma edgeSet_sdiff_eq {V' : Type*} (K T : SimpleGraph V') :
    (K \ T).edgeSet = K.edgeSet \ T.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp

private lemma edgeSet_sdiff_ncard_eq_sub {V' : Type*} [Finite V'] {K T : SimpleGraph V'}
    (h : T ≤ K) : (K \ T).edgeSet.ncard = K.edgeSet.ncard - T.edgeSet.ncard := by
  rw [edgeSet_sdiff_eq, Set.ncard_sdiff (SimpleGraph.edgeSet_mono h) (Set.toFinite _)]

lemma edgeSet_sdiff_ncard_add {V' : Type*} [Finite V'] {T T' K : SimpleGraph V'}
    (h1 : T ≤ T') (h2 : T' ≤ K) :
    (K \ T).edgeSet.ncard = (T' \ T).edgeSet.ncard + (K \ T').edgeSet.ncard := by
  have h12 : T ≤ K := h1.trans h2
  have hle1 : T.edgeSet.ncard ≤ T'.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono h1) (Set.toFinite _)
  have hle2 : T'.edgeSet.ncard ≤ K.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono h2) (Set.toFinite _)
  rw [edgeSet_sdiff_ncard_eq_sub h12, edgeSet_sdiff_ncard_eq_sub h1, edgeSet_sdiff_ncard_eq_sub h2]
  omega

lemma support_sdiff_ncard_add {V' : Type*} [Finite V'] {T T' K : SimpleGraph V'}
    (h1 : T ≤ T') (h2 : T' ≤ K) :
    (K.support \ T.support).ncard =
      (T'.support \ T.support).ncard + (K.support \ T'.support).ncard := by
  have hs1 : T.support ⊆ T'.support := SimpleGraph.support_mono h1
  have hs2 : T'.support ⊆ K.support := SimpleGraph.support_mono h2
  have hle1 : T.support.ncard ≤ T'.support.ncard := Set.ncard_le_ncard hs1 (Set.toFinite _)
  have hle2 : T'.support.ncard ≤ K.support.ncard := Set.ncard_le_ncard hs2 (Set.toFinite _)
  rw [Set.ncard_sdiff (hs1.trans hs2) (Set.toFinite _), Set.ncard_sdiff hs1 (Set.toFinite _),
    Set.ncard_sdiff hs2 (Set.toFinite _)]
  omega

lemma edgeSet_sdiff_pos_of_lt {V' : Type*} [Finite V'] {T K : SimpleGraph V'} (h : T < K) :
    0 < (K \ T).edgeSet.ncard := by
  rw [Set.ncard_pos (Set.toFinite _)]
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : K.edgeSet ⊆ T.edgeSet := by
    intro e he
    by_contra heT
    have : e ∈ (K \ T).edgeSet := by rw [edgeSet_sdiff_eq]; exact ⟨he, heT⟩
    rw [hemp] at this
    exact this
  exact h.ne (le_antisymm h.le (SimpleGraph.edgeSet_subset_edgeSet.mp hsub))

lemma edgeSet_ncard_lt_of_lt {V' : Type*} [Finite V'] {T K : SimpleGraph V'} (h : T < K) :
    T.edgeSet.ncard < K.edgeSet.ncard := by
  have hpos := edgeSet_sdiff_pos_of_lt h
  rw [edgeSet_sdiff_ncard_eq_sub h.le] at hpos
  omega

@[simp]
lemma rhoCut_self {V' : Type*} (K : SimpleGraph V') : rhoCut K K = 0 := by
  rw [rhoCut_def]; simp

lemma rhoCut_pos_of_lt {V' : Type*} [Finite V'] {T K : SimpleGraph V'} (h : T < K) :
    0 < rhoCut K T := by
  rw [rhoCut_def]
  have he : (0 : ℝ≥0∞) < ((K \ T).edgeSet.ncard : ℝ≥0∞) := by
    exact_mod_cast edgeSet_sdiff_pos_of_lt h
  exact ENNReal.div_pos he.ne' (ENNReal.natCast_ne_top _)

private lemma ennreal_nat_div_le_div {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₁ * b₂ ≤ a₂ * b₁) (hb : b₂ = 0 → a₂ = 0 → a₁ = 0) :
    (a₁ : ℝ≥0∞) / (b₁ : ℝ≥0∞) ≤ (a₂ : ℝ≥0∞) / (b₂ : ℝ≥0∞) := by
  by_cases ha1 : a₁ = 0
  · simp [ha1]
  · by_cases hb2 : b₂ = 0
    · have ha2 : a₂ ≠ 0 := fun h ↦ ha1 (hb hb2 h)
      have ha2pos : (a₂ : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha2
      simp [hb2, ENNReal.div_zero ha2pos]
    · have hb1 : b₁ ≠ 0 := by
        intro h1
        rw [h1, mul_zero] at ha
        have : a₁ = 0 ∨ b₂ = 0 := Nat.mul_eq_zero.mp (Nat.le_zero.mp ha)
        exact this.elim ha1 hb2
      have h1 : (b₁ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb1
      have h2 : (b₂ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb2
      have hmul : (a₁ : ℝ≥0∞) * (b₂ : ℝ≥0∞) ≤ (a₂ : ℝ≥0∞) * (b₁ : ℝ≥0∞) := by exact_mod_cast ha
      calc (a₁ : ℝ≥0∞) / (b₁ : ℝ≥0∞)
          = ((a₁ : ℝ≥0∞) * (b₂ : ℝ≥0∞)) / ((b₁ : ℝ≥0∞) * (b₂ : ℝ≥0∞)) :=
              (ENNReal.mul_div_mul_right _ _ h2 (ENNReal.natCast_ne_top _)).symm
        _ ≤ ((a₂ : ℝ≥0∞) * (b₁ : ℝ≥0∞)) / ((b₁ : ℝ≥0∞) * (b₂ : ℝ≥0∞)) :=
              ENNReal.div_le_div_right hmul _
        _ = ((b₁ : ℝ≥0∞) * (a₂ : ℝ≥0∞)) / ((b₁ : ℝ≥0∞) * (b₂ : ℝ≥0∞)) := by
              rw [mul_comm (a₂ : ℝ≥0∞)]
        _ = (a₂ : ℝ≥0∞) / (b₂ : ℝ≥0∞) :=
              ENNReal.mul_div_mul_left _ _ h1 (ENNReal.natCast_ne_top _)

private lemma ennreal_nat_div_mul_le {a b c d : ℕ}
    (hle : (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞)) :
    a * d ≤ c * b := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · have htop : (a : ℝ≥0∞) / (b : ℝ≥0∞) = ⊤ := by
        rw [hb, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast ha)]
      rw [htop, top_le_iff] at hle
      by_cases hd : d = 0
      · subst hd; simp
      · exfalso
        have hlt : (c : ℝ≥0∞) / (d : ℝ≥0∞) < ⊤ :=
          ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by exact_mod_cast hd)
        exact hlt.ne hle
    · by_cases hd : d = 0
      · subst hd; simp
      · have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
        have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
        have hmul : ((a : ℝ≥0∞) / (b : ℝ≥0∞)) * ((b : ℝ≥0∞) * (d : ℝ≥0∞)) ≤
            ((c : ℝ≥0∞) / (d : ℝ≥0∞)) * ((b : ℝ≥0∞) * (d : ℝ≥0∞)) :=
          mul_le_mul' hle le_rfl
        have hl : ((a : ℝ≥0∞) / (b : ℝ≥0∞)) * ((b : ℝ≥0∞) * (d : ℝ≥0∞)) =
            (a : ℝ≥0∞) * (d : ℝ≥0∞) := by
          rw [← mul_assoc, ENNReal.div_mul_cancel hb' (ENNReal.natCast_ne_top _)]
        have hr : ((c : ℝ≥0∞) / (d : ℝ≥0∞)) * ((b : ℝ≥0∞) * (d : ℝ≥0∞)) =
            (c : ℝ≥0∞) * (b : ℝ≥0∞) := by
          rw [mul_comm (b : ℝ≥0∞) (d : ℝ≥0∞), ← mul_assoc,
            ENNReal.div_mul_cancel hd' (ENNReal.natCast_ne_top _)]
        rw [hl, hr] at hmul
        exact_mod_cast hmul

end GraphCutHelpers

/-! ### 2. Balanced Graph-Cuts and the Four $\rho$-Lemmas -/

section RhoLemmas

/-- A graph-cut `K | T` is *balanced* if `T ≤ K` and every intermediate subgraph `T ≤ T' ≤ K`
satisfies `ρ(T' | T) ≤ ρ(K | T)` (`lem:balanced-density-inequality`, `appendix_iz.tex:88`). -/
def IsBalancedGraphCut {V' : Type*} (K T : SimpleGraph V') : Prop :=
  T ≤ K ∧ ∀ T' : SimpleGraph V', T ≤ T' → T' ≤ K → rhoCut T' T ≤ rhoCut K T

lemma isBalancedGraphCut_def {V' : Type*} (K T : SimpleGraph V') :
    IsBalancedGraphCut K T ↔
      T ≤ K ∧ ∀ T' : SimpleGraph V', T ≤ T' → T' ≤ K → rhoCut T' T ≤ rhoCut K T := Iff.rfl

@[simp]
lemma isBalancedGraphCut_iff {V' : Type*} (K T : SimpleGraph V') :
    IsBalancedGraphCut K T ↔
      T ≤ K ∧ ∀ T' : SimpleGraph V', T ≤ T' → T' ≤ K → rhoCut T' T ≤ rhoCut K T := Iff.rfl

/-- `A < J ≤ H` maximizes `ρ(· | A)` among proper supergraphs of `A` inside `H`. -/
def IsRhoMaximizer {V' : Type*} (H A J : SimpleGraph V') : Prop :=
  A < J ∧ J ≤ H ∧ ∀ J' : SimpleGraph V', A < J' → J' ≤ H → rhoCut J' A ≤ rhoCut J A

lemma isRhoMaximizer_def {V' : Type*} (H A J : SimpleGraph V') :
    IsRhoMaximizer H A J ↔
      A < J ∧ J ≤ H ∧ ∀ J' : SimpleGraph V', A < J' → J' ≤ H → rhoCut J' A ≤ rhoCut J A := Iff.rfl

/-- `J` is the inclusion-maximal maximizer of `ρ(· | A)` inside `H`. -/
def IsMaximalRhoMaximizer {V' : Type*} (H A J : SimpleGraph V') : Prop :=
  IsRhoMaximizer H A J ∧ ∀ J' : SimpleGraph V', IsRhoMaximizer H A J' → J' ≤ J

lemma isMaximalRhoMaximizer_def {V' : Type*} (H A J : SimpleGraph V') :
    IsMaximalRhoMaximizer H A J ↔
      IsRhoMaximizer H A J ∧ ∀ J' : SimpleGraph V', IsRhoMaximizer H A J' → J' ≤ J := Iff.rfl

lemma IsRhoMaximizer.isBalancedGraphCut {V' : Type*} {H A J : SimpleGraph V'}
    (hJ : IsRhoMaximizer H A J) : IsBalancedGraphCut J A := by
  refine ⟨hJ.1.le, fun T' hAT hTJ ↦ ?_⟩
  rcases hAT.eq_or_lt with rfl | hlt
  · simp
  · exact hJ.2.2 T' hlt (hTJ.trans hJ.2.1)

/-- Modularity inequality (`lem:density-inequality-modularity`, `appendix_iz.tex:78-83`):
for all subgraphs `A, B`, `ρ(B | A ⊓ B) ≤ ρ(A ⊔ B | A)`. -/
theorem density_modularity {V' : Type*} [Finite V'] (A B : SimpleGraph V') :
    rhoCut B (A ⊓ B) ≤ rhoCut (A ⊔ B) A := by
  rw [rhoCut_def, rhoCut_def]
  have he : ((A ⊔ B) \ A).edgeSet = (B \ (A ⊓ B)).edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [edgeSet_sdiff_eq, Set.mem_sdiff, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
      SimpleGraph.inf_adj]
    tauto
  have hv : (A ⊔ B).support \ A.support ⊆ B.support \ (A ⊓ B).support := by
    intro v hv
    rw [Set.mem_sdiff, support_sup_eq] at hv
    rw [Set.mem_sdiff]
    exact ⟨hv.1.elim (fun h ↦ (hv.2 h).elim) id, fun h ↦ hv.2 (support_inf_subset A B h).1⟩
  rw [he]
  exact ENNReal.div_le_div_left
    (by exact_mod_cast Set.ncard_le_ncard hv (Set.toFinite _)) _

/-- Cross-multiplied balanced-cut density inequality (`lem:balanced-density-inequality`) valid for
every intermediate subgraph `T ≤ T' ≤ K` (including `T' = K` where both sides vanish). -/
theorem balanced_density_mul_ineq {V' : Type*} [Finite V'] {K T T' : SimpleGraph V'}
    (hbal : IsBalancedGraphCut K T) (h1 : T ≤ T') (h2 : T' ≤ K) :
    (K \ T).edgeSet.ncard * (K.support \ T'.support).ncard ≤
      (K \ T').edgeSet.ncard * (K.support \ T.support).ncard := by
  set e₁ := (T' \ T).edgeSet.ncard
  set e₂ := (K \ T').edgeSet.ncard
  set v₁ := (T'.support \ T.support).ncard
  set v₂ := (K.support \ T'.support).ncard
  have he : (K \ T).edgeSet.ncard = e₁ + e₂ := edgeSet_sdiff_ncard_add h1 h2
  have hv : (K.support \ T.support).ncard = v₁ + v₂ := support_sdiff_ncard_add h1 h2
  rw [he, hv]
  have hle := hbal.2 T' h1 h2
  rw [rhoCut_def, rhoCut_def, he, hv] at hle
  have hmul : e₁ * (v₁ + v₂) ≤ (e₁ + e₂) * v₁ := ennreal_nat_div_mul_le hle
  nlinarith

/-- Balanced-cut density inequality (`lem:balanced-density-inequality`, `appendix_iz.tex:88-90`):
if `K | T` is balanced and `T ≤ T' < K`, then `ρ(K | T) ≤ ρ(K | T')`. -/
theorem balanced_density_ineq {V' : Type*} [Finite V'] {K T T' : SimpleGraph V'}
    (hbal : IsBalancedGraphCut K T) (h1 : T ≤ T') (h2 : T' < K) :
    rhoCut K T ≤ rhoCut K T' := by
  rw [rhoCut_def, rhoCut_def]
  refine ennreal_nat_div_le_div (balanced_density_mul_ineq hbal h1 h2.le) ?_
  intro _ he0
  exact absurd he0 (edgeSet_sdiff_pos_of_lt h2).ne'

/-- Union density inequality under balancedness (`lem:maximizer-union`, `appendix_iz.tex:94-97`):
if `A ≤ J₁, J₂` and at least one of `J₁ | A`, `J₂ | A` is balanced, then
`min (ρ(J₁ | A)) (ρ(J₂ | A)) ≤ ρ(J₁ ⊔ J₂ | A)`. -/
theorem rhoCut_sup_ge_min {V' : Type*} [Finite V'] {A J₁ J₂ : SimpleGraph V'}
    (h1 : A ≤ J₁) (h2 : A ≤ J₂)
    (hbal : IsBalancedGraphCut J₁ A ∨ IsBalancedGraphCut J₂ A) :
    min (rhoCut J₁ A) (rhoCut J₂ A) ≤ rhoCut (J₁ ⊔ J₂) A := by
  wlog hbal₂ : IsBalancedGraphCut J₂ A generalizing J₁ J₂
  · rcases hbal with hbal₁ | hbal₂'
    · simpa only [min_comm, sup_comm] using this h2 h1 (Or.inr hbal₁) hbal₁
    · exact absurd hbal₂' hbal₂
  classical
  let _ := Fintype.ofFinite V'
  let E₁ := graphEdgeFinset J₁ \ graphEdgeFinset A
  let E₂ := graphEdgeFinset J₂ \ graphEdgeFinset A
  let E₀ := graphEdgeFinset (J₁ ⊓ J₂) \ graphEdgeFinset A
  let EU := graphEdgeFinset (J₁ ⊔ J₂) \ graphEdgeFinset A
  have hEU_eq : EU = E₁ ∪ E₂ := by
    ext e; simp [EU, E₁, E₂]; tauto
  have hE₀_eq : E₀ = E₁ ∩ E₂ := by
    ext e; simp [E₀, E₁, E₂]; tauto
  have heU : ((J₁ ⊔ J₂) \ A).edgeSet.ncard = EU.card := by
    rw [edgeSet_sdiff_ncard_eq_sub (le_sup_of_le_left h1), ← card_graphEdgeFinset,
      ← card_graphEdgeFinset, ← Finset.card_sdiff_of_subset
        (graphEdgeFinset_le_iff.mpr (le_sup_of_le_left h1))]
  have he1 : (J₁ \ A).edgeSet.ncard = E₁.card := by
    rw [edgeSet_sdiff_ncard_eq_sub h1, ← card_graphEdgeFinset, ← card_graphEdgeFinset,
      ← Finset.card_sdiff_of_subset (graphEdgeFinset_le_iff.mpr h1)]
  have he2 : (J₂ \ A).edgeSet.ncard = E₂.card := by
    rw [edgeSet_sdiff_ncard_eq_sub h2, ← card_graphEdgeFinset, ← card_graphEdgeFinset,
      ← Finset.card_sdiff_of_subset (graphEdgeFinset_le_iff.mpr h2)]
  have he0 : ((J₁ ⊓ J₂) \ A).edgeSet.ncard = E₀.card := by
    rw [edgeSet_sdiff_ncard_eq_sub (le_inf h1 h2), ← card_graphEdgeFinset, ← card_graphEdgeFinset,
      ← Finset.card_sdiff_of_subset (graphEdgeFinset_le_iff.mpr (le_inf h1 h2))]
  have hcardE : EU.card + E₀.card = E₁.card + E₂.card := by
    rw [hEU_eq, hE₀_eq, Finset.card_union_add_card_inter]
  have hE0_le1 : E₀.card ≤ E₁.card := by
    rw [hE₀_eq]; exact Finset.card_le_card Finset.inter_subset_left
  have hE0_le2 : E₀.card ≤ E₂.card := by
    rw [hE₀_eq]; exact Finset.card_le_card Finset.inter_subset_right
  set e₁ := (J₁ \ A).edgeSet.ncard
  set e₂ := (J₂ \ A).edgeSet.ncard
  set e₀ := ((J₁ ⊓ J₂) \ A).edgeSet.ncard
  set eU := ((J₁ ⊔ J₂) \ A).edgeSet.ncard
  have he_add : eU + e₀ = e₁ + e₂ := by rw [heU, he0, he1, he2]; exact hcardE
  have he0_le1 : e₀ ≤ e₁ := by rw [he0, he1]; exact hE0_le1
  have he0_le2 : e₀ ≤ e₂ := by rw [he0, he2]; exact hE0_le2
  set v₁ := (J₁.support \ A.support).ncard
  set v₂ := (J₂.support \ A.support).ncard
  set v₀ := ((J₁ ⊓ J₂).support \ A.support).ncard
  set vU := ((J₁ ⊔ J₂).support \ A.support).ncard
  have hvU_le : vU ≤ v₁ + v₂ - v₀ := by
    have hsU : (J₁ ⊔ J₂).support \ A.support =
        (J₁.support \ A.support) ∪ (J₂.support \ A.support) := by
      rw [support_sup_eq, Set.union_sdiff_distrib]
    have hinf_sub : (J₁ ⊓ J₂).support \ A.support ⊆
        (J₁.support \ A.support) ∩ (J₂.support \ A.support) := fun v hv ↦ by
      have hi := support_inf_subset J₁ J₂ hv.1
      exact ⟨⟨hi.1, hv.2⟩, ⟨hi.2, hv.2⟩⟩
    have hv0_le : v₀ ≤ ((J₁.support \ A.support) ∩ (J₂.support \ A.support)).ncard :=
      Set.ncard_le_ncard hinf_sub (Set.toFinite _)
    have hun := Set.ncard_union_add_ncard_inter (J₁.support \ A.support) (J₂.support \ A.support)
      (Set.toFinite _) (Set.toFinite _)
    rw [← hsU] at hun
    change vU + ((J₁.support \ A.support) ∩ (J₂.support \ A.support)).ncard = v₁ + v₂ at hun
    omega
  have hv1_le_vU : v₁ ≤ vU :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (SimpleGraph.support_mono le_sup_left))
      (Set.toFinite _)
  have hv0_le1 : v₀ ≤ v₁ :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (SimpleGraph.support_mono inf_le_left))
      (Set.toFinite _)
  have hv0_le2 : v₀ ≤ v₂ :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left (SimpleGraph.support_mono inf_le_right))
      (Set.toFinite _)
  rcases Nat.eq_zero_or_pos e₁ with he1_0 | he1_pos
  · rw [rhoCut_def, show (J₁ \ A).edgeSet.ncard = 0 from he1_0]; simp
  rcases Nat.eq_zero_or_pos e₂ with he2_0 | he2_pos
  · rw [rhoCut_def _ A, rhoCut_def J₂ A, show (J₂ \ A).edgeSet.ncard = 0 from he2_0]; simp
  by_cases hv₂0 : v₂ = 0
  · have hv0_0 : v₀ = 0 := by omega
    have he_ge : e₁ ≤ eU := by omega
    have hv_le : vU ≤ v₁ := by omega
    calc min (rhoCut J₁ A) (rhoCut J₂ A)
        ≤ rhoCut J₁ A := min_le_left _ _
      _ = (e₁ : ℝ≥0∞) / (v₁ : ℝ≥0∞) := by rw [rhoCut_def]
      _ ≤ (eU : ℝ≥0∞) / (vU : ℝ≥0∞) :=
          ENNReal.div_le_div (by exact_mod_cast he_ge) (by exact_mod_cast hv_le)
      _ = rhoCut (J₁ ⊔ J₂) A := by rw [rhoCut_def]
  · have hv2_pos : 0 < v₂ := Nat.pos_of_ne_zero hv₂0
    have hbal_step : e₂ * v₀ ≥ e₀ * v₂ := by
      have hbal_le := hbal₂.2 (J₁ ⊓ J₂) (le_inf h1 h2) inf_le_right
      rw [rhoCut_def, rhoCut_def] at hbal_le
      exact ennreal_nat_div_mul_le hbal_le
    have hstep2 : (e₂ - e₀) * v₂ ≥ e₂ * (v₂ - v₀) := by
      zify [he0_le2, hv0_le2]
      zify at hbal_step
      nlinarith
    by_cases hv₁0 : v₁ = 0
    · have hv0_0 : v₀ = 0 := by omega
      have he0_0 : e₀ = 0 := by
        rw [hv0_0, mul_zero] at hbal_step
        exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp hbal_step)).resolve_right hv₂0
      have he_ge : e₂ ≤ eU := by omega
      have hv_le : vU ≤ v₂ := by omega
      calc min (rhoCut J₁ A) (rhoCut J₂ A)
          ≤ rhoCut J₂ A := min_le_right _ _
        _ = (e₂ : ℝ≥0∞) / (v₂ : ℝ≥0∞) := by rw [rhoCut_def]
        _ ≤ (eU : ℝ≥0∞) / (vU : ℝ≥0∞) :=
            ENNReal.div_le_div (by exact_mod_cast he_ge) (by exact_mod_cast hv_le)
        _ = rhoCut (J₁ ⊔ J₂) A := by rw [rhoCut_def]
    · have hv1_pos : 0 < v₁ := Nat.pos_of_ne_zero hv₁0
      have hvU_pos : 0 < vU := lt_of_lt_of_le hv1_pos hv1_le_vU
      have hvU' : (vU : ℤ) ≤ v₁ + (v₂ - v₀) := by omega
      have heU' : (eU : ℤ) = e₁ + (e₂ - e₀) := by omega
      have hstep2' : (e₂ : ℤ) * (v₂ - v₀) ≤ (e₂ - e₀) * v₂ := by
        zify [he0_le2, hv0_le2] at hstep2 ⊢
        exact hstep2
      rw [rhoCut_def J₁ A, rhoCut_def J₂ A, rhoCut_def (J₁ ⊔ J₂) A, min_le_iff]
      by_cases h12 : e₁ * v₂ ≤ e₂ * v₁
      · left
        refine ennreal_nat_div_le_div ?_ fun h _ ↦ absurd h hvU_pos.ne'
        have h12' : (e₁ : ℤ) * v₂ ≤ e₂ * v₁ := by exact_mod_cast h12
        have hdiff_mul : (e₁ : ℤ) * (v₂ - v₀) * v₂ ≤ ((e₂ - e₀) * v₁) * v₂ := calc
          (e₁ : ℤ) * (v₂ - v₀) * v₂ = (e₁ * v₂) * (v₂ - v₀) := by ring
          _ ≤ (e₂ * v₁) * (v₂ - v₀) := mul_le_mul_of_nonneg_right h12' (by omega)
          _ = v₁ * (e₂ * (v₂ - v₀)) := by ring
          _ ≤ v₁ * ((e₂ - e₀) * v₂) := mul_le_mul_of_nonneg_left hstep2' (by omega)
          _ = ((e₂ - e₀) * v₁) * v₂ := by ring
        have hdiff : (e₁ : ℤ) * (v₂ - v₀) ≤ (e₂ - e₀) * v₁ :=
          Int.le_of_mul_le_mul_right hdiff_mul (by exact_mod_cast hv2_pos)
        have htot : (e₁ : ℤ) * vU ≤ eU * v₁ := calc
          (e₁ : ℤ) * vU ≤ e₁ * (v₁ + (v₂ - v₀)) :=
              mul_le_mul_of_nonneg_left hvU' (by omega)
          _ = e₁ * v₁ + e₁ * (v₂ - v₀) := by ring
          _ ≤ e₁ * v₁ + (e₂ - e₀) * v₁ := by linarith
          _ = eU * v₁ := by rw [heU']; ring
        exact_mod_cast htot
      · right
        have h21 : e₂ * v₁ ≤ e₁ * v₂ := by omega
        refine ennreal_nat_div_le_div ?_ fun h _ ↦ absurd h hvU_pos.ne'
        have h21' : (e₂ : ℤ) * v₁ ≤ e₁ * v₂ := by exact_mod_cast h21
        have htot : (e₂ : ℤ) * vU ≤ eU * v₂ := calc
          (e₂ : ℤ) * vU ≤ e₂ * (v₁ + (v₂ - v₀)) :=
              mul_le_mul_of_nonneg_left hvU' (by omega)
          _ = e₂ * v₁ + e₂ * (v₂ - v₀) := by ring
          _ ≤ e₁ * v₂ + (e₂ - e₀) * v₂ := add_le_add h21' hstep2'
          _ = eU * v₂ := by rw [heU']; ring
        exact_mod_cast htot

/-- Consecutive-layer monotonicity (`lem:monoton_onion`, `appendix_iz.tex:101-103`):
if `A < B ≤ C` and `B` maximizes `ρ(· | A)` up to `C`, then `ρ(C | B) ≤ ρ(B | A)`. -/
theorem rhoCut_le_of_isRhoMaximizer {V' : Type*} [Finite V'] {A B C : SimpleGraph V'}
    (hAB : A < B) (hBC : B ≤ C) (hmax : ∀ J', A < J' → J' ≤ C → rhoCut J' A ≤ rhoCut B A) :
    rhoCut C B ≤ rhoCut B A := by
  rcases hBC.eq_or_lt with rfl | hBC_lt
  · simp
  · have hAC : A < C := lt_of_lt_of_le hAB hBC
    have hle := hmax C hAC le_rfl
    rw [rhoCut_def, rhoCut_def, edgeSet_sdiff_ncard_add hAB.le hBC,
      support_sdiff_ncard_add hAB.le hBC] at hle
    set e₁ := (B \ A).edgeSet.ncard
    set v₁ := (B.support \ A.support).ncard
    set e₂ := (C \ B).edgeSet.ncard
    set v₂ := (C.support \ B.support).ncard
    have he2 : 0 < e₂ := edgeSet_sdiff_pos_of_lt hBC_lt
    by_cases hv1 : v₁ = 0
    · have he1 : 0 < e₁ := edgeSet_sdiff_pos_of_lt hAB
      rw [rhoCut_def C B, rhoCut_def B A, show (B.support \ A.support).ncard = 0 from hv1,
        Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast he1.ne')]
      exact le_top
    · have hv1_pos : 0 < v₁ := Nat.pos_of_ne_zero hv1
      have hmul := ennreal_nat_div_mul_le hle
      have hv2 : v₂ ≠ 0 := by
        intro hv2
        rw [hv2, add_zero, add_mul] at hmul
        have hpos : 0 < e₂ * v₁ := Nat.mul_pos he2 hv1_pos
        omega
      have hmul2 : e₂ * v₁ ≤ e₁ * v₂ := by
        rw [add_mul, mul_add] at hmul
        omega
      rw [rhoCut_def, rhoCut_def]
      exact ennreal_nat_div_le_div hmul2 (fun h _ ↦ absurd h hv1)

/-- Strict inequality version of `lem:monoton_onion` when `B` is the *maximal* maximizer up to
`C`: if `B < C`, then `ρ(C | B) < ρ(B | A)`. -/
theorem rhoCut_lt_of_isMaximalRhoMaximizer {V' : Type*} [Finite V'] {H A B C : SimpleGraph V'}
    (hB : IsMaximalRhoMaximizer H A B) (hBC : B < C) (hCH : C ≤ H) :
    rhoCut C B < rhoCut B A := by
  have hle := rhoCut_le_of_isRhoMaximizer hB.1.1 hBC.le
    fun J' hAJ' hJC ↦ hB.1.2.2 J' hAJ' (hJC.trans hCH)
  refine lt_of_le_of_ne hle fun heq ↦ hBC.not_ge (hB.2 C ⟨lt_trans hB.1.1 hBC, hCH, ?_⟩)
  intro J' hAJ' hJH
  refine (hB.1.2.2 J' hAJ' hJH).trans_eq ?_
  have he1 : 0 < (B \ A).edgeSet.ncard := edgeSet_sdiff_pos_of_lt hB.1.1
  have he2 : 0 < (C \ B).edgeSet.ncard := edgeSet_sdiff_pos_of_lt hBC
  by_cases hv1 : (B.support \ A.support).ncard = 0
  · have htopBA : rhoCut B A = ⊤ := by
      rw [rhoCut_def, hv1, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast he1.ne')]
    have htopCB : rhoCut C B = ⊤ := heq.trans htopBA
    have hv2 : (C.support \ B.support).ncard = 0 := by
      by_contra hv2
      have hfin : rhoCut C B < ⊤ := by
        rw [rhoCut_def]
        exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by exact_mod_cast hv2)
      exact hfin.ne htopCB
    have hvCA : (C.support \ A.support).ncard = 0 := by
      rw [support_sdiff_ncard_add hB.1.1.le hBC.le, hv1, hv2]
    have heCA : 0 < (C \ A).edgeSet.ncard := edgeSet_sdiff_pos_of_lt (lt_trans hB.1.1 hBC)
    have htopCA : rhoCut C A = ⊤ := by
      rw [rhoCut_def, hvCA, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast heCA.ne')]
    rw [htopBA, htopCA]
  · have hv2 : (C.support \ B.support).ncard ≠ 0 := by
      intro hv2
      have htop : rhoCut C B = ⊤ := by
        rw [rhoCut_def, hv2, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast he2.ne')]
      rw [htop] at heq
      have hfin : rhoCut B A < ⊤ := by
        rw [rhoCut_def]
        exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by exact_mod_cast hv1)
      exact hfin.ne heq.symm
    rw [rhoCut_def, rhoCut_def] at heq
    have hmul : (C \ B).edgeSet.ncard * (B.support \ A.support).ncard =
        (B \ A).edgeSet.ncard * (C.support \ B.support).ncard := by
      have ha : (C \ B).edgeSet.ncard * (B.support \ A.support).ncard ≤
          (B \ A).edgeSet.ncard * (C.support \ B.support).ncard :=
        ennreal_nat_div_mul_le heq.le
      have hb : (B \ A).edgeSet.ncard * (C.support \ B.support).ncard ≤
          (C \ B).edgeSet.ncard * (B.support \ A.support).ncard :=
        ennreal_nat_div_mul_le heq.ge
      omega
    rw [rhoCut_def, rhoCut_def, edgeSet_sdiff_ncard_add hB.1.1.le hBC.le,
      support_sdiff_ncard_add hB.1.1.le hBC.le]
    refine le_antisymm ?_ ?_
    · refine ennreal_nat_div_le_div ?_ (fun h _ ↦ absurd (by omega) hv1)
      rw [add_mul, mul_add]; omega
    · refine ennreal_nat_div_le_div ?_ (fun h _ ↦ absurd h hv1)
      rw [add_mul, mul_add]; omega

end RhoLemmas

/-! ### 3. Construction, Uniqueness, and Properties of the Onion Decomposition (`dfn:onion`) -/

section OnionConstruction

lemma exists_isMaximalRhoMaximizer {V' : Type*} [Finite V'] {H A : SimpleGraph V'}
    (hAH : A < H) : ∃ J : SimpleGraph V', IsMaximalRhoMaximizer H A J := by
  classical
  let _ := Fintype.ofFinite V'
  let M : Finset (SimpleGraph V') := Finset.univ.filter (fun J ↦ IsRhoMaximizer H A J)
  have hCand : (Finset.univ.filter (fun J : SimpleGraph V' ↦ A < J ∧ J ≤ H)).Nonempty :=
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAH, le_rfl⟩⟩
  obtain ⟨J₀, hJ₀mem, hJ₀max⟩ :=
    (Finset.univ.filter (fun J : SimpleGraph V' ↦ A < J ∧ J ≤ H)).exists_max_image
      (fun J ↦ rhoCut J A) hCand
  have hJ₀ : IsRhoMaximizer H A J₀ := by
    have hJ₀' := (Finset.mem_filter.mp hJ₀mem).2
    refine ⟨hJ₀'.1, hJ₀'.2, fun J' hAJ' hJH ↦ hJ₀max J' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hAJ', hJH⟩)⟩
  have hMne : M.Nonempty := ⟨J₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ₀⟩⟩
  have hsup_all : ∀ s : Finset (SimpleGraph V'), s.Nonempty →
      (∀ y ∈ s, IsRhoMaximizer H A y) → IsRhoMaximizer H A (s.sup id) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; simp at hs
    | @insert x s hx ih =>
      intro _ hall
      have hx' : IsRhoMaximizer H A x := hall x (Finset.mem_insert_self x s)
      by_cases hs : s.Nonempty
      · have hsy : IsRhoMaximizer H A (s.sup id) :=
          ih hs fun y hy ↦ hall y (Finset.mem_insert_of_mem hy)
        have heq_val : rhoCut x A = rhoCut (s.sup id) A :=
          le_antisymm (hsy.2.2 x hx'.1 hx'.2.1) (hx'.2.2 (s.sup id) hsy.1 hsy.2.1)
        have hsup := rhoCut_sup_ge_min hx'.1.le hsy.1.le (Or.inl hx'.isBalancedGraphCut)
        rw [heq_val, min_self] at hsup
        rw [Finset.sup_insert]
        refine ⟨lt_of_lt_of_le hx'.1 le_sup_left, sup_le hx'.2.1 hsy.2.1, fun J' hAJ' hJH ↦ ?_⟩
        exact (hsy.2.2 J' hAJ' hJH).trans hsup
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_insert, Finset.sup_empty,
          id_eq, sup_bot_eq]
        exact hx'
  have hJmax_mem : IsRhoMaximizer H A (M.sup id) :=
    hsup_all M hMne fun y hy ↦ (Finset.mem_filter.mp hy).2
  exact ⟨M.sup id, hJmax_mem, fun J' hJ' ↦
    Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩)⟩

/-- Chooses the unique maximal maximizer of `ρ(· | A)` strictly above `A` inside `H` (or `H` if
`¬ A < H`). -/
noncomputable def nextOnionLayer {V' : Type*} [Finite V'] (H A : SimpleGraph V') :
    SimpleGraph V' :=
  by classical exact
    if h : A < H then (exists_isMaximalRhoMaximizer h).choose else H

lemma nextOnionLayer_spec {V' : Type*} [Finite V'] {H A : SimpleGraph V'} (h : A < H) :
    IsMaximalRhoMaximizer H A (nextOnionLayer H A) := by
  dsimp only [nextOnionLayer]
  split_ifs
  exact (exists_isMaximalRhoMaximizer h).choose_spec

lemma nextOnionLayer_eq_of_isMaximal {V' : Type*} [Finite V'] {H A J : SimpleGraph V'}
    (hJ : IsMaximalRhoMaximizer H A J) : nextOnionLayer H A = J := by
  have hspec := nextOnionLayer_spec (lt_of_lt_of_le hJ.1.1 hJ.1.2.1)
  exact le_antisymm (hJ.2 _ hspec.1) (hspec.2 J hJ.1)

/-- Recursive onion decomposition chain `J^(0) = ⊥, J^(1), ...` of `H` (`dfn:onion`,
`non-sparse_iz.tex:161-170`). -/
noncomputable def onionLayer {V' : Type*} [Finite V'] (H : SimpleGraph V') : ℕ → SimpleGraph V'
  | 0 => ⊥
  | t + 1 => by
    classical
    exact let prev := onionLayer H t
      if prev < H then nextOnionLayer H prev else H

@[simp]
lemma onionLayer_zero {V' : Type*} [Finite V'] (H : SimpleGraph V') : onionLayer H 0 = ⊥ := rfl

lemma onionLayer_succ_of_lt {V' : Type*} [Finite V'] {H : SimpleGraph V'} {t : ℕ}
    (hlt : onionLayer H t < H) :
    onionLayer H (t + 1) = nextOnionLayer H (onionLayer H t) := by
  dsimp only [onionLayer]
  split_ifs
  rfl

lemma onionLayer_le {V' : Type*} [Finite V'] (H : SimpleGraph V') (t : ℕ) :
    onionLayer H t ≤ H := by
  induction t with
  | zero => exact bot_le
  | succ t ih =>
    dsimp only [onionLayer]
    split_ifs with hlt
    · exact (nextOnionLayer_spec hlt).1.2.1
    · exact le_rfl

lemma onionLayer_mono {V' : Type*} [Finite V'] (H : SimpleGraph V') : Monotone (onionLayer H) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  dsimp only [onionLayer]
  split_ifs with hlt
  · exact (nextOnionLayer_spec hlt).1.1.le
  · exact onionLayer_le H t

lemma exists_onionLayer_eq_self {V' : Type*} [Finite V'] (H : SimpleGraph V') :
    ∃ m : ℕ, onionLayer H m = H := by
  have hstep : ∀ t : ℕ, onionLayer H t ≠ H →
      (onionLayer H t).edgeSet.ncard < (onionLayer H (t + 1)).edgeSet.ncard := by
    intro t hne
    have hlt : onionLayer H t < H := lt_of_le_of_ne (onionLayer_le H t) hne
    rw [onionLayer_succ_of_lt hlt]
    exact edgeSet_ncard_lt_of_lt (nextOnionLayer_spec hlt).1.1
  by_contra hnone
  push Not at hnone
  have hinc : ∀ t : ℕ, t ≤ (onionLayer H t).edgeSet.ncard := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := hstep t (hnone t)
      omega
  have hle : ∀ t : ℕ, (onionLayer H t).edgeSet.ncard ≤ H.edgeSet.ncard := fun t ↦
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (onionLayer_le H t)) (Set.toFinite _)
  have := (hinc (H.edgeSet.ncard + 1)).trans (hle (H.edgeSet.ncard + 1))
  omega

/-- Number of layers `M = M(H) ≤ |H|` in the onion decomposition of `H` (`dfn:onion`). -/
noncomputable def onionLength {V' : Type*} [Finite V'] (H : SimpleGraph V') : ℕ :=
  by classical exact Nat.find (exists_onionLayer_eq_self H)

lemma onionLayer_onionLength {V' : Type*} [Finite V'] (H : SimpleGraph V') :
    onionLayer H (onionLength H) = H := by
  classical
  exact Nat.find_spec (exists_onionLayer_eq_self H)

lemma onionLayer_lt_of_lt_onionLength {V' : Type*} [Finite V'] {H : SimpleGraph V'} {t : ℕ}
    (ht : t < onionLength H) : onionLayer H t < H := by
  classical
  refine lt_of_le_of_ne (onionLayer_le H t) ?_
  exact Nat.find_min (exists_onionLayer_eq_self H) ht

lemma onionLayer_strictMono_le {V' : Type*} [Finite V'] {H : SimpleGraph V'} {t : ℕ}
    (ht : t < onionLength H) : onionLayer H t < onionLayer H (t + 1) := by
  have hlt := onionLayer_lt_of_lt_onionLength ht
  rw [onionLayer_succ_of_lt hlt]
  exact (nextOnionLayer_spec hlt).1.1

lemma onionLayer_isMaximalRhoMaximizer {V' : Type*} [Finite V'] {H : SimpleGraph V'} {t : ℕ}
    (ht : t < onionLength H) :
    IsMaximalRhoMaximizer H (onionLayer H t) (onionLayer H (t + 1)) := by
  have hlt := onionLayer_lt_of_lt_onionLength ht
  rw [onionLayer_succ_of_lt hlt]
  exact nextOnionLayer_spec hlt

lemma onionLayer_strictMono {V' : Type*} [Finite V'] {H : SimpleGraph V'} {s t : ℕ}
    (hst : s < t) (ht : t ≤ onionLength H) : onionLayer H s < onionLayer H t := by
  have : ∀ d : ℕ, s + d + 1 ≤ onionLength H → onionLayer H s < onionLayer H (s + d + 1) := by
    intro d
    induction d with
    | zero => intro hd; exact onionLayer_strictMono_le (by omega)
    | succ d ih =>
      intro hd
      exact lt_trans (ih (by omega)) (onionLayer_strictMono_le (by omega))
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d + 1 := ⟨t - s - 1, by omega⟩
  exact this d ht

lemma onionLength_le_edgeSet_ncard {V' : Type*} [Finite V'] (H : SimpleGraph V') :
    onionLength H ≤ H.edgeSet.ncard := by
  have hinc : ∀ t ≤ onionLength H, t ≤ (onionLayer H t).edgeSet.ncard := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have := edgeSet_ncard_lt_of_lt (onionLayer_strictMono_le (by omega : t < onionLength H))
      have := ih (by omega)
      omega
  simpa [onionLayer_onionLength H] using hinc (onionLength H) le_rfl

@[simp]
lemma onionLength_bot {V' : Type*} [Finite V'] :
    onionLength (⊥ : SimpleGraph V') = 0 := by
  classical
  have h0 : onionLayer (⊥ : SimpleGraph V') 0 = ⊥ := rfl
  exact Nat.le_zero.mp (Nat.find_min' (exists_onionLayer_eq_self ⊥) h0)

lemma onionLength_pos_iff {V' : Type*} [Finite V'] {H : SimpleGraph V'} :
    0 < onionLength H ↔ H ≠ ⊥ := by
  constructor
  · intro hpos hbot; subst hbot; simp at hpos
  · intro hne
    by_contra h0
    have hlen : onionLength H = 0 := by omega
    have heq := onionLayer_onionLength H
    rw [hlen, onionLayer_zero] at heq
    exact hne heq.symm

/-- Uniqueness of the onion decomposition (`lem:onion-universality`(a), `non-sparse_iz.tex:187`):
any maximal-density peeling chain from `⊥` to `H` coincides with `onionLayer H` and `onionLength H`.
-/
theorem onionLayer_unique {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    {J : ℕ → SimpleGraph V'} {M : ℕ} (hJ0 : J 0 = ⊥) (hJM : J M = H)
    (hstep : ∀ t < M, IsMaximalRhoMaximizer H (J t) (J (t + 1))) :
    M = onionLength H ∧ ∀ t ≤ M, J t = onionLayer H t := by
  have hprefix : ∀ t ≤ M, t ≤ onionLength H → J t = onionLayer H t := by
    intro t htM hton
    induction t with
    | zero => rw [hJ0, onionLayer_zero]
    | succ t ih =>
      have ht_eq := ih (by omega) (by omega)
      rw [onionLayer_succ_of_lt (onionLayer_lt_of_lt_onionLength (by omega))]
      have hmax := hstep t (by omega)
      rw [ht_eq] at hmax
      exact (nextOnionLayer_eq_of_isMaximal hmax).symm
  have hle1 : M ≤ onionLength H := by
    by_contra hgt
    have ht : onionLength H < M := Nat.lt_of_not_ge hgt
    have heq := hprefix (onionLength H) ht.le le_rfl
    rw [onionLayer_onionLength] at heq
    have hstep_len := (hstep (onionLength H) ht).1
    rw [heq] at hstep_len
    exact (lt_of_lt_of_le hstep_len.1 hstep_len.2.1).false
  have hle2 : onionLength H ≤ M := by
    by_contra hgt
    have ht : M < onionLength H := Nat.lt_of_not_ge hgt
    have heq := hprefix M le_rfl ht.le
    rw [hJM] at heq
    have hlt := onionLayer_lt_of_lt_onionLength ht
    rw [← heq] at hlt
    exact hlt.false
  have hMeq : M = onionLength H := le_antisymm hle1 hle2
  exact ⟨hMeq, fun t htM ↦ hprefix t htM (hMeq ▸ htM)⟩

/-- Strict anti-monotonicity of onion layer cut densities (`lem:monoton_onion`, strict form):
for `t + 1 < onionLength H`, `ρ(J^(t+2) | J^(t+1)) < ρ(J^(t+1) | J^(t))`. -/
theorem onionLayer_rhoCut_strictAnti {V' : Type*} [Finite V'] {H : SimpleGraph V'} {t : ℕ}
    (ht : t + 1 < onionLength H) :
    rhoCut (onionLayer H (t + 2)) (onionLayer H (t + 1)) <
      rhoCut (onionLayer H (t + 1)) (onionLayer H t) :=
  rhoCut_lt_of_isMaximalRhoMaximizer (onionLayer_isMaximalRhoMaximizer (by omega))
    (onionLayer_strictMono_le ht) (onionLayer_le H _)

/-- Non-increasing monotonicity of onion layer cut densities (`lem:monoton_onion`,
`appendix_iz.tex:101-103`): if `s ≤ t` and `t < onionLength H`, then
`ρ(J^(t+1) | J^(t)) ≤ ρ(J^(s+1) | J^(s))`. -/
theorem onionLayer_rhoCut_anti {V' : Type*} [Finite V'] {H : SimpleGraph V'} {s t : ℕ}
    (hst : s ≤ t) (ht : t < onionLength H) :
    rhoCut (onionLayer H (t + 1)) (onionLayer H t) ≤
      rhoCut (onionLayer H (s + 1)) (onionLayer H s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => simp
  | succ d ih =>
    exact (onionLayer_rhoCut_strictAnti (by omega : s + d + 1 < onionLength H)).le.trans
      (ih (by omega))

/-- Every onion layer `J^(t)` (`t ≤ M`) is vertex-induced in `H`: any edge of `H` with both
endpoints in `V(J^(t))` already belongs to `J^(t)`. -/
theorem onionLayer_isInduced {V' : Type*} [Finite V'] (H : SimpleGraph V') (t : ℕ)
    (ht : t ≤ onionLength H) :
    ∀ u v : V', H.Adj u v → u ∈ (onionLayer H t).support → v ∈ (onionLayer H t).support →
      (onionLayer H t).Adj u v := by
  induction t with
  | zero => intro u _ _ hu; simp at hu
  | succ t ih =>
    intro u v huv hu hv
    by_contra hnot
    have hmax := onionLayer_isMaximalRhoMaximizer (by omega : t < onionLength H)
    set J := onionLayer H (t + 1)
    set Jprev := onionLayer H t
    set J' := J ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hJ'lt : J < J' := lt_of_le_of_ne le_sup_left fun heq ↦ by
      have hadj : J'.Adj u v := Or.inr ⟨rfl, huv.ne⟩
      rw [← heq] at hadj
      exact hnot hadj
    have hJ'leH : J' ≤ H := sup_le hmax.1.2.1 fun a b hab ↦ by
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    have hsupp : J'.support = J.support := by
      refine Set.Subset.antisymm ?_ (SimpleGraph.support_mono le_sup_left)
      intro x hx
      rw [support_sup_eq] at hx
      rcases hx with hx | ⟨y, hy⟩
      · exact hx
      · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
        rcases hy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hprev_lt : Jprev < J' := lt_trans hmax.1.1 hJ'lt
    have he_lt : (J \ Jprev).edgeSet.ncard < (J' \ Jprev).edgeSet.ncard := by
      rw [edgeSet_sdiff_ncard_eq_sub hmax.1.1.le, edgeSet_sdiff_ncard_eq_sub hprev_lt.le]
      have := edgeSet_ncard_lt_of_lt hJ'lt
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hmax.1.1.le) (Set.toFinite _)
      omega
    have hv_eq : (J'.support \ Jprev.support).ncard = (J.support \ Jprev.support).ncard := by
      rw [hsupp]
    have htop_imp : (J.support \ Jprev.support).ncard = 0 → False := by
      intro hv0
      have hemp : J.support ⊆ Jprev.support := by
        have hdiff0 := (Set.ncard_eq_zero (Set.toFinite _)).mp hv0
        exact Set.sdiff_eq_empty.mp hdiff0
      have e_diff : (J \ Jprev).edgeSet.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        exact edgeSet_sdiff_pos_of_lt hmax.1.1
      obtain ⟨e, he⟩ := e_diff
      induction e using Sym2.ind with | _ a b =>
      rw [edgeSet_sdiff_eq, Set.mem_sdiff, SimpleGraph.mem_edgeSet] at he
      have hadj : J.Adj a b := he.1
      have ha : a ∈ Jprev.support := hemp ⟨b, hadj⟩
      have hb : b ∈ Jprev.support := hemp ⟨a, hadj.symm⟩
      exact he.2 (ih (by omega) a b (hmax.1.2.1 hadj) ha hb)
    have hv_pos : 0 < (J.support \ Jprev.support).ncard := Nat.pos_of_ne_zero htop_imp
    have hle_max := hmax.1.2.2 J' hprev_lt hJ'leH
    rw [rhoCut_def, rhoCut_def, hv_eq] at hle_max
    have hmul := ennreal_nat_div_mul_le hle_max
    nlinarith

lemma onionLayer_support_sdiff_nonempty {V' : Type*} [Finite V'] {H : SimpleGraph V'} {t : ℕ}
    (ht : t < onionLength H) :
    ((onionLayer H (t + 1)).support \ (onionLayer H t).support).Nonempty := by
  rw [← Set.ncard_pos (Set.toFinite _)]
  by_contra h0
  have hv0 : ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard = 0 := by omega
  have hemp : (onionLayer H (t + 1)).support ⊆ (onionLayer H t).support :=
    Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hv0)
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (edgeSet_sdiff_pos_of_lt (onionLayer_strictMono_le ht))
  induction e using Sym2.ind with | _ a b =>
  rw [edgeSet_sdiff_eq, Set.mem_sdiff, SimpleGraph.mem_edgeSet] at he
  have hadj : (onionLayer H (t + 1)).Adj a b := he.1
  exact he.2 (onionLayer_isInduced H t ht.le a b (onionLayer_le H (t + 1) hadj)
    (hemp ⟨b, hadj⟩) (hemp ⟨a, hadj.symm⟩))

lemma rhoCut_onionLayer_lt_top {V' : Type*} [Finite V'] {H : SimpleGraph V'} {t : ℕ}
    (ht : t < onionLength H) :
    rhoCut (onionLayer H (t + 1)) (onionLayer H t) < ⊤ := by
  rw [rhoCut_def]
  exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
    (by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr
      (onionLayer_support_sdiff_nonempty ht)).ne')

end OnionConstruction

/-! ### 4. Simplifying $\rho_q$ and $\varphi_q$, and Minimax Duality (`th:min-max-duality`) -/

section OnionDuality

/-- Existence and uniqueness of the onion index `t < onionLength H` bracketed by
`|J^(t)| ≤ q |H| < |J^(t+1)|` (`lem:onion-universality`(b)). -/
lemma existsUnique_onionIndex {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    (hH : 0 < H.edgeSet.ncard) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃! t : ℕ, t < onionLength H ∧
      ((onionLayer H t).edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) ∧
      q * (H.edgeSet.ncard : ℝ) < ((onionLayer H (t + 1)).edgeSet.ncard : ℝ) := by
  have hHne : H ≠ ⊥ := fun hbot ↦ by subst hbot; simp at hH
  have hMpos : 0 < onionLength H := onionLength_pos_iff.mpr hHne
  have hqH_lt : q * (H.edgeSet.ncard : ℝ) < (H.edgeSet.ncard : ℝ) := by
    nlinarith [show (0 : ℝ) < H.edgeSet.ncard from by exact_mod_cast hH]
  have hset_ne : ∃ s : ℕ, s ≤ onionLength H ∧
      q * (H.edgeSet.ncard : ℝ) < ((onionLayer H s).edgeSet.ncard : ℝ) :=
    ⟨onionLength H, le_rfl, by simpa [onionLayer_onionLength H] using hqH_lt⟩
  classical
  let s := Nat.find hset_ne
  have hs_spec := Nat.find_spec hset_ne
  have hs_pos : 0 < s := by
    by_contra hs0
    have h0 : s = 0 := by omega
    have hlt : q * (H.edgeSet.ncard : ℝ) < ((onionLayer H 0).edgeSet.ncard : ℝ) := by
      simpa [s, h0] using hs_spec.2
    rw [onionLayer_zero] at hlt
    simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, Nat.cast_zero] at hlt
    nlinarith [show (0 : ℝ) ≤ H.edgeSet.ncard from Nat.cast_nonneg _]
  let t := s - 1
  have ht_lt : t < onionLength H := by omega
  have ht_le : ((onionLayer H t).edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hset_ne (by omega : t < s) ⟨by omega, hgt⟩
  have ht_succ : q * (H.edgeSet.ncard : ℝ) < ((onionLayer H (t + 1)).edgeSet.ncard : ℝ) := by
    simpa [t, Nat.sub_add_cancel hs_pos] using hs_spec.2
  refine ⟨t, ⟨ht_lt, ht_le, ht_succ⟩, fun t' ⟨ht'lt, ht'le, ht'succ⟩ ↦ ?_⟩
  have hcard_mono : ∀ {a b : ℕ}, a ≤ b →
      ((onionLayer H a).edgeSet.ncard : ℝ) ≤ ((onionLayer H b).edgeSet.ncard : ℝ) :=
    fun {a b} hab ↦ Nat.cast_le.mpr
      (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (onionLayer_mono H hab)) (Set.toFinite _))
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hcard_mono (show t' + 1 ≤ t by omega); linarith
  · have := hcard_mono (show t + 1 ≤ t' by omega); linarith

/-- Characterization of `ρ_q` via the onion decomposition (`lem:onion-universality`(b),
`appendix_iz.tex:114-131`). -/
theorem rhoThresh_eq_onionLayer {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    (hH : 0 < H.edgeSet.ncard) {q : ℝ} (hq1 : q < 1) {t : ℕ}
    (ht : t < onionLength H) (hlo : ((onionLayer H t).edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard)
    (hhi : q * (H.edgeSet.ncard : ℝ) < ((onionLayer H (t + 1)).edgeSet.ncard : ℝ)) :
    rhoThresh H q = rhoCut (onionLayer H (t + 1)) (onionLayer H t) := by
  refine le_antisymm ?_ ?_
  · calc rhoThresh H q
        ≤ ⨆ (J : SimpleGraph V') (_ : onionLayer H t < J) (_ : J ≤ H),
            rhoCut J (onionLayer H t) :=
          (iInf₂_le (onionLayer H t) (onionLayer_le H t)).trans (iInf_le _ hlo)
      _ ≤ rhoCut (onionLayer H (t + 1)) (onionLayer H t) := by
          refine iSup₂_le fun J hJt ↦ iSup_le fun hJH ↦ ?_
          exact (onionLayer_isMaximalRhoMaximizer ht).1.2.2 J hJt hJH
  · refine le_iInf₂ fun Sstar hSH ↦ le_iInf fun hSstarCard ↦ ?_
    have hnotH : ¬ onionLayer H (onionLength H) ≤ Sstar := by
      rw [onionLayer_onionLength H]
      intro hle
      have hcard : H.edgeSet.ncard ≤ Sstar.edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle) (Set.toFinite _)
      have hlt : q * (H.edgeSet.ncard : ℝ) < (H.edgeSet.ncard : ℝ) := by
        nlinarith [show (0 : ℝ) < H.edgeSet.ncard from by exact_mod_cast hH]
      have : (H.edgeSet.ncard : ℝ) ≤ Sstar.edgeSet.ncard := by exact_mod_cast hcard
      linarith
    have hex_le : ∃ r ≤ onionLength H, onionLayer H r ≤ Sstar ∧
        ∀ r' ≤ onionLength H, onionLayer H r' ≤ Sstar → r' ≤ r := by
      classical
      let R := (Finset.range (onionLength H + 1)).filter (fun r ↦ onionLayer H r ≤ Sstar)
      have hRne : R.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by rw [onionLayer_zero]; exact bot_le⟩⟩
      obtain ⟨r, hrmem, hrmax⟩ := R.exists_max_image id hRne
      have hr := Finset.mem_filter.mp hrmem
      exact ⟨r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr.1), hr.2, fun r' hr' hle ↦
        hrmax r' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr'), hle⟩)⟩
    obtain ⟨r, hr_le, hr_sub, hr_max⟩ := hex_le
    have hr_lt : r < onionLength H := lt_of_le_of_ne hr_le fun hEq ↦ hnotH (hEq ▸ hr_sub)
    have hnot_succ : ¬ onionLayer H (r + 1) ≤ Sstar := fun hle ↦ by
      have := hr_max (r + 1) hr_lt hle
      omega
    have hr_le_t : r ≤ t := by
      by_contra hgt
      have htr : t + 1 ≤ r := by omega
      have hcard1 : (onionLayer H (t + 1)).edgeSet.ncard ≤ (onionLayer H r).edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (onionLayer_mono H htr)) (Set.toFinite _)
      have hcard2 : (onionLayer H r).edgeSet.ncard ≤ Sstar.edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hr_sub) (Set.toFinite _)
      have : ((onionLayer H (t + 1)).edgeSet.ncard : ℝ) ≤ Sstar.edgeSet.ncard := by
        exact_mod_cast hcard1.trans hcard2
      linarith
    set Jtilde := onionLayer H (r + 1) ⊔ Sstar
    set Stilde := onionLayer H (r + 1) ⊓ Sstar
    have hSJtilde : Sstar < Jtilde := lt_of_le_of_ne le_sup_right fun hEq ↦
      hnot_succ (le_sup_left.trans hEq.symm.le)
    have hJtildeH : Jtilde ≤ H := sup_le (onionLayer_le H (r + 1)) hSH
    have hStilde_lt : Stilde < onionLayer H (r + 1) := lt_of_le_of_ne inf_le_left fun hEq ↦
      hnot_succ (hEq.symm.le.trans inf_le_right)
    have hbal : IsBalancedGraphCut (onionLayer H (r + 1)) (onionLayer H r) :=
      (onionLayer_isMaximalRhoMaximizer hr_lt).1.isBalancedGraphCut
    have hstep1 := onionLayer_rhoCut_anti hr_le_t ht
    have hstep2 := balanced_density_ineq hbal (le_inf (onionLayer_mono H (Nat.le_succ r)) hr_sub)
      hStilde_lt
    have hstep3 := density_modularity Sstar (onionLayer H (r + 1))
    rw [sup_comm, inf_comm] at hstep3
    have hstep4 : rhoCut Jtilde Sstar ≤
        ⨆ (J : SimpleGraph V') (_ : Sstar < J) (_ : J ≤ H), rhoCut J Sstar :=
      calc rhoCut Jtilde Sstar
          ≤ ⨆ (_ : Jtilde ≤ H), rhoCut Jtilde Sstar :=
              le_iSup (fun _ : Jtilde ≤ H ↦ rhoCut Jtilde Sstar) hJtildeH
        _ ≤ ⨆ (_ : Sstar < Jtilde) (_ : Jtilde ≤ H), rhoCut Jtilde Sstar :=
              le_iSup (fun _ : Sstar < Jtilde ↦
                ⨆ (_ : Jtilde ≤ H), rhoCut Jtilde Sstar) hSJtilde
        _ ≤ ⨆ (J : SimpleGraph V') (_ : Sstar < J) (_ : J ≤ H), rhoCut J Sstar :=
              le_iSup (fun J : SimpleGraph V' ↦
                ⨆ (_ : Sstar < J) (_ : J ≤ H), rhoCut J Sstar) Jtilde
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Characterization of `φ_q` via the onion decomposition (`lem:onion-universality`(b),
`non-sparse_iz.tex:188-192`). -/
theorem phiThresh_eq_onionLayer {n : ℕ} {H : SimpleGraph (Fin n)} (hH : 0 < H.edgeSet.ncard)
    {q : ℝ} (hq1 : q < 1) {t : ℕ} (ht : t < onionLength H)
    (hlo : ((onionLayer H t).edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard)
    (hhi : q * (H.edgeSet.ncard : ℝ) < ((onionLayer H (t + 1)).edgeSet.ncard : ℝ)) :
    phiThresh n H q = edgeThresh n (rhoCut (onionLayer H (t + 1)) (onionLayer H t)) ∧
      phiThresh n H q = (n : ℝ) ^ (- ((((onionLayer H (t + 1)).support \
        (onionLayer H t).support).ncard : ℝ) /
        (((onionLayer H (t + 1)) \ (onionLayer H t)).edgeSet.ncard : ℝ))) := by
  have hrho := rhoThresh_eq_onionLayer hH hq1 ht hlo hhi
  have hphi : phiThresh n H q = edgeThresh n (rhoCut (onionLayer H (t + 1)) (onionLayer H t)) := by
    rw [phiThresh_of_lt_one H hq1, hrho]
  refine ⟨hphi, ?_⟩
  rw [hphi, edgeThresh_def]
  have hpos := rhoCut_pos_of_lt (onionLayer_strictMono_le ht)
  split_ifs with h0
  · exact absurd h0 hpos.ne'
  · rw [rhoCut_def]
    set e : ℕ := ((onionLayer H (t + 1)) \ (onionLayer H t)).edgeSet.ncard
    set v : ℕ := ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard
    have he : 0 < e := edgeSet_sdiff_pos_of_lt (onionLayer_strictMono_le ht)
    have hv : 0 < v := (Set.ncard_pos (Set.toFinite _)).mpr (onionLayer_support_sdiff_nonempty ht)
    have hv' : (v : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv.ne'
    rw [ENNReal.inv_div (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl hv'), ENNReal.toReal_div]
    simp

private lemma onion_layer_sdiff_edge_sum_aux {V' : Type*} [Finite V'] {H S : SimpleGraph V'}
    (k : ℕ) (hk : k ≤ onionLength H) (hSJ : S ≤ onionLayer H k) :
    ∑ i ∈ Finset.range k,
      ((onionLayer H (i + 1)) \ (onionLayer H i ⊔ (S ⊓ onionLayer H (i + 1)))).edgeSet.ncard =
      ((onionLayer H k) \ S).edgeSet.ncard := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk_le : k ≤ onionLength H := by omega
    have ih' := ih hk_le (inf_le_right : S ⊓ onionLayer H k ≤ onionLayer H k)
    have hlayer : ∀ i ∈ Finset.range k,
        (S ⊓ onionLayer H k) ⊓ onionLayer H (i + 1) = S ⊓ onionLayer H (i + 1) := by
      intro i hi
      have hi_le : i + 1 ≤ k := Finset.mem_range.mp hi
      rw [inf_assoc, inf_eq_right.mpr (onionLayer_mono H hi_le)]
    have hsum_eq :
        (∑ i ∈ Finset.range k,
          ((onionLayer H (i + 1)) \
            (onionLayer H i ⊔ ((S ⊓ onionLayer H k) ⊓ onionLayer H (i + 1)))).edgeSet.ncard) =
          ∑ i ∈ Finset.range k,
            ((onionLayer H (i + 1)) \
              (onionLayer H i ⊔ (S ⊓ onionLayer H (i + 1)))).edgeSet.ncard :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hlayer i hi]
    rw [hsum_eq] at ih'
    rw [ih']
    have he1 : (onionLayer H k \ (S ⊓ onionLayer H k)).edgeSet.ncard =
        (onionLayer H k).edgeSet.ncard - (S ⊓ onionLayer H k).edgeSet.ncard :=
      edgeSet_sdiff_ncard_eq_sub inf_le_right
    have hmid_le : onionLayer H k ⊔ (S ⊓ onionLayer H (k + 1)) ≤ onionLayer H (k + 1) :=
      sup_le (onionLayer_mono H (Nat.le_succ k)) inf_le_right
    have he2 : (onionLayer H (k + 1) \ (onionLayer H k ⊔ (S ⊓ onionLayer H (k + 1)))).edgeSet.ncard
        = (onionLayer H (k + 1)).edgeSet.ncard -
          (onionLayer H k ⊔ (S ⊓ onionLayer H (k + 1))).edgeSet.ncard :=
      edgeSet_sdiff_ncard_eq_sub hmid_le
    have he_top : (onionLayer H (k + 1) \ S).edgeSet.ncard =
        (onionLayer H (k + 1)).edgeSet.ncard - S.edgeSet.ncard :=
      edgeSet_sdiff_ncard_eq_sub hSJ
    have hsup_card : (onionLayer H k ⊔ (S ⊓ onionLayer H (k + 1))).edgeSet.ncard +
        (S ⊓ onionLayer H k).edgeSet.ncard =
        (onionLayer H k).edgeSet.ncard + (S ⊓ onionLayer H (k + 1)).edgeSet.ncard := by
      have hinter_eq : (onionLayer H k ⊓ (S ⊓ onionLayer H (k + 1))).edgeSet =
          (S ⊓ onionLayer H k).edgeSet := by
        ext e; simp only [SimpleGraph.edgeSet_inf, Set.mem_inter_iff]
        exact ⟨fun ⟨hk', hS, _⟩ ↦ ⟨hS, hk'⟩, fun ⟨hS, hk'⟩ ↦
          ⟨hk', hS, SimpleGraph.edgeSet_mono (onionLayer_mono H (Nat.le_succ k)) hk'⟩⟩
      have hnc := Set.ncard_union_add_ncard_inter (onionLayer H k).edgeSet
        (S ⊓ onionLayer H (k + 1)).edgeSet (Set.toFinite _) (Set.toFinite _)
      rw [← SimpleGraph.edgeSet_sup, ← SimpleGraph.edgeSet_inf, hinter_eq] at hnc
      exact hnc
    have hS_eq : S ⊓ onionLayer H (k + 1) = S := inf_eq_left.mpr hSJ
    rw [hS_eq] at he2 hsup_card ⊢
    have hle1 : (S ⊓ onionLayer H k).edgeSet.ncard ≤ (onionLayer H k).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inf_le_right) (Set.toFinite _)
    have hle2 : (onionLayer H k ⊔ S).edgeSet.ncard ≤ (onionLayer H (k + 1)).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (sup_le (onionLayer_mono H (Nat.le_succ k)) hSJ))
        (Set.toFinite _)
    rw [he1, he2, he_top]
    omega

private lemma onion_layer_sdiff_support_sum {V' : Type*} [Finite V'] {H S : SimpleGraph V'}
    (k : ℕ) (hSJ : S ≤ onionLayer H k) :
    ((onionLayer H k).support \ S.support).ncard ≤
      ∑ i ∈ Finset.range k,
        ((onionLayer H (i + 1)).support \
          (onionLayer H i ⊔ (S ⊓ onionLayer H (i + 1))).support).ncard := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (inf_le_right : S ⊓ onionLayer H k ≤ onionLayer H k)
    have hlayer : ∀ i ∈ Finset.range k,
        (S ⊓ onionLayer H k) ⊓ onionLayer H (i + 1) = S ⊓ onionLayer H (i + 1) := by
      intro i hi
      have hi_le : i + 1 ≤ k := Finset.mem_range.mp hi
      rw [inf_assoc, inf_eq_right.mpr (onionLayer_mono H hi_le)]
    have hsum_eq :
        (∑ i ∈ Finset.range k,
          ((onionLayer H (i + 1)).support \
            (onionLayer H i ⊔ ((S ⊓ onionLayer H k) ⊓ onionLayer H (i + 1))).support).ncard) =
          ∑ i ∈ Finset.range k,
            ((onionLayer H (i + 1)).support \
              (onionLayer H i ⊔ (S ⊓ onionLayer H (i + 1))).support).ncard :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hlayer i hi]
    rw [hsum_eq] at ih'
    have hsub : (onionLayer H k).support \ S.support ⊆
        (onionLayer H k).support \ (S ⊓ onionLayer H k).support := by
      intro v hv
      exact ⟨hv.1, fun h ↦ hv.2 (support_inf_subset S (onionLayer H k) h).1⟩
    have hle_k : ((onionLayer H k).support \ S.support).ncard ≤
        ((onionLayer H k).support \ (S ⊓ onionLayer H k).support).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hS_eq : S ⊓ onionLayer H (k + 1) = S := inf_eq_left.mpr hSJ
    rw [hS_eq]
    have hpart : (onionLayer H (k + 1)).support \ S.support ⊆
        ((onionLayer H k).support \ S.support) ∪
          ((onionLayer H (k + 1)).support \ (onionLayer H k ⊔ S).support) := by
      intro v hv
      rw [Set.mem_union, Set.mem_sdiff, Set.mem_sdiff, support_sup_eq]
      by_cases hvk : v ∈ (onionLayer H k).support
      · exact Or.inl ⟨hvk, hv.2⟩
      · exact Or.inr ⟨hv.1, fun h ↦ h.elim hvk hv.2⟩
    have hun := Set.ncard_union_le ((onionLayer H k).support \ S.support)
      ((onionLayer H (k + 1)).support \ (onionLayer H k ⊔ S).support)
    have hle_tot := (Set.ncard_le_ncard hpart (Set.toFinite _)).trans hun
    omega

private lemma onionLayer_rhoCut_le_of_le {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    {q : ℝ} {t : ℕ} (ht : t < onionLength H)
    (hhi : q * (H.edgeSet.ncard : ℝ) < ((onionLayer H (t + 1)).edgeSet.ncard : ℝ))
    {S : SimpleGraph V'} (hSJ : S ≤ onionLayer H (t + 1))
    (hScard : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)) :
    rhoCut (onionLayer H (t + 1)) (onionLayer H t) ≤ rhoCut (onionLayer H (t + 1)) S := by
  have hS_lt : S < onionLayer H (t + 1) := lt_of_le_of_ne hSJ fun hEq ↦ by
    rw [hEq] at hScard; linarith
  let a : ℕ → ℕ := fun i ↦
    ((onionLayer H (i + 1)) \ (onionLayer H i ⊔ (S ⊓ onionLayer H (i + 1)))).edgeSet.ncard
  let b : ℕ → ℕ := fun i ↦
    ((onionLayer H (i + 1)).support \
      (onionLayer H i ⊔ (S ⊓ onionLayer H (i + 1))).support).ncard
  let e : ℕ := ((onionLayer H (t + 1)) \ onionLayer H t).edgeSet.ncard
  let v : ℕ := ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard
  have hlayer_mul : ∀ i ∈ Finset.range (t + 1), e * b i ≤ a i * v := by
    intro i hi
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_len : i < onionLength H := lt_of_le_of_lt hit ht
    have hanti := onionLayer_rhoCut_anti hit ht
    have hbal := (onionLayer_isMaximalRhoMaximizer hi_len).1.isBalancedGraphCut
    let T' := onionLayer H i ⊔ (S ⊓ onionLayer H (i + 1))
    have h1 : onionLayer H i ≤ T' := le_sup_left
    have h2 : T' ≤ onionLayer H (i + 1) :=
      sup_le (onionLayer_mono H (Nat.le_succ i)) inf_le_right
    rcases h2.eq_or_lt with hEq | hlt'
    · have hb0 : b i = 0 := by
        dsimp only [b]
        change ((onionLayer H (i + 1)).support \ T'.support).ncard = 0
        rw [hEq, sdiff_self]
        simp
      simp [hb0]
    · have hbal' := balanced_density_ineq hbal h1 hlt'
      have hchain := hanti.trans hbal'
      rw [rhoCut_def, rhoCut_def] at hchain
      exact ennreal_nat_div_mul_le hchain
  have hsum_mul : e * (∑ i ∈ Finset.range (t + 1), b i) ≤
      (∑ i ∈ Finset.range (t + 1), a i) * v := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hlayer_mul
  have he_sum : ∑ i ∈ Finset.range (t + 1), a i = (onionLayer H (t + 1) \ S).edgeSet.ncard :=
    onion_layer_sdiff_edge_sum_aux (t + 1) (by omega) hSJ
  have hv_sum : ((onionLayer H (t + 1)).support \ S.support).ncard ≤
      ∑ i ∈ Finset.range (t + 1), b i :=
    onion_layer_sdiff_support_sum (t + 1) hSJ
  have htot_mul : e * ((onionLayer H (t + 1)).support \ S.support).ncard ≤
      (onionLayer H (t + 1) \ S).edgeSet.ncard * v :=
    (Nat.mul_le_mul_left e hv_sum).trans (hsum_mul.trans_eq (by rw [he_sum]))
  rw [rhoCut_def, rhoCut_def]
  exact ennreal_nat_div_le_div htot_mul fun _ h0 ↦ absurd h0 (edgeSet_sdiff_pos_of_lt hS_lt).ne'

/-- Minimax duality for modified subgraph expectation thresholds (`th:min-max-duality`(a),
`lem:minimax`, `appendix_iz.tex:84-121`, `248-250`): for all `H` and `q ∈ [0, 1)`, `ρ̃_q = ρ_q`.
-/
theorem rhoTildeThresh_eq_rhoThresh {V' : Type*} [Finite V'] (H : SimpleGraph V') {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    rhoTildeThresh H q = rhoThresh H q := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun Jstar hJstarH ↦ ?_
    by_cases hJstar_le : (Jstar.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)
    · calc ⨅ (S : SimpleGraph V') (_ : S ≤ Jstar)
              (_ : (S.edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard), rhoCut Jstar S
          ≤ ⨅ (_ : Jstar ≤ Jstar)
              (_ : (Jstar.edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard), rhoCut Jstar Jstar :=
              iInf_le _ Jstar
        _ ≤ ⨅ (_ : (Jstar.edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard), rhoCut Jstar Jstar :=
              iInf_le _ le_rfl
        _ ≤ rhoCut Jstar Jstar := iInf_le _ hJstar_le
        _ = 0 := rhoCut_self Jstar
        _ ≤ rhoThresh H q := bot_le
    · push Not at hJstar_le
      refine le_iInf₂ fun S hSH ↦ le_iInf fun hScard ↦ ?_
      have hnot_le : ¬ Jstar ≤ S := fun hle ↦ by
        have : (Jstar.edgeSet.ncard : ℝ) ≤ S.edgeSet.ncard :=
          Nat.cast_le.mpr (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle) (Set.toFinite _))
        linarith
      have hSJ' : S < Jstar ⊔ S := lt_of_le_of_ne le_sup_right fun hEq ↦
        hnot_le (le_sup_left.trans hEq.symm.le)
      have hJ'H : Jstar ⊔ S ≤ H := sup_le hJstarH hSH
      have hTcard : ((Jstar ⊓ S).edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) := by
        have : ((Jstar ⊓ S).edgeSet.ncard : ℝ) ≤ S.edgeSet.ncard :=
          Nat.cast_le.mpr
            (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono inf_le_right) (Set.toFinite _))
        exact this.trans hScard
      have hmod := density_modularity S Jstar
      rw [sup_comm, inf_comm] at hmod
      calc ⨅ (S' : SimpleGraph V') (_ : S' ≤ Jstar)
              (_ : (S'.edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard), rhoCut Jstar S'
          ≤ ⨅ (_ : Jstar ⊓ S ≤ Jstar)
              (_ : ((Jstar ⊓ S).edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard),
                rhoCut Jstar (Jstar ⊓ S) :=
              iInf_le _ (Jstar ⊓ S)
        _ ≤ ⨅ (_ : ((Jstar ⊓ S).edgeSet.ncard : ℝ) ≤ q * H.edgeSet.ncard),
              rhoCut Jstar (Jstar ⊓ S) :=
              iInf_le _ inf_le_left
        _ ≤ rhoCut Jstar (Jstar ⊓ S) := iInf_le _ hTcard
        _ ≤ rhoCut (Jstar ⊔ S) S := hmod
        _ ≤ ⨆ (_ : Jstar ⊔ S ≤ H), rhoCut (Jstar ⊔ S) S :=
              le_iSup (fun _ : Jstar ⊔ S ≤ H ↦ rhoCut (Jstar ⊔ S) S) hJ'H
        _ ≤ ⨆ (_ : S < Jstar ⊔ S) (_ : Jstar ⊔ S ≤ H), rhoCut (Jstar ⊔ S) S :=
              le_iSup (fun _ : S < Jstar ⊔ S ↦
                ⨆ (_ : Jstar ⊔ S ≤ H), rhoCut (Jstar ⊔ S) S) hSJ'
        _ ≤ ⨆ (J : SimpleGraph V') (_ : S < J) (_ : J ≤ H), rhoCut J S :=
              le_iSup (fun J : SimpleGraph V' ↦
                ⨆ (_ : S < J) (_ : J ≤ H), rhoCut J S) (Jstar ⊔ S)
  · by_cases hH : H.edgeSet.ncard = 0
    · have hHbot : H = ⊥ := by
        rw [← SimpleGraph.edgeSet_eq_empty, ← Set.ncard_eq_zero (Set.toFinite _)]
        exact hH
      subst hHbot
      have hrho0 : rhoThresh (⊥ : SimpleGraph V') q = 0 := by
        refine le_antisymm ?_ bot_le
        have h1 : rhoThresh (⊥ : SimpleGraph V') q ≤
            ⨆ (J : SimpleGraph V') (_ : (⊥ : SimpleGraph V') < J) (_ : J ≤ ⊥), rhoCut J ⊥ := by
          rw [rhoThresh_def]
          exact iInf_le_of_le (⊥ : SimpleGraph V')
            (iInf_le_of_le le_rfl (iInf_le_of_le (by simp) le_rfl))
        have h2 : (⨆ (J : SimpleGraph V') (_ : (⊥ : SimpleGraph V') < J) (_ : J ≤ ⊥),
            rhoCut J ⊥) ≤ 0 :=
          iSup₂_le fun J hlt ↦ iSup_le fun hle ↦ (lt_of_lt_of_le hlt hle).false.elim
        exact h1.trans h2
      rw [hrho0]
      exact bot_le
    · have hHpos : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hH
      obtain ⟨t, ⟨ht, hlo, hhi⟩, _⟩ := existsUnique_onionIndex hHpos hq0 hq1
      rw [rhoThresh_eq_onionLayer hHpos hq1 ht hlo hhi]
      refine le_iSup₂_of_le (onionLayer H (t + 1)) (onionLayer_le H (t + 1)) ?_
      exact le_iInf₂ fun S hSJ ↦ le_iInf fun hScard ↦
        onionLayer_rhoCut_le_of_le ht hhi hSJ hScard

/-- Equivalence of `φ̃_q` and `φ_q` (`th:min-max-duality`(a), `lem:minimax`, `appendix_iz.tex:92`).
-/
theorem phiTildeThresh_eq_phiThresh {n : ℕ} (H : SimpleGraph (Fin n)) {q : ℝ} (hq0 : 0 ≤ q) :
    phiTildeThresh n H q = phiThresh n H q := by
  by_cases hq1 : 1 ≤ q
  · simp [phiTildeThresh_def, phiThresh_def, hq1]
  · rw [phiTildeThresh_of_lt_one H (lt_of_not_ge hq1), phiThresh_of_lt_one H (lt_of_not_ge hq1),
      rhoTildeThresh_eq_rhoThresh H hq0 (lt_of_not_ge hq1)]

/-- Existence of a simultaneous minimax/maximin pair `(S^*, J^*)` with `q |H| ≤ |J^*|`,
recording inner optimality for both `rhoThresh` and `rhoTildeThresh`
(`th:min-max-duality`(b), `appendix_iz.tex:93`). -/
theorem exists_minimax_pair_ge_mul {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    (hH : 0 < H.edgeSet.ncard) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ S J : SimpleGraph V', S < J ∧ J ≤ H ∧
      (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) ∧
      q * (H.edgeSet.ncard : ℝ) ≤ (J.edgeSet.ncard : ℝ) ∧
      (∀ J' : SimpleGraph V', S < J' → J' ≤ H → rhoCut J' S ≤ rhoCut J S) ∧
      (∀ S' : SimpleGraph V', S' ≤ J → (S'.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ) →
        rhoCut J S ≤ rhoCut J S') ∧
      rhoThresh H q = rhoCut J S ∧
      rhoTildeThresh H q = rhoCut J S := by
  obtain ⟨t, ⟨ht, hlo, hhi⟩, _⟩ := existsUnique_onionIndex hH hq0 hq1
  have hrho := rhoThresh_eq_onionLayer hH hq1 ht hlo hhi
  exact ⟨onionLayer H t, onionLayer H (t + 1), onionLayer_strictMono_le ht,
    onionLayer_le H (t + 1), hlo, hhi.le, (onionLayer_isMaximalRhoMaximizer ht).1.2.2,
    fun S' hS'J hS'card ↦ onionLayer_rhoCut_le_of_le ht hhi hS'J hS'card, hrho,
    (rhoTildeThresh_eq_rhoThresh H hq0 hq1).trans hrho⟩

end OnionDuality

end Papers.arxiv_2503_15723
