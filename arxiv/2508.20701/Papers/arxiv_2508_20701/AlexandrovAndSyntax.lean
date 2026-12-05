module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ares Fabregat-Hernández, Javier Palanca,
   Vicent Botti, "Transparent Semantic Spaces: A Categorical Approach to Explainable Word
   Embeddings", arXiv:2508.20701 (v1), https://arxiv.org/abs/2508.20701. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Enriched.FunctorObj
public import PaperLib.CategoryTheory.Enriched.Representable
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.AlexandrovDiscrete
public import Papers.arxiv_2508_20701.Defs

/-!
# Alexandrov Spaces, Syntax Categories, and Enriched Weighted Colimits (`arXiv:2508.20701v1`)

Formalization of Section 2 (`sec:Spaces`: $X_T$, $\mathcal{C}_T$, $\mathcal{L}_T$) and
Appendix B (`sec:AppendixB`, `def:ecolim`) of Fabregat-Hernández, Palanca, and Botti
(`arXiv:2508.20701v1`), proved under standard Lean axioms.

## Source notes

Lemma 2.6 (`lem:aux`) and Theorem 2.7 (`thm:colimmaxprob`) are formally refuted under standard
Lean axioms; see `## Formalization Notes` and `## Refuted Key Results` in
`Papers/arxiv-2508.20701/README.md`.
-/

public section

namespace Papers.arxiv_2508_20701

open CategoryTheory MonoidalCategory Opposite
open scoped Papers.arxiv_2508_20701 MonoidalClosed

section AlexandrovSpace

variable {α : Type*} {T : List α}

/-- The upper-set topology on `Topology.WithUpperSet (TextExpr T)` is Alexandrov-discrete. -/
theorem alexandrovDiscrete_withUpperSet (T : List α) :
    AlexandrovDiscrete (Topology.WithUpperSet (TextExpr T)) :=
  Topology.IsUpperSet.toAlexandrovDiscrete

/-- The upper-set topology on `TextExpr T` itself is Alexandrov-discrete. -/
theorem alexandrovDiscrete_upperSet (T : List α) :
    @AlexandrovDiscrete (TextExpr T) (Topology.upperSet (TextExpr T)) :=
  @Topology.IsUpperSet.toAlexandrovDiscrete (TextExpr T) _ (Topology.upperSet (TextExpr T))
    inferInstance

/-- In `Topology.WithUpperSet (TextExpr T)`, `𝓝 (toUpperSet x)` is the principal filter of the
preimage of `alexandrovNbhd x`. -/
theorem nhds_toUpperSet_eq_principal (x : TextExpr T) :
    nhds (Topology.WithUpperSet.toUpperSet x) =
      Filter.principal (Topology.WithUpperSet.ofUpperSet ⁻¹' alexandrovNbhd x) := by
  rw [Topology.IsUpperSet.nhds_eq_principal_Ici]; congr 1; ext t
  simp only [Set.mem_Ici, Set.mem_preimage, mem_alexandrovNbhd]
  rw [← Topology.WithUpperSet.ofUpperSet_le_iff, Topology.WithUpperSet.ofUpperSet_toUpperSet]

/-- In `Topology.upperSet (TextExpr T)`, `𝓝 x = Filter.principal (alexandrovNbhd x)`. -/
theorem nhds_upperSet_eq_principal (x : TextExpr T) :
    @nhds (TextExpr T) (Topology.upperSet (TextExpr T)) x =
      Filter.principal (alexandrovNbhd x) := by
  let : TopologicalSpace (TextExpr T) := Topology.upperSet (TextExpr T)
  rw [Topology.IsUpperSet.nhds_eq_principal_Ici]; congr 1; ext t; simp [mem_alexandrovNbhd]

/-- Each `alexandrovNbhd x` is open in `Topology.upperSet (TextExpr T)` and is the smallest open
neighborhood of `x`. -/
theorem isOpen_alexandrovNbhd (x : TextExpr T) :
    @IsOpen (TextExpr T) (Topology.upperSet (TextExpr T)) (alexandrovNbhd x) := by
  let : TopologicalSpace (TextExpr T) := Topology.upperSet (TextExpr T)
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
  exact fun _ _ hab ha => mem_alexandrovNbhd.mpr ((mem_alexandrovNbhd.mp ha).trans hab)
theorem alexandrovNbhd_subset_of_isOpen {x : TextExpr T} {U : Set (TextExpr T)}
    (hU : @IsOpen (TextExpr T) (Topology.upperSet (TextExpr T)) U) (hx : x ∈ U) :
    alexandrovNbhd x ⊆ U := by
  let : TopologicalSpace (TextExpr T) := Topology.upperSet (TextExpr T)
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hU
  exact fun _ ht => hU (mem_alexandrovNbhd.mp ht) hx

/-- Cone intersection theorem: `U_v ∩ U_w` is the union of `U_g` over common extensions `g`. -/
theorem alexandrovNbhd_inter (v w : TextExpr T) :
    alexandrovNbhd v ∩ alexandrovNbhd w =
      ⋃ g ∈ {g : TextExpr T | v ≤ g ∧ w ≤ g}, alexandrovNbhd g := by
  ext t; simp only [Set.mem_inter_iff, mem_alexandrovNbhd, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop]
  exact ⟨fun ⟨hv, hw⟩ => ⟨t, ⟨hv, hw⟩, le_rfl⟩,
    fun ⟨_, ⟨hv, hw⟩, hgt⟩ => ⟨hv.trans hgt, hw.trans hgt⟩⟩
theorem alexandrovNbhd_inter_eq_of_least {v w g : TextExpr T} (hv : v ≤ g) (hw : w ≤ g)
    (hmin : ∀ t : TextExpr T, v ≤ t → w ≤ t → g ≤ t) :
    alexandrovNbhd v ∩ alexandrovNbhd w = alexandrovNbhd g := by
  ext t; simp only [Set.mem_inter_iff, mem_alexandrovNbhd]
  exact ⟨fun ⟨hvt, hwt⟩ => hmin t hvt hwt, fun hgt => ⟨hv.trans hgt, hw.trans hgt⟩⟩
theorem alexandrovNbhd_inter_eq_of_isLUB {v w g : TextExpr T}
    (hg : IsLUB ({v, w} : Set (TextExpr T)) g) :
    alexandrovNbhd v ∩ alexandrovNbhd w = alexandrovNbhd g :=
  alexandrovNbhd_inter_eq_of_least (hg.1 (Set.mem_insert v _))
    (hg.1 (Set.mem_insert_of_mem v rfl)) (fun _ hvt hwt => hg.2 (by simp [hvt, hwt]))
theorem alexandrovNbhd_inter_nonempty (v w : TextExpr T) :
    (alexandrovNbhd v ∩ alexandrovNbhd w).Nonempty := by
  refine ⟨⟨T, List.infix_refl T⟩, ?_, ?_⟩ <;>
    simp [mem_alexandrovNbhd, textExpr_le_iff, TextExpr.isInfix]

/-- Non-uniqueness remark: for `T = [0, 1, 2, 1, 0]`, `U_[0] ∩ U_[1]` is not a single cone. -/
theorem alexandrovNbhd_inter_not_principal :
    let T : List (Fin 3) := [0, 1, 2, 1, 0]
    ¬ ∃ g : TextExpr T, alexandrovNbhd ⟨[0], by decide⟩ ∩ alexandrovNbhd ⟨[1], by decide⟩ =
      alexandrovNbhd g := by
  intro T ⟨g, hg⟩
  have h01 : (⟨[0, 1], by decide⟩ : TextExpr T) ∈ alexandrovNbhd g := hg ▸
    ⟨by simp only [mem_alexandrovNbhd, textExpr_le_iff]; decide,
     by simp only [mem_alexandrovNbhd, textExpr_le_iff]; decide⟩
  have h10 : (⟨[1, 0], by decide⟩ : TextExpr T) ∈ alexandrovNbhd g := hg ▸
    ⟨by simp only [mem_alexandrovNbhd, textExpr_le_iff]; decide,
     by simp only [mem_alexandrovNbhd, textExpr_le_iff]; decide⟩
  have hgs : g ∈ alexandrovNbhd ⟨[0], by decide⟩ ∩ alexandrovNbhd ⟨[1], by decide⟩ :=
    hg ▸ mem_alexandrovNbhd.mpr le_rfl
  simp only [Set.mem_inter_iff, mem_alexandrovNbhd, textExpr_le_iff] at hgs h01 h10
  have hle2 : g.val.length ≤ 2 := h01.length_le; have hge1 : 1 ≤ g.val.length := hgs.1.length_le
  rcases (by omega : g.val.length = 1 ∨ g.val.length = 2) with hlen | hlen
  · rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
    cases ((List.IsInfix.eq_of_length hgs.1 (by rw [ha]; rfl)).trans ha).trans
      ((List.IsInfix.eq_of_length hgs.2 (by rw [ha]; rfl)).trans ha).symm
  · cases (List.IsInfix.eq_of_length h01 (by simpa using hlen)).symm.trans
      (List.IsInfix.eq_of_length h10 (by simpa using hlen))

/-- Grading union: `X_T = ⋃ n, X_T^n`, and graded pieces are pairwise disjoint. -/
theorem iUnion_gradedPiece (T : List α) : (⋃ n : ℕ, gradedPiece T n) = Set.univ := by
  ext x; simp [mem_gradedPiece]
theorem pairwise_disjoint_gradedPiece (T : List α) :
    Pairwise (fun m n => Disjoint (gradedPiece T m) (gradedPiece T n)) := by
  intro m n hmn; rw [Set.disjoint_left]; intro x hxm hxn
  rw [mem_gradedPiece] at hxm hxn; exact hmn (hxm.symm.trans hxn)
theorem gradedPiece_zero (T : List α) : gradedPiece T 0 = {eosExpr T} := by
  ext x; simp only [mem_gradedPiece, exprLen_def, List.length_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun hx => by ext1; rw [hx, eosExpr_val], fun hx => by rw [hx, eosExpr_val]⟩
theorem alexandrovNbhd_eos (T : List α) : alexandrovNbhd (eosExpr T) = Set.univ := by
  ext x; simp [mem_alexandrovNbhd]
theorem filteredNbhd_eq_empty_of_lt {x : TextExpr T} {n : ℕ} (h : n < exprLen x) :
    filteredNbhd x n = ∅ := by
  ext t; simp only [mem_filteredNbhd, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxt _; have := exprLen_mono hxt; omega
theorem iUnion_filteredNbhd (x : TextExpr T) : (⋃ n : ℕ, filteredNbhd x n) = alexandrovNbhd x := by
  ext t; simp [mem_filteredNbhd, mem_alexandrovNbhd]
theorem filteredNbhdLe_eq_biUnion (x : TextExpr T) (n : ℕ) :
    filteredNbhdLe x n = ⋃ m ≤ n, filteredNbhd x m := by
  ext t; simp only [mem_filteredNbhdLe, Set.mem_iUnion, mem_filteredNbhd, exists_prop]
  exact ⟨fun ⟨hxt, hl⟩ => ⟨exprLen t, hl, hxt, rfl⟩, fun ⟨_, hm, hxt, heq⟩ => ⟨hxt, heq ▸ hm⟩⟩

end AlexandrovSpace

section SyntaxCategory

variable {α : Type*} {T : List α}

/-- Partial order on `SyntaxObj T w` inherited from `TextExpr T`. -/
instance instPartialOrderSyntaxObj {w : SyntaxWeights T} : PartialOrder (SyntaxObj T w) :=
  PartialOrder.lift SyntaxObj.val (fun _ _ h => SyntaxObj.ext h)
@[simp] theorem syntaxObj_le_iff {w : SyntaxWeights T} (x y : SyntaxObj T w) :
    x ≤ y ↔ x.val ≤ y.val := by rfl
theorem syntaxObj_hom_iff {w : SyntaxWeights T} (x y : SyntaxObj T w) :
    Nonempty (x ⟶ y) ↔ x.val ≤ y.val := ⟨fun ⟨f⟩ => f.le, fun h => ⟨homOfLE h⟩⟩

/-- Length grading functor `ℓ : C_T ⥤ ℕ` mapping `x` to `exprLen x.val`. -/
def lengthFunctor {w : SyntaxWeights T} : SyntaxObj T w ⥤ ℕ :=
  Monotone.functor (fun _ _ h => exprLen_mono h)
@[simp] theorem lengthFunctor_obj {w : SyntaxWeights T} (x : SyntaxObj T w) :
    (lengthFunctor (T := T) (w := w)).obj x = exprLen x.val := by rfl

/-- Graded fiber `C_T^n = ℓ⁻¹(n)` in `SyntaxObj T w`. -/
def syntaxGradedFiber (T : List α) (w : SyntaxWeights T) (n : ℕ) : Set (SyntaxObj T w) :=
  {x | lengthFunctor.obj x = n}
@[simp] theorem mem_syntaxGradedFiber {w : SyntaxWeights T} {n : ℕ} {x : SyntaxObj T w} :
    x ∈ syntaxGradedFiber T w n ↔ x.val ∈ gradedPiece T n := by rw [mem_gradedPiece]; rfl

/-- Necessary condition for a nonzero enriched hom weight: `exprLen x ≤ exprLen y`. -/
theorem exprLen_le_of_hom_ne_zero {w : SyntaxWeights T} {x y : TextExpr T}
    (h : (w.hom x y : ℝ) ≠ 0) : exprLen x ≤ exprLen y :=
  exprLen_mono (by by_contra hnot; exact h (by simp [w.hom_zero_of_not_le hnot]))
theorem exprLen_lt_of_hom_ne_zero_of_ne {w : SyntaxWeights T} {x y : TextExpr T} (hne : x ≠ y)
    (h : (w.hom x y : ℝ) ≠ 0) : exprLen x < exprLen y := by
  have hle : x ≤ y := by by_contra hnot; exact h (by simp [w.hom_zero_of_not_le hnot])
  refine lt_of_le_of_ne (exprLen_mono hle) fun heq => hne ?_
  ext1; exact List.IsInfix.eq_of_length (by simpa [textExpr_le_iff] using hle)
    (by simpa [exprLen_def] using heq)
theorem hom_eq_zero_of_ne_of_len_eq (w : SyntaxWeights T) {x y : TextExpr T} (hne : x ≠ y)
    (hlen : exprLen x = exprLen y) : w.hom x y = 0 := by
  by_contra hnz
  have := exprLen_lt_of_hom_ne_zero_of_ne hne (by simpa [unitInterval.coe_ne_zero] using hnz); omega

/-- Example 2.1(1) (`exa:probs`): forward `n`-gram conditional probability `p(g⁻ w | g⁻)`. -/
theorem empiricalCondProb_append_singleton [DecidableEq α] (gMinus : TextExpr T) (w : α)
    (hgw : gMinus.val ++ [w] <:+: T) :
    (empiricalCondProb ⟨gMinus.val ++ [w], hgw⟩ gMinus : ℝ) =
      (occCount T (gMinus.val ++ [w]) : ℝ) / (occCount T gMinus.val : ℝ) :=
  empiricalCondProb_of_le (by rw [textExpr_le_iff]; exact ⟨[], [w], by simp⟩)

/-- Example 2.1(2) (`exa:probs`): backward `n`-gram conditional probability `p(w g⁺ | g⁺)`. -/
theorem empiricalCondProb_cons [DecidableEq α] (gPlus : TextExpr T) (w : α)
    (hwg : w :: gPlus.val <:+: T) :
    (empiricalCondProb ⟨w :: gPlus.val, hwg⟩ gPlus : ℝ) =
      (occCount T (w :: gPlus.val) : ℝ) / (occCount T gPlus.val : ℝ) :=
  empiricalCondProb_of_le (by rw [textExpr_le_iff]; exact ⟨[w], [], by simp⟩)

/-- Total occurrence count of `g⁻ v g⁺` summed over unigrams `v ∈ C_T^1`. -/
noncomputable def windowContextDenom [DecidableEq α] (T : List α) (gMinus gPlus : List α) : ℕ :=
  let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
  ∑ v ∈ Finset.univ.filter (fun x : TextExpr T => exprLen x = 1),
    occCount T (gMinus ++ v.val ++ gPlus)

/-- Window-based conditional probability `p(w | g^±)` of Equation `(eq:pw2v)`. -/
noncomputable def windowContextProb [DecidableEq α] (T : List α) (gMinus gPlus : List α)
    (w : α) : ℝ :=
  (occCount T (gMinus ++ [w] ++ gPlus) : ℝ) / (windowContextDenom T gMinus gPlus : ℝ)
theorem windowContextProb_def [DecidableEq α] (T : List α) (gMinus gPlus : List α) (w : α) :
    windowContextProb T gMinus gPlus w =
      (occCount T (gMinus ++ [w] ++ gPlus) : ℝ) / (windowContextDenom T gMinus gPlus : ℝ) := by rfl
theorem windowContextProb_nonneg [DecidableEq α] (T : List α) (gMinus gPlus : List α) (w : α) :
    0 ≤ windowContextProb T gMinus gPlus w := by
  rw [windowContextProb_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem windowContextProb_le_one [DecidableEq α] (T : List α) (gMinus gPlus : List α) (w : α) :
    windowContextProb T gMinus gPlus w ≤ 1 := by
  rw [windowContextProb_def]
  by_cases hzero : occCount T (gMinus ++ [w] ++ gPlus) = 0
  · rw [hzero]; simp
  · have hinf := occCount_pos_iff_isInfix.mp (Nat.pos_of_ne_zero hzero)
    let v0 : TextExpr T := ⟨[w], List.IsInfix.trans ⟨gMinus, gPlus, rfl⟩ hinf⟩
    let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
    have hmem : v0 ∈ Finset.univ.filter (fun x : TextExpr T => exprLen x = 1) := by
      simp [exprLen_def, v0]
    have hle : occCount T (gMinus ++ [w] ++ gPlus) ≤ windowContextDenom T gMinus gPlus := by
      simpa [windowContextDenom, v0] using
        Finset.single_le_sum (f := fun v : TextExpr T => occCount T (gMinus ++ v.val ++ gPlus))
          (fun _ _ => Nat.zero_le _) hmem
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

end SyntaxCategory

section CategoryLT

/-- Lemma 2.2 (`lem:yoneda`), covariant Yoneda version: `x ≅ y` iff `coyoneda(x) ≅ coyoneda(y)`.
-/
theorem iso_iff_coyoneda_iso {C : Type*} [Category C] {x y : C} :
    Nonempty (x ≅ y) ↔ Nonempty (coyoneda.obj (op x) ≅ coyoneda.obj (op y)) :=
  ⟨fun ⟨e⟩ => ⟨(coyoneda.mapIso e.op).symm⟩,
   fun ⟨e⟩ => ⟨((Coyoneda.fullyFaithful.preimageIso e).unop).symm⟩⟩

/-- Contravariant Yoneda version of Lemma 2.2 (`lem:yoneda`). -/
theorem iso_iff_yoneda_iso {C : Type*} [Category C] {x y : C} :
    Nonempty (x ≅ y) ↔ Nonempty (yoneda.obj x ≅ yoneda.obj y) :=
  ⟨fun ⟨e⟩ => ⟨yoneda.mapIso e⟩, fun ⟨e⟩ => ⟨Yoneda.fullyFaithful.preimageIso e⟩⟩

/-- Goguen residuum on `ℝ`: `goguenDiv a b = 1` if `b = 0`, else `min (a / b) 1`. -/
noncomputable def goguenDiv (a b : ℝ) : ℝ := if b = 0 then 1 else min (a / b) 1
theorem goguenDiv_def (a b : ℝ) : goguenDiv a b = if b = 0 then 1 else min (a / b) 1 := by rfl
@[simp] theorem goguenDiv_zero (a : ℝ) : goguenDiv a 0 = 1 := by simp [goguenDiv_def]
@[simp] theorem goguenDiv_self (a : ℝ) : goguenDiv a a = 1 := by
  by_cases ha : a = 0 <;> simp [goguenDiv_def, ha]
theorem goguenDiv_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ goguenDiv a b := by
  rw [goguenDiv_def]; split_ifs; exacts [zero_le_one, le_min (div_nonneg ha hb) zero_le_one]
theorem goguenDiv_le_one (a b : ℝ) : goguenDiv a b ≤ 1 := by rw [goguenDiv_def]; split_ifs <;> simp

/-- Goguen residuum valued in `unitInterval`, serving as internal hom in `([0,1], ≤, *)`. -/
noncomputable def goguenDivUnit (a b : unitInterval) : unitInterval :=
  ⟨goguenDiv (a : ℝ) (b : ℝ), goguenDiv_nonneg a.2.1 b.2.1, goguenDiv_le_one (a : ℝ) (b : ℝ)⟩
@[simp] theorem coe_goguenDivUnit (a b : unitInterval) :
    (goguenDivUnit a b : ℝ) = goguenDiv (a : ℝ) (b : ℝ) := by rfl
@[simp] theorem goguenDivUnit_zero (a : unitInterval) : goguenDivUnit a 0 = 1 := by ext; simp
@[simp] theorem goguenDivUnit_self (a : unitInterval) : goguenDivUnit a a = 1 := by ext; simp
theorem goguenDivUnit_mono_left {a₁ a₂ b : unitInterval} (h : a₁ ≤ a₂) :
    goguenDivUnit a₁ b ≤ goguenDivUnit a₂ b := by
  change (goguenDivUnit a₁ b : ℝ) ≤ (goguenDivUnit a₂ b : ℝ)
  simp only [coe_goguenDivUnit, goguenDiv_def]; split_ifs with hb
  · exact le_rfl
  · exact min_le_min (div_le_div_of_nonneg_right h (lt_of_le_of_ne b.2.1 (Ne.symm hb)).le) le_rfl

/-- Residuation adjunction `a * x ≤ y ↔ x ≤ goguenDivUnit y a` on `unitInterval`. -/
theorem mul_le_iff_le_goguenDivUnit (x a y : unitInterval) :
    a * x ≤ y ↔ x ≤ goguenDivUnit y a := by
  change (a : ℝ) * (x : ℝ) ≤ (y : ℝ) ↔ (x : ℝ) ≤ goguenDiv (y : ℝ) (a : ℝ)
  rw [goguenDiv_def]; split_ifs with ha
  · simp [ha, y.2.1, x.2.2]
  · have hapos : 0 < (a : ℝ) := lt_of_le_of_ne a.2.1 (Ne.symm ha)
    rw [le_min_iff]; exact ⟨fun h => ⟨(le_div_iff₀ hapos).mpr (by linarith), x.2.2⟩,
      fun h => by have h1 := (le_div_iff₀ hapos).mp h.1; linarith⟩

/-- `unitInterval` with multiplication is a monoidal closed category with internal hom
`goguenDivUnit`. -/
noncomputable scoped instance instMonoidalClosedUnitInterval : MonoidalClosed unitInterval where
  closed a :=
    { rightAdj := { obj := fun y => goguenDivUnit y a
                    map := fun h => homOfLE (goguenDivUnit_mono_left h.le) }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun x y =>
            ⟨fun h => homOfLE ((mul_le_iff_le_goguenDivUnit x a y).mp h.le),
             fun h => homOfLE ((mul_le_iff_le_goguenDivUnit x a y).mpr h.le),
             fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
          homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
          homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ } }

variable {α : Type*} {T : List α}

/-- Example 2.3 (`exa:YE`): enriched Yoneda / representable `V`-functor `C_T(x, -) : C_T → [0,1]`.
-/
noncomputable def enrichedRepresentable {w : SyntaxWeights T} (x : SyntaxObj T w) :
    EnrichedFunctor unitInterval (SyntaxObj T w) unitInterval :=
  CategoryTheory.enrichedCoyoneda unitInterval x
@[simp] theorem enrichedRepresentable_obj {w : SyntaxWeights T} (x y : SyntaxObj T w) :
    (enrichedRepresentable x).obj y = (x ⟶[unitInterval] y) := by rfl

/-- Underlying functor `ForgetEnrichment unitInterval (SyntaxObj T w) ⥤ unitInterval`
of `C_T(x, -)`. -/
noncomputable def representableFunctor {w : SyntaxWeights T} (x : SyntaxObj T w) :
    ForgetEnrichment unitInterval (SyntaxObj T w) ⥤ unitInterval where
  obj y := x ⟶[unitInterval] (ForgetEnrichment.to unitInterval y)
  map {y z} f := homOfLE (by
    have hone : (ForgetEnrichment.to unitInterval y ⟶[unitInterval]
        ForgetEnrichment.to unitInterval z) = 1 :=
      le_antisymm unitInterval.le_one' (ForgetEnrichment.homTo unitInterval f).le
    have hcomp := w.hom_mul_le x.val (ForgetEnrichment.to unitInterval y).val
      (ForgetEnrichment.to unitInterval z).val
    rw [syntaxObj_eHom] at hone ⊢; rw [hone, mul_one] at hcomp; exact hcomp)
@[simp] theorem representableFunctor_obj {w : SyntaxWeights T} (x : SyntaxObj T w)
    (y : ForgetEnrichment unitInterval (SyntaxObj T w)) :
    (representableFunctor x).obj y =
      (x ⟶[unitInterval] (ForgetEnrichment.to unitInterval y)) := by rfl

/-- Along chains `x ≤ y ≤ z`, empirical conditional probability `t ↦ p(t | x)` is antitone. -/
theorem empiricalCondProb_antitone_above [DecidableEq α] {x y z : TextExpr T} (hxy : x ≤ y)
    (hyz : y ≤ z) : empiricalCondProb z x ≤ empiricalCondProb y x := by
  change (empiricalCondProb z x : ℝ) ≤ (empiricalCondProb y x : ℝ)
  rw [empiricalCondProb_of_le (hxy.trans hyz), empiricalCondProb_of_le hxy]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (occCount_le_of_isInfix hyz))
    (Nat.cast_nonneg _)

/-- Literal same-level morphism `p(x ‖ y)` of Definition 2.4 (`eq:samemorphism`):
`inf_{g ∈ C_T} min { p(g | x) / p(g | y), 1 }`. -/
noncomputable def lHomLiteral (w : SyntaxWeights T) (x y : TextExpr T) : unitInterval :=
  let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
  Finset.univ.inf (fun g : TextExpr T => goguenDivUnit (w.hom x g) (w.hom y g))
theorem lHomLiteral_def (w : SyntaxWeights T) (x y : TextExpr T) :
    lHomLiteral w x y = let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
      Finset.univ.inf (fun g : TextExpr T => goguenDivUnit (w.hom x g) (w.hom y g)) := by rfl
theorem lHomLiteral_le (w : SyntaxWeights T) (x y g : TextExpr T) :
    lHomLiteral w x y ≤ goguenDivUnit (w.hom x g) (w.hom y g) := by
  let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
  rw [lHomLiteral_def]; exact Finset.inf_le (Finset.mem_univ g)
theorem le_lHomLiteral (w : SyntaxWeights T) {x y : TextExpr T} {c : unitInterval}
    (h : ∀ g : TextExpr T, c ≤ goguenDivUnit (w.hom x g) (w.hom y g)) : c ≤ lHomLiteral w x y := by
  let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
  rw [lHomLiteral_def]; exact Finset.le_inf fun g _ => h g
@[simp] theorem lHomLiteral_self (w : SyntaxWeights T) (x : TextExpr T) :
    lHomLiteral w x x = 1 := le_antisymm unitInterval.le_one' (le_lHomLiteral w fun _ => by simp)

/-- Collapse theorem for Definition 2.4 (`eq:samemorphism`): distinct expressions of the same
length satisfy `lHomLiteral w x y = 0` (witnessed by `g = y`). -/
theorem lHomLiteral_eq_zero_of_ne_of_len_eq (w : SyntaxWeights T) {x y : TextExpr T}
    (hne : x ≠ y) (hlen : exprLen x = exprLen y) : lHomLiteral w x y = 0 := by
  have hnot : ¬ x ≤ y := fun hle => hne (by
    ext1; exact List.IsInfix.eq_of_length (by simpa [textExpr_le_iff] using hle)
      (by simpa [exprLen_def] using hlen))
  have hle0 := lHomLiteral_le w x y y; rw [w.hom_zero_of_not_le hnot, w.hom_self] at hle0
  exact le_antisymm (hle0.trans_eq (by ext; simp [goguenDiv_def])) unitInterval.nonneg'

/-- Piecewise notation `p(a ‖ b)` of Remark 2.5 (`re:notation`): equals `p(a | b) = w.hom b a`
if `ℓ(b) < ℓ(a)`, `lHomLiteral w a b` if `ℓ(b) = ℓ(a)`, and `0` otherwise. -/
noncomputable def lHomNotation (w : SyntaxWeights T) (a b : TextExpr T) : unitInterval :=
  if exprLen b < exprLen a then w.hom b a
  else if exprLen b = exprLen a then lHomLiteral w a b else 0
theorem lHomNotation_def (w : SyntaxWeights T) (a b : TextExpr T) :
    lHomNotation w a b = if exprLen b < exprLen a then w.hom b a
      else if exprLen b = exprLen a then lHomLiteral w a b else 0 := by rfl
@[simp] theorem lHomNotation_self (w : SyntaxWeights T) (a : TextExpr T) :
    lHomNotation w a a = 1 := by simp [lHomNotation_def]
theorem lHomNotation_of_lt (w : SyntaxWeights T) {a b : TextExpr T} (h : exprLen b < exprLen a) :
    lHomNotation w a b = w.hom b a := by simp [lHomNotation_def, h]
theorem lHomNotation_of_len_eq (w : SyntaxWeights T) {a b : TextExpr T}
    (h : exprLen b = exprLen a) : lHomNotation w a b = lHomLiteral w a b := by
  simp [lHomNotation_def, h]
theorem lHomNotation_of_gt (w : SyntaxWeights T) {a b : TextExpr T} (h : exprLen a < exprLen b) :
    lHomNotation w a b = 0 := by
  have h1 : ¬ exprLen b < exprLen a := by omega
  have h2 : exprLen b ≠ exprLen a := by omega
  simp [lHomNotation_def, h1, h2]
theorem lHomNotation_eq_zero_of_ne_of_len_eq (w : SyntaxWeights T) {a b : TextExpr T}
    (hne : a ≠ b) (hlen : exprLen a = exprLen b) : lHomNotation w a b = 0 := by
  rw [lHomNotation_of_len_eq w hlen.symm]; exact lHomLiteral_eq_zero_of_ne_of_len_eq w hne hlen

/-- Strict-extension variant `p_{strict}(x ‖ y)` taking the infimum of `goguenDivUnit (w.hom x g)
(w.hom y g)` over strict extensions `g` with `exprLen x < exprLen g`. -/
noncomputable def lHomStrict (w : SyntaxWeights T) (x y : TextExpr T) : unitInterval :=
  let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
  (Finset.univ.filter (fun g : TextExpr T => exprLen x < exprLen g)).inf
    (fun g : TextExpr T => goguenDivUnit (w.hom x g) (w.hom y g))
theorem lHomStrict_def (w : SyntaxWeights T) (x y : TextExpr T) :
    lHomStrict w x y = let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
      (Finset.univ.filter (fun g : TextExpr T => exprLen x < exprLen g)).inf
        (fun g : TextExpr T => goguenDivUnit (w.hom x g) (w.hom y g)) := by rfl
theorem lHomStrict_le (w : SyntaxWeights T) {x y g : TextExpr T} (hg : exprLen x < exprLen g) :
    lHomStrict w x y ≤ goguenDivUnit (w.hom x g) (w.hom y g) := by
  let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
  rw [lHomStrict_def]; exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩)
theorem le_lHomStrict (w : SyntaxWeights T) {x y : TextExpr T} {c : unitInterval}
    (h : ∀ g : TextExpr T, exprLen x < exprLen g → c ≤ goguenDivUnit (w.hom x g) (w.hom y g)) :
    c ≤ lHomStrict w x y := by
  let : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
  rw [lHomStrict_def]; exact Finset.le_inf fun g hg => h g (Finset.mem_filter.mp hg).2
@[simp] theorem lHomStrict_self (w : SyntaxWeights T) (x : TextExpr T) :
    lHomStrict w x x = 1 := le_antisymm unitInterval.le_one' (le_lHomStrict w fun _ _ => by simp)

/-- Piecewise `lHomStrictNotation` replacing `lHomLiteral` with `lHomStrict` on same-length
pairs. -/
noncomputable def lHomStrictNotation (w : SyntaxWeights T) (a b : TextExpr T) : unitInterval :=
  if exprLen b < exprLen a then w.hom b a
  else if exprLen b = exprLen a then lHomStrict w a b else 0
theorem lHomStrictNotation_def (w : SyntaxWeights T) (a b : TextExpr T) :
    lHomStrictNotation w a b = if exprLen b < exprLen a then w.hom b a
      else if exprLen b = exprLen a then lHomStrict w a b else 0 := by rfl
@[simp] theorem lHomStrictNotation_self (w : SyntaxWeights T) (a : TextExpr T) :
    lHomStrictNotation w a a = 1 := by simp [lHomStrictNotation_def]
theorem lHomStrictNotation_of_lt (w : SyntaxWeights T) {a b : TextExpr T}
    (h : exprLen b < exprLen a) : lHomStrictNotation w a b = w.hom b a := by
  simp [lHomStrictNotation_def, h]
theorem lHomStrictNotation_of_len_eq (w : SyntaxWeights T) {a b : TextExpr T}
    (h : exprLen b = exprLen a) : lHomStrictNotation w a b = lHomStrict w a b := by
  simp [lHomStrictNotation_def, h]
theorem lHomStrictNotation_of_gt (w : SyntaxWeights T) {a b : TextExpr T}
    (h : exprLen a < exprLen b) : lHomStrictNotation w a b = 0 := by
  have h1 : ¬ exprLen b < exprLen a := by omega
  have h2 : exprLen b ≠ exprLen a := by omega
  simp [lHomStrictNotation_def, h1, h2]

private lemma empHom_eq_div [DecidableEq α] {a b : TextExpr T} (hinf : a.val <:+: b.val) :
    ((empiricalSyntaxWeights T).hom a b : ℝ) =
      (occCount T b.val : ℝ) / (occCount T a.val : ℝ) := by
  simp only [empiricalSyntaxWeights_hom, empiricalCondProb_of_le (textExpr_le_iff a b |>.mpr hinf)]

private lemma empHom_eq_one [DecidableEq α] {a b : TextExpr T} (hinf : a.val <:+: b.val)
    (hc : occCount T b.val = occCount T a.val) : (empiricalSyntaxWeights T).hom a b = 1 :=
  Subtype.ext (by
    rw [empHom_eq_div hinf, hc]; exact div_self (Nat.cast_pos.mpr (occCount_pos a)).ne')

private lemma take_drop_infix {T l : List α} (h : l <:+: T) :
    ∃ i ≤ T.length, l = (T.drop i).take l.length := by
  rcases h with ⟨p, s, rfl⟩
  exact ⟨p.length, by simp, by rw [List.append_assoc, List.drop_left, List.take_left]⟩

private lemma textExpr_fin3_012_cases (t : TextExpr ([0, 1, 2] : List (Fin 3))) :
    t.val = [] ∨ t.val = [0] ∨ t.val = [1] ∨ t.val = [2] ∨
      t.val = [0, 1] ∨ t.val = [1, 2] ∨ t.val = [0, 1, 2] := by
  rcases take_drop_infix t.isInfix with ⟨i, hi, ht⟩
  have hi3 : i ≤ 3 := by simpa using hi
  have hl : t.val.length ≤ 3 := by simpa using t.isInfix.length_le
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    (rcases (by omega : t.val.length = 0 ∨ t.val.length = 1 ∨ t.val.length = 2 ∨
       t.val.length = 3) with h | h | h | h <;> (rw [h] at ht; simp at ht; simp [ht]))

private lemma occCount_012_eq_one {x : TextExpr ([0, 1, 2] : List (Fin 3))} (hne : x.val ≠ []) :
    occCount [0, 1, 2] x.val = 1 := by
  rcases textExpr_fin3_012_cases x with h | h | h | h | h | h | h
  · exact absurd h hne
  all_goals (rw [h]; simp only [occCount_def]; decide)

private lemma empHom_012_eq_one {a b : TextExpr ([0, 1, 2] : List (Fin 3))}
    (ha : a.val ≠ []) (hle : a.val <:+: b.val) : (empiricalSyntaxWeights [0, 1, 2]).hom a b = 1 :=
  empHom_eq_one hle (by rw [occCount_012_eq_one ha, occCount_012_eq_one fun hb => ha (by
    rw [hb] at hle; exact List.eq_nil_of_infix_nil hle)])

/-- Failure of enriched composition under `lHomStrict` and `lHomStrictNotation`: on
`T = [0, 1, 2]` with `x = [0]`, `y = [0, 1]`, `z = [1, 2]`, composition multiplies `1 * 1 = 1`
while the direct hom weight is `0`. -/
theorem lHomStrict_comp_fails :
    let T : List (Fin 3) := [0, 1, 2]; let w := empiricalSyntaxWeights T
    let x : TextExpr T := ⟨[0], by decide⟩; let y : TextExpr T := ⟨[0, 1], by decide⟩
    let z : TextExpr T := ⟨[1, 2], by decide⟩
    lHomStrict w x y = 1 ∧ lHomStrict w y z = 1 ∧ w.hom x z = 0 ∧
      w.hom x z < lHomStrict w x y * lHomStrict w y z ∧
      lHomStrictNotation w y x = 1 ∧ lHomStrictNotation w z y = 1 ∧
      lHomStrictNotation w z x = 0 ∧
      lHomStrictNotation w z x < lHomStrictNotation w y x * lHomStrictNotation w z y := by
  intro T w x y z
  have hxy : lHomStrict w x y = 1 := by
    refine le_antisymm unitInterval.le_one' (le_lHomStrict w fun g _ => ?_)
    have hle : w.hom y g ≤ w.hom x g := by
      by_cases hy : y ≤ g
      · have hx : x ≤ g := (textExpr_le_iff x y |>.mpr ⟨[], [1], by simp [x, y]⟩).trans hy
        change (w.hom y g : ℝ) ≤ (w.hom x g : ℝ)
        simp only [w, empiricalSyntaxWeights_hom, empiricalCondProb_of_le hy,
          empiricalCondProb_of_le hx]
        have hc : occCount T y.val = occCount T x.val := by
          simp only [occCount_def, T, x, y]; decide
        rw [hc]
      · simp [w.hom_zero_of_not_le hy]
    change (1 : unitInterval) ≤ goguenDivUnit (w.hom x g) (w.hom y g)
    rw [← mul_le_iff_le_goguenDivUnit, mul_one]; exact hle
  have hyz : lHomStrict w y z = 1 := by
    refine le_antisymm unitInterval.le_one' (le_lHomStrict w fun g hg => ?_)
    have hlen : g.val.length = 3 := by
      have h1 := g.isInfix.length_le; have hT : T.length = 3 := by decide
      have h2 : 2 < g.val.length := by simpa [exprLen_def, y] using hg
      omega
    have hgT : g.val = T := List.IsInfix.eq_of_length g.isInfix (by simpa [T] using hlen)
    have hy1 : w.hom y g = 1 := empHom_012_eq_one (by decide) (by rw [hgT]; decide)
    have hz1 : w.hom z g = 1 := empHom_012_eq_one (by decide) (by rw [hgT]; decide)
    simp [hy1, hz1]
  have hzy : lHomStrict w z y = 1 := by
    refine le_antisymm unitInterval.le_one' (le_lHomStrict w fun g hg => ?_)
    have hlen : g.val.length = 3 := by
      have h1 := g.isInfix.length_le; have hT : T.length = 3 := by decide
      have h2 : 2 < g.val.length := by simpa [exprLen_def, z] using hg
      omega
    have hgT : g.val = T := List.IsInfix.eq_of_length g.isInfix (by simpa [T] using hlen)
    have hy1 : w.hom y g = 1 := empHom_012_eq_one (by decide) (by rw [hgT]; decide)
    have hz1 : w.hom z g = 1 := empHom_012_eq_one (by decide) (by rw [hgT]; decide)
    simp [hy1, hz1]
  have hxz : w.hom x z = 0 := w.hom_zero_of_not_le (by rw [textExpr_le_iff]; decide)
  have hwyx : lHomStrictNotation w y x = 1 := by
    rw [lHomStrictNotation_of_lt w (by simp [exprLen_def, x, y])]
    exact empHom_012_eq_one (by decide) (by decide)
  have hwzy : lHomStrictNotation w z y = 1 := by
    rw [lHomStrictNotation_of_len_eq w (by simp [exprLen_def, y, z]), hzy]
  have hwzx : lHomStrictNotation w z x = 0 := by
    rw [lHomStrictNotation_of_lt w (by simp [exprLen_def, x, z]), hxz]
  refine ⟨hxy, hyz, hxz, ?_, hwyx, hwzy, hwzx, ?_⟩
  · rw [hxy, hyz, hxz, mul_one]; exact zero_lt_one
  · rw [hwyx, hwzy, hwzx, mul_one]; exact zero_lt_one

end CategoryLT

section EnrichedWeightedColimits

/-- Weighted cocone (`Appendix B, eq:univpropcolim`) packaged as a `WeightedCone` in `Cᵒᵖ`. -/
abbrev WeightedCocone {J : Type*} [Category J] {C : Type*} [Category C]
    (W : Jᵒᵖ ⥤ Type*) (F : J ⥤ C) := Limits.WeightedCone W F.op

/-- Ordinary weighted colimit predicate: `colimObj` is the point of a limit `WeightedCocone`. -/
def IsWeightedColimit {J : Type*} [Category J] {C : Type*} [Category C]
    (W : Jᵒᵖ ⥤ Type*) (F : J ⥤ C) (colimObj : C) : Prop :=
  ∃ c : WeightedCocone W F, c.pt = op colimObj ∧ Nonempty c.IsLimit

/-- Universal bijection of a limit `WeightedCocone` matching `eq:univpropcolim`. -/
noncomputable def isWeightedColimitEquiv {J : Type*} [Category J] {C : Type*} [Category C]
    {W : Jᵒᵖ ⥤ Type*} {F : J ⥤ C} (c : WeightedCocone W F) (hc : c.IsLimit) (Z : C) :
    (c.pt.unop ⟶ Z) ≃ (W ⟶ F.op ⋙ yoneda.obj Z) where
  toFun f := { app := fun _ => ↾fun x => (c.π x).unop ≫ f
               naturality := fun _ _ g => by
                 ext x; have hw := congrArg Quiver.Hom.unop (c.w x g)
                 simpa [Category.assoc] using congrArg (· ≫ f) hw.symm }
  invFun τ := (hc.lift (fun _ x => (τ.app _ x).op) (fun _ _ x g => by
    have h := congrArg (fun k => (k x).op) (τ.naturality g); simp)).unop
  left_inv _ := by apply Quiver.Hom.op_inj; apply hc.hom_ext; intro _ _; simp
  right_inv _ := by ext _ _; apply Quiver.Hom.op_inj; simp

/-- Enriched weighted limit (`Appendix B, def:ecolim`, `eq:eunivproplim`). -/
def IsEnrichedWeightedLimit {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] [MonoidalClosed V] {J : Type*} [EnrichedCategory V J]
    {C : Type*} [EnrichedCategory V C] (W : EnrichedFunctor V J V) (F : EnrichedFunctor V J C)
    [∀ c : C, EnrichedFunctor.HasNatTransObj V W (F.comp V (enrichedCoyoneda V c))]
    (limObj : C) : Prop :=
  ∀ c : C, Nonempty ((c ⟶[V] limObj) ≅
    EnrichedFunctor.natTransObj V W (F.comp V (enrichedCoyoneda V c)))

/-- Enriched weighted colimit (`Appendix B, def:ecolim`, `eq:eunivpropcolim`). -/
def IsEnrichedWeightedColimit {V : Type*} [Category V] [MonoidalCategory V]
    [BraidedCategory V] [MonoidalClosed V] {J : Type*} [EnrichedCategory V J]
    {C : Type*} [EnrichedCategory V C] (W : EnrichedFunctor V Jᵒᵖ V) (F : EnrichedFunctor V J C)
    [∀ c : C, EnrichedFunctor.HasNatTransObj V W (F.op.comp V (enrichedYoneda V c))]
    (colimObj : C) : Prop :=
  ∀ c : C, Nonempty ((colimObj ⟶[V] c) ≅
    EnrichedFunctor.natTransObj V W (F.op.comp V (enrichedYoneda V c)))

/-- `[0,1]`-enriched weighted limit predicate for a finite discrete diagram `F : J → C`. -/
noncomputable def IsUnitWeightedLimit {J C : Type*} [Fintype J]
    [EnrichedCategory unitInterval C] (W : J → unitInterval) (F : J → C) (limObj : C) : Prop :=
  ∀ c : C, (c ⟶[unitInterval] limObj) =
    Finset.univ.inf (fun j : J => goguenDivUnit (c ⟶[unitInterval] F j) (W j))

/-- `[0,1]`-enriched weighted colimit predicate for a finite discrete diagram `F : J → C`. -/
noncomputable def IsUnitWeightedColimit {J C : Type*} [Fintype J]
    [EnrichedCategory unitInterval C] (W : J → unitInterval) (F : J → C) (colimObj : C) : Prop :=
  ∀ c : C, (colimObj ⟶[unitInterval] c) =
    Finset.univ.inf (fun j : J => goguenDivUnit (F j ⟶[unitInterval] c) (W j))

/-- For `J = Fin 2` and positive weights `W 0, W 1 > 0`, `IsUnitWeightedColimit` agrees with
Equation `(eq:colimminT)`. -/
theorem isUnitWeightedColimit_fin2_iff {C : Type*} [EnrichedCategory unitInterval C]
    {W : Fin 2 → unitInterval} (hW : ∀ i : Fin 2, 0 < (W i : ℝ)) (F : Fin 2 → C) (gStar : C) :
    IsUnitWeightedColimit W F gStar ↔
      ∀ c : C, ((gStar ⟶[unitInterval] c : unitInterval) : ℝ) =
        min (((F 0 ⟶[unitInterval] c : unitInterval) : ℝ) / (W 0 : ℝ))
            (min (((F 1 ⟶[unitInterval] c : unitInterval) : ℝ) / (W 1 : ℝ)) 1) := by
  have hW0 : (W 0 : ℝ) ≠ 0 := (hW 0).ne'; have hW1 : (W 1 : ℝ) ≠ 0 := (hW 1).ne'
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hrhs : ∀ c : C, ((Finset.univ.inf (fun j : Fin 2 =>
      goguenDivUnit (F j ⟶[unitInterval] c) (W j)) : unitInterval) : ℝ) =
      min (((F 0 ⟶[unitInterval] c : unitInterval) : ℝ) / (W 0 : ℝ))
          (min (((F 1 ⟶[unitInterval] c : unitInterval) : ℝ) / (W 1 : ℝ)) 1) := by
    intro c; rw [huniv, Finset.inf_insert, Finset.inf_singleton]
    change min (goguenDiv ((F 0 ⟶[unitInterval] c : unitInterval) : ℝ) (W 0 : ℝ))
        (goguenDiv ((F 1 ⟶[unitInterval] c : unitInterval) : ℝ) (W 1 : ℝ)) = _
    simp only [goguenDiv_def, hW0, hW1, ↓reduceIte]; rw [min_assoc, min_left_comm 1 _ 1, min_self]
  exact ⟨fun h c => (congrArg (fun x : unitInterval => (x : ℝ)) (h c)).trans (hrhs c),
    fun h c => Subtype.ext ((h c).trans (hrhs c).symm)⟩

end EnrichedWeightedColimits

section Disproofs

private lemma min_eq_one_parts {a b : unitInterval} (h : (1 : ℝ) = min (a : ℝ) (min (b : ℝ) 1)) :
    (a : ℝ) = 1 ∧ (b : ℝ) = 1 :=
  ⟨le_antisymm a.2.2 (h ▸ min_le_left _ _),
    le_antisymm b.2.2 ((h ▸ min_le_right _ _).trans (min_le_left _ _))⟩

private lemma textExpr_fin2_010_cases (x : TextExpr ([0, 1, 0] : List (Fin 2))) :
    x.val = [] ∨ x.val = [0] ∨ x.val = [1] ∨
      x.val = [0, 1] ∨ x.val = [1, 0] ∨ x.val = [0, 1, 0] := by
  rcases take_drop_infix x.isInfix with ⟨i, hi, hx⟩
  have hi3 : i ≤ 3 := by simpa using hi
  have hl : x.val.length ≤ 3 := by simpa using x.isInfix.length_le
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    (rcases (by omega : x.val.length = 0 ∨ x.val.length = 1 ∨ x.val.length = 2 ∨
       x.val.length = 3) with h | h | h | h <;> (rw [h] at hx; simp at hx; simp [hx]))

private lemma empHom_010_ne_one {g : TextExpr ([0, 1, 0] : List (Fin 2))}
    (hgt : 1 < g.val.length) :
    ((empiricalSyntaxWeights [0, 1, 0]).hom ⟨[0], by decide⟩ g : ℝ) ≠ 1 := by
  have hc0 : occCount ([0, 1, 0] : List (Fin 2)) [0] = 2 := by simp only [occCount_def]; decide
  rcases textExpr_fin2_010_cases g with hg | hg | hg | hg | hg | hg
  · simp [hg] at hgt
  · simp [hg] at hgt
  · simp [hg] at hgt
  all_goals
    have hcg : occCount ([0, 1, 0] : List (Fin 2)) g.val = 1 := by
      rw [hg]; simp only [occCount_def]; decide
    rw [empHom_eq_div (T := ([0, 1, 0] : List (Fin 2))) (a := ⟨[0], by decide⟩) (b := g)
      (by rw [hg]; decide), hcg, hc0]; norm_num

/-- Standing non-vacuity witness for Lemma 2.6 (`lem:aux`) on `T = [0, 1, 0]` (`Fin 2`). -/
theorem nonvacuous_syntax_setup :
    let T : List (Fin 2) := [0, 1, 0]; let w := empiricalSyntaxWeights T
    let F : Fin 2 → TextExpr T := ![⟨[0], by decide⟩, ⟨[1], by decide⟩]
    let W : Fin 2 → unitInterval := ![1, 1]
    Nonempty (TextExpr T) ∧ F 0 ≠ F 1 ∧ exprLen (F 0) = 1 ∧ exprLen (F 1) = 1 ∧
      (∀ i : Fin 2, 0 < (W i : ℝ)) ∧ w.hom (F 0) (F 0) = 1 ∧ w.hom (F 1) (F 1) = 1 := by
  intro T w F W
  refine ⟨⟨eosExpr T⟩, (fun h => by cases (congrArg TextExpr.val h)),
    by simp [F, exprLen_def], by simp [F, exprLen_def],
    by rw [Fin.forall_fin_two]; simp [W], w.hom_self _, w.hom_self _⟩

/-- Disproof of Lemma 2.6 (`lem:aux`, Eq. `eq:colimminT`) under literal `lHomNotation`:
on the non-vacuous empirical syntax setup `T = [0, 1, 0]`, `F = ([0], [1])`, `W = (1, 1)`,
no `gStar` satisfies `eq:colimminT`. -/
theorem disproof_lem_aux_literal :
    let T : List (Fin 2) := [0, 1, 0]; let w := empiricalSyntaxWeights T
    let F : Fin 2 → TextExpr T := ![⟨[0], by decide⟩, ⟨[1], by decide⟩]
    let W : Fin 2 → unitInterval := ![1, 1]
    T ≠ [] ∧ F 0 ≠ F 1 ∧ exprLen (F 0) = 1 ∧ exprLen (F 1) = 1 ∧ (∀ i, 0 < (W i : ℝ)) ∧
      ¬ ∃ gStar : TextExpr T, ∀ t : TextExpr T, (lHomNotation w t gStar : ℝ) =
        min ((lHomNotation w t (F 0) : ℝ) / (W 0 : ℝ))
            (min ((lHomNotation w t (F 1) : ℝ) / (W 1 : ℝ)) 1) := by
  intro T w F W
  refine ⟨by decide, (fun h => by cases (congrArg TextExpr.val h)), by simp [F, exprLen_def],
    by simp [F, exprLen_def], by rw [Fin.forall_fin_two]; simp [W], ?_⟩
  rintro ⟨gStar, hgStar⟩
  have hself := hgStar gStar
  simp only [lHomNotation_self, Set.Icc.coe_one, W, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one] at hself
  obtain ⟨h0_eq, h1_eq⟩ := min_eq_one_parts hself
  rcases Nat.lt_trichotomy (exprLen gStar) 1 with hlt | heq | hgt
  · rw [lHomNotation_of_gt w (by simpa [exprLen_def, F] using hlt)] at h0_eq; simp at h0_eq
  · by_cases h0 : gStar = F 0
    · have hne : gStar ≠ F 1 := fun e => by cases congrArg TextExpr.val (h0.symm.trans e)
      rw [lHomNotation_eq_zero_of_ne_of_len_eq w hne (by simp [heq, F, exprLen_def])] at h1_eq
      simp at h1_eq
    · rw [lHomNotation_eq_zero_of_ne_of_len_eq w h0 (by simp [heq, F, exprLen_def])] at h0_eq
      simp at h0_eq
  · rw [lHomNotation_of_lt w (by simpa [exprLen_def, F] using hgt)] at h0_eq
    exact empHom_010_ne_one (by simpa [exprLen_def] using hgt) h0_eq

/-- Disproof of Lemma 2.6 (`lem:aux`) under `lHomStrictNotation`: on the non-vacuous empirical
corpus `T = [0, 1, 0]`, `F = ([0], [1])`, `W = (1, 1)`, no `gStar` satisfies `eq:colimminT`.
-/
theorem disproof_lem_aux_strict :
    let T : List (Fin 2) := [0, 1, 0]; let w := empiricalSyntaxWeights T
    let F : Fin 2 → TextExpr T := ![⟨[0], by decide⟩, ⟨[1], by decide⟩]
    let W : Fin 2 → unitInterval := ![1, 1]
    T ≠ [] ∧ F 0 ≠ F 1 ∧ exprLen (F 0) = 1 ∧ exprLen (F 1) = 1 ∧ (∀ i, 0 < (W i : ℝ)) ∧
      ¬ ∃ gStar : TextExpr T, ∀ t : TextExpr T, (lHomStrictNotation w t gStar : ℝ) =
        min ((lHomStrictNotation w t (F 0) : ℝ) / (W 0 : ℝ))
            (min ((lHomStrictNotation w t (F 1) : ℝ) / (W 1 : ℝ)) 1) := by
  intro T w F W
  refine ⟨by decide, (fun h => by cases (congrArg TextExpr.val h)), by simp [F, exprLen_def],
    by simp [F, exprLen_def], by rw [Fin.forall_fin_two]; simp [W], ?_⟩
  rintro ⟨gStar, hgStar⟩
  have hself := hgStar gStar
  simp only [lHomStrictNotation_self, Set.Icc.coe_one, W, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one] at hself
  obtain ⟨h0_eq, h1_eq⟩ := min_eq_one_parts hself
  have hc0 : occCount T (F 0).val = 2 := by simp only [occCount_def, T, F]; decide
  have hc1 : occCount T (F 1).val = 1 := by simp only [occCount_def, T, F]; decide
  let g01 : TextExpr T := ⟨[0, 1], by decide⟩
  have hc01 : occCount T g01.val = 1 := by simp only [occCount_def, T, g01]; decide
  rcases textExpr_fin2_010_cases gStar with hg | hg | hg | hg | hg | hg
  · rw [lHomStrictNotation_of_gt w (by simp [exprLen_def, hg, F])] at h0_eq; simp at h0_eq
  · rw [lHomStrictNotation_of_len_eq w (by simp [exprLen_def, hg, F])] at h1_eq
    have hcg : occCount T gStar.val = 2 := by rw [hg]; simp only [occCount_def, T]; decide
    have hle : (lHomStrict w gStar (F 1) : ℝ) ≤
        (goguenDivUnit (w.hom gStar g01) (w.hom (F 1) g01) : ℝ) :=
      lHomStrict_le w (by simp [exprLen_def, hg, g01])
    have hp0 := empHom_eq_div (T := T) (a := gStar) (b := g01) (by rw [hg]; decide)
    have hp1 := empHom_eq_div (T := T) (a := F 1) (b := g01)
      (by simp only [F, Matrix.cons_val_one, g01]; decide)
    rw [coe_goguenDivUnit, goguenDiv_def, hp0, hp1, hc01, hcg, hc1, h1_eq] at hle; norm_num at hle
  · have ht := hgStar g01
    have hcg : occCount T gStar.val = 1 := by rw [hg]; simp only [occCount_def, T]; decide
    rw [lHomStrictNotation_of_lt w (by simp [exprLen_def, hg, g01]),
      lHomStrictNotation_of_lt w (by simp [exprLen_def, F, g01]),
      lHomStrictNotation_of_lt w (by simp [exprLen_def, F, g01])] at ht
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Set.Icc.coe_one, div_one] at ht
    have hwg := empHom_eq_div (T := T) (a := gStar) (b := g01) (by rw [hg]; decide)
    have hw0 := empHom_eq_div (T := T) (a := F 0) (b := g01)
      (by simp only [F, Matrix.cons_val_zero, g01]; decide)
    rw [hwg, hw0, hc01, hcg, hc0] at ht; norm_num at ht
    have hle : (1 : ℝ) ≤ 1 / 2 := ht.trans_le (min_le_left _ _); norm_num at hle
  all_goals
    rw [lHomStrictNotation_of_lt w (by simp [exprLen_def, hg, F])] at h0_eq
    exact empHom_010_ne_one (by simp [hg]) h0_eq

/-- Refutation of Appendix A line 1013: no real numbers satisfy `1 < min a (min b 1)`. -/
theorem not_exists_min_gt_one : ∀ a b : ℝ, ¬ (1 < min a (min b 1)) := fun _ b h =>
  lt_irrefl 1 (lt_of_lt_of_le (lt_of_lt_of_le h (min_le_right _ _)) (min_le_right b 1))

/-- Disproof of Theorem 2.7 (`thm:colimmaxprob`): on `T = [0, 1, 2]` (`Fin 3`) with `F = ([0], [1])`
and `W = (1, 1)`, `gStar = [0, 1]` IS an exact weighted colimit satisfying Eq. `(eq:colimminT)`
for ALL `t : TextExpr T` and `gradedPiece T 3` IS nonempty (`[0, 1, 2]`), yet
`gStar ∉ gradedPiece T (2 * 1 + 1)` (`exprLen gStar = 2 ≠ 3`), and no element of
`gradedPiece T (2 * 1 + 1)` satisfies Eq. `(eq:colimminT)`. -/
theorem disproof_thm_colimmaxprob :
    let T : List (Fin 3) := [0, 1, 2]; let w := empiricalSyntaxWeights T
    let F : Fin 2 → TextExpr T := ![⟨[0], by decide⟩, ⟨[1], by decide⟩]
    let W : Fin 2 → unitInterval := ![1, 1]; let gStar : TextExpr T := ⟨[0, 1], by decide⟩
    (∀ i, 0 < (W i : ℝ)) ∧ exprLen (F 0) = 1 ∧ exprLen (F 1) = 1 ∧
      (∀ t : TextExpr T, (lHomNotation w t gStar : ℝ) =
        min ((lHomNotation w t (F 0) : ℝ) / (W 0 : ℝ))
            (min ((lHomNotation w t (F 1) : ℝ) / (W 1 : ℝ)) 1)) ∧
      (gradedPiece T 3).Nonempty ∧ gStar ∉ gradedPiece T (2 * 1 + 1) ∧
      (∀ t' ∈ gradedPiece T (2 * 1 + 1), ¬ ∀ t : TextExpr T, (lHomNotation w t t' : ℝ) =
        min ((lHomNotation w t (F 0) : ℝ) / (W 0 : ℝ))
            (min ((lHomNotation w t (F 1) : ℝ) / (W 1 : ℝ)) 1)) := by
  intro T w F W gStar
  have hcolim : ∀ t : TextExpr T, (lHomNotation w t gStar : ℝ) =
      min ((lHomNotation w t (F 0) : ℝ) / (W 0 : ℝ))
          (min ((lHomNotation w t (F 1) : ℝ) / (W 1 : ℝ)) 1) := by
    intro t; simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Set.Icc.coe_one, div_one]
    rcases textExpr_fin3_012_cases t with ht | ht | ht | ht | ht | ht | ht
    · rw [lHomNotation_of_gt w (by simp [exprLen_def, ht, gStar]),
        lHomNotation_of_gt w (by simp [exprLen_def, ht, F]),
        lHomNotation_of_gt w (by simp [exprLen_def, ht, F])]; simp
    · have hne : t ≠ F 1 := fun h => by cases (ht.symm.trans (congrArg TextExpr.val h))
      rw [lHomNotation_of_gt w (by simp [exprLen_def, ht, gStar]),
        lHomNotation_eq_zero_of_ne_of_len_eq w hne (by simp [exprLen_def, ht, F])]
      simp [(lHomNotation w t (F 0)).2.1]
    · have hne : t ≠ F 0 := fun h => by cases (ht.symm.trans (congrArg TextExpr.val h))
      rw [lHomNotation_of_gt w (by simp [exprLen_def, ht, gStar]),
        lHomNotation_eq_zero_of_ne_of_len_eq w hne (by simp [exprLen_def, ht, F])]
      simp [le_min (lHomNotation w t (F 1)).2.1 zero_le_one]
    · have hne : t ≠ F 0 := fun h => by cases (ht.symm.trans (congrArg TextExpr.val h))
      rw [lHomNotation_of_gt w (by simp [exprLen_def, ht, gStar]),
        lHomNotation_eq_zero_of_ne_of_len_eq w hne (by simp [exprLen_def, ht, F])]
      simp [le_min (lHomNotation w t (F 1)).2.1 zero_le_one]
    · have htg : t = gStar := by ext1; simpa [gStar] using ht
      have hw0 := empHom_012_eq_one (a := F 0) (b := gStar) (by decide)
        (by simp only [F, Matrix.cons_val_zero, gStar]; decide)
      have hw1 := empHom_012_eq_one (a := F 1) (b := gStar) (by decide)
        (by simp only [F, Matrix.cons_val_one, gStar]; decide)
      rw [htg, lHomNotation_self, lHomNotation_of_lt w (by simp [exprLen_def, gStar, F]),
        lHomNotation_of_lt w (by simp [exprLen_def, gStar, F]), hw0, hw1]; simp
    · have hne : t ≠ gStar := fun h => by cases (ht.symm.trans (congrArg TextExpr.val h))
      have hnot0 : ¬ F 0 ≤ t := by
        rw [textExpr_le_iff, ht]; simp only [F, Matrix.cons_val_zero]; decide
      rw [lHomNotation_eq_zero_of_ne_of_len_eq w hne (by simp [exprLen_def, ht, gStar]),
        lHomNotation_of_lt w (by simp [exprLen_def, ht, F]), w.hom_zero_of_not_le hnot0]
      simp [le_min (lHomNotation w t (F 1)).2.1 zero_le_one]
    · have hwg := empHom_012_eq_one (a := gStar) (b := t) (by decide)
        (by rw [ht]; simp only [gStar]; decide)
      have hw0 := empHom_012_eq_one (a := F 0) (b := t) (by decide)
        (by rw [ht]; simp only [F, Matrix.cons_val_zero]; decide)
      have hw1 := empHom_012_eq_one (a := F 1) (b := t) (by decide)
        (by rw [ht]; simp only [F, Matrix.cons_val_one]; decide)
      rw [lHomNotation_of_lt w (by simp [exprLen_def, ht, gStar]),
        lHomNotation_of_lt w (by simp [exprLen_def, ht, F]),
        lHomNotation_of_lt w (by simp [exprLen_def, ht, F]), hwg, hw0, hw1]; simp
  refine ⟨by rw [Fin.forall_fin_two]; simp [W], by simp [F, exprLen_def],
    by simp [F, exprLen_def], hcolim,
    ⟨⟨[0, 1, 2], List.infix_refl T⟩, by simp [mem_gradedPiece, exprLen_def]⟩,
    by simp [mem_gradedPiece, exprLen_def, gStar], ?_⟩
  intro t' ht' hfor; rw [mem_gradedPiece] at ht'
  have hgt : exprLen gStar < exprLen t' := by
    have : exprLen gStar = 2 := by simp [exprLen_def, gStar]
    omega
  have h_at := hfor gStar; rw [lHomNotation_of_gt w hgt] at h_at
  have hcol_g := hcolim gStar; rw [lHomNotation_self] at hcol_g
  rw [← hcol_g] at h_at; norm_num at h_at

private lemma unigram_021021031_cases (v : TextExpr ([0, 2, 1, 0, 2, 1, 0, 3, 1] : List (Fin 4)))
    (hv : exprLen v = 1) : v.val = [0] ∨ v.val = [1] ∨ v.val = [2] ∨ v.val = [3] := by
  rcases List.length_eq_one_iff.mp (by simpa [exprLen_def] using hv) with ⟨a, ha⟩
  fin_cases a <;> simp [ha]

/-- Companion refutation of Theorem 2.7 (`thm:colimmaxprob`, Eq. `eq:probW2V`) with a strictly
positive context denominator: on `T = [0, 2, 1, 0, 2, 1, 0, 3, 1]` (`Fin 4`) with `F = ([0], [1])`,
`0 < windowContextDenom T [0] [1]`, `tMax = [0, 2, 1]` uniquely maximizes `windowContextProb`
(`2/3 > 1/3`), yet for every positive weight functor `W : Fin 2 → unitInterval`, `tMax` fails Eq.
`(eq:colimminT)` at `t = [0, 3, 1]`. -/
theorem disproof_thm_colimmaxprob_nonempty_context :
    let T : List (Fin 4) := [0, 2, 1, 0, 2, 1, 0, 3, 1]
    let w := empiricalSyntaxWeights T
    let F : Fin 2 → TextExpr T := ![⟨[0], by decide⟩, ⟨[1], by decide⟩]
    let tMax : TextExpr T := ⟨[0, 2, 1], by decide⟩
    let tAlt : TextExpr T := ⟨[0, 3, 1], by decide⟩
    0 < windowContextDenom T [0] [1] ∧
      windowContextProb T [0] [1] 2 = 2 / 3 ∧
      windowContextProb T [0] [1] 3 = 1 / 3 ∧
      (∀ v : Fin 4, v ≠ 2 → windowContextProb T [0] [1] v < windowContextProb T [0] [1] 2) ∧
      ∀ W : Fin 2 → unitInterval, (∀ i, 0 < (W i : ℝ)) →
        (lHomNotation w tAlt tMax : ℝ) <
          min ((lHomNotation w tAlt (F 0) : ℝ) / (W 0 : ℝ))
              (min ((lHomNotation w tAlt (F 1) : ℝ) / (W 1 : ℝ)) 1) := by
  intro T w F tMax tAlt
  have hden : windowContextDenom T [0] [1] = 3 := by
    let _ : Fintype (TextExpr T) := Fintype.ofFinite (TextExpr T)
    rw [windowContextDenom]
    have hsub : Finset.univ.filter (fun x : TextExpr T => exprLen x = 1) =
        {⟨[0], by decide⟩, ⟨[1], by decide⟩, ⟨[2], by decide⟩, ⟨[3], by decide⟩} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, TextExpr.ext_iff]
      exact ⟨unigram_021021031_cases v, by rintro (h | h | h | h) <;> simp [exprLen_def, h]⟩
    rw [hsub, Finset.sum_insert (by simp [TextExpr.ext_iff]),
      Finset.sum_insert (by simp [TextExpr.ext_iff]),
      Finset.sum_insert (by simp [TextExpr.ext_iff]), Finset.sum_singleton]
    have h0 : occCount T ([0] ++ ([0] : List (Fin 4)) ++ [1]) = 0 := by
      simp only [occCount_def, T]; decide
    have h1 : occCount T ([0] ++ ([1] : List (Fin 4)) ++ [1]) = 0 := by
      simp only [occCount_def, T]; decide
    have h2 : occCount T ([0] ++ ([2] : List (Fin 4)) ++ [1]) = 2 := by
      simp only [occCount_def, T]; decide
    have h3 : occCount T ([0] ++ ([3] : List (Fin 4)) ++ [1]) = 1 := by
      simp only [occCount_def, T]; decide
    simp only [h0, h1, h2, h3]; norm_num
  have hp2 : windowContextProb T [0] [1] 2 = 2 / 3 := by
    rw [windowContextProb_def, hden]
    have h2 : occCount T ([0] ++ [2] ++ [1]) = 2 := by simp only [occCount_def, T]; decide
    rw [h2]; norm_num
  have hp3 : windowContextProb T [0] [1] 3 = 1 / 3 := by
    rw [windowContextProb_def, hden]
    have h3 : occCount T ([0] ++ [3] ++ [1]) = 1 := by simp only [occCount_def, T]; decide
    rw [h3]; norm_num
  refine ⟨by omega, hp2, hp3, fun v hv => ?_, fun W hW => ?_⟩
  · rw [hp2]
    fin_cases v <;> dsimp
    · rw [windowContextProb_def, hden]
      have h0 : occCount T ([0] ++ ([0] : List (Fin 4)) ++ [1]) = 0 := by
        simp only [occCount_def, T]; decide
      rw [h0]; norm_num
    · rw [windowContextProb_def, hden]
      have h1 : occCount T ([0] ++ ([1] : List (Fin 4)) ++ [1]) = 0 := by
        simp only [occCount_def, T]; decide
      rw [h1]; norm_num
    · exact absurd rfl hv
    · exact hp3.trans_lt (by norm_num)
  · have hne : tAlt ≠ tMax := fun h => by cases congrArg TextExpr.val h
    rw [lHomNotation_eq_zero_of_ne_of_len_eq w hne (by simp [exprLen_def, tAlt, tMax]),
      Set.Icc.coe_zero, lHomNotation_of_lt w (by simp [exprLen_def, tAlt, F]),
      lHomNotation_of_lt w (by simp [exprLen_def, tAlt, F])]
    have h0pos : (0 : ℝ) < (w.hom (F 0) tAlt : ℝ) := by
      rw [empHom_eq_div (by dsimp [F, tAlt]; decide)]
      have hc0 : occCount T (F 0).val = 3 := by simp only [occCount_def, T, F]; decide
      have hca : occCount T tAlt.val = 1 := by simp only [occCount_def, T, tAlt]; decide
      rw [hc0, hca]; norm_num
    have h1pos : (0 : ℝ) < (w.hom (F 1) tAlt : ℝ) := by
      rw [empHom_eq_div (by dsimp [F, tAlt]; decide)]
      have hc1 : occCount T (F 1).val = 3 := by simp only [occCount_def, T, F]; decide
      have hca : occCount T tAlt.val = 1 := by simp only [occCount_def, T, tAlt]; decide
      rw [hc1, hca]; norm_num
    exact lt_min (div_pos h0pos (hW 0)) (lt_min (div_pos h1pos (hW 1)) zero_lt_one)

end Disproofs

end Papers.arxiv_2508_20701
