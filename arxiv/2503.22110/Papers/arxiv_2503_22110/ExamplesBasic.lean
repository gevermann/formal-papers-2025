module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Lacina, Grace Stadnyk,
   "Equivalences and Distinctions in Lexicographic Shellability of Posets", arXiv:2503.22110
   (v1), https://arxiv.org/abs/2503.22110v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22110.LabelingTheory
public import PaperLib.Order.Interval.ShellablePoset

import Mathlib.Tactic.FinCases

/-!
# Examples of Shellable Posets: Foundational Helpers, Six-Element Example, and `P_grad`

Formalization of finite-poset verification helpers, Section 2 (`ex: labelings`, `fig: labelings`,
`L244-315`), and the graded 15-element poset `PGrad` (`fig: ccnotclex`, `L337-437`, `L634`)
from Lacina and Stadnyk, *Equivalences and Distinctions in Lexicographic Shellability of Posets*
(`arXiv:2503.22110v1`):

- Finite-poset covering characterization, saturated-chain enumeration, and boolean EC/EL checkers.
- `ExLabelingsP` (`fig: labelings`): 6-element poset with `exEL`, `exCL`, `exCC`, proving their
  exact classification (`EL`, root-dependent `CL` not `EL`, `EC` not `CL`) and pairwise distinct
  maximal-chain lexicographic orders.
- `PGrad` (`fig: ccnotclex`): graded 15-element poset that is EC-shellable (`pGradEC`) and dual
  EL-shellable (`pGradDualEL`), fails atom-ordering condition (2) (hence is not CL-shellable and
  admits no RAO, graded RAO, or GRAO), and exhibits four topologically descending maximal chains
  `(1,6,1)`, `(1,7,1)`, `(1,9,1)`, `(1,11,1)` in `[⊥, c₁]` (`L634`).

## Source correspondence

- `ct-hershstadnyk.tex`:
  - Section 2 (`ex: labelings`, `fig: labelings`, L244-315): `ExLabelingsP`, `exEL`, `exCL`,
    `exCC`, `isELLabeling_exEL`, `isCLLabeling_exCL`, `exCL_not_edgeLabeling`,
    `isECLabeling_exCC`, `not_isCLLabeling_exCC`, `exLabelings_lex_orders_pairwise_distinct`.
  - Section 3 (`fig: ccnotclex`, L337-437, L617-635): `PGrad`, `pGradEC`, `pGradDualEL`,
    `isECLabeling_pGradEC`, `not_satisfiesAtomOrderCond2_pGrad`, `not_isCLShellable_pGrad`,
    `isELLabeling_pGradDualEL`, `pGrad_c1_four_descending_chains`.
-/

public section

namespace Papers.arxiv_2503_22110

open Order

/-! ### 1. Finite-poset covering, chain enumeration, and labeling verification helpers -/

section FinitePosetTools

/-- Covering relation equivalence from an explicit upward-cover list and three finite checks. -/
theorem covBy_iff_of_covList {P : Type*} [PartialOrder P] (cov : P → List P)
    (hlt : ∀ x y : P, y ∈ cov x → x < y)
    (hwit : ∀ x y : P, x < y → ∃ z ∈ cov x, z ≤ y)
    (hno : ∀ x y z : P, y ∈ cov x → z ∈ cov x → ¬ (z < y)) (x y : P) :
    x ⋖ y ↔ y ∈ cov x := by
  constructor
  · rintro ⟨hxy, hmid⟩
    obtain ⟨z, hz, hzy⟩ := hwit x y hxy
    rcases eq_or_lt_of_le hzy with rfl | hltz
    · exact hz
    · exact absurd hltz (hmid (hlt x z hz))
  · intro hy
    refine ⟨hlt x y hy, fun w hxw hwy ↦ ?_⟩
    obtain ⟨z, hz, hzw⟩ := hwit x w hxw
    exact hno x y z hy hz (lt_of_le_of_lt hzw hwy)

/-- Boolean decision procedure for `List.Lex (· < ·)` on `List ℕ`. -/
@[expose] def lexBool : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexBool as bs)

/-- Correctness of `lexBool`. -/
theorem lexBool_iff : ∀ l₁ l₂ : List ℕ, lexBool l₁ l₂ = true ↔ List.Lex (· < ·) l₁ l₂
  | [], [] => ⟨by simp [lexBool], fun h ↦ by cases h⟩
  | [], _ :: _ => ⟨fun _ ↦ List.Lex.nil, by simp [lexBool]⟩
  | _ :: _, [] => ⟨by simp [lexBool], fun h ↦ by cases h⟩
  | a :: as, b :: bs => by
    simp only [lexBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, list_lex_cons_iff]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, (lexBool_iff as bs).mp h⟩
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, (lexBool_iff as bs).mpr h⟩

/-- Boolean decision procedure for `l₁ <+: l₂` on `List ℕ`. -/
@[expose] def isPrefixBool : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && isPrefixBool as bs

/-- Correctness of `isPrefixBool`. -/
theorem isPrefixBool_iff : ∀ l₁ l₂ : List ℕ, isPrefixBool l₁ l₂ = true ↔ l₁ <+: l₂
  | [], _ => ⟨fun _ ↦ List.nil_prefix, by simp [isPrefixBool]⟩
  | _ :: _, [] => ⟨by simp [isPrefixBool], fun ⟨t, ht⟩ ↦ by simp at ht⟩
  | a :: as, b :: bs => by
    simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, h⟩
      exact List.cons_prefix_cons.mpr ⟨rfl, (isPrefixBool_iff as bs).mp h⟩
    · intro h
      have h1 := List.cons_prefix_cons.mp h
      exact ⟨h1.1, (isPrefixBool_iff as bs).mpr h1.2⟩

/-- Boolean check for strict increasing chains in `List ℕ`. -/
@[expose] def isStrictIncBool : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictIncBool (b :: rest)

/-- Correctness of `isStrictIncBool`. -/
theorem isStrictIncBool_iff : ∀ l : List ℕ, isStrictIncBool l = true ↔ l.IsChain (· < ·)
  | [] => ⟨fun _ ↦ List.IsChain.nil, by simp [isStrictIncBool]⟩
  | [_] => ⟨fun _ ↦ List.IsChain.singleton _, by simp [isStrictIncBool]⟩
  | a :: b :: rest => by
    simp only [isStrictIncBool, Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons]
    exact and_congr_right fun _ ↦ isStrictIncBool_iff (b :: rest)

/-- Label sequence of a chain under an edge labeling (independent of the root). -/
@[expose] def edgeLabelSeq {P Λ : Type*} (lam : EdgeLabeling P Λ) : List P → List Λ
  | [] | [_] => []
  | x :: y :: rest => lam x y :: edgeLabelSeq lam (y :: rest)

/-- `labelSeq (edgeToCE lam) r c` reduces to `edgeLabelSeq lam c`. -/
theorem labelSeq_edgeToCE_eq {P Λ : Type*} (lam : EdgeLabeling P Λ) :
    ∀ (r c : List P), labelSeq (edgeToCE lam) r c = edgeLabelSeq lam c
  | _, [] => by simp [labelSeq_nil, edgeLabelSeq]
  | _, [_] => by simp [labelSeq_singleton, edgeLabelSeq]
  | r, x :: y :: rest => by
    simp only [labelSeq_cons_cons, edgeToCE_apply, edgeLabelSeq]
    exact congrArg (lam x y :: ·) (labelSeq_edgeToCE_eq lam (r ++ [y]) (y :: rest))

/-- Explicit label sequence of a chain under a chain-edge labeling (`@[expose]` version of
`labelSeq` for finite `decide` proofs). -/
@[expose] def ceLabelSeq {P Λ : Type*} (lam : CELabeling P Λ) : List P → List P → List Λ
  | _, [] | _, [_] => []
  | r, x :: y :: rest => lam r x y :: ceLabelSeq lam (r ++ [y]) (y :: rest)

/-- `labelSeq lam r c` agrees with `ceLabelSeq lam r c`. -/
theorem labelSeq_eq_ceLabelSeq {P Λ : Type*} (lam : CELabeling P Λ) :
    ∀ (r c : List P), labelSeq lam r c = ceLabelSeq lam r c
  | _, [] => by simp [labelSeq_nil, ceLabelSeq]
  | _, [_] => by simp [labelSeq_singleton, ceLabelSeq]
  | r, x :: y :: rest => by
    simp only [labelSeq_cons_cons, ceLabelSeq]
    exact congrArg (lam r x y :: ·) (labelSeq_eq_ceLabelSeq lam (r ++ [y]) (y :: rest))

/-- Fuel-bounded enumeration of saturated chains from `x` to `y`. -/
@[expose] def satChainsAux {P : Type*} [DecidableEq P] (cov : P → List P) :
    ℕ → P → P → List (List P)
  | 0, x, y => if x = y then [[x]] else []
  | fuel + 1, x, y =>
    (if x = y then [[x]] else []) ++
      (cov x).flatMap fun z ↦ (satChainsAux cov fuel z y).map (x :: ·)

private lemma mem_satChainsAux_iff {P : Type*} [PartialOrder P] [DecidableEq P]
    (cov : P → List P) (lvl : P → ℕ)
    (hcov : ∀ x y : P, x ⋖ y ↔ y ∈ cov x)
    (hlvl_cov : ∀ x y : P, y ∈ cov x → lvl x < lvl y)
    (hlvl_mono : ∀ x y : P, x ≤ y → lvl x ≤ lvl y) :
    ∀ (fuel : ℕ) (x y : P) (c : List P), lvl y - lvl x ≤ fuel →
      (c ∈ satChainsAux cov fuel x y ↔ IsSaturatedChain x y c)
  | 0, x, y, c, hfuel => by
    have hle : lvl y ≤ lvl x := by omega
    constructor
    · intro hc
      dsimp only [satChainsAux] at hc
      split_ifs at hc with h
      · simp only [List.mem_singleton] at hc; subst h hc; exact isSaturatedChain_singleton.mpr rfl
      · simp at hc
    · intro hc
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | cons a as =>
        have ha : a = x := by simpa using hc.2.1
        subst a
        cases as with
        | nil =>
          have hxy : x = y := by simpa using hc.2.2
          subst y
          simp [satChainsAux]
        | cons b bs =>
          have h1 := isSaturatedChain_cons_cons.mp hc
          have hxb : lvl x < lvl b := hlvl_cov x b ((hcov x b).mp h1.1)
          have hby : lvl b ≤ lvl y := hlvl_mono b y h1.2.le
          omega
  | fuel + 1, x, y, c, hfuel => by
    constructor
    · intro hc
      dsimp only [satChainsAux] at hc
      rw [List.mem_append] at hc
      rcases hc with hc | hc
      · split_ifs at hc with h
        · simp only [List.mem_singleton] at hc; subst h hc
          exact isSaturatedChain_singleton.mpr rfl
        · simp at hc
      · simp only [List.mem_flatMap, List.mem_map] at hc
        rcases hc with ⟨z, hz, c', hc', rfl⟩
        have hxz : x ⋖ z := (hcov x z).mpr hz
        have hlt : lvl x < lvl z := hlvl_cov x z hz
        have hc's : IsSaturatedChain z y c' :=
          (mem_satChainsAux_iff cov lvl hcov hlvl_cov hlvl_mono fuel z y c' (by omega)).mp hc'
        cases c' with
        | nil => exact absurd rfl hc's.ne_nil
        | cons b bs =>
          have hbz : b = z := by simpa using hc's.2.1
          subst b
          exact isSaturatedChain_cons_cons.mpr ⟨hxz, hc's⟩
    · intro hc
      dsimp only [satChainsAux]
      rw [List.mem_append]
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | cons a as =>
        have ha : a = x := by simpa using hc.2.1
        subst a
        cases as with
        | nil =>
          have hxy : x = y := by simpa using hc.2.2
          subst y
          exact Or.inl (by simp)
        | cons b bs =>
          have h1 := isSaturatedChain_cons_cons.mp hc
          have hcov_b : b ∈ cov x := (hcov x b).mp h1.1
          have hlt : lvl x < lvl b := hlvl_cov x b hcov_b
          refine Or.inr (List.mem_flatMap.mpr ⟨b, hcov_b, List.mem_map.mpr ⟨b :: bs, ?_, rfl⟩⟩)
          exact (mem_satChainsAux_iff cov lvl hcov hlvl_cov hlvl_mono fuel b y (b :: bs)
            (by omega)).mpr h1.2

/-- Exact list of saturated chains from `x` to `y` using `lvl y - lvl x` fuel. -/
@[expose] def satChains {P : Type*} [DecidableEq P] (cov : P → List P) (lvl : P → ℕ)
    (x y : P) : List (List P) :=
  satChainsAux cov (lvl y - lvl x) x y

/-- Membership in `satChains cov lvl x y` characterizes `IsSaturatedChain x y`. -/
theorem mem_satChains_iff {P : Type*} [PartialOrder P] [DecidableEq P]
    (cov : P → List P) (lvl : P → ℕ)
    (hcov : ∀ x y : P, x ⋖ y ↔ y ∈ cov x)
    (hlvl_cov : ∀ x y : P, y ∈ cov x → lvl x < lvl y)
    (hlvl_mono : ∀ x y : P, x ≤ y → lvl x ≤ lvl y) (x y : P) (c : List P) :
    c ∈ satChains cov lvl x y ↔ IsSaturatedChain x y c :=
  mem_satChainsAux_iff cov lvl hcov hlvl_cov hlvl_mono (lvl y - lvl x) x y c le_rfl

/-- Boolean check for a 2-step topological ascent under an edge labeling. -/
@[expose] def isEdgeTopAscB {P : Type*} [DecidableEq P] (cov : P → List P) (lvl : P → ℕ)
    (lam : EdgeLabeling P ℕ) (x y z : P) : Bool :=
  decide (y ∈ cov x) && decide (z ∈ cov y) &&
    (satChains cov lvl x z).all fun c ↦
      decide (c = [x, y, z]) || lexBool [lam x y, lam y z] (edgeLabelSeq lam c)

/-- Correctness of `isEdgeTopAscB`. -/
theorem isEdgeTopAscB_iff {P : Type*} [PartialOrder P] [BoundedOrder P] [DecidableEq P]
    (cov : P → List P) (lvl : P → ℕ)
    (hcov : ∀ x y : P, x ⋖ y ↔ y ∈ cov x)
    (hlvl_cov : ∀ x y : P, y ∈ cov x → lvl x < lvl y)
    (hlvl_mono : ∀ x y : P, x ≤ y → lvl x ≤ lvl y)
    (lam : EdgeLabeling P ℕ) {r : List P} {x y z : P} (hr : IsSaturatedChain ⊥ x r) :
    IsTopologicalAscent (edgeToCE lam) r x y z ↔ isEdgeTopAscB cov lvl lam x y z = true := by
  rw [isTopologicalAscent_def]
  simp only [isEdgeTopAscB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨_, hxy, hyz, hlex⟩
    refine ⟨⟨(hcov x y).mp hxy, (hcov y z).mp hyz⟩, fun c hc ↦ ?_⟩
    by_cases hne : c = [x, y, z]
    · exact Or.inl hne
    · refine Or.inr ((lexBool_iff _ _).mpr ?_)
      have hc' := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x z c).mp hc
      simpa [edgeToCE_apply, labelSeq_edgeToCE_eq] using hlex c hc' hne
  · rintro ⟨⟨hxy, hyz⟩, hall⟩
    refine ⟨hr, (hcov x y).mpr hxy, (hcov y z).mpr hyz, fun c hc hne ↦ ?_⟩
    have hc' := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x z c).mpr hc
    rcases hall c hc' with heq | hlex
    · exact absurd heq hne
    · simpa [edgeToCE_apply, labelSeq_edgeToCE_eq] using (lexBool_iff _ _).mp hlex

/-- Boolean check for a chain being topologically ascending under an edge labeling. -/
@[expose] def isEdgeTopAscChainB {P : Type*} [DecidableEq P] (cov : P → List P) (lvl : P → ℕ)
    (lam : EdgeLabeling P ℕ) : List P → Bool
  | [] => false
  | [_] => true
  | [x, y] => decide (y ∈ cov x)
  | x :: y :: z :: rest =>
    isEdgeTopAscB cov lvl lam x y z && isEdgeTopAscChainB cov lvl lam (y :: z :: rest)

/-- Correctness of `isEdgeTopAscChainB`. -/
theorem isEdgeTopAscChainB_iff {P : Type*} [PartialOrder P] [BoundedOrder P] [DecidableEq P]
    (cov : P → List P) (lvl : P → ℕ)
    (hcov : ∀ x y : P, x ⋖ y ↔ y ∈ cov x)
    (hlvl_cov : ∀ x y : P, y ∈ cov x → lvl x < lvl y)
    (hlvl_mono : ∀ x y : P, x ≤ y → lvl x ≤ lvl y)
    (lam : EdgeLabeling P ℕ) :
    ∀ {x y : P} {r c : List P}, IsSaturatedChain ⊥ x r → IsSaturatedChain x y c →
      (IsTopologicallyAscending (edgeToCE lam) r c ↔
        isEdgeTopAscChainB cov lvl lam c = true)
  | _, _, _, [], _, hc => absurd rfl hc.ne_nil
  | _, _, _, [_], _, _ => by simp [isEdgeTopAscChainB]
  | x, _, r, [a, b], _, hc => by
    have ha : a = x := by simpa using hc.2.1
    subst a
    simp [isTopologicallyAscending_pair, isEdgeTopAscChainB, hcov]
  | x, y, r, a :: b :: d :: rest, hr, hc => by
    have ha : a = x := by simpa using hc.2.1
    subst a
    have h1 := isSaturatedChain_cons_cons.mp hc
    have hr' := isSaturatedChain_append_covBy hr h1.1
    simp only [isTopologicallyAscending_cons_cons_cons, isEdgeTopAscChainB, Bool.and_eq_true]
    exact and_congr (isEdgeTopAscB_iff cov lvl hcov hlvl_cov hlvl_mono lam hr)
      (isEdgeTopAscChainB_iff cov lvl hcov hlvl_cov hlvl_mono lam hr' h1.2)

/-- Boolean check verifying EC-labeling conditions on `[x, y]`. -/
@[expose] def isECIntervalB {P : Type*} [DecidableEq P] (cov : P → List P) (lvl : P → ℕ)
    (lam : EdgeLabeling P ℕ) (x y : P) : Bool :=
  let cs := satChains cov lvl x y
  (match cs.find? (isEdgeTopAscChainB cov lvl lam) with
  | none => false
  | some c =>
    cs.all (fun c' ↦ !isEdgeTopAscChainB cov lvl lam c' || decide (c' = c)) &&
    cs.all (fun c' ↦ decide (c' = c) || lexBool (edgeLabelSeq lam c) (edgeLabelSeq lam c'))) &&
  cs.all fun c₁ ↦ cs.all fun c₂ ↦
    decide (c₁ = c₂) ||
      (decide (edgeLabelSeq lam c₁ ≠ edgeLabelSeq lam c₂) &&
        !isPrefixBool (edgeLabelSeq lam c₁) (edgeLabelSeq lam c₂))

/-- Derives `IsECLabeling lam` from `isECIntervalB` passing on all `x < y`. -/
theorem isECLabeling_of_isECIntervalB {P : Type*} [PartialOrder P] [BoundedOrder P]
    [DecidableEq P] (cov : P → List P) (lvl : P → ℕ)
    (hcov : ∀ x y : P, x ⋖ y ↔ y ∈ cov x)
    (hlvl_cov : ∀ x y : P, y ∈ cov x → lvl x < lvl y)
    (hlvl_mono : ∀ x y : P, x ≤ y → lvl x ≤ lvl y)
    (lam : EdgeLabeling P ℕ)
    (hcheck : ∀ x y : P, x < y → isECIntervalB cov lvl lam x y = true) :
    IsECLabeling lam := by
  rw [isECLabeling_def, isCCLabeling_def]
  refine ⟨(isTCLLabeling_def _).mpr fun x y r hxy hr ↦ ?_, fun x y r hxy hr c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
  · have hchk := hcheck x y hxy
    simp only [isECIntervalB, Bool.and_eq_true] at hchk
    cases hf : (satChains cov lvl x y).find? (isEdgeTopAscChainB cov lvl lam) with
    | none => simp [hf] at hchk
    | some c =>
      have hfind := hchk.1
      simp only [hf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hfind
      have hc_mem := List.mem_of_find?_eq_some hf
      have hc_ta := List.find?_some (p := isEdgeTopAscChainB cov lvl lam) hf
      have hc_sat := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c).mp hc_mem
      refine ⟨c, hc_sat,
        (isEdgeTopAscChainB_iff cov lvl hcov hlvl_cov hlvl_mono lam hr hc_sat).mpr hc_ta, ?_, ?_⟩
      · intro c' hc' hta'
        have hc'_mem := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c').mpr hc'
        have hc'_b :=
          (isEdgeTopAscChainB_iff cov lvl hcov hlvl_cov hlvl_mono lam hr hc').mp hta'
        rcases hfind.1 c' hc'_mem with hfalse | heq
        · exact absurd hc'_b (by simp [hfalse])
        · exact heq
      · intro c' hc' hne
        have hc'_mem := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c').mpr hc'
        rcases hfind.2 c' hc'_mem with heq | hlex
        · exact absurd heq hne
        · simpa [labelSeq_edgeToCE_eq] using (lexBool_iff _ _).mp hlex
  · have hchk := hcheck x y hxy
    simp only [isECIntervalB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hchk
    have hc₁m := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c₁).mpr hc₁
    have hc₂m := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c₂).mpr hc₂
    rcases hchk.2 c₁ hc₁m c₂ hc₂m with heq | ⟨hne_lbl, hnp⟩
    · exact absurd heq hne
    · refine ⟨by simpa [labelSeq_edgeToCE_eq] using hne_lbl, fun hp ↦ ?_⟩
      rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq, ← isPrefixBool_iff] at hp
      simp [hp] at hnp

/-- Boolean check verifying EL-labeling conditions on `[x, y]`. -/
@[expose] def isELIntervalB {P : Type*} [DecidableEq P] (cov : P → List P) (lvl : P → ℕ)
    (lam : EdgeLabeling P ℕ) (x y : P) : Bool :=
  let cs := satChains cov lvl x y
  match cs.find? (fun c ↦ isStrictIncBool (edgeLabelSeq lam c)) with
  | none => false
  | some c =>
    cs.all (fun c' ↦ !isStrictIncBool (edgeLabelSeq lam c') || decide (c' = c)) &&
    cs.all (fun c' ↦ decide (c' = c) || lexBool (edgeLabelSeq lam c) (edgeLabelSeq lam c'))

/-- Derives `IsELLabeling lam` from `isELIntervalB` passing on all `x < y`. -/
theorem isELLabeling_of_isELIntervalB {P : Type*} [PartialOrder P] [BoundedOrder P]
    [DecidableEq P] (cov : P → List P) (lvl : P → ℕ)
    (hcov : ∀ x y : P, x ⋖ y ↔ y ∈ cov x)
    (hlvl_cov : ∀ x y : P, y ∈ cov x → lvl x < lvl y)
    (hlvl_mono : ∀ x y : P, x ≤ y → lvl x ≤ lvl y)
    (lam : EdgeLabeling P ℕ)
    (hcheck : ∀ x y : P, x < y → isELIntervalB cov lvl lam x y = true) :
    IsELLabeling lam := by
  rw [isELLabeling_def, isCLLabeling_def]
  intro x y r hxy _
  have hchk := hcheck x y hxy
  dsimp only [isELIntervalB] at hchk
  cases hf : (satChains cov lvl x y).find? (fun c ↦ isStrictIncBool (edgeLabelSeq lam c)) with
  | none => simp [hf] at hchk
  | some c =>
    simp only [hf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hchk
    have hc_mem := List.mem_of_find?_eq_some hf
    have hc_inc := List.find?_some (p := fun c ↦ isStrictIncBool (edgeLabelSeq lam c)) hf
    have hc_sat := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c).mp hc_mem
    refine ⟨c, hc_sat, ?_, fun c' hc' hinc' ↦ ?_, fun c' hc' hne ↦ ?_⟩
    · rw [labelSeq_edgeToCE_eq, ← isStrictIncBool_iff]; exact hc_inc
    · have hc'_mem := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c').mpr hc'
      rw [labelSeq_edgeToCE_eq, ← isStrictIncBool_iff] at hinc'
      rcases hchk.1 c' hc'_mem with hfalse | heq
      · exact absurd hinc' (by simp [hfalse])
      · exact heq
    · have hc'_mem := (mem_satChains_iff cov lvl hcov hlvl_cov hlvl_mono x y c').mpr hc'
      rcases hchk.2 c' hc'_mem with heq | hlex
      · exact absurd heq hne
      · simpa [labelSeq_edgeToCE_eq] using (lexBool_iff _ _).mp hlex

/-- Shared refutation helper for `SatisfiesAtomOrderCond2` when every pair of distinct atoms has
a witnessing upper bound lacking an intermediate cover from the second atom above the first. -/
theorem not_cond2_of_two_atoms {P : Type*} [PartialOrder P] [BoundedOrder P]
    (a₁ a₂ : P) (ha₁ : (⊥ : P) ⋖ a₁) (ha₂ : (⊥ : P) ⋖ a₂) (hne : a₁ ≠ a₂)
    (hfail : ∀ a b : P, (⊥ : P) ⋖ a → (⊥ : P) ⋖ b → a ≠ b →
      ∃ y : P, a < y ∧ b < y ∧ ∀ z : P, ¬ (b ⋖ z ∧ z ≤ y ∧ a < z))
    (ord : List P) : ¬ SatisfiesAtomOrderCond2 P ord := by
  intro hord
  obtain ⟨hnodup, hmem, hcond⟩ := (satisfiesAtomOrderCond2_def P ord).mp hord
  have hm₁ : a₁ ∈ ord := (hmem a₁).mpr ha₁
  have hm₂ : a₂ ∈ ord := (hmem a₂).mpr ha₂
  have hlen : 2 ≤ ord.length := by
    rcases ord with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at hm₁
    · simp only [List.mem_singleton] at hm₁ hm₂; exact absurd (hm₁.trans hm₂.symm) hne
    · simp
  let i : Fin ord.length := ⟨0, by omega⟩
  let j : Fin ord.length := ⟨1, by omega⟩
  have hij : i < j := Nat.zero_lt_one
  have hi_cov := (hmem ord[i]).mp (List.getElem_mem _)
  have hj_cov := (hmem ord[j]).mp (List.getElem_mem _)
  have hne' : ord[i] ≠ ord[j] := fun h ↦ hij.ne (List.nodup_iff_injective_getElem.mp hnodup h)
  obtain ⟨y, huy, hvy, hnoz⟩ := hfail ord[i] ord[j] hi_cov hj_cov hne'
  obtain ⟨k, z, hkj, hvz, hzy, hkz⟩ := hcond hij y huy hvy
  have hk_lt : k.1 < 1 := hkj
  have hk0 : k = i := Fin.ext (by dsimp [i]; omega)
  subst hk0
  exact hnoz z ⟨hvz, hzy, hkz⟩

/-- In any `GradeOrder ℕ R`, the length of a saturated chain from `a` to `b` satisfies
`c.length + grade ℕ a = grade ℕ b + 1`. -/
theorem length_eq_of_isSaturatedChain_of_gradeOrder {R : Type*} [PartialOrder R] [GradeOrder ℕ R] :
    ∀ {a b : R} {c : List R}, IsSaturatedChain a b c →
      a ≤ b ∧ c.length + grade ℕ a = grade ℕ b + 1
  | _, _, [], hc => absurd rfl hc.ne_nil
  | a, b, [x], hc => by
    have hxa : x = a := by simpa using hc.2.1
    have hxb : x = b := by simpa using hc.2.2
    subst x b
    exact ⟨le_rfl, by simp only [List.length_singleton]; omega⟩
  | a, b, x :: y :: rest, hc => by
    have hxa : x = a := by simpa using hc.2.1
    subst x
    have h1 := isSaturatedChain_cons_cons.mp hc
    have ih := length_eq_of_isSaturatedChain_of_gradeOrder h1.2
    have ih2 := ih.2
    have hgr : grade ℕ y = grade ℕ a + 1 := (Nat.covBy_iff_add_one_eq.mp (h1.1.grade ℕ)).symm
    simp only [List.length_cons] at ih2 ⊢
    exact ⟨h1.1.le.trans ih.1, by omega⟩

end FinitePosetTools

/-! ### 2. Six-element example (`ex: labelings`, `fig: labelings`, `ct-hershstadnyk.tex:244-315`) -/

section ExLabelings

/-- The 6-element poset of `fig: labelings` (`0=bot`, `1=left1`, `2=right1`, `3=left2`,
`4=right2`, `5=top`). -/
structure ExLabelingsP where
  /-- Underlying `Fin 6` index. -/
  val : Fin 6
  deriving DecidableEq

instance : Fintype ExLabelingsP :=
  Fintype.ofEquiv (Fin 6) ⟨ExLabelingsP.mk, ExLabelingsP.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Rank function on `ExLabelingsP`. -/
@[expose] def exRank (x : ExLabelingsP) : ℕ :=
  match x.val.1 with | 0 => 0 | 1 | 2 => 1 | 3 | 4 => 2 | _ => 3

instance : PartialOrder ExLabelingsP where
  le x y := x = y ∨ exRank x < exRank y
  lt x y := exRank x < exRank y
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := h₁.elim (· ▸ h₂) fun h₁ ↦ h₂.elim (· ▸ Or.inr h₁) (Or.inr ∘ h₁.trans)
  lt_iff_le_not_ge _ _ := ⟨fun h ↦ ⟨Or.inr h, by rintro (rfl | hyx) <;> omega⟩,
    fun ⟨hxy, hyx⟩ ↦ hxy.elim (fun h ↦ absurd (h ▸ Or.inl rfl) hyx) id⟩
  le_antisymm x y h₁ h₂ := h₁.elim id fun h₁ ↦ h₂.elim Eq.symm fun h₂ ↦ absurd h₁ (by omega)

instance : DecidableRel ((· ≤ ·) : ExLabelingsP → ExLabelingsP → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ exRank x < exRank y))

instance : DecidableLT ExLabelingsP :=
  fun x y ↦ inferInstanceAs (Decidable (exRank x < exRank y))

instance : BoundedOrder ExLabelingsP where
  bot := ⟨0⟩
  top := ⟨5⟩
  bot_le x := by
    rcases x with ⟨x⟩; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (by decide)
  le_top x := by
    rcases x with ⟨x⟩; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (by decide)

private def exCov (x : ExLabelingsP) : List ExLabelingsP :=
  match x.val.1 with | 0 => [⟨1⟩, ⟨2⟩] | 1 | 2 => [⟨3⟩, ⟨4⟩] | 3 | 4 => [⟨5⟩] | _ => []

private lemma ex_covBy_iff (x y : ExLabelingsP) : x ⋖ y ↔ y ∈ exCov x := by
  refine covBy_iff_of_covList exCov ?_ ?_ ?_ x y
  · have : ∀ i j : Fin 6, (⟨j⟩ : ExLabelingsP) ∈ exCov ⟨i⟩ →
        (⟨i⟩ : ExLabelingsP) < ⟨j⟩ := by decide
    intro a b hab; exact this a.val b.val hab
  · have : ∀ i j : Fin 6, (⟨i⟩ : ExLabelingsP) < ⟨j⟩ →
        ∃ z ∈ exCov ⟨i⟩, z ≤ (⟨j⟩ : ExLabelingsP) := by decide
    intro a b hab; exact this a.val b.val hab
  · have : ∀ i j k : Fin 6, (⟨j⟩ : ExLabelingsP) ∈ exCov ⟨i⟩ →
        (⟨k⟩ : ExLabelingsP) ∈ exCov ⟨i⟩ → ¬ ((⟨k⟩ : ExLabelingsP) < ⟨j⟩) := by decide
    intro a b c hb hc; exact this a.val b.val c.val hb hc

private lemma ex_lvl_cov (x y : ExLabelingsP) (hy : y ∈ exCov x) : exRank x < exRank y := by
  have : ∀ i j : Fin 6, (⟨j⟩ : ExLabelingsP) ∈ exCov ⟨i⟩ → exRank ⟨i⟩ < exRank ⟨j⟩ := by decide
  exact this x.val y.val hy

private lemma ex_lvl_mono (x y : ExLabelingsP) (hxy : x ≤ y) : exRank x ≤ exRank y :=
  hxy.elim (· ▸ le_rfl) Nat.le_of_lt

/-- EL-labeling of `ExLabelingsP` (left diagram of `fig: labelings`). -/
def exEL : EdgeLabeling ExLabelingsP ℕ := fun x y ↦
  match x.val.1, y.val.1 with
  | 0, 1 => 1 | 0, 2 => 3 | 1, 3 => 2 | 1, 4 => 3
  | 2, 3 => 1 | 2, 4 => 2 | 3, 5 => 3 | 4, 5 => 1 | _, _ => 0

/-- Definitional characterization of `exEL`. -/
theorem exEL_apply (x y : ExLabelingsP) :
    exEL x y = match x.val.1, y.val.1 with
      | 0, 1 => 1 | 0, 2 => 3 | 1, 3 => 2 | 1, 4 => 3
      | 2, 3 => 1 | 2, 4 => 2 | 3, 5 => 3 | 4, 5 => 1 | _, _ => 0 := by rfl

/-- CL-labeling of `ExLabelingsP` (middle diagram of `fig: labelings`): circled labels apply when
the root contains the left atom `⟨1⟩`, boxed labels otherwise. -/
def exCL : CELabeling ExLabelingsP ℕ := fun r x y ↦
  match x.val.1, y.val.1 with
  | 0, 1 => 1 | 0, 2 => 3 | 1, 3 => 2 | 1, 4 => 3
  | 2, 3 => 2 | 2, 4 => 1
  | 3, 5 => if (⟨1⟩ : ExLabelingsP) ∈ r then 3 else 1
  | 4, 5 => 2 | _, _ => 0

/-- Definitional characterization of `exCL`. -/
theorem exCL_apply (r : List ExLabelingsP) (x y : ExLabelingsP) :
    exCL r x y = match x.val.1, y.val.1 with
      | 0, 1 => 1 | 0, 2 => 3 | 1, 3 => 2 | 1, 4 => 3
      | 2, 3 => 2 | 2, 4 => 1
      | 3, 5 => if (⟨1⟩ : ExLabelingsP) ∈ r then 3 else 1
      | 4, 5 => 2 | _, _ => 0 := by rfl

/-- EC-labeling of `ExLabelingsP` (right diagram of `fig: labelings`). -/
def exCC : EdgeLabeling ExLabelingsP ℕ := fun x y ↦
  match x.val.1, y.val.1 with
  | 0, 1 => 1 | 0, 2 => 1 | 1, 3 => 2 | 1, 4 => 5
  | 2, 3 => 3 | 2, 4 => 4 | 3, 5 => 4 | 4, 5 => 5 | _, _ => 0

/-- Definitional characterization of `exCC`. -/
theorem exCC_apply (x y : ExLabelingsP) :
    exCC x y = match x.val.1, y.val.1 with
      | 0, 1 => 1 | 0, 2 => 1 | 1, 3 => 2 | 1, 4 => 5
      | 2, 3 => 3 | 2, 4 => 4 | 3, 5 => 4 | 4, 5 => 5 | _, _ => 0 := by rfl

/-- `exEL` is an EL-labeling of `ExLabelingsP`. -/
theorem isELLabeling_exEL : IsELLabeling exEL := by
  refine isELLabeling_of_isELIntervalB exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono exEL ?_
  have h : ∀ i j : Fin 6, (⟨i⟩ : ExLabelingsP) < ⟨j⟩ →
      isELIntervalB exCov exRank exEL ⟨i⟩ ⟨j⟩ = true := by decide
  intro x y hxy; exact h x.val y.val hxy

private def isCLRootB (lam : CELabeling ExLabelingsP ℕ) (r : List ExLabelingsP)
    (x y : ExLabelingsP) : Bool :=
  let cs := satChains exCov exRank x y
  match cs.find? (fun c ↦ isStrictIncBool (ceLabelSeq lam r c)) with
  | none => false
  | some c =>
    cs.all (fun c' ↦ !isStrictIncBool (ceLabelSeq lam r c') || decide (c' = c)) &&
    cs.all (fun c' ↦ decide (c' = c) || lexBool (ceLabelSeq lam r c) (ceLabelSeq lam r c'))

/-- `exCL` is a CL-labeling of `ExLabelingsP`. -/
theorem isCLLabeling_exCL : IsCLLabeling exCL := by
  have hchk : ∀ i j : Fin 6, (⟨i⟩ : ExLabelingsP) < ⟨j⟩ →
      (satChains exCov exRank ⊥ ⟨i⟩).all (fun r ↦ isCLRootB exCL r ⟨i⟩ ⟨j⟩) = true := by
    decide
  rw [isCLLabeling_def]
  intro x y r hxy hr
  have hr_mem := (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⊥ x r).mpr hr
  have hroot : isCLRootB exCL r x y = true :=
    (List.all_eq_true.mp (hchk x.val y.val hxy)) r hr_mem
  dsimp only [isCLRootB] at hroot
  cases hf : (satChains exCov exRank x y).find?
      (fun c ↦ isStrictIncBool (ceLabelSeq exCL r c)) with
  | none => simp [hf] at hroot
  | some c =>
    simp only [hf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hroot
    have hc_mem := List.mem_of_find?_eq_some hf
    have hc_inc : (labelSeq exCL r c).IsChain (· < ·) := by
      rw [labelSeq_eq_ceLabelSeq, ← isStrictIncBool_iff]
      exact List.find?_some (p := fun c ↦ isStrictIncBool (ceLabelSeq exCL r c)) hf
    have hc_sat :=
      (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono x y c).mp hc_mem
    refine ⟨c, hc_sat, hc_inc, fun c' hc' hinc' ↦ ?_, fun c' hc' hne ↦ ?_⟩
    · have hc'_mem :=
        (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono x y c').mpr hc'
      rw [labelSeq_eq_ceLabelSeq, ← isStrictIncBool_iff] at hinc'
      rcases hroot.1 c' hc'_mem with hfalse | heq
      · exact absurd hinc' (by simp [hfalse])
      · exact heq
    · have hc'_mem :=
        (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono x y c').mpr hc'
      rcases hroot.2 c' hc'_mem with heq | hlex
      · exact absurd heq hne
      · rw [labelSeq_eq_ceLabelSeq, labelSeq_eq_ceLabelSeq, ← lexBool_iff]
        exact hlex

/-- The top-left edge `3 ⋖ 5` receives different labels in `exCL` along the two roots through
atom `1` versus atom `2`. -/
theorem exCL_root_dependent :
    exCL [⟨0⟩, ⟨1⟩, ⟨3⟩] ⟨3⟩ ⟨5⟩ ≠ exCL [⟨0⟩, ⟨2⟩, ⟨3⟩] ⟨3⟩ ⟨5⟩ := by decide

/-- Even on the prefix roots `[0, 1]` and `[0, 2]`, `exCL` assigns distinct labels to `3 ⋖ 5`. -/
theorem exCL_root_dependent_atoms :
    exCL [⟨0⟩, ⟨1⟩] ⟨3⟩ ⟨5⟩ ≠ exCL [⟨0⟩, ⟨2⟩] ⟨3⟩ ⟨5⟩ := by decide

/-- `exCL` is not induced by any edge labeling. -/
theorem exCL_not_edgeLabeling :
    ∀ e : EdgeLabeling ExLabelingsP ℕ, edgeToCE e ≠ exCL := by
  intro e heq
  have h1 : edgeToCE e [⟨0⟩, ⟨1⟩, ⟨3⟩] ⟨3⟩ ⟨5⟩ = edgeToCE e [⟨0⟩, ⟨2⟩, ⟨3⟩] ⟨3⟩ ⟨5⟩ := by
    simp [edgeToCE_apply]
  rw [heq] at h1
  exact exCL_root_dependent h1

/-- `exCL` differs from every edge labeling on some valid rooted cover relation. -/
theorem exCL_not_edgeLabeling_valid_roots :
    ∀ e : EdgeLabeling ExLabelingsP ℕ, ∃ r x y,
      IsSaturatedChain ⊥ x r ∧ x ⋖ y ∧ edgeToCE e r x y ≠ exCL r x y := by
  intro e
  have hr₁ : IsSaturatedChain (⊥ : ExLabelingsP) ⟨3⟩ [⟨0⟩, ⟨1⟩, ⟨3⟩] :=
    (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⊥ ⟨3⟩ _).mp (by decide)
  have hr₂ : IsSaturatedChain (⊥ : ExLabelingsP) ⟨3⟩ [⟨0⟩, ⟨2⟩, ⟨3⟩] :=
    (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⊥ ⟨3⟩ _).mp (by decide)
  have hcov : (⟨3⟩ : ExLabelingsP) ⋖ ⟨5⟩ := (ex_covBy_iff _ _).mpr (by decide)
  by_cases h : e ⟨3⟩ ⟨5⟩ = 3
  · refine ⟨[⟨0⟩, ⟨2⟩, ⟨3⟩], ⟨3⟩, ⟨5⟩, hr₂, hcov, ?_⟩
    simp [edgeToCE_apply, h, exCL_apply]
  · refine ⟨[⟨0⟩, ⟨1⟩, ⟨3⟩], ⟨3⟩, ⟨5⟩, hr₁, hcov, ?_⟩
    simp [edgeToCE_apply, h, exCL_apply]

/-- `exCC` is an EC-labeling of `ExLabelingsP`. -/
theorem isECLabeling_exCC : IsECLabeling exCC := by
  refine isECLabeling_of_isECIntervalB exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono exCC ?_
  have h : ∀ i j : Fin 6, (⟨i⟩ : ExLabelingsP) < ⟨j⟩ →
      isECIntervalB exCov exRank exCC ⟨i⟩ ⟨j⟩ = true := by decide
  intro x y hxy; exact h x.val y.val hxy

/-- `edgeToCE exCC` is a CC-labeling of `ExLabelingsP`. -/
theorem isCCLabeling_exCC : IsCCLabeling (edgeToCE exCC) :=
  isECLabeling_exCC.isCCLabeling

/-- `exCC` is not a CL-labeling (multiple maximal chains of `[0, 3]` are strictly increasing). -/
theorem not_isCLLabeling_exCC : ¬ IsCLLabeling (edgeToCE exCC) := by
  intro hCL
  have hbot : IsSaturatedChain (⊥ : ExLabelingsP) ⊥ [⊥] := isSaturatedChain_singleton.mpr rfl
  obtain ⟨c, _, _, huniq, _⟩ := (isCLLabeling_def _).mp hCL
    (by decide : (⟨0⟩ : ExLabelingsP) < ⟨3⟩) hbot
  have hc₁ : IsSaturatedChain (⟨0⟩ : ExLabelingsP) ⟨3⟩ [⟨0⟩, ⟨1⟩, ⟨3⟩] :=
    (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⟨0⟩ ⟨3⟩ _).mp (by decide)
  have hc₂ : IsSaturatedChain (⟨0⟩ : ExLabelingsP) ⟨3⟩ [⟨0⟩, ⟨2⟩, ⟨3⟩] :=
    (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⟨0⟩ ⟨3⟩ _).mp (by decide)
  have hi₁ : (labelSeq (edgeToCE exCC) [⊥] [⟨0⟩, ⟨1⟩, ⟨3⟩]).IsChain (· < ·) := by
    rw [labelSeq_edgeToCE_eq, ← isStrictIncBool_iff]; decide
  have hi₂ : (labelSeq (edgeToCE exCC) [⊥] [⟨0⟩, ⟨2⟩, ⟨3⟩]).IsChain (· < ·) := by
    rw [labelSeq_edgeToCE_eq, ← isStrictIncBool_iff]; decide
  exact absurd ((huniq _ hc₁ hi₁).trans (huniq _ hc₂ hi₂).symm) (by decide)

/-- `exCC` is not an EL-labeling. -/
theorem not_isELLabeling_exCC : ¬ IsELLabeling exCC :=
  fun h ↦ not_isCLLabeling_exCC h.isCLLabeling

/-- The lexicographic orders induced on maximal chains of `ExLabelingsP` by `exEL`, `exCL`, and
`exCC` are pairwise distinct. -/
theorem exLabelings_lex_orders_pairwise_distinct :
    let lexRel (lam : CELabeling ExLabelingsP ℕ) (c₁ c₂ : List ExLabelingsP) : Prop :=
      IsMaximalChain c₁ ∧ IsMaximalChain c₂ ∧
        List.Lex (· < ·) (labelSeq lam [⊥] c₁) (labelSeq lam [⊥] c₂)
    lexRel (edgeToCE exEL) ≠ lexRel exCL ∧
      lexRel (edgeToCE exEL) ≠ lexRel (edgeToCE exCC) ∧
      lexRel exCL ≠ lexRel (edgeToCE exCC) := by
  have hm0145 : IsMaximalChain ([⟨0⟩, ⟨1⟩, ⟨4⟩, ⟨5⟩] : List ExLabelingsP) :=
    isMaximalChain_def.mpr <|
      (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⊥ ⊤ _).mp (by decide)
  have hm0235 : IsMaximalChain ([⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩] : List ExLabelingsP) :=
    isMaximalChain_def.mpr <|
      (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⊥ ⊤ _).mp (by decide)
  have hm0245 : IsMaximalChain ([⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨5⟩] : List ExLabelingsP) :=
    isMaximalChain_def.mpr <|
      (mem_satChains_iff exCov exRank ex_covBy_iff ex_lvl_cov ex_lvl_mono ⊥ ⊤ _).mp (by decide)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (congrFun h [⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩]) [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨5⟩]
    have hEL : List.Lex (· < ·) (labelSeq (edgeToCE exEL) [⊥] [⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩])
        (labelSeq (edgeToCE exEL) [⊥] [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨5⟩]) := by
      rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq, ← lexBool_iff]; decide
    have hCL : ¬ List.Lex (· < ·) (labelSeq exCL [⊥] [⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩])
        (labelSeq exCL [⊥] [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨5⟩]) := by
      rw [labelSeq_eq_ceLabelSeq, labelSeq_eq_ceLabelSeq, ← lexBool_iff]; decide
    exact hCL ((iff_of_eq h1).mp ⟨hm0235, hm0245, hEL⟩).2.2
  · have h1 := congrFun (congrFun h [⟨0⟩, ⟨1⟩, ⟨4⟩, ⟨5⟩]) [⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩]
    have hEL : List.Lex (· < ·) (labelSeq (edgeToCE exEL) [⊥] [⟨0⟩, ⟨1⟩, ⟨4⟩, ⟨5⟩])
        (labelSeq (edgeToCE exEL) [⊥] [⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩]) := by
      rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq, ← lexBool_iff]; decide
    have hCC : ¬ List.Lex (· < ·) (labelSeq (edgeToCE exCC) [⊥] [⟨0⟩, ⟨1⟩, ⟨4⟩, ⟨5⟩])
        (labelSeq (edgeToCE exCC) [⊥] [⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨5⟩]) := by
      rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq, ← lexBool_iff]; decide
    exact hCC ((iff_of_eq h1).mp ⟨hm0145, hm0235, hEL⟩).2.2
  · have h1 := congrFun (congrFun h [⟨0⟩, ⟨1⟩, ⟨4⟩, ⟨5⟩]) [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨5⟩]
    have hCL : List.Lex (· < ·) (labelSeq exCL [⊥] [⟨0⟩, ⟨1⟩, ⟨4⟩, ⟨5⟩])
        (labelSeq exCL [⊥] [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨5⟩]) := by
      rw [labelSeq_eq_ceLabelSeq, labelSeq_eq_ceLabelSeq, ← lexBool_iff]; decide
    have hCC : ¬ List.Lex (· < ·) (labelSeq (edgeToCE exCC) [⊥] [⟨0⟩, ⟨1⟩, ⟨4⟩, ⟨5⟩])
        (labelSeq (edgeToCE exCC) [⊥] [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨5⟩]) := by
      rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq, ← lexBool_iff]; decide
    exact hCC ((iff_of_eq h1).mp ⟨hm0145, hm0245, hCL⟩).2.2

end ExLabelings

/-! ### 3. Graded 15-element poset `P_grad` (`fig: ccnotclex`, `ct-hershstadnyk.tex:337-437`) -/

section PGradSection

/-- Graded 15-element poset `P_grad` (`0=bot`, `1..3=a0..a2`, `4..9=b0..b5`, `10..13=c0..c3`,
`14=top`). -/
structure PGrad where
  /-- Underlying `Fin 15` index. -/
  val : Fin 15

instance : DecidableEq PGrad
  | ⟨a⟩, ⟨b⟩ =>
    if h : a = b then isTrue (congrArg PGrad.mk h)
    else isFalse fun heq ↦ h (congrArg PGrad.val heq)

instance : Fintype PGrad :=
  Fintype.ofEquiv (Fin 15) ⟨PGrad.mk, PGrad.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Rank function on `PGrad`. -/
@[expose] def pGradRank (x : PGrad) : ℕ :=
  match x.val.1 with
  | 0 => 0
  | 1 | 2 | 3 => 1
  | 4 | 5 | 6 | 7 | 8 | 9 => 2
  | 10 | 11 | 12 | 13 => 3
  | _ => 4

/-- Upward cover list in `PGrad`. -/
@[expose] def pGradCov (x : PGrad) : List PGrad :=
  match x.val.1 with
  | 0 => [⟨1⟩, ⟨2⟩, ⟨3⟩]
  | 1 => [⟨4⟩, ⟨5⟩, ⟨7⟩, ⟨8⟩] | 2 => [⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨9⟩] | 3 => [⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩]
  | 4 => [⟨10⟩, ⟨11⟩] | 5 => [⟨11⟩, ⟨12⟩] | 6 => [⟨10⟩, ⟨11⟩]
  | 7 => [⟨11⟩, ⟨13⟩] | 8 => [⟨11⟩, ⟨12⟩] | 9 => [⟨11⟩, ⟨13⟩]
  | 10 | 11 | 12 | 13 => [⟨14⟩]
  | _ => []

private lemma pGrad_cov_rank {x y : PGrad} (h : y ∈ pGradCov x) :
    pGradRank y = pGradRank x + 1 := by
  have : ∀ i j : Fin 15, (⟨j⟩ : PGrad) ∈ pGradCov ⟨i⟩ →
      pGradRank ⟨j⟩ = pGradRank ⟨i⟩ + 1 := by decide
  exact this x.val y.val h

/-- Strict order decision on `PGrad`. -/
@[expose] def pGradLtB (x y : PGrad) : Bool :=
  decide (pGradRank x + 2 ≤ pGradRank y) || decide (y ∈ pGradCov x)

private lemma pGradLtB_rank {x y : PGrad} (h : pGradLtB x y = true) :
    pGradRank x < pGradRank y := by
  simp only [pGradLtB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · have := pGrad_cov_rank h; omega

instance : PartialOrder PGrad where
  le x y := x = y ∨ pGradLtB x y = true
  lt x y := pGradLtB x y = true
  le_refl _ := Or.inl rfl
  le_trans x y z h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · have hr₁ := pGradLtB_rank h₁
        have hr₂ := pGradLtB_rank h₂
        exact Or.inr (by simp only [pGradLtB, Bool.or_eq_true, decide_eq_true_eq]; left; omega)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      have hr := pGradLtB_rank h
      rintro (rfl | hge)
      · omega
      · exact absurd (pGradLtB_rank hge) (by omega)
    · rintro ⟨rfl | hle, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact hle
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · rfl
    · rcases h₂ with rfl | h₂
      · rfl
      · exact absurd (pGradLtB_rank h₂) (by have := pGradLtB_rank h₁; omega)

instance : DecidableRel ((· ≤ ·) : PGrad → PGrad → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ pGradLtB x y = true))

instance : DecidableLT PGrad :=
  fun x y ↦ inferInstanceAs (Decidable (pGradLtB x y = true))

instance : BoundedOrder PGrad where
  bot := ⟨0⟩
  top := ⟨14⟩
  bot_le x := by
    rcases x with ⟨x⟩; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (by decide)
  le_top x := by
    rcases x with ⟨x⟩; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr (by decide)

private lemma pGrad_covBy_iff (x y : PGrad) : x ⋖ y ↔ y ∈ pGradCov x := by
  refine covBy_iff_of_covList pGradCov ?_ ?_ ?_ x y
  · intro a b hab; exact by simp [LT.lt, pGradLtB, hab]
  · have : ∀ i j : Fin 15, (⟨i⟩ : PGrad) < ⟨j⟩ →
        ∃ z ∈ pGradCov ⟨i⟩, z ≤ (⟨j⟩ : PGrad) := by decide
    intro a b hab; exact this a.val b.val hab
  · intro a b c hb hc hcb
    have hr₁ := pGrad_cov_rank hb
    have hr₂ := pGrad_cov_rank hc
    have hr₃ := pGradLtB_rank hcb
    omega

instance : GradeOrder ℕ PGrad where
  grade := pGradRank
  grade_strictMono _ _ h := by exact pGradLtB_rank h
  covBy_grade _ _ h := by
    have hr := pGrad_cov_rank ((pGrad_covBy_iff _ _).mp h)
    exact Nat.covBy_iff_add_one_eq.mpr hr.symm

private lemma pGrad_lvl_mono (x y : PGrad) (hxy : x ≤ y) : pGradRank x ≤ pGradRank y :=
  hxy.elim (· ▸ le_rfl) (Nat.le_of_lt ∘ pGradLtB_rank)

/-- EC-labeling (bold labels) of `PGrad` (`fig: ccnotclex`, `ct-hershstadnyk.tex:378-428`). -/
def pGradEC : EdgeLabeling PGrad ℕ := fun x y ↦
  match x.val.1, y.val.1 with
  | 0, 1 | 0, 2 | 0, 3 | 1, 4 | 1, 7 | 4, 10 | 5, 11 | 6, 11 | 8, 11 | 9, 11
  | 10, 14 | 11, 14 | 12, 14 | 13, 14 => 1
  | 1, 5 => 9 | 1, 8 => 10
  | 2, 4 => 2 | 2, 5 => 8 | 2, 6 => 3 | 2, 9 => 6
  | 3, 6 => 7 | 3, 7 => 4 | 3, 8 => 11 | 3, 9 => 5
  | 4, 11 | 5, 12 | 6, 10 | 8, 12 | 9, 13 => 2
  | 7, 11 => 3 | 7, 13 => 4 | _, _ => 0

/-- Definitional characterization of `pGradEC`. -/
theorem pGradEC_apply (x y : PGrad) :
    pGradEC x y = match x.val.1, y.val.1 with
      | 0, 1 | 0, 2 | 0, 3 | 1, 4 | 1, 7 | 4, 10 | 5, 11 | 6, 11 | 8, 11 | 9, 11
      | 10, 14 | 11, 14 | 12, 14 | 13, 14 => 1
      | 1, 5 => 9 | 1, 8 => 10
      | 2, 4 => 2 | 2, 5 => 8 | 2, 6 => 3 | 2, 9 => 6
      | 3, 6 => 7 | 3, 7 => 4 | 3, 8 => 11 | 3, 9 => 5
      | 4, 11 | 5, 12 | 6, 10 | 8, 12 | 9, 13 => 2
      | 7, 11 => 3 | 7, 13 => 4 | _, _ => 0 := by rfl

/-- Dual EL-labeling (parenthesized labels) of `PGradᵒᵈ` (`fig: ccnotclex`, `L378-428`). -/
def pGradDualEL : EdgeLabeling PGradᵒᵈ ℕ := fun x y ↦
  match (OrderDual.ofDual y).val.1, (OrderDual.ofDual x).val.1 with
  | 0, 1 | 3, 6 | 4, 10 | 7, 13 | 8, 12 | 11, 14 => 1
  | 0, 2 | 1, 4 | 1, 5 | 9, 11 | 13, 14 => 2
  | 0, 3 | 1, 7 | 2, 9 | 6, 11 | 12, 14 => 4
  | 2, 6 | 3, 9 | 7, 11 | 10, 14 => 3
  | 2, 5 => 1 | 3, 8 | 4, 11 => 5 | 5, 11 => 6 | 8, 11 => 7 | _, _ => 0

/-- Definitional characterization of `pGradDualEL`. -/
theorem pGradDualEL_apply (x y : PGradᵒᵈ) :
    pGradDualEL x y =
      match (OrderDual.ofDual y).val.1, (OrderDual.ofDual x).val.1 with
      | 0, 1 | 3, 6 | 4, 10 | 7, 13 | 8, 12 | 11, 14 => 1
      | 0, 2 | 1, 4 | 1, 5 | 9, 11 | 13, 14 => 2
      | 0, 3 | 1, 7 | 2, 9 | 6, 11 | 12, 14 => 4
      | 2, 6 | 3, 9 | 7, 11 | 10, 14 => 3
      | 2, 5 => 1 | 3, 8 | 4, 11 => 5 | 5, 11 => 6 | 8, 11 => 7 | _, _ => 0 := by rfl

/-- `pGradEC` is an EC-labeling of `PGrad`. -/
theorem isECLabeling_pGradEC : IsECLabeling pGradEC := by
  refine isECLabeling_of_isECIntervalB pGradCov pGradRank pGrad_covBy_iff
    (fun x y h ↦ by have := pGrad_cov_rank h; omega) pGrad_lvl_mono pGradEC ?_
  have h : ∀ i j : Fin 15, (⟨i⟩ : PGrad) < ⟨j⟩ →
      isECIntervalB pGradCov pGradRank pGradEC ⟨i⟩ ⟨j⟩ = true := by decide
  intro x y hxy; exact h x.val y.val hxy

/-- `PGrad` is CC-shellable. -/
theorem isCCShellable_pGrad : IsCCShellable PGrad :=
  ((isECShellable_def PGrad).mpr ⟨ℕ, inferInstance, pGradEC, isECLabeling_pGradEC⟩).isCCShellable

/-- `PGrad` is TCL-shellable. -/
theorem isTCLShellable_pGrad : IsTCLShellable PGrad :=
  isCCShellable_pGrad.isTCLShellable

/-- No atom ordering of `PGrad` satisfies atom-ordering condition (2). -/
theorem not_satisfiesAtomOrderCond2_pGrad :
    ∀ ord : List PGrad, ¬ SatisfiesAtomOrderCond2 PGrad ord := by
  refine not_cond2_of_two_atoms ⟨1⟩ ⟨2⟩ ((pGrad_covBy_iff ⊥ ⟨1⟩).mpr (by decide))
    ((pGrad_covBy_iff ⊥ ⟨2⟩).mpr (by decide)) (by decide) ?_
  intro a b ha hb hne
  let y : PGrad :=
    if (a = ⟨1⟩ ∧ b = ⟨2⟩) ∨ (a = ⟨2⟩ ∧ b = ⟨1⟩) then ⟨13⟩
    else if (a = ⟨1⟩ ∧ b = ⟨3⟩) ∨ (a = ⟨3⟩ ∧ b = ⟨1⟩) then ⟨10⟩
    else ⟨12⟩
  refine ⟨y, ?_⟩
  have hfail : ∀ i j : Fin 15, (⊥ : PGrad) ⋖ ⟨i⟩ → (⊥ : PGrad) ⋖ ⟨j⟩ → (⟨i⟩ : PGrad) ≠ ⟨j⟩ →
      let y' : PGrad :=
        if (⟨i⟩ = (⟨1⟩ : PGrad) ∧ ⟨j⟩ = (⟨2⟩ : PGrad)) ∨
            (⟨i⟩ = (⟨2⟩ : PGrad) ∧ ⟨j⟩ = (⟨1⟩ : PGrad)) then ⟨13⟩
        else if (⟨i⟩ = (⟨1⟩ : PGrad) ∧ ⟨j⟩ = (⟨3⟩ : PGrad)) ∨
            (⟨i⟩ = (⟨3⟩ : PGrad) ∧ ⟨j⟩ = (⟨1⟩ : PGrad)) then ⟨10⟩
        else ⟨12⟩
      (⟨i⟩ : PGrad) < y' ∧ (⟨j⟩ : PGrad) < y' ∧
        ∀ z : Fin 15, ¬ ((⟨j⟩ : PGrad) ⋖ ⟨z⟩ ∧ (⟨z⟩ : PGrad) ≤ y' ∧ (⟨i⟩ : PGrad) < ⟨z⟩) := by
    intro i j hi hj hneq; rw [pGrad_covBy_iff] at hi hj
    have hcov_r : ∀ z : Fin 15, (⟨j⟩ : PGrad) ⋖ ⟨z⟩ ↔ (⟨z⟩ : PGrad) ∈ pGradCov ⟨j⟩ :=
      fun z ↦ pGrad_covBy_iff ⟨j⟩ ⟨z⟩
    simp only [hcov_r]
    revert i j hi hj hneq; decide
  obtain ⟨h1, h2, h3⟩ := hfail a.val b.val ha hb hne
  exact ⟨h1, h2, fun z ↦ h3 z.val⟩

/-- `PGrad` is not CL-shellable. -/
theorem not_isCLShellable_pGrad : ¬ IsCLShellable PGrad := fun h ↦
  let ⟨ord, hord⟩ := isCLShellable_implies_exists_cond2 h
  not_satisfiesAtomOrderCond2_pGrad ord hord

/-- `PGrad` does not admit a recursive atom ordering. -/
theorem not_isRAO_pGrad : ¬ IsRAO PGrad := fun h ↦
  let ⟨ord, hord⟩ := h.satisfiesAtomOrderCond2
  not_satisfiesAtomOrderCond2_pGrad ord hord

/-- `PGrad` does not admit a graded recursive atom ordering. -/
theorem not_isGradedRAO_pGrad : ¬ IsGradedRAO PGrad := fun h ↦
  let ⟨ord, hord⟩ := h.satisfiesAtomOrderCond2
  not_satisfiesAtomOrderCond2_pGrad ord hord

/-- `PGrad` does not admit a generalized recursive atom ordering. -/
theorem not_isGRAO_pGrad : ¬ IsGRAO PGrad := fun h ↦
  let ⟨ord, hord⟩ := h.satisfiesAtomOrderCond2
  not_satisfiesAtomOrderCond2_pGrad ord hord

private def pGradDualCov (x : PGradᵒᵈ) : List PGradᵒᵈ :=
  match (OrderDual.ofDual x).val.1 with
  | 1 | 2 | 3 => [OrderDual.toDual ⟨0⟩]
  | 4 | 5 => [OrderDual.toDual ⟨1⟩, OrderDual.toDual ⟨2⟩]
  | 6 | 9 => [OrderDual.toDual ⟨2⟩, OrderDual.toDual ⟨3⟩]
  | 7 | 8 => [OrderDual.toDual ⟨1⟩, OrderDual.toDual ⟨3⟩]
  | 10 => [OrderDual.toDual ⟨4⟩, OrderDual.toDual ⟨6⟩]
  | 11 => [OrderDual.toDual ⟨4⟩, OrderDual.toDual ⟨5⟩, OrderDual.toDual ⟨6⟩,
           OrderDual.toDual ⟨7⟩, OrderDual.toDual ⟨8⟩, OrderDual.toDual ⟨9⟩]
  | 12 => [OrderDual.toDual ⟨5⟩, OrderDual.toDual ⟨8⟩]
  | 13 => [OrderDual.toDual ⟨7⟩, OrderDual.toDual ⟨9⟩]
  | 14 => [OrderDual.toDual ⟨10⟩, OrderDual.toDual ⟨11⟩,
           OrderDual.toDual ⟨12⟩, OrderDual.toDual ⟨13⟩]
  | _ => []

private lemma pGradDual_covBy_iff (x y : PGradᵒᵈ) : x ⋖ y ↔ y ∈ pGradDualCov x := by
  rw [← ofDual_covBy_ofDual_iff, pGrad_covBy_iff]
  have h : ∀ i j : Fin 15, ((⟨i⟩ : PGrad) ∈ pGradCov ⟨j⟩) ↔
      (OrderDual.toDual (⟨j⟩ : PGrad) ∈ pGradDualCov (OrderDual.toDual ⟨i⟩)) := by decide
  exact h (OrderDual.ofDual x).val (OrderDual.ofDual y).val

private abbrev pGradDualLvl : PGradᵒᵈ → ℕ := (Order.gradeOrderDual (P := PGrad)).grade

private lemma pGradDual_lvl_cov (x y : PGradᵒᵈ) (hy : y ∈ pGradDualCov x) :
    pGradDualLvl x < pGradDualLvl y := by
  let _ : GradeOrder ℕ PGradᵒᵈ := Order.gradeOrderDual
  have hcov : OrderDual.ofDual y ⋖ OrderDual.ofDual x :=
    ofDual_covBy_ofDual_iff.mpr ((pGradDual_covBy_iff x y).mpr hy)
  have hr := pGrad_cov_rank ((pGrad_covBy_iff _ _).mp hcov)
  have hle : pGradRank (OrderDual.ofDual x) ≤ 4 := by
    have : ∀ i : Fin 15, pGradRank ⟨i⟩ ≤ 4 := by decide
    exact this (OrderDual.ofDual x).val
  change grade ℕ x < grade ℕ y
  rw [Order.gradeOrderDual_grade, Order.gradeOrderDual_grade]
  change grade ℕ (⊤ : PGrad) - pGradRank (OrderDual.ofDual x) <
    grade ℕ (⊤ : PGrad) - pGradRank (OrderDual.ofDual y)
  have htop : grade ℕ (⊤ : PGrad) = 4 := rfl
  omega

private lemma pGradDual_lvl_mono (x y : PGradᵒᵈ) (hxy : x ≤ y) :
    pGradDualLvl x ≤ pGradDualLvl y := by
  let _ : GradeOrder ℕ PGradᵒᵈ := Order.gradeOrderDual
  have hle := pGrad_lvl_mono _ _ (OrderDual.ofDual_le_ofDual.mpr hxy)
  change grade ℕ x ≤ grade ℕ y
  rw [Order.gradeOrderDual_grade, Order.gradeOrderDual_grade]
  change grade ℕ (⊤ : PGrad) - pGradRank (OrderDual.ofDual x) ≤
    grade ℕ (⊤ : PGrad) - pGradRank (OrderDual.ofDual y)
  omega

/-- `pGradDualEL` is an EL-labeling of `PGradᵒᵈ`. -/
theorem isELLabeling_pGradDualEL : IsELLabeling pGradDualEL := by
  refine isELLabeling_of_isELIntervalB pGradDualCov pGradDualLvl pGradDual_covBy_iff
    pGradDual_lvl_cov pGradDual_lvl_mono pGradDualEL ?_
  have h : ∀ i j : Fin 15, OrderDual.toDual (⟨i⟩ : PGrad) < OrderDual.toDual (⟨j⟩ : PGrad) →
      isELIntervalB pGradDualCov pGradDualLvl pGradDualEL
        (OrderDual.toDual (⟨i⟩ : PGrad)) (OrderDual.toDual (⟨j⟩ : PGrad)) = true := by
    decide
  intro x y hxy; exact h (OrderDual.ofDual x).val (OrderDual.ofDual y).val hxy

/-- `pGradDualEL` is also an EC-labeling of `PGradᵒᵈ`. -/
theorem isECLabeling_pGradDualEL : IsECLabeling pGradDualEL := by
  refine isECLabeling_of_isECIntervalB pGradDualCov pGradDualLvl pGradDual_covBy_iff
    pGradDual_lvl_cov pGradDual_lvl_mono pGradDualEL ?_
  have h : ∀ i j : Fin 15, OrderDual.toDual (⟨i⟩ : PGrad) < OrderDual.toDual (⟨j⟩ : PGrad) →
      isECIntervalB pGradDualCov pGradDualLvl pGradDualEL
        (OrderDual.toDual (⟨i⟩ : PGrad)) (OrderDual.toDual (⟨j⟩ : PGrad)) = true := by
    decide
  intro x y hxy; exact h (OrderDual.ofDual x).val (OrderDual.ofDual y).val hxy

/-- `PGradᵒᵈ` is EL-shellable. -/
theorem isELShellable_pGradDual : IsELShellable PGradᵒᵈ :=
  (isELShellable_def PGradᵒᵈ).mpr ⟨ℕ, inferInstance, pGradDualEL, isELLabeling_pGradDualEL⟩

/-- `PGradᵒᵈ` is CL-shellable. -/
theorem isCLShellable_pGradDual : IsCLShellable PGradᵒᵈ :=
  isELShellable_pGradDual.isCLShellable

/-- The four maximal chains in `[⊥, c₁]` (`c₁ = ⟨11⟩`, rank 3 and degree 7) whose consecutive
pairs are all topological descents under `pGradEC`: label sequences `(1,6,1)`, `(1,7,1)`,
`(1,9,1)`, and `(1,11,1)` (`ct-hershstadnyk.tex:634`, noting the prose mentions 3 of the 4). -/
theorem pGrad_c1_four_descending_chains :
    let c161 : List PGrad := [⟨0⟩, ⟨2⟩, ⟨9⟩, ⟨11⟩]
    let c171 : List PGrad := [⟨0⟩, ⟨3⟩, ⟨6⟩, ⟨11⟩]
    let c191 : List PGrad := [⟨0⟩, ⟨1⟩, ⟨5⟩, ⟨11⟩]
    let c1111 : List PGrad := [⟨0⟩, ⟨3⟩, ⟨8⟩, ⟨11⟩]
    let allDesc (c : List PGrad) : Prop :=
      match c with
      | [a, b, d, e] =>
        IsTopologicalDescent (edgeToCE pGradEC) [⊥] a b d ∧
          IsTopologicalDescent (edgeToCE pGradEC) [⊥, b] b d e
      | _ => False
    (c161 ≠ c171 ∧ c161 ≠ c191 ∧ c161 ≠ c1111 ∧ c171 ≠ c191 ∧ c171 ≠ c1111 ∧ c191 ≠ c1111) ∧
    (labelSeq (edgeToCE pGradEC) [⊥] c161 = [1, 6, 1] ∧
     labelSeq (edgeToCE pGradEC) [⊥] c171 = [1, 7, 1] ∧
     labelSeq (edgeToCE pGradEC) [⊥] c191 = [1, 9, 1] ∧
     labelSeq (edgeToCE pGradEC) [⊥] c1111 = [1, 11, 1]) ∧
    (∀ c ∈ [c161, c171, c191, c1111],
      IsSaturatedChain ⊥ ⟨11⟩ c ∧ ¬ IsTopologicallyAscending (edgeToCE pGradEC) [⊥] c) ∧
    (∀ c : List PGrad,
      (IsSaturatedChain ⊥ ⟨11⟩ c ∧ allDesc c) ↔ c ∈ [c161, c171, c191, c1111]) := by
  have hr₀ : IsSaturatedChain (⊥ : PGrad) ⊥ [⊥] := isSaturatedChain_singleton.mpr rfl
  let four : List (List PGrad) :=
    [[⟨0⟩, ⟨2⟩, ⟨9⟩, ⟨11⟩], [⟨0⟩, ⟨3⟩, ⟨6⟩, ⟨11⟩],
     [⟨0⟩, ⟨1⟩, ⟨5⟩, ⟨11⟩], [⟨0⟩, ⟨3⟩, ⟨8⟩, ⟨11⟩]]
  have h1 : (satChains pGradCov pGradRank (⊥ : PGrad) ⟨11⟩).all (fun c ↦
      match c with
      | [a, b, d, e] =>
        (!isEdgeTopAscB pGradCov pGradRank pGradEC a b d &&
          !isEdgeTopAscB pGradCov pGradRank pGradEC b d e) ==
          decide (c ∈ four)
      | _ => false) = true := by decide
  have hlen : ∀ c ∈ satChains pGradCov pGradRank (⊥ : PGrad) ⟨11⟩, c.length = 4 := by decide
  have hall_sat : ∀ c ∈ four,
      c ∈ satChains pGradCov pGradRank ⊥ ⟨11⟩ ∧
        ¬ isEdgeTopAscChainB pGradCov pGradRank pGradEC c = true := by decide
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp only [labelSeq_edgeToCE_eq]; decide
  · intro c hc
    obtain ⟨hmem, hnta⟩ := hall_sat c hc
    have hsat :=
      (mem_satChains_iff pGradCov pGradRank pGrad_covBy_iff
        (fun x y h ↦ by have := pGrad_cov_rank h; omega) pGrad_lvl_mono ⊥ ⟨11⟩ c).mp hmem
    refine ⟨hsat, fun hta ↦ hnta ?_⟩
    exact (isEdgeTopAscChainB_iff pGradCov pGradRank pGrad_covBy_iff
      (fun x y h ↦ by have := pGrad_cov_rank h; omega) pGrad_lvl_mono pGradEC hr₀ hsat).mp hta
  · intro c
    constructor
    · rintro ⟨hc, hd⟩
      have hmem := (mem_satChains_iff pGradCov pGradRank pGrad_covBy_iff
        (fun x y h ↦ by have := pGrad_cov_rank h; omega) pGrad_lvl_mono ⊥ ⟨11⟩ c).mpr hc
      have hlen4 := hlen _ hmem
      rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨f, fs⟩⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hlen4
      all_goals try (exfalso; omega)
      rcases hd with ⟨hd1, hd2⟩
      rw [isTopologicalDescent_def] at hd1 hd2
      have hb1 : isEdgeTopAscB pGradCov pGradRank pGradEC a b d = false :=
        Bool.eq_false_iff.mpr fun hb ↦
          hd1.2.2.2 ((isEdgeTopAscB_iff pGradCov pGradRank pGrad_covBy_iff
            (fun x y h ↦ by have := pGrad_cov_rank h; omega)
            pGrad_lvl_mono pGradEC hd1.1).mpr hb)
      have hb2 : isEdgeTopAscB pGradCov pGradRank pGradEC b d e = false :=
        Bool.eq_false_iff.mpr fun hb ↦
          hd2.2.2.2 ((isEdgeTopAscB_iff pGradCov pGradRank pGrad_covBy_iff
            (fun x y h ↦ by have := pGrad_cov_rank h; omega)
            pGrad_lvl_mono pGradEC hd2.1).mpr hb)
      have hceq := eq_of_beq (List.all_eq_true.mp h1 [a, b, d, e] hmem)
      rw [hb1, hb2] at hceq
      have hd : decide ([a, b, d, e] ∈ four) = true := by simpa using hceq.symm
      exact decide_eq_true_eq.mp hd
    · intro hmem_four
      have hsat_mem := (hall_sat c hmem_four).1
      have hsat := (mem_satChains_iff pGradCov pGradRank pGrad_covBy_iff
        (fun x y h ↦ by have := pGrad_cov_rank h; omega) pGrad_lvl_mono ⊥ ⟨11⟩ c).mp hsat_mem
      refine ⟨hsat, ?_⟩
      have hlen4 := hlen _ hsat_mem
      rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨f, fs⟩⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hlen4
      all_goals try (exfalso; omega)
      have hceq := eq_of_beq (List.all_eq_true.mp h1 [a, b, d, e] hsat_mem)
      have ht : decide (([a, b, d, e] : List PGrad) ∈ four) = true := decide_eq_true hmem_four
      rw [ht] at hceq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hceq
      have ha_bot : a = ⊥ := by simpa using hsat.2.1
      subst ha_bot
      have hs1 := isSaturatedChain_cons_cons.mp hsat
      have hs2 := isSaturatedChain_cons_cons.mp hs1.2
      have hr1 := isSaturatedChain_append_covBy hr₀ hs1.1
      refine ⟨(isTopologicalDescent_def _ _ _ _ _).mpr ⟨hr₀, hs1.1, hs2.1, fun hta ↦ ?_⟩,
        (isTopologicalDescent_def _ _ _ _ _).mpr
          ⟨hr1, hs2.1, (isSaturatedChain_cons_cons.mp hs2.2).1, fun hta ↦ ?_⟩⟩
      · exact Bool.false_ne_true (hceq.1.symm.trans ((isEdgeTopAscB_iff pGradCov pGradRank
          pGrad_covBy_iff (fun x y h ↦ by have := pGrad_cov_rank h; omega)
          pGrad_lvl_mono pGradEC hr₀).mp hta))
      · exact Bool.false_ne_true (hceq.2.symm.trans ((isEdgeTopAscB_iff pGradCov pGradRank
          pGrad_covBy_iff (fun x y h ↦ by have := pGrad_cov_rank h; omega)
          pGrad_lvl_mono pGradEC hr1).mp hta))

end PGradSection

end Papers.arxiv_2503_22110
