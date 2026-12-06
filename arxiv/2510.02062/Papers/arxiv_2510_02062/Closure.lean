module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Kamiński, "Definable sets in
   Skolem arithmetic", arXiv:2510.02062 (v1), https://arxiv.org/abs/2510.02062v1. Original paper
   copyright (c) 2025 Łukasz Kamiński, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.ModelTheory.Definability
public import Papers.arxiv_2510_02062.Basic

import Mathlib.Combinatorics.Hall.Finite

/-!
# Closure Properties and Matching Characterization for Semiskolemian Sets

Formalizes the closure properties of skolemian and semiskolemian sets and the forward direction
(definable implies semiskolemian) in Łukasz Kamiński's *Definable sets in Skolem arithmetic*
(`arXiv:2510.02062v1`, `skolem.tex`, lines 190–430): atomic formulas and `mulLanguage` term
equalities, intersections via correct index matchings, the bipartite matching characterization of
`skolemDef`, complementation via Hall's Marriage Theorem, coordinate projection, and structural
induction over `mulLanguage` formulas.

## Main declarations

- `skolemDefList`, `skolemDefList_map_eq_skolemDef_equivFin`, `IsSkolemian.of_skolemDefList`,
  `eqCoordSet`, `eqCoordSet_eq_skolemDefZero`, `mulCoordSet`, `mulCoordSet_eq_skolemDefZero`,
  `termExp`, `valNat_realize_term`, `realize_bdEqual_eq_skolemDefZero`: list-indexed `skolemDef`
  and atomic `mulLanguage` equalities.
- `IsCorrectMatching`, `correctMatchings`, `interClause`, `skolemDef_inter_skolemDef`,
  `IsLiteralCorrectMatching`, `skolemDef_inter_skolemDef_literal`,
  `IsSkolemian.inter_isSemiskolemian`, `IsSemiskolemian.inter`, `IsSemiskolemian.iInter_fin`:
  intersection of skolemian and semiskolemian sets.
- `valBipartiteGraph`, `nonDefaultPrimes`, `mem_skolemDef_iff_matchings`: bipartite matching
  characterization of membership in `skolemDef`.
- `complBeta`, `complGamma`, `complSetA`, `complSetB`, `mem_complSetA_iff_not_matching`,
  `mem_complSetB_iff_not_matching`, `compl_skolemDef_eq_union`,
  `IsSkolemian.compl_isSemiskolemian`, `IsSemiskolemian.compl`: complementation via Hall's theorem.
- `validProjSubsets`, `projSet_skolemDef_eq_biUnion`, `projSet_skolemDef_eq`,
  `projSet_skolemDef_of_zero_notMem`, `IsSkolemian.projSet_isSemiskolemian`,
  `IsSemiskolemian.projSet`, `isSemiskolemian_realize_boundedFormula`,
  `isSemiskolemian_of_empty_definable`: projection and definability implies semiskolemian.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`): forward main
theorem (Theorem 2, lines 190–220), atomic formulas (lines 228–266), intersection
(lines 267–304), matching claim (Claim 3, lines 312–362), and complement / projection
(lines 305–311, 364–429).

## Formalization Notes

- `skolem.tex` (lines 282–296): the literal set union over `IsLiteralCorrectMatching` equals
  $S \cap S'$ (`skolemDef_inter_skolemDef_literal`), while `IsCorrectMatching` requires
  `(none, none) ∉ P` so no clause $\alpha_i \cap \beta_j$ equals $\alpha \cap \beta$ (which
  contains $\mathbf{0}$).
- `skolem.tex` (lines 418–429): the literal set identity $\pi_x(\mathrm{Def}(\alpha_1, \ldots,
  \alpha_n; \alpha)) = \mathrm{Def}(\pi_x(\alpha_1), \ldots, \pi_x(\alpha_n); \pi_x(\alpha))$
  holds unconditionally (`projSet_skolemDef_eq`), and yields a skolemian representation when
  $\mathbf{0} \notin \pi_x(\alpha_i)$ (`projSet_skolemDef_of_zero_notMem`); in general
  `projSet_skolemDef_eq_biUnion` splits over `validProjSubsets` and removes $\mathbf{0}$ from
  retained clauses.
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder

/-! ## Section 1: List-Indexed `skolemDef` and Atomic Formulas -/

section AtomicFormulas
variable {d : ℕ}

/-- List-indexed prime-power product set `skolemDef L.get α`. -/
def skolemDefList (L : List (Set (Fin d → ℕ))) (α : Set (Fin d → ℕ)) : Set (Fin d → ℕ+) :=
  skolemDef L.get α
lemma skolemDefList_def (L : List (Set (Fin d → ℕ))) (α : Set (Fin d → ℕ)) :
    skolemDefList L α = skolemDef L.get α := by rfl
@[simp, grind =] lemma skolemDefList_nil (α : Set (Fin d → ℕ)) :
    skolemDefList ([] : List (Set (Fin d → ℕ))) α = skolemDefZero α := by
  rw [skolemDefList_def, skolemDefZero_def]; exact congrArg (skolemDef · α) (funext fun i ↦ i.elim0)
@[simp, grind =] lemma skolemDefList_ofFn {n : ℕ} (αs : Fin n → Set (Fin d → ℕ))
    (α : Set (Fin d → ℕ)) : skolemDefList (List.ofFn αs) α = skolemDef αs α := by
  rw [skolemDefList_def, show (List.ofFn αs).get = αs ∘ finCongr List.length_ofFn from
    funext fun i ↦ (List.get_ofFn αs i).trans (congrArg αs (Fin.ext rfl)), skolemDef_reindex]
@[simp, grind =] lemma skolemDefList_replicate (n : ℕ) (β α : Set (Fin d → ℕ)) :
    skolemDefList (List.replicate n β) α = skolemDef (fun _ : Fin n ↦ β) α := by
  rw [← List.ofFn_const, skolemDefList_ofFn]

/-- Reindexing bridge between `skolemDefList (L.map f) α` and `skolemDef` via `P.equivFin`. -/
theorem skolemDefList_map_eq_skolemDef_equivFin {ι : Type*} (P : Finset ι) (L : List ι)
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ P) (f : ι → Set (Fin d → ℕ))
    (α : Set (Fin d → ℕ)) : skolemDefList (L.map f) α =
      skolemDef (fun e : Fin P.card ↦ f (P.equivFin.symm e).1) α := by
  classical rw [skolemDefList_def]
  have hlen : (L.map f).length = L.length := List.length_map f
  let toP : Fin (L.map f).length → P := fun k ↦
    ⟨L.get (k.cast hlen), (hmem _).mp (List.get_mem L _)⟩
  have hbij : Function.Bijective toP :=
    ⟨fun _ _ h ↦ Fin.ext (by
        simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) (congrArg (·.1) h))),
      fun ⟨x, hx⟩ ↦ let ⟨k, hk⟩ := List.mem_iff_get.mp ((hmem x).mpr hx)
        ⟨k.cast hlen.symm, Subtype.ext (by simpa [toP] using hk)⟩⟩
  let e : Fin (L.map f).length ≃ Fin P.card := (Equiv.ofBijective toP hbij).trans P.equivFin
  have hc : (L.map f).get = (fun c : Fin P.card ↦ f (P.equivFin.symm c).1) ∘ e := by
    ext k; simp [e, toP]
  rw [hc, skolemDef_reindex]

/-- `skolemDefList L α` is skolemian under the semilinearity and zero-membership conditions. -/
lemma IsSkolemian.of_skolemDefList {L : List (Set (Fin d → ℕ))} {α : Set (Fin d → ℕ)}
    (hL : ∀ β ∈ L, IsSemilinearSet β) (hα : IsSemilinearSet α)
    (h0α : (0 : Fin d → ℕ) ∈ α) (h0L : ∀ β ∈ L, (0 : Fin d → ℕ) ∉ β) :
    IsSkolemian (skolemDefList L α) := by
  rw [skolemDefList_def]
  exact IsSkolemian.of_skolemDef (fun i ↦ hL _ (List.get_mem L i)) hα h0α
    (fun i ↦ h0L _ (List.get_mem L i))

/-- The atomic coordinate-equality set $\{\mathbf{w} \in (\mathbb{N}_+)^d \mid w_i = w_j\}$. -/
def eqCoordSet (i j : Fin d) : Set (Fin d → ℕ+) := {w | w i = w j}
lemma eqCoordSet_def (i j : Fin d) : eqCoordSet i j = {w | w i = w j} := by rfl
@[simp, grind =] lemma mem_eqCoordSet_iff {i j : Fin d} {w : Fin d → ℕ+} :
    w ∈ eqCoordSet i j ↔ w i = w j := by rfl

/-- Coordinate equality $w_i = w_j$ equals $\mathrm{Def}(\{v \mid v_i = v_j\})$. -/
theorem eqCoordSet_eq_skolemDefZero (i j : Fin d) :
    eqCoordSet i j = skolemDefZero {v : Fin d → ℕ | v i = v j} := by
  ext w; rw [mem_eqCoordSet_iff, mem_skolemDefZero_iff (by rfl), eq_iff_forall_valNat_eq]
  simp only [Set.mem_ofPred_eq, valVec_apply]

/-- The set defined by $x_i = x_j$ in $(\mathbb{N}_+)^d$ is skolemian. -/
theorem isSkolemian_eqCoordSet (i j : Fin d) : IsSkolemian (eqCoordSet i j) := by
  rw [eqCoordSet_eq_skolemDefZero]; refine isSkolemian_skolemDefZero ?_ rfl
  simpa only [zero_add, Pi.evalAddMonoidHom_apply] using isSemilinearSet_setOfPred_eq (0 : ℕ) 0
    (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℕ) i) (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℕ) j)
/-- The set defined by $x_i = x_j$ in $(\mathbb{N}_+)^d$ is semiskolemian. -/
theorem isSemiskolemian_eqCoordSet (i j : Fin d) : IsSemiskolemian (eqCoordSet i j) :=
  (isSkolemian_eqCoordSet i j).isSemiskolemian

/-- The atomic multiplication set $\{\mathbf{w} \in (\mathbb{N}_+)^d \mid w_i \cdot w_j = w_k\}$. -/
def mulCoordSet (i j k : Fin d) : Set (Fin d → ℕ+) := {w | w i * w j = w k}
lemma mulCoordSet_def (i j k : Fin d) : mulCoordSet i j k = {w | w i * w j = w k} := by rfl
@[simp, grind =] lemma mem_mulCoordSet_iff {i j k : Fin d} {w : Fin d → ℕ+} :
    w ∈ mulCoordSet i j k ↔ w i * w j = w k := by rfl

/-- Coordinate multiplication $w_i \cdot w_j = w_k$ equals
$\mathrm{Def}(\{v \mid v_i + v_j = v_k\})$. -/
theorem mulCoordSet_eq_skolemDefZero (i j k : Fin d) :
    mulCoordSet i j k = skolemDefZero {v : Fin d → ℕ | v i + v j = v k} := by
  ext w; rw [mem_mulCoordSet_iff, mem_skolemDefZero_iff (by simp), eq_iff_forall_valNat_eq]
  simp only [Set.mem_ofPred_eq, valVec_apply, valNat_mul]

/-- The set defined by $x_i \cdot x_j = x_k$ in $(\mathbb{N}_+)^d$ is skolemian. -/
theorem isSkolemian_mulCoordSet (i j k : Fin d) : IsSkolemian (mulCoordSet i j k) := by
  rw [mulCoordSet_eq_skolemDefZero]; refine isSkolemian_skolemDefZero ?_ (by simp)
  simpa only [zero_add, AddMonoidHom.add_apply, Pi.evalAddMonoidHom_apply] using
    isSemilinearSet_setOfPred_eq (0 : ℕ) 0
      (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℕ) i + Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℕ) j)
      (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℕ) k)
/-- The set defined by $x_i \cdot x_j = x_k$ in $(\mathbb{N}_+)^d$ is semiskolemian. -/
theorem isSemiskolemian_mulCoordSet (i j k : Fin d) : IsSemiskolemian (mulCoordSet i j k) :=
  (isSkolemian_mulCoordSet i j k).isSemiskolemian

/-- Exponent-count vector $\mathbf{c}(t) \in \mathbb{N}^d$ of a `mulLanguage` term $t$. -/
def termExp : mulLanguage.Term (Empty ⊕ Fin d) → (Fin d → ℕ)
  | .var (.inl e) => e.elim
  | .var (.inr i) => basisVec i
  | @FirstOrder.Language.Term.func _ _ l ω ts =>
    match l, ω with | 2, .mul => termExp (ts 0) + termExp (ts 1)
@[simp, grind =] lemma termExp_var_inl (e : Empty) :
    termExp (d := d) (.var (.inl e)) = e.elim := e.elim
@[simp, grind =] lemma termExp_var_inr (i : Fin d) : termExp (.var (.inr i)) = basisVec i := by rfl
@[simp, grind =] lemma termExp_func_two (ω : mulLanguage.Functions 2)
    (ts : Fin 2 → mulLanguage.Term (Empty ⊕ Fin d)) :
    termExp (.func ω ts) = termExp (ts 0) + termExp (ts 1) := by cases ω; rfl
lemma termExp_def (t : mulLanguage.Term (Empty ⊕ Fin d)) :
    termExp t = match t with
      | .var (.inl e) => e.elim | .var (.inr i) => basisVec i
      | @FirstOrder.Language.Term.func _ _ l ω ts =>
        match l, ω with | 2, .mul => termExp (ts 0) + termExp (ts 1) := by
  cases t with
  | var a => cases a with | inl e => exact e.elim | inr _ => rfl
  | @func l ω _ => obtain ⟨⟨⟩, rfl⟩ : ∃ ω' : MulLanguageFunc l, ω = ω' := ⟨ω, rfl⟩; rfl

/-- Valuation of a realized `mulLanguage` term: $V_p(t(\mathbf{w})) = \sum_i c_t(i) V_p(w_i)$. -/
theorem valNat_realize_term (p : Nat.Primes) (t : mulLanguage.Term (Empty ⊕ Fin d))
    (w : Fin d → ℕ+) :
    valNat p (t.realize (Sum.elim Empty.elim w)) = ∑ i, termExp t i * valVec p w i := by
  induction t with
  | var a => cases a with | inl e => exact e.elim | inr _ => simp [basisVec_apply]
  | @func l ω ts ih =>
    obtain ⟨⟨⟩, rfl⟩ : ∃ ω' : MulLanguageFunc l, ω = ω' := ⟨ω, rfl⟩
    change valNat p (Language.Structure.funMap mulLanguageOp
      (fun j ↦ (ts j).realize (Sum.elim Empty.elim w))) =
      ∑ i, (termExp (ts 0) + termExp (ts 1)) i * valVec p w i
    rw [mulLanguage_funMap_two, valNat_mul, ih 0, ih 1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (add_mul _ _ _).symm

private def dotWeightHom (c : Fin d → ℕ) : (Fin d → ℕ) →+ ℕ :=
  ⟨⟨fun v ↦ ∑ i, c i * v i, by simp⟩, fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]⟩

/-- Realization set of `t₁.bdEqual t₂` as `skolemDefZero` of
$\sum_i c_1(i) v_i = \sum_i c_2(i) v_i$. -/
theorem realize_bdEqual_eq_skolemDefZero (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    {w : Fin d → ℕ+ | (t₁.bdEqual t₂).Realize Empty.elim w} =
      skolemDefZero {v : Fin d → ℕ | ∑ i, termExp t₁ i * v i = ∑ i, termExp t₂ i * v i} := by
  ext w; rw [Set.mem_ofPred_eq, FirstOrder.Language.BoundedFormula.realize_bdEqual,
    mem_skolemDefZero_iff (by simp), eq_iff_forall_valNat_eq]
  simp only [valNat_realize_term, Set.mem_ofPred_eq]

/-- Every `mulLanguage` atomic equality $t_1 = t_2$ defines a skolemian set. -/
theorem isSkolemian_realize_bdEqual (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    IsSkolemian {w : Fin d → ℕ+ | (t₁.bdEqual t₂).Realize Empty.elim w} := by
  rw [realize_bdEqual_eq_skolemDefZero]; refine isSkolemian_skolemDefZero ?_ (by simp)
  simpa only [zero_add, dotWeightHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
    isSemilinearSet_setOfPred_eq (0 : ℕ) 0 (dotWeightHom (termExp t₁)) (dotWeightHom (termExp t₂))
/-- Every `mulLanguage` atomic equality $t_1 = t_2$ defines a semiskolemian set. -/
theorem isSemiskolemian_realize_bdEqual (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    IsSemiskolemian {w : Fin d → ℕ+ | (t₁.bdEqual t₂).Realize Empty.elim w} :=
  (isSkolemian_realize_bdEqual t₁ t₂).isSemiskolemian

end AtomicFormulas

/-! ## Section 2: Closure under Intersection -/

section Intersection
variable {d n m : ℕ}

/-- A finite relation $P \subseteq (\{0\} \cup [n]) \times (\{0\} \cup [m])$ (modeled via `Option`)
is a *correct matching* if `(none, none) ∉ P` and every `some i` on the left and `some j` on the
right has a unique partner in `P`; excluding `(none, none)` keeps $\mathbf{0}$ out of clauses. -/
def IsCorrectMatching (P : Finset (Option (Fin n) × Option (Fin m))) : Prop :=
  (none, none) ∉ P ∧ (∀ i : Fin n, ∃! j : Option (Fin m), (some i, j) ∈ P) ∧
    (∀ j : Fin m, ∃! i : Option (Fin n), (i, some j) ∈ P)
lemma isCorrectMatching_def (P : Finset (Option (Fin n) × Option (Fin m))) :
    IsCorrectMatching P = ((none, none) ∉ P ∧ (∀ i, ∃! j, (some i, j) ∈ P) ∧
      (∀ j, ∃! i, (i, some j) ∈ P)) := by rfl
@[simp, grind =] lemma isCorrectMatching_iff {P : Finset (Option (Fin n) × Option (Fin m))} :
    IsCorrectMatching P ↔ (none, none) ∉ P ∧ (∀ i, ∃! j, (some i, j) ∈ P) ∧
      (∀ j, ∃! i, (i, some j) ∈ P) := by rfl

/-- Computable decidability of `IsCorrectMatching` over finite `Option (Fin _)` domains. -/
scoped instance instDecidablePredIsCorrectMatching :
    DecidablePred (IsCorrectMatching (n := n) (m := m)) := fun P ↦
  decidable_of_iff ((none, none) ∉ P ∧
    (∀ i, ∃ j, (some i, j) ∈ P ∧ ∀ j', (some i, j') ∈ P → j' = j) ∧
    (∀ j, ∃ i, (i, some j) ∈ P ∧ ∀ i', (i', some j) ∈ P → i' = i)) isCorrectMatching_iff.symm

/-- The finite family $\mathcal{P}$ of all correct index matchings. -/
def correctMatchings (n m : ℕ) : Finset (Finset (Option (Fin n) × Option (Fin m))) :=
  Finset.univ.filter IsCorrectMatching
lemma correctMatchings_def (n m : ℕ) :
    correctMatchings n m = Finset.univ.filter IsCorrectMatching := by rfl
@[simp, grind =] lemma mem_correctMatchings_iff {P : Finset (Option (Fin n) × Option (Fin m))} :
    P ∈ correctMatchings n m ↔ IsCorrectMatching P := by simp [correctMatchings_def]

/-- The intersection clause $\alpha_a \cap \beta_b$, where `none` selects $\alpha$ or $\beta$. -/
def interClause (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ))
    (βs : Fin m → Set (Fin d → ℕ)) (β : Set (Fin d → ℕ))
    (p : Option (Fin n) × Option (Fin m)) : Set (Fin d → ℕ) := (p.1.elim α αs) ∩ (p.2.elim β βs)
lemma interClause_def (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ))
    (βs : Fin m → Set (Fin d → ℕ)) (β : Set (Fin d → ℕ)) (p : Option (Fin n) × Option (Fin m)) :
    interClause αs α βs β p = (p.1.elim α αs) ∩ (p.2.elim β βs) := by rfl
@[simp, grind =] lemma mem_interClause_iff {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    {βs : Fin m → Set (Fin d → ℕ)} {β : Set (Fin d → ℕ)}
    {p : Option (Fin n) × Option (Fin m)} {v : Fin d → ℕ} :
    v ∈ interClause αs α βs β p ↔ v ∈ p.1.elim α αs ∧ v ∈ p.2.elim β βs := by rfl

private noncomputable def invIdx {k : ℕ} (ps : Fin k → Nat.Primes) (p : Nat.Primes) :
    Option (Fin k) :=
  have := Classical.propDecidable (∃ i, ps i = p)
  if h : ∃ i, ps i = p then some h.choose else none
private lemma invIdx_eq_some {k : ℕ} {ps : Fin k → Nat.Primes} (hps : Function.Injective ps)
    {p : Nat.Primes} {i : Fin k} : invIdx ps p = some i ↔ ps i = p := by
  classical simp only [invIdx]; split_ifs with h
  · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
      fun hi ↦ congrArg some (hps (h.choose_spec.trans hi.symm))⟩
  · exact ⟨False.elim, fun hi ↦ absurd ⟨i, hi⟩ h⟩
private lemma invIdx_apply {k : ℕ} {ps : Fin k → Nat.Primes} (hps : Function.Injective ps)
    (i : Fin k) : invIdx ps (ps i) = some i := (invIdx_eq_some hps).mpr rfl
private lemma invIdx_eq_none {k : ℕ} {ps : Fin k → Nat.Primes} (hps : Function.Injective ps)
    {p : Nat.Primes} : invIdx ps p = none ↔ p ∉ Set.range ps := by
  simp [Option.eq_none_iff_forall_ne_some, invIdx_eq_some hps, Set.mem_range]

private lemma valVec_mem_elim_invIdx {k : ℕ} {ps : Fin k → Nat.Primes}
    (hps : Function.Injective ps) {γs : Fin k → Set (Fin d → ℕ)} {γ : Set (Fin d → ℕ)}
    {w : Fin d → ℕ+} (hmem : ∀ i, valVec (ps i) w ∈ γs i)
    (hdef : ∀ q ∉ Set.range ps, valVec q w ∈ γ) (p : Nat.Primes) :
    valVec p w ∈ (invIdx ps p).elim γ γs := by
  cases h : invIdx ps p with
  | none => exact hdef p ((invIdx_eq_none hps).mp h)
  | some i => rw [← (invIdx_eq_some hps).mp h]; exact hmem i

private lemma mem_skolemDef_of_option_proj {ι : Type*} {k : ℕ} {f : ι → Option (Fin k)}
    {r : ι → Nat.Primes} (hr_inj : Function.Injective r)
    (huniq : ∀ i : Fin k, ∃ x : ι, f x = some i ∧ ∀ y : ι, f y = some i → y = x)
    {γs : Fin k → Set (Fin d → ℕ)} {γ : Set (Fin d → ℕ)} (h0γ : (0 : Fin d → ℕ) ∈ γ)
    {w : Fin d → ℕ+} (hmem : ∀ x : ι, valVec (r x) w ∈ (f x).elim γ γs)
    (hdef : ∀ q ∉ Set.range r, valVec q w ∈ γ) : w ∈ skolemDef γs γ := by
  choose xs hxs hxs_uniq using huniq
  refine (mem_skolemDef_iff_valVec_all h0γ).mpr ⟨fun i ↦ r (xs i),
    fun i₁ i₂ heq ↦ Option.some.inj ((hxs i₁).symm.trans (hr_inj heq ▸ hxs i₂)),
    fun i ↦ by simpa [hxs i] using hmem (xs i), fun q hq ↦ ?_⟩
  by_cases hqr : q ∈ Set.range r
  · obtain ⟨x, rfl⟩ := hqr; cases hx : f x with
    | none => simpa [hx] using hmem x
    | some i => exact absurd ⟨i, congrArg r (hxs_uniq i x hx).symm⟩ hq
  · exact hdef q hqr

/-- **Intersection Decomposition of `skolemDef`**: the intersection of two skolemian sets equals
the union over all correct matchings $P \in \mathcal{P}$ of
$\mathrm{Def}((\alpha_i \cap \beta_j)_{(i, j) \in P}; \alpha \cap \beta)$. -/
theorem skolemDef_inter_skolemDef {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    {βs : Fin m → Set (Fin d → ℕ)} {β : Set (Fin d → ℕ)}
    (h0α : (0 : Fin d → ℕ) ∈ α) (h0β : (0 : Fin d → ℕ) ∈ β) :
    skolemDef αs α ∩ skolemDef βs β = ⋃ P ∈ correctMatchings n m,
      skolemDef (fun e : Fin P.card ↦ interClause αs α βs β (P.equivFin.symm e).1) (α ∩ β) := by
  classical
  have h0αβ : (0 : Fin d → ℕ) ∈ α ∩ β := ⟨h0α, h0β⟩
  refine Set.Subset.antisymm (fun w ⟨hwα, hwβ⟩ ↦ ?_) (Set.iUnion₂_subset fun P hP w hw ↦ ?_)
  · obtain ⟨ps, hps_inj, hps_mem, hps_def⟩ := (mem_skolemDef_iff_valVec_all h0α).mp hwα
    obtain ⟨qs, hqs_inj, hqs_mem, hqs_def⟩ := (mem_skolemDef_iff_valVec_all h0β).mp hwβ
    let U : Finset Nat.Primes := Finset.univ.image ps ∪ Finset.univ.image qs
    let pairOf : Nat.Primes → Option (Fin n) × Option (Fin m) := fun p ↦ (invIdx ps p, invIdx qs p)
    have hmemU : ∀ p, p ∈ U ↔ invIdx ps p ≠ none ∨ invIdx qs p ≠ none := fun p ↦ by
      simp [U, invIdx_eq_none hps_inj, invIdx_eq_none hqs_inj, Set.mem_range]
    have hpair_inj : Set.InjOn pairOf U := fun p₁ hp₁ p₂ _ heq ↦ by
      rcases Finset.mem_union.mp hp₁ with hp₁ | hp₁
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp₁
        exact (invIdx_eq_some hps_inj).mp ((congrArg (·.1) heq).symm.trans (invIdx_apply hps_inj i))
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp₁
        exact (invIdx_eq_some hqs_inj).mp ((congrArg (·.2) heq).symm.trans (invIdx_apply hqs_inj j))
    let P : Finset (Option (Fin n) × Option (Fin m)) := U.image pairOf
    have hmemP {a b} : (a, b) ∈ P ↔
        (a ≠ none ∨ b ≠ none) ∧ ∃ p, invIdx ps p = a ∧ invIdx qs p = b := by
      simp only [P, Finset.mem_image, pairOf, Prod.ext_iff, hmemU]
      exact ⟨fun ⟨p, h1, h2, h3⟩ ↦ ⟨by rwa [← h2, ← h3], p, h2, h3⟩,
        fun ⟨h1, p, h2, h3⟩ ↦ ⟨p, by rwa [h2, h3], h2, h3⟩⟩
    have hP : IsCorrectMatching P := ⟨by simp [hmemP],
      fun i ↦ ⟨invIdx qs (ps i), by simp [hmemP, invIdx_eq_some hps_inj],
        fun b hb ↦ by obtain ⟨_, p, hp, rfl⟩ := hmemP.mp hb; rw [(invIdx_eq_some hps_inj).mp hp]⟩,
      fun j ↦ ⟨invIdx ps (qs j), by simp [hmemP, invIdx_eq_some hqs_inj],
        fun a ha ↦ by obtain ⟨_, p, rfl, hp⟩ := hmemP.mp ha; rw [(invIdx_eq_some hqs_inj).mp hp]⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨P, mem_correctMatchings_iff.mpr hP, ?_⟩
    let eUP : U ≃ P := Equiv.ofBijective (fun u : U ↦ ⟨pairOf u.1, Finset.mem_image_of_mem _ u.2⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext (hpair_inj u₁.2 u₂.2 (congrArg Subtype.val h)),
        fun ⟨y, hy⟩ ↦ let ⟨p, hp, hy'⟩ := Finset.mem_image.mp hy; ⟨⟨p, hp⟩, Subtype.ext hy'⟩⟩
    let rs : Fin P.card → Nat.Primes := fun e ↦ (eUP.symm (P.equivFin.symm e)).1
    refine (mem_skolemDef_iff_valVec_all h0αβ).mpr
      ⟨rs, Subtype.val_injective.comp (eUP.symm.injective.comp P.equivFin.symm.injective),
        fun e ↦ ?_, fun q hq ↦ ?_⟩
    · let u : U := eUP.symm (P.equivFin.symm e)
      rw [congrArg Subtype.val (eUP.apply_symm_apply (P.equivFin.symm e)).symm, mem_interClause_iff]
      exact ⟨valVec_mem_elim_invIdx hps_inj hps_mem hps_def u.1,
        valVec_mem_elim_invIdx hqs_inj hqs_mem hqs_def u.1⟩
    · have hqU : q ∉ U := fun hmem ↦ hq ⟨P.equivFin (eUP ⟨q, hmem⟩), by simp [rs]⟩
      exact ⟨hps_def q fun ⟨i, hi⟩ ↦
          hqU ((hmemU q).mpr (Or.inl (by simp [← hi, invIdx_apply hps_inj]))),
        hqs_def q fun ⟨j, hj⟩ ↦
          hqU ((hmemU q).mpr (Or.inr (by simp [← hj, invIdx_apply hqs_inj])))⟩
  · obtain ⟨_, hL, hR⟩ := isCorrectMatching_iff.mp (mem_correctMatchings_iff.mp hP)
    obtain ⟨rs, hrs_inj, hrs_mem, hrs_def⟩ := (mem_skolemDef_iff_valVec_all h0αβ).mp hw
    let r : P → Nat.Primes := rs ∘ P.equivFin
    have hr_inj : Function.Injective r := hrs_inj.comp P.equivFin.injective
    have hr_mem : ∀ x : P, valVec (r x) w ∈ interClause αs α βs β x.1 := fun x ↦ by
      simpa [r] using hrs_mem (P.equivFin x)
    have hr_def : ∀ q ∉ Set.range r, valVec q w ∈ α ∩ β := fun q hq ↦
      hrs_def q (P.equivFin.surjective.range_comp rs ▸ hq)
    refine ⟨mem_skolemDef_of_option_proj (f := fun x : P ↦ x.1.1) hr_inj (fun i ↦ ?_) h0α
        (fun x ↦ (mem_interClause_iff.mp (hr_mem x)).1) (fun q hq ↦ (hr_def q hq).1),
      mem_skolemDef_of_option_proj (f := fun x : P ↦ x.1.2) hr_inj (fun j ↦ ?_) h0β
        (fun x ↦ (mem_interClause_iff.mp (hr_mem x)).2) (fun q hq ↦ (hr_def q hq).2)⟩
    · obtain ⟨j, hj, hju⟩ := hL i; exact ⟨⟨(some i, j), hj⟩, rfl,
        fun ⟨⟨_, b⟩, hab⟩ ha ↦ Subtype.ext (Prod.ext ha (hju b (ha ▸ hab)))⟩
    · obtain ⟨i, hi, hiu⟩ := hR j; exact ⟨⟨(i, some j), hi⟩, rfl,
        fun ⟨⟨a, _⟩, hab⟩ hb ↦ Subtype.ext (Prod.ext (hiu a (hb ▸ hab)) hb)⟩

/-- Literal `correct` matching predicate from `skolem.tex` (lines 282–290) without the
`(none, none) ∉ P` guard. As sets, the union over `IsLiteralCorrectMatching` still equals
$S \cap S'$ (`skolemDef_inter_skolemDef_literal`), though disjuncts with `(none, none) ∈ P`
include clause $\alpha \cap \beta$ containing $\mathbf{0}$ and thus fail `0 ∉ γ_r`. -/
def IsLiteralCorrectMatching (P : Finset (Option (Fin n) × Option (Fin m))) : Prop :=
  (∀ i : Fin n, ∃! j : Option (Fin m), (some i, j) ∈ P) ∧
    (∀ j : Fin m, ∃! i : Option (Fin n), (i, some j) ∈ P)

lemma isLiteralCorrectMatching_def (P : Finset (Option (Fin n) × Option (Fin m))) :
    IsLiteralCorrectMatching P = ((∀ i : Fin n, ∃! j : Option (Fin m), (some i, j) ∈ P) ∧
      (∀ j : Fin m, ∃! i : Option (Fin n), (i, some j) ∈ P)) := by rfl

@[simp, grind =] lemma isLiteralCorrectMatching_iff
    {P : Finset (Option (Fin n) × Option (Fin m))} :
    IsLiteralCorrectMatching P ↔
      (∀ i : Fin n, ∃! j : Option (Fin m), (some i, j) ∈ P) ∧
        (∀ j : Fin m, ∃! i : Option (Fin n), (i, some j) ∈ P) := by rfl

/-- The literal union formula of `skolem.tex` (lines 294–296) over `IsLiteralCorrectMatching`
matches `skolemDef αs α ∩ skolemDef βs β` as a set, while `skolemDef_inter_skolemDef` restricts
to `(none, none) ∉ P` so each disjunct satisfies the skolemian condition
$\mathbf{0} \notin \gamma_r$. -/
theorem skolemDef_inter_skolemDef_literal {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    {βs : Fin m → Set (Fin d → ℕ)} {β : Set (Fin d → ℕ)}
    (h0α : (0 : Fin d → ℕ) ∈ α) (h0β : (0 : Fin d → ℕ) ∈ β) :
    skolemDef αs α ∩ skolemDef βs β =
      ⋃ P ∈ (@Finset.univ (Finset (Option (Fin n) × Option (Fin m))) _).filter
          (fun P ↦ @decide (IsLiteralCorrectMatching P) (Classical.propDecidable _)),
        skolemDef (fun e : Fin P.card ↦ interClause αs α βs β (P.equivFin.symm e).1) (α ∩ β) := by
  classical
  have h0αβ : (0 : Fin d → ℕ) ∈ α ∩ β := ⟨h0α, h0β⟩
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun P hP w hw ↦ ?_)
  · rw [skolemDef_inter_skolemDef h0α h0β]
    refine Set.iUnion₂_subset fun P hP ↦ Set.subset_iUnion₂_of_subset P ?_ Set.Subset.rfl
    have hcm := isCorrectMatching_iff.mp (mem_correctMatchings_iff.mp hP)
    simp [Finset.mem_filter, hcm.2.1, hcm.2.2]
  · have hlit : IsLiteralCorrectMatching P := by simpa [Finset.mem_filter] using hP
    let P' := P.erase (none, none)
    have hP' : IsCorrectMatching P' := by
      refine ⟨Finset.notMem_erase _ P, fun i ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨j, hj, hju⟩ := hlit.1 i
        refine ⟨j, Finset.mem_erase.mpr ⟨by simp, hj⟩, fun j' hj' ↦
          hju j' (Finset.mem_erase.mp hj').2⟩
      · obtain ⟨i, hi, hiu⟩ := hlit.2 j
        refine ⟨i, Finset.mem_erase.mpr ⟨by simp, hi⟩, fun i' hi' ↦
          hiu i' (Finset.mem_erase.mp hi').2⟩
    obtain ⟨rs, hrs_inj, hrs_mem, hrs_def⟩ := (mem_skolemDef_iff_valVec_all h0αβ).mp hw
    let f : Fin P'.card → Fin P.card := fun e' ↦
      P.equivFin ⟨(P'.equivFin.symm e').1, Finset.mem_of_mem_erase (P'.equivFin.symm e').2⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 := congrArg Subtype.val (P.equivFin.injective hab)
      exact P'.equivFin.symm.injective (Subtype.ext h1)
    have hw' : w ∈ skolemDef
        (fun e' : Fin P'.card ↦ interClause αs α βs β (P'.equivFin.symm e').1) (α ∩ β) := by
      refine (mem_skolemDef_iff_valVec_all h0αβ).mpr
        ⟨rs ∘ f, hrs_inj.comp hf_inj, fun e' ↦ ?_, fun q hq ↦ ?_⟩
      · simpa [f] using hrs_mem (f e')
      · by_cases hqr : q ∈ Set.range rs
        · obtain ⟨e, rfl⟩ := hqr
          have hmem_erase : (P.equivFin.symm e).1 ∉ P' := by
            intro hmem
            exact hq ⟨P'.equivFin ⟨(P.equivFin.symm e).1, hmem⟩, by simp [f]⟩
          have heq : (P.equivFin.symm e).1 = (none, none) := by
            by_contra hne
            exact hmem_erase (Finset.mem_erase.mpr ⟨hne, (P.equivFin.symm e).2⟩)
          have hmem_clause := hrs_mem e
          rw [heq] at hmem_clause
          exact hmem_clause
        · exact hrs_def q hqr
    rw [skolemDef_inter_skolemDef h0α h0β]
    exact Set.mem_iUnion₂.mpr ⟨P', mem_correctMatchings_iff.mpr hP', hw'⟩

/-- The intersection of two skolemian sets is semiskolemian. -/
theorem IsSkolemian.inter_isSemiskolemian {S T : Set (Fin d → ℕ+)}
    (hS : IsSkolemian S) (hT : IsSkolemian T) : IsSemiskolemian (S ∩ T) := by
  obtain ⟨n, αs, α, hαs, hα, h0α, h0αs, rfl⟩ := isSkolemian_iff.mp hS
  obtain ⟨m, βs, β, hβs, hβ, h0β, h0βs, rfl⟩ := isSkolemian_iff.mp hT
  rw [skolemDef_inter_skolemDef h0α h0β]
  refine IsSemiskolemian.biUnion_finset fun P hP ↦ (IsSkolemian.of_skolemDef
    (fun e ↦ IsSemilinearSet.inter (by cases (P.equivFin.symm e).1.1; exacts [hα, hαs _])
      (by cases (P.equivFin.symm e).1.2; exacts [hβ, hβs _]))
    (hα.inter hβ) ⟨h0α, h0β⟩ (fun e ↦ ?_)).isSemiskolemian
  obtain ⟨h00, _, _⟩ := isCorrectMatching_iff.mp (mem_correctMatchings_iff.mp hP)
  rcases hp : (P.equivFin.symm e).1 with ⟨_ | i, _ | j⟩
  · exact False.elim (h00 (hp ▸ (P.equivFin.symm e).2))
  · exact fun h ↦ h0βs j (mem_interClause_iff.mp h).2
  · exact fun h ↦ h0αs i (mem_interClause_iff.mp h).1
  · exact fun h ↦ h0αs i (mem_interClause_iff.mp h).1

/-- Semiskolemian sets are closed under binary intersection. -/
theorem IsSemiskolemian.inter {S T : Set (Fin d → ℕ+)}
    (hS : IsSemiskolemian S) (hT : IsSemiskolemian T) : IsSemiskolemian (S ∩ T) := by
  obtain ⟨m₁, Ss₁, hSs₁, rfl⟩ := isSemiskolemian_iff.mp hS
  obtain ⟨m₂, Ss₂, hSs₂, rfl⟩ := isSemiskolemian_iff.mp hT
  have heq : (⋃ i, Ss₁ i) ∩ (⋃ j, Ss₂ j) = ⋃ i, ⋃ j, Ss₁ i ∩ Ss₂ j := by
    ext w; simp [Set.mem_iUnion, exists_and_left, exists_and_right]
  rw [heq]; exact IsSemiskolemian.iUnion_fin fun i ↦
    IsSemiskolemian.iUnion_fin fun j ↦ (hSs₁ i).inter_isSemiskolemian (hSs₂ j)

/-- Semiskolemian sets are closed under `Fin`-indexed intersections. -/
theorem IsSemiskolemian.iInter_fin {k : ℕ} {Ss : Fin k → Set (Fin d → ℕ+)}
    (hSs : ∀ i, IsSemiskolemian (Ss i)) : IsSemiskolemian (⋂ i, Ss i) := by
  induction k with
  | zero => simpa using (IsSemiskolemian.univ (d := d))
  | succ k ih =>
    have heq : (⋂ i : Fin (k + 1), Ss i) = (⋂ i : Fin k, Ss i.castSucc) ∩ Ss (Fin.last k) := by
      ext w; simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ']
    rw [heq]; exact (ih fun j ↦ hSs j.castSucc).inter (hSs (Fin.last k))

end Intersection

/-! ## Section 3: Bipartite Matching Characterization of `skolemDef` -/

section MatchingCharacterization
variable {d n : ℕ}

/-- Valuation bipartite graph on `primeSupport w` and `Fin n` with edge $(p, i)$ iff
$V_p(\mathbf{w}) \in \alpha_i$. -/
def valBipartiteGraph (αs : Fin n → Set (Fin d → ℕ)) (w : Fin d → ℕ+) :
    BipartiteGraph (primeSupport w) (Fin n) := BipartiteGraph.ofAdj fun p i ↦ valVec p.1 w ∈ αs i
lemma valBipartiteGraph_def (αs : Fin n → Set (Fin d → ℕ)) (w : Fin d → ℕ+) :
    valBipartiteGraph αs w = BipartiteGraph.ofAdj fun p i ↦ valVec p.1 w ∈ αs i := by rfl
@[simp, grind =] lemma valBipartiteGraph_adj (αs : Fin n → Set (Fin d → ℕ))
    (w : Fin d → ℕ+) (p : primeSupport w) (i : Fin n) :
    (valBipartiteGraph αs w).Adj p i ↔ valVec p.1 w ∈ αs i := by rfl

/-- The subset $P_0 \subseteq \mathrm{supp}(\mathbf{w})$ of primes with
$V_p(\mathbf{w}) \notin \alpha$. -/
def nonDefaultPrimes (α : Set (Fin d → ℕ)) (w : Fin d → ℕ+) : Set (primeSupport w) :=
  {p | valVec p.1 w ∉ α}
lemma nonDefaultPrimes_def (α : Set (Fin d → ℕ)) (w : Fin d → ℕ+) :
    nonDefaultPrimes α w = {p | valVec p.1 w ∉ α} := by rfl
@[simp, grind =] lemma mem_nonDefaultPrimes_iff {α : Set (Fin d → ℕ)} {w : Fin d → ℕ+}
    {p : primeSupport w} : p ∈ nonDefaultPrimes α w ↔ valVec p.1 w ∉ α := by rfl

/-- **Bipartite Matching Characterization of `skolemDef`**: when $\mathbf{0} \in \alpha$ and
$\mathbf{0} \notin \alpha_i$ for all $i$, $\mathbf{w} \in \mathrm{Def}(\alpha_1, \ldots, \alpha_n;
\alpha)$ iff `valBipartiteGraph αs w` admits matchings covering `nonDefaultPrimes α w` on the top
and `Set.univ` on the bottom. -/
theorem mem_skolemDef_iff_matchings {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    (h0α : (0 : Fin d → ℕ) ∈ α) (h0αs : ∀ i, (0 : Fin d → ℕ) ∉ αs i) {w : Fin d → ℕ+} :
    w ∈ skolemDef αs α ↔
      (∃ M, (valBipartiteGraph αs w).IsMatching M ∧
        BipartiteGraph.CoversTop M (nonDefaultPrimes α w)) ∧
      (∃ M, (valBipartiteGraph αs w).IsMatching M ∧
        BipartiteGraph.CoversBot M Set.univ) := by
  constructor
  · intro hw
    obtain ⟨ps, hps_inj, hps_mem, hps_def⟩ := (mem_skolemDef_iff_valVec_all h0α).mp hw
    choose φ hφ using fun s : nonDefaultPrimes α w ↦
      show ∃ i, ps i = s.1.1 from by_contra fun h ↦ s.2 (hps_def s.1.1 h)
    refine ⟨(BipartiteGraph.exists_isMatching_coversTop_iff _ _).mpr
        ⟨φ, fun s₁ s₂ h ↦ Subtype.ext (Subtype.ext ((hφ s₁).symm.trans (h ▸ hφ s₂))),
          fun s ↦ (valBipartiteGraph_adj αs w s.1 (φ s)).mpr (hφ s ▸ hps_mem (φ s))⟩,
      (BipartiteGraph.exists_isMatching_coversBot_iff _ _).mpr
        ⟨fun t ↦ ⟨ps t.1, mem_primeSupport_iff.mpr fun h0 ↦ h0αs t.1 (h0 ▸ hps_mem t.1)⟩,
          fun _ _ h ↦ Subtype.ext (hps_inj (congrArg Subtype.val h)), fun t ↦ hps_mem t.1⟩⟩
  · rintro ⟨⟨M₁, hM₁, hC₁⟩, ⟨M₂, hM₂, hC₂⟩⟩
    obtain ⟨M, _, hM, hTop, hBot⟩ := exists_matching_coversTop_coversBot hM₁ hC₁ hM₂ hC₂
    choose ps' hps' using fun i : Fin n ↦ hBot i trivial
    refine mem_skolemDef_iff_valVec.mpr ⟨fun i ↦ (ps' i).1,
      fun i₁ i₂ heq ↦ hM.eq_of_left (Subtype.ext heq ▸ hps' i₁) (hps' i₂),
      fun i ↦ (valBipartiteGraph_adj αs w (ps' i) i).mp (hM.adj (hps' i)),
      fun q hq hq_ne ↦ by_contra fun hnot ↦ ?_⟩
    obtain ⟨i, hi⟩ := hTop ⟨q, mem_primeSupport_iff.mpr hq_ne⟩ (mem_nonDefaultPrimes_iff.mpr hnot)
    exact hq ⟨i, congrArg Subtype.val (hM.eq_of_right hi (hps' i)).symm⟩

end MatchingCharacterization

/-! ## Section 4: Closure under Complement via Hall's Marriage Theorem -/

section Complement
variable {d n : ℕ}

/-- The semilinear set $\beta_I = \alpha^c \cap \bigcap_{i \in I} \alpha_i^c$. -/
def complBeta (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)) (I : Finset (Fin n)) :
    Set (Fin d → ℕ) := αᶜ ∩ ⋂ i ∈ I, (αs i)ᶜ
lemma complBeta_def (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)) (I : Finset (Fin n)) :
    complBeta αs α I = αᶜ ∩ ⋂ i ∈ I, (αs i)ᶜ := by rfl
@[simp, grind =] lemma mem_complBeta_iff {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    {I : Finset (Fin n)} {v : Fin d → ℕ} :
    v ∈ complBeta αs α I ↔ v ∉ α ∧ ∀ i ∈ I, v ∉ αs i := by simp [complBeta_def]

/-- The semilinear set $\gamma_I = \bigcup_{i \in I} \alpha_i$. -/
def complGamma (αs : Fin n → Set (Fin d → ℕ)) (I : Finset (Fin n)) : Set (Fin d → ℕ) :=
  ⋃ i ∈ I, αs i
lemma complGamma_def (αs : Fin n → Set (Fin d → ℕ)) (I : Finset (Fin n)) :
    complGamma αs I = ⋃ i ∈ I, αs i := by rfl
@[simp, grind =] lemma mem_complGamma_iff {αs : Fin n → Set (Fin d → ℕ)} {I : Finset (Fin n)}
    {v : Fin d → ℕ} : v ∈ complGamma αs I ↔ ∃ i ∈ I, v ∈ αs i := by simp [complGamma_def]

/-- The semiskolemian set $S_a$ of vectors failing top-covering for `nonDefaultPrimes α w`. -/
def complSetA (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)) : Set (Fin d → ℕ+) :=
  skolemDef (fun _ : Fin (n + 1) ↦ αᶜ) Set.univ ∪ ⋃ n' ∈ Finset.range (n + 1),
    ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = n - n' + 1),
      skolemDef (fun _ : Fin n' ↦ complBeta αs α I) Set.univ
lemma complSetA_def (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)) :
    complSetA αs α = skolemDef (fun _ : Fin (n + 1) ↦ αᶜ) Set.univ ∪ ⋃ n' ∈ Finset.range (n + 1),
      ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = n - n' + 1),
        skolemDef (fun _ : Fin n' ↦ complBeta αs α I) Set.univ := by rfl

/-- The semiskolemian set $S_b$ of vectors failing bottom-covering for `Set.univ : Set (Fin n)`. -/
def complSetB (αs : Fin n → Set (Fin d → ℕ)) : Set (Fin d → ℕ+) :=
  ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))),
    ⋃ n' ∈ Finset.range I.card, skolemDef (fun _ : Fin n' ↦ complGamma αs I) (complGamma αs I)ᶜ
lemma complSetB_def (αs : Fin n → Set (Fin d → ℕ)) :
    complSetB αs = ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))),
      ⋃ n' ∈ Finset.range I.card,
        skolemDef (fun _ : Fin n' ↦ complGamma αs I) (complGamma αs I)ᶜ := by rfl

private def liftNonDefault {m : ℕ} {α : Set (Fin d → ℕ)} (h0α : (0 : Fin d → ℕ) ∈ α)
    {w : Fin d → ℕ+} (ps : Fin m → Nat.Primes) (hps : ∀ k, valVec (ps k) w ∉ α) (k : Fin m) :
    nonDefaultPrimes α w :=
  ⟨⟨ps k, mem_primeSupport_iff.mpr fun h0 ↦ hps k (h0 ▸ h0α)⟩, hps k⟩

private lemma exists_finset_card_lt_biUnion {ι α : Type*} [Finite ι] [DecidableEq α]
    {t : ι → Finset α} (hno : ¬ ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x) :
    ∃ s : Finset ι, (s.biUnion t).card < s.card := by
  cases nonempty_fintype ι; by_contra! h; exact hno (HallMarriageTheorem.hall_hard_inductive h)

/-- Hall's Marriage Theorem characterization of `complSetA`: when $\mathbf{0} \in \alpha$,
$\mathbf{w} \in S_a$ iff `valBipartiteGraph αs w` has no matching covering `nonDefaultPrimes α w`
on the top. -/
theorem mem_complSetA_iff_not_matching {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    (h0α : (0 : Fin d → ℕ) ∈ α) {w : Fin d → ℕ+} :
    w ∈ complSetA αs α ↔ ¬ ∃ M, (valBipartiteGraph αs w).IsMatching M ∧
      BipartiteGraph.CoversTop M (nonDefaultPrimes α w) := by
  classical
  rw [BipartiteGraph.exists_isMatching_coversTop_iff, complSetA_def]
  constructor
  · rintro (hw_many | hw_hall) ⟨φ, hφ_inj, hφ_adj⟩
    · obtain ⟨ps, hps_inj, hps_mem, _⟩ := (mem_skolemDef_iff_valVec_all (Set.mem_univ 0)).mp hw_many
      have hle := Fintype.card_le_of_injective (φ ∘ liftNonDefault h0α ps hps_mem)
        (hφ_inj.comp fun _ _ h ↦ hps_inj (congrArg (fun x : nonDefaultPrimes α w ↦ x.1.1) h))
      simp at hle
    · simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw_hall
      obtain ⟨n', _, I, hI_card, hw_mem⟩ := hw_hall
      obtain ⟨ps, hps_inj, hps_mem, _⟩ := (mem_skolemDef_iff_valVec_all (Set.mem_univ 0)).mp hw_mem
      let g := liftNonDefault h0α ps fun k ↦ (mem_complBeta_iff.mp (hps_mem k)).1
      have hg_inj : Function.Injective (φ ∘ g) := hφ_inj.comp fun _ _ h ↦
        hps_inj (congrArg (fun x : nonDefaultPrimes α w ↦ x.1.1) h)
      have hle : n' ≤ (Iᶜ).card := by
        rw [← Finset.card_fin n', ← Finset.card_image_of_injective _ hg_inj]
        refine Finset.card_le_card fun j hj ↦ ?_
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_compl.mpr fun hjI ↦
          (mem_complBeta_iff.mp (hps_mem k)).2 (φ (g k)) hjI (hφ_adj (g k))
      have hsum : I.card + (Iᶜ).card = n := by simp
      omega
  · intro hno
    let U₀ : Finset (nonDefaultPrimes α w) := Finset.univ
    by_cases hcard : n < U₀.card
    · obtain ⟨Q, _, hQ_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
      let e : Fin (n + 1) ≃ Q := (Q.equivFin.trans (finCongr hQ_card)).symm
      exact Or.inl ((mem_skolemDef_iff_valVec_all (Set.mem_univ 0)).mpr
        ⟨fun k ↦ (e k).1.1.1,
          fun _ _ h ↦ e.injective (Subtype.ext (Subtype.ext (Subtype.ext h))),
          fun k ↦ mem_nonDefaultPrimes_iff.mp (e k).1.2, fun _ _ ↦ trivial⟩)
    · refine Or.inr ?_; push Not at hcard
      let t : nonDefaultPrimes α w → Finset (Fin n) := fun s ↦
        Finset.univ.filter fun i ↦ valVec s.1.1 w ∈ αs i
      obtain ⟨S, hS_lt⟩ := exists_finset_card_lt_biUnion (t := t) fun ⟨f, hf_inj, hf_mem⟩ ↦
        hno ⟨f, hf_inj, fun s ↦ (Finset.mem_filter.mp (hf_mem s)).2⟩
      have hS_le : S.card ≤ U₀.card := Finset.card_le_univ S
      have hJc : n - S.card + 1 ≤ ((S.biUnion t)ᶜ).card := by
        have hsum : (S.biUnion t).card + ((S.biUnion t)ᶜ).card = n := by simp
        omega
      obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hJc
      simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      let eS : Fin S.card ≃ S := S.equivFin.symm
      refine ⟨S.card, Nat.lt_succ_of_le (hS_le.trans hcard), I, hI_card,
        (mem_skolemDef_iff_valVec_all (Set.mem_univ 0)).mpr ⟨fun k ↦ (eS k).1.1.1,
          fun _ _ h ↦ eS.injective (Subtype.ext (Subtype.ext (Subtype.ext h))),
          fun k ↦ mem_complBeta_iff.mpr ⟨mem_nonDefaultPrimes_iff.mp (eS k).1.2,
            fun i hi hm ↦ (Finset.mem_compl.mp (hI_sub hi)) (Finset.mem_biUnion.mpr
              ⟨(eS k).1, (eS k).2, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩⟩)⟩,
          fun _ _ ↦ trivial⟩⟩

/-- Hall's Marriage Theorem characterization of `complSetB`: when $\mathbf{0} \notin \alpha_i$ for
all $i$, $\mathbf{w} \in S_b$ iff `valBipartiteGraph αs w` has no matching covering `Set.univ`
on the bottom. -/
theorem mem_complSetB_iff_not_matching {αs : Fin n → Set (Fin d → ℕ)}
    (h0αs : ∀ i, (0 : Fin d → ℕ) ∉ αs i) {w : Fin d → ℕ+} :
    w ∈ complSetB αs ↔ ¬ ∃ M, (valBipartiteGraph αs w).IsMatching M ∧
      BipartiteGraph.CoversBot M Set.univ := by
  classical
  rw [BipartiteGraph.exists_isMatching_coversBot_iff, complSetB_def]
  constructor
  · rintro hw ⟨ψ, hψ_inj, hψ_adj⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_range, exists_true_left] at hw
    obtain ⟨I, n', hn'_lt, hw_mem⟩ := hw
    have h0γ : (0 : Fin d → ℕ) ∈ (complGamma αs I)ᶜ := fun h ↦
      let ⟨i, _, hi⟩ := mem_complGamma_iff.mp h; h0αs i hi
    obtain ⟨ps, _, _, hps_def⟩ := (mem_skolemDef_iff_valVec_all h0γ).mp hw_mem
    let g : Fin n → Nat.Primes := fun i ↦ (ψ ⟨i, trivial⟩).1
    have hg_inj : Function.Injective g := fun _ _ h ↦ congrArg Subtype.val (hψ_inj (Subtype.ext h))
    have hsub : I.image g ⊆ Finset.univ.image ps := fun p hp ↦ by
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨k, hk⟩ : g i ∈ Set.range ps := by_contra fun hnot ↦
        (hps_def (g i) hnot) (mem_complGamma_iff.mpr ⟨i, hiI, hψ_adj ⟨i, trivial⟩⟩)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    have hcard : I.card ≤ n' := by
      rw [← Finset.card_image_of_injective I hg_inj, ← Finset.card_fin n']
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  · intro hno
    let t : Fin n → Finset (primeSupport w) := fun i ↦
      Finset.univ.filter fun p ↦ valVec p.1 w ∈ αs i
    obtain ⟨I, hI_lt⟩ := exists_finset_card_lt_biUnion (t := t) fun ⟨f, hf_inj, hf_mem⟩ ↦
      hno ⟨fun s ↦ f s.1, fun _ _ h ↦ Subtype.ext (hf_inj h),
        fun s ↦ (Finset.mem_filter.mp (hf_mem s.1)).2⟩
    let Q : Finset (primeSupport w) := I.biUnion t
    let eQ : Fin Q.card ≃ Q := Q.equivFin.symm
    simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_range, exists_true_left]
    refine ⟨I, Q.card, hI_lt, mem_skolemDef_iff_valVec.mpr
      ⟨fun k ↦ (eQ k).1.1, fun _ _ h ↦ eQ.injective (Subtype.ext (Subtype.ext h)), fun k ↦ ?_,
        fun q hq hq_ne hmemγ ↦ ?_⟩⟩
    · obtain ⟨i, hiI, hip⟩ := Finset.mem_biUnion.mp (eQ k).2
      exact mem_complGamma_iff.mpr ⟨i, hiI, (Finset.mem_filter.mp hip).2⟩
    · obtain ⟨i, hiI, hqi⟩ := mem_complGamma_iff.mp hmemγ
      let q' : primeSupport w := ⟨q, mem_primeSupport_iff.mpr hq_ne⟩
      exact hq ⟨eQ.symm ⟨q', Finset.mem_biUnion.mpr
        ⟨i, hiI, Finset.mem_filter.mpr ⟨Finset.mem_univ q', hqi⟩⟩⟩, by simp [q']⟩

/-- **Complement Decomposition of `skolemDef`**: when $\mathbf{0} \in \alpha$ and
$\mathbf{0} \notin \alpha_i$ for all $i$, `(skolemDef αs α)ᶜ = complSetA αs α ∪ complSetB αs`. -/
theorem compl_skolemDef_eq_union {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    (h0α : (0 : Fin d → ℕ) ∈ α) (h0αs : ∀ i, (0 : Fin d → ℕ) ∉ αs i) :
    (skolemDef αs α)ᶜ = complSetA αs α ∪ complSetB αs := by
  ext w; rw [Set.mem_compl_iff, mem_skolemDef_iff_matchings h0α h0αs, not_and_or, Set.mem_union,
    mem_complSetA_iff_not_matching h0α, mem_complSetB_iff_not_matching h0αs]

/-- The complement of a skolemian set is semiskolemian. -/
theorem IsSkolemian.compl_isSemiskolemian {S : Set (Fin d → ℕ+)} (hS : IsSkolemian S) :
    IsSemiskolemian Sᶜ := by
  obtain ⟨n, αs, α, hαs, hα, h0α, h0αs, rfl⟩ := isSkolemian_iff.mp hS
  rw [compl_skolemDef_eq_union h0α h0αs]; refine IsSemiskolemian.union ?_ ?_
  · rw [complSetA_def]; refine IsSemiskolemian.union
      (IsSkolemian.of_skolemDef (fun _ ↦ hα.compl) IsSemilinearSet.univ (Set.mem_univ 0)
        (fun _ h ↦ h h0α)).isSemiskolemian
      (IsSemiskolemian.biUnion_finset fun _ _ ↦ IsSemiskolemian.biUnion_finset fun _ _ ↦
        (IsSkolemian.of_skolemDef
          (fun _ ↦ hα.compl.inter (IsSemilinearSet.biInter_finset fun i _ ↦ (hαs i).compl))
          IsSemilinearSet.univ (Set.mem_univ 0)
          (fun _ h ↦ (mem_complBeta_iff.mp h).1 h0α)).isSemiskolemian)
  · rw [complSetB_def]
    refine IsSemiskolemian.biUnion_finset fun I _ ↦ IsSemiskolemian.biUnion_finset fun _ _ ↦ ?_
    have hγ : IsSemilinearSet (complGamma αs I) := IsSemilinearSet.biUnion_finset fun i _ ↦ hαs i
    have h0γ : (0 : Fin d → ℕ) ∉ complGamma αs I := fun h ↦
      let ⟨i, _, hi⟩ := mem_complGamma_iff.mp h; h0αs i hi
    exact (IsSkolemian.of_skolemDef (fun _ ↦ hγ) hγ.compl h0γ (fun _ ↦ h0γ)).isSemiskolemian

/-- Semiskolemian sets are closed under complementation. -/
theorem IsSemiskolemian.compl {S : Set (Fin d → ℕ+)} (hS : IsSemiskolemian S) :
    IsSemiskolemian Sᶜ := by
  obtain ⟨m, Ss, hSs, rfl⟩ := isSemiskolemian_iff.mp hS
  rw [Set.compl_iUnion]; exact IsSemiskolemian.iInter_fin fun j ↦ (hSs j).compl_isSemiskolemian

end Complement

/-! ## Section 5: Closure under Projecting Away a Coordinate -/

section Projection
variable {d n : ℕ}

private lemma exists_injective_primes_disjoint (F : Finset Nat.Primes) (k : ℕ) :
    ∃ qs : Fin k → Nat.Primes, Function.Injective qs ∧ ∀ j, qs j ∉ F :=
  let e := F.finite_toSet.infinite_compl.natEmbedding
  ⟨fun j ↦ (e j).1, Subtype.val_injective.comp (e.injective.comp Fin.val_injective),
    fun j ↦ (e j).2⟩

/-- Subsets $J \subseteq [n]$ whose complement indices satisfy $\mathbf{0} \in \pi_x(\alpha_i)$. -/
noncomputable def validProjSubsets (x : Fin (d + 1)) (αs : Fin n → Set (Fin (d + 1) → ℕ)) :
    Finset (Finset (Fin n)) :=
  @Finset.filter _ (fun J ↦ ∀ i, i ∉ J → (0 : Fin d → ℕ) ∈ projSet x (αs i))
    (Classical.decPred _) Finset.univ
lemma validProjSubsets_def (x : Fin (d + 1)) (αs : Fin n → Set (Fin (d + 1) → ℕ)) :
    validProjSubsets x αs = @Finset.filter _
      (fun J ↦ ∀ i, i ∉ J → (0 : Fin d → ℕ) ∈ projSet x (αs i))
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_validProjSubsets_iff {x : Fin (d + 1)}
    {αs : Fin n → Set (Fin (d + 1) → ℕ)} {J : Finset (Fin n)} :
    J ∈ validProjSubsets x αs ↔ ∀ i, i ∉ J → (0 : Fin d → ℕ) ∈ projSet x (αs i) := by
  simp [validProjSubsets_def]

private lemma projVec_prod {ι : Type*} (x : Fin (d + 1)) (s : Finset ι)
    (f : ι → Fin (d + 1) → ℕ+) : projVec x (∏ i ∈ s, f i) = ∏ i ∈ s, projVec x (f i) := by
  ext j; simp [projVec_apply, Finset.prod_apply]

private lemma skolemDefList_sort_map (J : Finset (Fin n)) (f : Fin n → Set (Fin d → ℕ))
    (β : Set (Fin d → ℕ)) : skolemDefList ((J.sort (· ≤ ·)).map f) β =
      skolemDef (fun e : Fin J.card ↦ f (J.equivFin.symm e).1) β :=
  skolemDefList_map_eq_skolemDef_equivFin J (J.sort (· ≤ ·)) (J.sort_nodup (· ≤ ·))
    (fun _ ↦ J.mem_sort (· ≤ ·)) f β

private lemma valVec_prod_finset {m : ℕ} (S : Finset Nat.Primes) (V : Nat.Primes → Fin m → ℕ)
    (q : Nat.Primes) : valVec q (∏ p ∈ S, primePowVec p (V p)) = if q ∈ S then V q else 0 := by
  rw [valVec_prod]; split_ifs with hq
  · rw [Finset.sum_eq_single q (fun p _ hpq ↦ valVec_primePowVec_ne hpq.symm _)
      (fun h ↦ absurd hq h), valVec_primePowVec_self]
  · exact Finset.sum_eq_zero fun p hp ↦ valVec_primePowVec_ne (fun h : q = p ↦ hq (h ▸ hp)) _

/-- **Coordinate Projection Decomposition of `skolemDef`**: when $\mathbf{0} \in \alpha$,
projecting `skolemDef αs α` along $x$ equals the union over `validProjSubsets x αs` of
`skolemDefList` over $\pi_x(\alpha_j) \setminus \{\mathbf{0}\}$. -/
theorem projSet_skolemDef_eq_biUnion (x : Fin (d + 1)) {αs : Fin n → Set (Fin (d + 1) → ℕ)}
    {α : Set (Fin (d + 1) → ℕ)} (h0α : (0 : Fin (d + 1) → ℕ) ∈ α) :
    projSet x (skolemDef αs α) = ⋃ J ∈ validProjSubsets x αs,
      skolemDefList ((J.sort (· ≤ ·)).map fun j ↦ projSet x (αs j) \ {0}) (projSet x α) := by
  classical
  have h0projα : (0 : Fin d → ℕ) ∈ projSet x α := mem_projSet_iff.mpr ⟨0, h0α, projVec_zero x⟩
  ext u; rw [mem_projSet_iff]; simp only [Set.mem_iUnion, mem_validProjSubsets_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ps, hps_inj, hps_mem, hps_def⟩ := (mem_skolemDef_iff_valVec_all h0α).mp hw
    let J : Finset (Fin n) := Finset.univ.filter fun i ↦ valVec (ps i) (projVec x w) ≠ 0
    refine ⟨J, fun i hi ↦ ?_, ?_⟩
    · have h0 : valVec (ps i) (projVec x w) = 0 := by simpa [J] using hi
      rw [valVec_projVec] at h0; exact mem_projSet_iff.mpr ⟨valVec (ps i) w, hps_mem i, h0⟩
    · rw [skolemDefList_sort_map]
      refine (mem_skolemDef_iff_valVec_all h0projα).mpr ⟨fun e ↦ ps (J.equivFin.symm e).1,
        hps_inj.comp (Subtype.val_injective.comp J.equivFin.symm.injective),
        fun e ↦ ⟨mem_projSet_iff.mpr ⟨valVec (ps (J.equivFin.symm e).1) w,
          hps_mem _, (valVec_projVec _ x w).symm⟩, (Finset.mem_filter.mp (J.equivFin.symm e).2).2⟩,
        fun q hq ↦ ?_⟩
      by_cases hq_ps : q ∈ Set.range ps
      · obtain ⟨i, rfl⟩ := hq_ps
        have h0 : valVec (ps i) (projVec x w) = 0 := by
          simpa [J] using (fun hi : i ∈ J ↦ hq ⟨J.equivFin ⟨i, hi⟩, by simp⟩)
        exact h0.symm ▸ h0projα
      · exact mem_projSet_iff.mpr ⟨valVec q w, hps_def q hq_ps, (valVec_projVec q x w).symm⟩
  · rintro ⟨J, hJ, hu⟩; rw [skolemDefList_sort_map] at hu
    obtain ⟨psJ, hpsJ_inj, hpsJ_mem, hpsJ_def⟩ := (mem_skolemDef_iff_valVec_all h0projα).mp hu
    let F := primeSupport u ∪ Finset.univ.image psJ
    obtain ⟨qs, hqs_inj, hqs_disj⟩ := exists_injective_primes_disjoint F n
    have hmF : ∀ e, psJ e ∈ F := fun e ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    let ps : Fin n → Nat.Primes := fun i ↦ if hi : i ∈ J then psJ (J.equivFin ⟨i, hi⟩) else qs i
    have hps_inj : Function.Injective ps := fun i₁ i₂ heq ↦ by
      dsimp only [ps] at heq; split_ifs at heq with h₁ h₂ h₂
      · exact congrArg Subtype.val (J.equivFin.injective (hpsJ_inj heq))
      · exact absurd (heq ▸ hmF _) (hqs_disj _)
      · exact absurd (heq.symm ▸ hmF _) (hqs_disj _)
      · exact hqs_inj heq
    choose vs hvs_mem hvs_proj using show ∀ i, ∃ v ∈ αs i, projVec x v = valVec (ps i) u from
      fun i ↦ by
        dsimp only [ps]; split_ifs with hi
        · have hm := (hpsJ_mem (J.equivFin ⟨i, hi⟩)).1
          simp only [Equiv.symm_apply_apply] at hm; exact mem_projSet_iff.mp hm
        · have h0u : valVec (qs i) u = 0 := by_contra fun hne ↦
            hqs_disj i (Finset.mem_union_left _ (mem_primeSupport_iff.mpr hne))
          rw [h0u]; exact mem_projSet_iff.mp (hJ i hi)
    choose vq hvq_mem hvq_proj using
      show ∀ q, ∃ v ∈ α, (q ∉ Set.range ps → projVec x v = valVec q u) from fun q ↦
        if hq : q ∈ Set.range ps then ⟨0, h0α, fun h ↦ absurd hq h⟩ else
          let ⟨v, hv, hp⟩ := mem_projSet_iff.mp (hpsJ_def q fun ⟨e, he⟩ ↦ hq
            ⟨(J.equivFin.symm e).1, by simp [ps, (J.equivFin.symm e).2, he]⟩)
          ⟨v, hv, fun _ ↦ hp⟩
    let P_all : Finset Nat.Primes := primeSupport u ∪ Finset.univ.image ps
    let V : Nat.Primes → Fin (d + 1) → ℕ := fun p ↦ (invIdx ps p).elim (vq p) vs
    have hV_proj : ∀ p, projVec x (V p) = valVec p u := fun p ↦ by
      dsimp only [V]; cases hopt : invIdx ps p with
      | none => exact hvq_proj p ((invIdx_eq_none hps_inj).mp hopt)
      | some i => rw [← (invIdx_eq_some hps_inj).mp hopt]; exact hvs_proj i
    refine ⟨∏ p ∈ P_all, primePowVec p (V p),
      (mem_skolemDef_iff_valVec_all h0α).mpr ⟨ps, hps_inj, fun i ↦ ?_, fun q hq ↦ ?_⟩, ?_⟩
    · have hm : ps i ∈ P_all :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem ps (Finset.mem_univ i))
      simp only [valVec_prod_finset, hm, ↓reduceIte, V, invIdx_apply hps_inj, Option.elim_some]
      exact hvs_mem i
    · rw [valVec_prod_finset]; split_ifs with hqP
      · simp only [V, (invIdx_eq_none hps_inj).mpr hq, Option.elim_none]; exact hvq_mem q
      · exact h0α
    · rw [projVec_prod]; simp_rw [projVec_primePowVec, hV_proj]
      exact prod_primePowVec_valVec_of_subset u Finset.subset_union_left

/-- Unconditional set identity from `skolem.tex` (lines 426–429):
$\pi_x(\mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha)) =
\mathrm{Def}(\pi_x(\alpha_1), \ldots, \pi_x(\alpha_n); \pi_x(\alpha))$.
When some $\pi_x(\alpha_i)$ contains $\mathbf{0}$, the right-hand side is not a valid skolemian
presentation (`not_isSkolemian_projSet_errataProjSourceSet` in `Errata.lean`); use
`projSet_skolemDef_eq_biUnion` in general or `projSet_skolemDef_of_zero_notMem` when
$\mathbf{0} \notin \pi_x(\alpha_i)$ for all $i$. -/
theorem projSet_skolemDef_eq (x : Fin (d + 1)) (αs : Fin n → Set (Fin (d + 1) → ℕ))
    (α : Set (Fin (d + 1) → ℕ)) :
    projSet x (skolemDef αs α) = skolemDef (fun i ↦ projSet x (αs i)) (projSet x α) := by
  ext u
  rw [mem_projSet_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, ps, qs, vs, us, hinj, hvs, hus, rfl⟩ := mem_skolemDef_iff.mp hw
    refine mem_skolemDef_iff.mpr
      ⟨k, ps, qs, fun i ↦ projVec x (vs i), fun j ↦ projVec x (us j), hinj,
        fun i ↦ mem_projSet_iff.mpr ⟨vs i, hvs i, rfl⟩,
        fun j ↦ mem_projSet_iff.mpr ⟨us j, hus j, rfl⟩, ?_⟩
    simp [projVec_mul, projVec_prod]
  · intro hu
    obtain ⟨k, ps, qs, vs', us', hinj, hvs', hus', rfl⟩ := mem_skolemDef_iff.mp hu
    choose vs hvs_mem hvs_eq using fun i ↦ mem_projSet_iff.mp (hvs' i)
    choose us hus_mem hus_eq using fun j ↦ mem_projSet_iff.mp (hus' j)
    refine ⟨(∏ i, primePowVec (ps i) (vs i)) * (∏ j, primePowVec (qs j) (us j)),
      mem_skolemDef_iff.mpr ⟨k, ps, qs, vs, us, hinj, hvs_mem, hus_mem, rfl⟩, ?_⟩
    simp [projVec_mul, projVec_prod, hvs_eq, hus_eq]

/-- Direct projection formula when $\mathbf{0} \notin \pi_x(\alpha_i)$ for every clause $i$. -/
theorem projSet_skolemDef_of_zero_notMem (x : Fin (d + 1)) {αs : Fin n → Set (Fin (d + 1) → ℕ)}
    {α : Set (Fin (d + 1) → ℕ)} (h0α : (0 : Fin (d + 1) → ℕ) ∈ α)
    (h0proj : ∀ i, (0 : Fin d → ℕ) ∉ projSet x (αs i)) :
    projSet x (skolemDef αs α) = skolemDef (fun i ↦ projSet x (αs i)) (projSet x α) := by
  have hvalid : validProjSubsets x αs = {Finset.univ} := by
    ext J; simp only [mem_validProjSubsets_iff, Finset.mem_singleton]
    exact ⟨fun hJ ↦ Finset.eq_univ_iff_forall.mpr fun i ↦ by_contra fun hi ↦ h0proj i (hJ i hi),
      fun h i hi ↦ absurd (h ▸ Finset.mem_univ i) hi⟩
  rw [projSet_skolemDef_eq_biUnion x h0α, hvalid, Finset.set_biUnion_singleton,
    skolemDefList_sort_map]
  simp_rw [show ∀ j, projSet x (αs j) \ {0} = projSet x (αs j) from fun j ↦
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (h0proj j))]
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n :=
    (Finset.univ : Finset (Fin n)).equivFin.symm.trans
      ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact skolemDef_reindex e (fun i ↦ projSet x (αs i)) (projSet x α)

/-- Under $\mathbf{0} \notin \pi_x(\alpha_i)$ for all $i$, projecting a skolemian set along $x$
yields a skolemian set directly. -/
theorem isSkolemian_projSet_skolemDef_of_zero_notMem (x : Fin (d + 1))
    {αs : Fin n → Set (Fin (d + 1) → ℕ)} {α : Set (Fin (d + 1) → ℕ)}
    (hαs : ∀ i, IsSemilinearSet (αs i)) (hα : IsSemilinearSet α)
    (h0α : (0 : Fin (d + 1) → ℕ) ∈ α)
    (h0proj : ∀ i, (0 : Fin d → ℕ) ∉ projSet x (αs i)) :
    IsSkolemian (projSet x (skolemDef αs α)) := by
  rw [projSet_skolemDef_of_zero_notMem x h0α h0proj]
  exact IsSkolemian.of_skolemDef (fun i ↦ IsSemilinearSet.projSet x (hαs i))
    (IsSemilinearSet.projSet x hα) (mem_projSet_iff.mpr ⟨0, h0α, projVec_zero x⟩) h0proj

/-- Projecting away a coordinate of a skolemian set produces a semiskolemian set. -/
theorem IsSkolemian.projSet_isSemiskolemian (x : Fin (d + 1)) {S : Set (Fin (d + 1) → ℕ+)}
    (hS : IsSkolemian S) : IsSemiskolemian (projSet x S) := by
  obtain ⟨n, αs, α, hαs, hα, h0α, _, rfl⟩ := isSkolemian_iff.mp hS
  rw [projSet_skolemDef_eq_biUnion x h0α]
  refine IsSemiskolemian.biUnion_finset fun J _ ↦
    (IsSkolemian.of_skolemDefList (fun β hβ ↦ ?_) (IsSemilinearSet.projSet x hα)
      (mem_projSet_iff.mpr ⟨0, h0α, projVec_zero x⟩) (fun β hβ ↦ ?_)).isSemiskolemian
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hβ
    exact (IsSemilinearSet.projSet x (hαs j)).sdiff (IsSemilinearSet.singleton 0)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hβ; exact fun h0 ↦ h0.2 rfl

/-- Semiskolemian sets are closed under projecting away a coordinate. -/
theorem IsSemiskolemian.projSet (x : Fin (d + 1)) {S : Set (Fin (d + 1) → ℕ+)}
    (hS : IsSemiskolemian S) : IsSemiskolemian (projSet x S) := by
  obtain ⟨m, Ss, hSs, rfl⟩ := isSemiskolemian_iff.mp hS
  rw [projSet_iUnion]; exact IsSemiskolemian.iUnion_fin fun j ↦ (hSs j).projSet_isSemiskolemian x

end Projection

/-! ## Section 6: Definability in Skolem Arithmetic Implies Semiskolemian -/

section DefinabilityForward
variable {d : ℕ}

private lemma projVec_last_snoc (w : Fin d → ℕ+) (a : ℕ+) :
    projVec (Fin.last d) (Fin.snoc w a) = w := by ext i; simp [projVec_apply]
private lemma snoc_projVec_last (w' : Fin (d + 1) → ℕ+) :
    Fin.snoc (projVec (Fin.last d) w') (w' (Fin.last d)) = w' := by
  have h : projVec (Fin.last d) w' = Fin.init w' := by ext i; simp [projVec_apply, Fin.init]
  rw [h, Fin.snoc_init_self]

/-- Realizing `ψ.ex` in `ℕ+` coincides with projecting `ψ`'s realization set along `Fin.last d`. -/
theorem realize_ex_eq_projSet (ψ : mulLanguage.BoundedFormula Empty (d + 1)) :
    {w : Fin d → ℕ+ | ψ.ex.Realize Empty.elim w} =
      projSet (Fin.last d) {w' : Fin (d + 1) → ℕ+ | ψ.Realize Empty.elim w'} := by
  ext w; simp only [Set.mem_ofPred_eq, FirstOrder.Language.BoundedFormula.realize_ex,
    mem_projSet_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨Fin.snoc w a, ha, projVec_last_snoc w a⟩,
    fun ⟨w', hw', hproj⟩ ↦ ⟨w' (Fin.last d), by rwa [← hproj, snoc_projVec_last]⟩⟩

/-- Realizing `ψ.all` in `ℕ+` coincides with `(projSet (Fin.last d) {w' | ψ.Realize ...}ᶜ)ᶜ`. -/
theorem realize_all_eq_compl_projSet_compl (ψ : mulLanguage.BoundedFormula Empty (d + 1)) :
    {w : Fin d → ℕ+ | ψ.all.Realize Empty.elim w} =
      (projSet (Fin.last d) {w' : Fin (d + 1) → ℕ+ | ψ.Realize Empty.elim w'}ᶜ)ᶜ := by
  ext w; simp only [Set.mem_ofPred_eq, FirstOrder.Language.BoundedFormula.realize_all,
    Set.mem_compl_iff, mem_projSet_iff]
  exact ⟨fun h ⟨w', hw', hp⟩ ↦ hw' (snoc_projVec_last w' ▸ hp ▸ h (w' (Fin.last d))),
    fun h a ↦ by_contra fun hnot ↦ h ⟨Fin.snoc w a, hnot, projVec_last_snoc w a⟩⟩

/-- Every `φ : mulLanguage.BoundedFormula Empty d` defines a semiskolemian subset of
$(\mathbb{N}_+)^d$. -/
theorem isSemiskolemian_realize_boundedFormula (φ : mulLanguage.BoundedFormula Empty d) :
    IsSemiskolemian {w : Fin d → ℕ+ | φ.Realize Empty.elim w} := by
  induction φ with
  | falsum => exact IsSemiskolemian.empty
  | equal t₁ t₂ => exact isSemiskolemian_realize_bdEqual t₁ t₂
  | rel R _ => exact Empty.elim R
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have heq : {w : Fin _ → ℕ+ | (φ₁.imp φ₂).Realize Empty.elim w} =
        {w | φ₁.Realize Empty.elim w}ᶜ ∪ {w | φ₂.Realize Empty.elim w} := by
      ext w; simp [imp_iff_not_or]
    exact heq ▸ ih₁.compl.union ih₂
  | @all k ψ ih =>
    exact realize_all_eq_compl_projSet_compl ψ ▸ (ih.compl.projSet (Fin.last k)).compl

/-- Every `φ : mulLanguage.Formula (Fin d)` defines a semiskolemian subset of $(\mathbb{N}_+)^d$. -/
theorem isSemiskolemian_realize_formula (φ : mulLanguage.Formula (Fin d)) :
    IsSemiskolemian {w : Fin d → ℕ+ | φ.Realize w} := by
  let ψ : mulLanguage.BoundedFormula Empty d := Language.BoundedFormula.relabel Sum.inr φ
  have heq : {w : Fin d → ℕ+ | φ.Realize w} = {w : Fin d → ℕ+ | ψ.Realize Empty.elim w} := by
    ext w; simp only [ψ, Set.mem_ofPred_eq, Language.BoundedFormula.realize_relabel,
      Language.Formula.Realize]
    have h1 : (Sum.elim Empty.elim (w ∘ Fin.castAdd 0) ∘ Sum.inr) = w := by ext i; rfl
    rw [h1]
    exact iff_of_eq (congrArg (Language.BoundedFormula.Realize φ w) (Subsingleton.elim _ _))
  exact heq ▸ isSemiskolemian_realize_boundedFormula ψ

/-- Every parameter-free `mulLanguage`-definable subset of $(\mathbb{N}_+)^d$ is semiskolemian. -/
theorem isSemiskolemian_of_empty_definable {S : Set (Fin d → ℕ+)}
    (hS : (∅ : Set ℕ+).Definable mulLanguage S) : IsSemiskolemian S := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp hS; exact isSemiskolemian_realize_formula φ

end DefinabilityForward

end Papers.arxiv_2510_02062
