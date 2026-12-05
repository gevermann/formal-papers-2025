module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merina Aruja, Lisa Mathew, Jayakrishna
   Vijayakumar, "On Quantum Context-Free Grammars", arXiv:2505.13937,
   https://arxiv.org/abs/2505.13937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Definitions for Quantum Context-Free Grammars (`arXiv:2505.13937`)

Core definitions and basic API for the paper *On Quantum Context-Free Grammars* by Merina Aruja,
Lisa Mathew, and Jayakrishna Vijayakumar (`arXiv:2505.13937`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2505_13937.QuantumRule`, `Papers.arxiv_2505_13937.QuantumGrammar`:
  general quantum grammars (Definition 1, `main.tex:116-120`) and context-freeness
  `QuantumGrammar.IsContextFree` (Definition 2, `main.tex:142-144`).
* `Papers.arxiv_2505_13937.QuantumCFG`: quantum context-free grammars over terminal alphabet `T`,
  nonterminal alphabet `N`, and amplitude dimensionality `n`, projecting to Mathlib's
  `ContextFreeGrammar` via `QuantumCFG.toCFG` and carrying amplitude vectors in
  `EuclideanSpace ℂ (Fin n)` (Definitions 1–2, Remark 1, `main.tex:116-144`).
* `Papers.arxiv_2505_13937.LeftmostRewrites`, `Papers.arxiv_2505_13937.LeftmostDeriv`,
  `QuantumCFG.derivAmp`, `QuantumCFG.wordAmp`, `QuantumCFG.wordProb`,
  `QuantumCFG.IsWellFormedLanguage`: leftmost derivations, derivation amplitudes, word amplitudes,
  word probabilities, and well-formed quantum languages (`main.tex:125-141`).
* `Papers.arxiv_2505_13937.AreOrthogonal`, `mem_unitaryGroup_iff_orthonormal_rows'`,
  `mem_unitaryGroup_iff_orthonormal_cols'`: orthogonality on `EuclideanSpace ℂ (Fin n)` and
  unitary matrix characterizations recalling `CslibFrontier` (Definitions 3–5, `main.tex:146-158`).
* `Papers.arxiv_2505_13937.RowIndex`, `Papers.arxiv_2505_13937.ColIndex`,
  `QuantumCFG.evolutionMatrix`, `QuantumCFG.IsUnitaryEvolution`, `QuantumCFG.IsUnitary`
  (and leftmost counterparts): evolution matrices `U_a` and unitary QCFGs
  (Definitions 6–7, `main.tex:204-209`).
* `QuantumCFG.SatisfiesRowNorm`, `QuantumCFG.SatisfiesSeparabilityA`,
  `QuantumCFG.SatisfiesStrongSeparabilityA`, `QuantumCFG.SatisfiesLeftmostSeparabilityA`,
  `QuantumCFG.SatisfiesSumSeparabilityA`, `QuantumCFG.SatisfiesPairwiseSeparabilityB`,
  `QuantumCFG.SatisfiesSumSeparabilityB`, `QuantumCFG.SatisfiesWellFormedness`:
  the well-formedness criteria (1), (2a), and (2b) (`main.tex:218-234`).
* `QuantumCFG.IsNonDegenerate`: standing non-degeneracy predicate ensuring positive dimension,
  reachable and productive nonterminals, used terminals, no epsilon-productions, nonempty language,
  and finitely many generated sentential forms.
-/

public section

namespace Papers.arxiv_2505_13937

open scoped InnerProductSpace Matrix

/-! ### Section 2.1: Quantum Grammars and Quantum Context-Free Grammars -/

/-- A general production rule `α → β` of a quantum grammar, with `α ∈ N*` and `β ∈ (N ∪ T)*`
(Definition 1, `main.tex:116-120`). -/
@[ext]
structure QuantumRule (T N : Type*) where
  /-- Left-hand side string `α ∈ N*` of nonterminals. -/
  input : List N
  /-- Right-hand side string `β ∈ (N ∪ T)*` of terminals and nonterminals. -/
  output : List (Symbol T N)
deriving DecidableEq

/-- A quantum grammar `G = (N, T, I, P)` of dimensionality `n` assigning a complex amplitude
vector `c(p) ∈ ℂ^n` to each production rule `p : α → β` (Definition 1, `main.tex:116-120`;
Remark 1, `main.tex:121-123`). -/
@[ext]
structure QuantumGrammar (T N : Type*) (n : ℕ) where
  /-- Initial nonterminal `I ∈ N`. -/
  initial : N
  /-- Finite set `P` of productions `α → β`. -/
  rules : Finset (QuantumRule T N)
  /-- Complex amplitude vector `c(α → β) ∈ ℂ^n` attached to each production. -/
  amp : QuantumRule T N → EuclideanSpace ℂ (Fin n)

/-- A quantum grammar is context-free (QCFG) if every production has a single nonterminal on the
left-hand side, `α ∈ N` (Definition 2, `main.tex:142-144`). -/
def QuantumGrammar.IsContextFree {T N : Type*} {n : ℕ} (G : QuantumGrammar T N n) : Prop :=
  ∀ r ∈ G.rules, r.input.length = 1

/-- A quantum context-free grammar (QCFG) over terminal alphabet `T`, nonterminal alphabet `N`,
and amplitude dimensionality `n`, carrying the data of Mathlib's `ContextFreeGrammar T` together
with complex amplitude vectors `c(p) ∈ ℂ^n` for each production `p : A → β`
(Definitions 1–2, Remark 1, `main.tex:116-144`). -/
@[ext]
structure QuantumCFG (T : Type*) (N : Type) (n : ℕ) where
  /-- Initial nonterminal `I ∈ N`. -/
  initial : N
  /-- Finite set `P` of context-free productions `A → β`. -/
  rules : Finset (ContextFreeRule T N)
  /-- Amplitude vector `c(A → β) ∈ ℂ^n` associated to each context-free production. -/
  amp : ContextFreeRule T N → EuclideanSpace ℂ (Fin n)

namespace QuantumCFG

variable {T : Type*} {N : Type} {n : ℕ}

/-- Underlying classical `ContextFreeGrammar` of a `QuantumCFG`. -/
abbrev toCFG (G : QuantumCFG T N n) : ContextFreeGrammar T where
  NT := N
  initial := G.initial
  rules := G.rules

/-- Single-step production in the underlying `ContextFreeGrammar`. -/
abbrev Produces (G : QuantumCFG T N n) (u v : List (Symbol T N)) : Prop :=
  G.toCFG.Produces u v

/-- Multi-step derivation in the underlying `ContextFreeGrammar`. -/
abbrev Derives (G : QuantumCFG T N n) (u v : List (Symbol T N)) : Prop :=
  G.toCFG.Derives u v

/-- Reachability of a sentential form from `G.initial` in the underlying `ContextFreeGrammar`. -/
abbrev Generates (G : QuantumCFG T N n) (u : List (Symbol T N)) : Prop :=
  G.toCFG.Generates u

/-- Classical formal language generated by the underlying `ContextFreeGrammar`. -/
abbrev language (G : QuantumCFG T N n) : Language T :=
  G.toCFG.language

/-- Embed a context-free rule `A → β` as a general `QuantumRule` with singleton input `[A]`. -/
def ruleToQuantumRule {N' : Type*} (r : ContextFreeRule T N') : QuantumRule T N' :=
  ⟨[r.input], r.output⟩

/-- `ruleToQuantumRule` is injective. -/
theorem ruleToQuantumRule_injective {N' : Type*} :
    Function.Injective (ruleToQuantumRule (T := T) (N' := N')) := by
  intro r₁ r₂ h
  exact ContextFreeRule.ext
    (List.cons.inj (congrArg QuantumRule.input h)).1
    (congrArg QuantumRule.output h)

/-- View a `QuantumCFG` as a general `QuantumGrammar` (Definition 2, `main.tex:142-144`). -/
noncomputable def toQuantumGrammar (G : QuantumCFG T N n) : QuantumGrammar T N n where
  initial := G.initial
  rules := @Finset.image _ _ (Classical.decEq _) ruleToQuantumRule G.rules
  amp := fun r ↦
    match r.input with
    | [A] => G.amp ⟨A, r.output⟩
    | _ => 0

/-- Every `QuantumCFG`, viewed as a `QuantumGrammar`, satisfies `QuantumGrammar.IsContextFree`. -/
theorem toQuantumGrammar_isContextFree (G : QuantumCFG T N n) :
    G.toQuantumGrammar.IsContextFree := by
  intro r hr
  have hr' : r ∈ @Finset.image _ _ (Classical.decEq _) ruleToQuantumRule G.rules := hr
  rcases (@Finset.mem_image _ _ (Classical.decEq _) ruleToQuantumRule G.rules r).mp hr' with
    ⟨r', _, rfl⟩
  rfl

/-- Amplitude preservation under the embedding `QuantumCFG.toQuantumGrammar`. -/
@[simp]
theorem toQuantumGrammar_amp (G : QuantumCFG T N n) (r : ContextFreeRule T N) :
    G.toQuantumGrammar.amp (ruleToQuantumRule r) = G.amp r := by rfl

/-- The set `R(A) = { β ∈ (N ∪ T)* | A → β }` of right-hand sides for a nonterminal `A`
(`main.tex:138`). -/
def ruleOutputs (G : QuantumCFG T N n) [DecidableEq T] [DecidableEq N] (A : N) :
    Finset (List (Symbol T N)) :=
  (G.rules.filter fun r ↦ r.input = A).image ContextFreeRule.output

/-- Membership characterization of `R(A)` (`main.tex:138`). -/
theorem mem_ruleOutputs_iff (G : QuantumCFG T N n) [DecidableEq T] [DecidableEq N]
    (A : N) (β : List (Symbol T N)) :
    β ∈ G.ruleOutputs A ↔ ⟨A, β⟩ ∈ G.rules := by
  simp only [ruleOutputs, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨A', β'⟩, ⟨hr, hA⟩, hβ⟩
    simp only at hA hβ
    subst hA
    subst hβ
    exact hr
  · intro h
    exact ⟨⟨A, β⟩, ⟨h, rfl⟩, rfl⟩

end QuantumCFG

/-! ### Leftmost Derivations, Derivation Amplitudes, and Quantum Languages -/

/-- Single-step leftmost application of a context-free rule `r : A → β`: replaces the leftmost
nonterminal occurrence in `u` (preceded strictly by terminals `x.map Symbol.terminal`) with
`r.output` (`main.tex:125-128`, matching Example 1 `main.tex:264-303`). -/
def LeftmostRewrites {T N : Type*} (r : ContextFreeRule T N)
    (u v : List (Symbol T N)) : Prop :=
  ∃ (x : List T) (y : List (Symbol T N)),
    u = x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y ∧
    v = x.map Symbol.terminal ++ r.output ++ y

/-- Characterization of `LeftmostRewrites`. -/
theorem leftmostRewrites_iff {T N : Type*} {r : ContextFreeRule T N}
    {u v : List (Symbol T N)} :
    LeftmostRewrites r u v ↔
      ∃ (x : List T) (y : List (Symbol T N)),
        u = x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y ∧
        v = x.map Symbol.terminal ++ r.output ++ y := by rfl

/-- Every leftmost rewrite step is in particular a general `ContextFreeRule.Rewrites` step. -/
theorem LeftmostRewrites.toRewrites {T N : Type*} {r : ContextFreeRule T N}
    {u v : List (Symbol T N)} (h : LeftmostRewrites r u v) : r.Rewrites u v := by
  rcases h with ⟨x, y, rfl, rfl⟩
  exact ContextFreeRule.rewrites_of_exists_parts r (x.map Symbol.terminal) y

/-- Concrete leftmost derivation chain `α₀ ⇒ α₁ ⇒ ⋯ ⇒ αₘ` in a quantum context-free grammar `G`
(`main.tex:126-127`). -/
inductive LeftmostDeriv {T : Type*} {N : Type} {n : ℕ} (G : QuantumCFG T N n) :
    List (Symbol T N) → List (Symbol T N) → Type _
  /-- Zero-step derivation `s ⇒⁰ s`. -/
  | nil (s : List (Symbol T N)) : LeftmostDeriv G s s
  /-- One leftmost step `s ⇒ t` via `r ∈ G.rules` followed by a derivation `t ⇒* u`. -/
  | cons {s t u : List (Symbol T N)} {r : ContextFreeRule T N}
      (hr : r ∈ G.rules) (hstep : LeftmostRewrites r s t) (rest : LeftmostDeriv G t u) :
      LeftmostDeriv G s u

namespace LeftmostDeriv

variable {T : Type*} {N : Type} {n : ℕ} {G : QuantumCFG T N n}

/-- The list of production rules `[p₁, …, pₘ]` applied along a leftmost derivation. -/
def rules : ∀ {s u : List (Symbol T N)}, LeftmostDeriv G s u → List (ContextFreeRule T N)
  | _, _, .nil _ => []
  | _, _, .cons (r := r) _ _ rest => r :: rest.rules

/-- Concatenation of two compatible leftmost derivations. -/
def append : ∀ {s t u : List (Symbol T N)},
    LeftmostDeriv G s t → LeftmostDeriv G t u → LeftmostDeriv G s u
  | _, _, _, .nil _, d₂ => d₂
  | _, _, _, .cons hr hstep rest, d₂ => .cons hr hstep (rest.append d₂)

/-- `rules` distributes over `append`. -/
@[simp]
theorem rules_append {s t u : List (Symbol T N)}
    (d₁ : LeftmostDeriv G s t) (d₂ : LeftmostDeriv G t u) :
    (d₁.append d₂).rules = d₁.rules ++ d₂.rules := by
  induction d₁ with
  | nil _ => rfl
  | cons hr hstep rest ih =>
    simp only [append, rules, ih, List.cons_append]

/-- Every leftmost derivation induces a `ContextFreeGrammar.Derives` relation. -/
theorem toDerives {s u : List (Symbol T N)} (d : LeftmostDeriv G s u) :
    G.Derives s u := by
  induction d with
  | nil s => exact ContextFreeGrammar.Derives.refl (g := G.toCFG) s
  | cons hr hstep _ ih =>
    exact ContextFreeGrammar.Produces.trans_derives (g := G.toCFG) ⟨_, hr, hstep.toRewrites⟩ ih

/-- Single-step leftmost derivation. -/
def single {s t : List (Symbol T N)} {r : ContextFreeRule T N}
    (hr : r ∈ G.rules) (hstep : LeftmostRewrites r s t) : LeftmostDeriv G s t :=
  .cons hr hstep (.nil t)

/-- `rules` of a zero-step derivation is empty. -/
@[simp]
theorem rules_nil (s : List (Symbol T N)) : (LeftmostDeriv.nil (G := G) s).rules = [] := by rfl

/-- `rules` of a `cons` derivation prepends the step rule. -/
@[simp]
theorem rules_cons {s t u : List (Symbol T N)} {r : ContextFreeRule T N}
    (hr : r ∈ G.rules) (hstep : LeftmostRewrites r s t) (rest : LeftmostDeriv G t u) :
    (LeftmostDeriv.cons hr hstep rest).rules = r :: rest.rules := by rfl

/-- `rules` of a single-step derivation is the singleton list `[r]`. -/
@[simp]
theorem rules_single {s t : List (Symbol T N)} {r : ContextFreeRule T N}
    (hr : r ∈ G.rules) (hstep : LeftmostRewrites r s t) :
    (LeftmostDeriv.single hr hstep).rules = [r] := by rfl

end LeftmostDeriv

namespace QuantumCFG

variable {T : Type*} {N : Type} {n : ℕ}

/-- Componentwise amplitude vector `c(d) ∈ ℂ^n` of a leftmost derivation chain `d`, whose `k`-th
component is the product `∏ᵢ c_k(pᵢ)` over all rules `pᵢ` in the chain (`main.tex:127`). -/
noncomputable def derivAmp (G : QuantumCFG T N n) {s u : List (Symbol T N)}
    (d : LeftmostDeriv G s u) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦ (d.rules.map fun r ↦ (G.amp r).ofLp k).prod

/-- Coordinate formula for `derivAmp`. -/
@[simp]
theorem derivAmp_apply (G : QuantumCFG T N n) {s u : List (Symbol T N)}
    (d : LeftmostDeriv G s u) (k : Fin n) :
    (G.derivAmp d).ofLp k = (d.rules.map fun r ↦ (G.amp r).ofLp k).prod := by rfl

/-- Coordinate multiplicativity of `derivAmp` under derivation concatenation. -/
theorem derivAmp_append_apply (G : QuantumCFG T N n) {s t u : List (Symbol T N)}
    (d₁ : LeftmostDeriv G s t) (d₂ : LeftmostDeriv G t u) (k : Fin n) :
    (G.derivAmp (d₁.append d₂)).ofLp k = (G.derivAmp d₁).ofLp k * (G.derivAmp d₂).ofLp k := by
  simp only [derivAmp_apply, LeftmostDeriv.rules_append, List.map_append, List.prod_append]

/-- Total amplitude vector `c(w) ∈ ℂ^n` of a terminal word `w ∈ T*`, obtained by summing the
derivation amplitudes over all leftmost derivations `I ⇒* w` (`main.tex:128-129`). -/
noncomputable def wordAmp (G : QuantumCFG T N n) (w : List T) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k ↦
    ∑' d : LeftmostDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal),
      (G.derivAmp d).ofLp k

/-- Coordinate formula for `wordAmp`. -/
@[simp]
theorem wordAmp_apply (G : QuantumCFG T N n) (w : List T) (k : Fin n) :
    (G.wordAmp w).ofLp k =
      ∑' d : LeftmostDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal),
        (G.derivAmp d).ofLp k := by rfl

/-- Quantum language probability `f(w) = ∑_{k=1}^n |c_k(w)|²` associated with a terminal word
`w ∈ T*` (`main.tex:129-132`). -/
noncomputable def wordProb (G : QuantumCFG T N n) (w : List T) : ℝ :=
  ∑ k : Fin n, ‖(G.wordAmp w).ofLp k‖ ^ 2

/-- The word probability equals the squared Euclidean norm `‖c(w)‖²`. -/
theorem wordProb_eq_norm_sq (G : QuantumCFG T N n) (w : List T) :
    G.wordProb w = ‖G.wordAmp w‖ ^ 2 := by
  rw [wordProb, EuclideanSpace.norm_sq_eq]

/-- Every word probability is nonnegative. -/
theorem wordProb_nonneg (G : QuantumCFG T N n) (w : List T) : 0 ≤ G.wordProb w := by
  rw [wordProb_eq_norm_sq]
  exact sq_nonneg _

/-- If there are no leftmost derivations of `w`, then `wordAmp w = 0`. -/
theorem wordAmp_eq_zero_of_isEmpty (G : QuantumCFG T N n) (w : List T)
    (h : IsEmpty (LeftmostDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal))) :
    G.wordAmp w = 0 := by
  ext k
  simp only [wordAmp_apply, PiLp.zero_apply]
  exact tsum_empty

/-- If there are no leftmost derivations of `w`, then `wordProb w = 0`. -/
theorem wordProb_eq_zero_of_isEmpty (G : QuantumCFG T N n) (w : List T)
    (h : IsEmpty (LeftmostDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal))) :
    G.wordProb w = 0 := by
  rw [wordProb_eq_norm_sq, G.wordAmp_eq_zero_of_isEmpty w h, norm_zero, zero_pow two_ne_zero]

/-- A quantum language `f` generated by `G` is well-formed if every word probability lies in
`[0, 1]` (`main.tex:106, 302`). -/
def IsWellFormedLanguage (G : QuantumCFG T N n) : Prop :=
  ∀ w : List T, 0 ≤ G.wordProb w ∧ G.wordProb w ≤ 1

/-- Characterization of `QuantumCFG.IsWellFormedLanguage`. -/
theorem isWellFormedLanguage_iff (G : QuantumCFG T N n) :
    G.IsWellFormedLanguage ↔ ∀ w : List T, 0 ≤ G.wordProb w ∧ G.wordProb w ≤ 1 := by rfl

end QuantumCFG

/-! ### Section 2.1: Inner Product, Orthogonality, and Unitary Matrices -/

/-- Exact coordinate formula for the complex inner product `⟨u, v⟩ = ∑ᵢ bar(uᵢ) vᵢ` on
`EuclideanSpace ℂ (Fin n)` (Definition 3, `main.tex:146-148`). -/
theorem inner_eq_sum_conj_mul {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℂ u v = ∑ i : Fin n, starRingEnd ℂ (u.ofLp i) * v.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, mul_comm]

/-- Two vectors in `ℂ^n` are orthogonal iff their inner product vanishes
(Definition 4, `main.tex:149-151`). -/
def AreOrthogonal {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) : Prop :=
  inner ℂ u v = 0

/-- Inner-product characterization of orthogonality (Definition 4, `main.tex:149-151`). -/
theorem areOrthogonal_iff {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    AreOrthogonal u v ↔ inner ℂ u v = 0 := by rfl

/-- Coordinate sum characterization of orthogonality (Definition 4, `main.tex:149-151`). -/
theorem areOrthogonal_iff_sum_eq_zero {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    AreOrthogonal u v ↔ ∑ i : Fin n, starRingEnd ℂ (u.ofLp i) * v.ofLp i = 0 := by
  rw [areOrthogonal_iff, inner_eq_sum_conj_mul]

/-- Characterization of unitary square complex matrices as `U * Uᴴ = 1 ∧ Uᴴ * U = 1`
(Definition 5, `main.tex:152-158`). -/
theorem mem_unitaryGroup_iff_mul_conjTranspose_and_conjTranspose_mul
    {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    U ∈ Matrix.unitaryGroup n ℂ ↔ U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
  constructor
  · intro h
    exact ⟨Matrix.mem_unitaryGroup_iff.mp h, Matrix.mem_unitaryGroup_iff'.mp h⟩
  · intro h
    exact Matrix.mem_unitaryGroup_iff.mpr h.1

/-- Equivalence between `U ∈ Matrix.unitaryGroup n ℂ` and invertibility with `U⁻¹ = Uᴴ`
(Definition 5, `main.tex:152-158`). -/
theorem mem_unitaryGroup_iff_isUnit_and_inv_eq_conjTranspose
    {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    U ∈ Matrix.unitaryGroup n ℂ ↔ IsUnit U ∧ U⁻¹ = Uᴴ := by
  constructor
  · intro h
    have hmul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h
    have hmul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp h
    have hdet : IsUnit U.det := Matrix.UnitaryGroup.det_isUnit ⟨U, h⟩
    have hu : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hdet
    refine ⟨hu, ?_⟩
    have hinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
    calc
      U⁻¹ = (Uᴴ * U) * U⁻¹ := by rw [hmul', Matrix.one_mul]
      _ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_assoc]
      _ = Uᴴ := by rw [hinv, Matrix.mul_one]
  · rintro ⟨hu, hinv⟩
    have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hu
    rw [Matrix.mem_unitaryGroup_iff]
    change U * Uᴴ = 1
    rw [← hinv]
    exact Matrix.mul_nonsing_inv U hdet

/-- Recall of `CslibFrontier`'s orthonormal-row characterization of `Matrix.unitaryGroup`. -/
theorem mem_unitaryGroup_iff_orthonormal_rows'
    {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    U ∈ Matrix.unitaryGroup n ℂ ↔
      Orthonormal ℂ (fun i : n ↦ WithLp.toLp 2 (U i)) :=
  Matrix.mem_unitaryGroup_iff_orthonormal_rows U

/-- Recall of `CslibFrontier`'s orthonormal-column characterization of `Matrix.unitaryGroup`. -/
theorem mem_unitaryGroup_iff_orthonormal_cols'
    {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    U ∈ Matrix.unitaryGroup n ℂ ↔
      Orthonormal ℂ (fun j : n ↦ WithLp.toLp 2 (fun i ↦ U i j)) :=
  Matrix.mem_unitaryGroup_iff_orthonormal_cols U

/-! ### Section 3: Evolution Matrices `U_a`, Unitarity, and Well-Formedness Criteria -/

/-- Row index of the evolution matrix `U_a`: a generated sentential form containing at least one
nonterminal (Definition 6, `main.tex:204-206`, `main.tex:210`). -/
@[ext]
structure RowIndex {T : Type*} {N : Type} {n : ℕ} (G : QuantumCFG T N n) where
  /-- Sentential form indexing the row. -/
  form : List (Symbol T N)
  /-- The sentential form is generated from `G.initial`. -/
  generates : G.Generates form
  /-- The sentential form contains at least one nonterminal. -/
  hasNonterminal : ∃ A : N, Symbol.nonterminal A ∈ form

/-- Column index of the evolution matrix `U_a`: an ordered pair consisting of a sentential form
containing at least one occurrence of `a ∈ T` together with a production rule `r ∈ G.rules` used
to derive it in one step from a row sentential form (Definition 6, `main.tex:204-206`). -/
@[ext]
structure ColIndex {T : Type*} {N : Type} {n : ℕ} (G : QuantumCFG T N n) (a : T) where
  /-- Derived sentential form indexing the column. -/
  form : List (Symbol T N)
  /-- Production rule used in the single derivation step. -/
  rule : ContextFreeRule T N
  /-- The rule belongs to `G.rules`. -/
  rule_mem : rule ∈ G.rules
  /-- The sentential form contains at least one occurrence of `a`. -/
  hasTerminal : Symbol.terminal a ∈ form
  /-- There exists a row sentential form from which `rule` derives `form`. -/
  derived : ∃ s : RowIndex G, rule.Rewrites s.form form

/-- Leftmost-derivation variant of `ColIndex`, requiring the deriving step to be leftmost. -/
@[ext]
structure LeftmostColIndex {T : Type*} {N : Type} {n : ℕ} (G : QuantumCFG T N n) (a : T) where
  /-- Derived sentential form indexing the column. -/
  form : List (Symbol T N)
  /-- Production rule used in the leftmost derivation step. -/
  rule : ContextFreeRule T N
  /-- The rule belongs to `G.rules`. -/
  rule_mem : rule ∈ G.rules
  /-- The sentential form contains at least one occurrence of `a`. -/
  hasTerminal : Symbol.terminal a ∈ form
  /-- There exists a row sentential form from which `rule` leftmost-derives `form`. -/
  derived : ∃ s : RowIndex G, LeftmostRewrites rule s.form form

namespace QuantumCFG

variable {T : Type*} {N : Type} {n : ℕ}

/-- Every column sentential form of `U_a` is generated by `G`. -/
theorem ColIndex.generates {G : QuantumCFG T N n} {a : T} (j : ColIndex G a) :
    G.Generates j.form := by
  rcases j.derived with ⟨s, hs⟩
  exact ContextFreeGrammar.Derives.trans_produces s.generates ⟨j.rule, j.rule_mem, hs⟩

/-- Every leftmost column sentential form of `U_a` is generated by `G`. -/
theorem LeftmostColIndex.generates {G : QuantumCFG T N n} {a : T} (j : LeftmostColIndex G a) :
    G.Generates j.form := by
  rcases j.derived with ⟨s, hs⟩
  exact ContextFreeGrammar.Derives.trans_produces s.generates ⟨j.rule, j.rule_mem, hs.toRewrites⟩

/-- The `(i, j)`-th entry of the evolution matrix `U_a`: the amplitude vector `c(r)` of the
production `r` when `r` rewrites `i.form` to `j.form`, and `0` otherwise
(Definition 6, `main.tex:204-206`). -/
noncomputable def evolutionMatrix (G : QuantumCFG T N n) (a : T)
    (i : RowIndex G) (j : ColIndex G a) : EuclideanSpace ℂ (Fin n) := by
  classical
  exact if j.rule.Rewrites i.form j.form then G.amp j.rule else 0

/-- Evaluation of `evolutionMatrix` when the rewrite holds. -/
theorem evolutionMatrix_of_rewrites (G : QuantumCFG T N n) (a : T)
    (i : RowIndex G) (j : ColIndex G a) (h : j.rule.Rewrites i.form j.form) :
    G.evolutionMatrix a i j = G.amp j.rule := by
  classical
  simp only [evolutionMatrix, h, ↓reduceIte]

/-- Evaluation of `evolutionMatrix` when the rewrite does not hold. -/
theorem evolutionMatrix_of_not_rewrites (G : QuantumCFG T N n) (a : T)
    (i : RowIndex G) (j : ColIndex G a) (h : ¬ j.rule.Rewrites i.form j.form) :
    G.evolutionMatrix a i j = 0 := by
  classical
  simp only [evolutionMatrix, h, ↓reduceIte]

/-- Scalar matrix form of `U_a` when `n = 1`. -/
noncomputable def scalarEvolutionMatrix (G : QuantumCFG T N 1) (a : T) :
    Matrix (RowIndex G) (ColIndex G a) ℂ :=
  fun i j ↦ (G.evolutionMatrix a i j).ofLp 0

/-- Entrywise evaluation of `scalarEvolutionMatrix`. -/
theorem scalarEvolutionMatrix_apply (G : QuantumCFG T N 1) (a : T)
    (i : RowIndex G) (j : ColIndex G a) :
    G.scalarEvolutionMatrix a i j = (G.evolutionMatrix a i j).ofLp 0 := by rfl

/-- Leftmost-derivation variant of the evolution matrix `U_a`. -/
noncomputable def leftmostEvolutionMatrix (G : QuantumCFG T N n) (a : T)
    (i : RowIndex G) (j : LeftmostColIndex G a) : EuclideanSpace ℂ (Fin n) := by
  classical
  exact if LeftmostRewrites j.rule i.form j.form then G.amp j.rule else 0

/-- Evaluation of `leftmostEvolutionMatrix` when the leftmost rewrite holds. -/
theorem leftmostEvolutionMatrix_of_rewrites (G : QuantumCFG T N n) (a : T)
    (i : RowIndex G) (j : LeftmostColIndex G a) (h : LeftmostRewrites j.rule i.form j.form) :
    G.leftmostEvolutionMatrix a i j = G.amp j.rule := by
  classical
  simp only [leftmostEvolutionMatrix, h, ↓reduceIte]

/-- Evaluation of `leftmostEvolutionMatrix` when the leftmost rewrite does not hold. -/
theorem leftmostEvolutionMatrix_of_not_rewrites (G : QuantumCFG T N n) (a : T)
    (i : RowIndex G) (j : LeftmostColIndex G a) (h : ¬ LeftmostRewrites j.rule i.form j.form) :
    G.leftmostEvolutionMatrix a i j = 0 := by
  classical
  simp only [leftmostEvolutionMatrix, h, ↓reduceIte]

/-- Unitarity of the evolution matrix `U_a`: both rows (`U_a U_a^* = I`) and columns
(`U_a^* U_a = I`) form orthonormal systems (Definitions 5–7, `main.tex:152-158, 204-209`).
In `FiniteSupport.lean`, every row and column is proved to have finite support, so both `tsum`s
are genuinely finite sums; when `n = 1` and the index sets are finite, this coincides with
`Matrix.unitaryGroup`. -/
structure IsUnitaryEvolution (G : QuantumCFG T N n) (a : T) : Prop where
  /-- Every row of `U_a` has unit norm (`(U_a U_a^*)_{i,i} = 1`). -/
  row_norm : ∀ i : RowIndex G,
    ∑' j : ColIndex G a, inner ℂ (G.evolutionMatrix a i j) (G.evolutionMatrix a i j) = (1 : ℂ)
  /-- Distinct rows of `U_a` are orthogonal (`(U_a U_a^*)_{i₁,i₂} = 0`). -/
  row_orth : ∀ i₁ i₂ : RowIndex G, i₁ ≠ i₂ →
    ∑' j : ColIndex G a, inner ℂ (G.evolutionMatrix a i₂ j) (G.evolutionMatrix a i₁ j) = (0 : ℂ)
  /-- Every column of `U_a` has unit norm (`(U_a^* U_a)_{j,j} = 1`). -/
  col_norm : ∀ j : ColIndex G a,
    ∑' i : RowIndex G, inner ℂ (G.evolutionMatrix a i j) (G.evolutionMatrix a i j) = (1 : ℂ)
  /-- Distinct columns of `U_a` are orthogonal (`(U_a^* U_a)_{j₁,j₂} = 0`). -/
  col_orth : ∀ j₁ j₂ : ColIndex G a, j₁ ≠ j₂ →
    ∑' i : RowIndex G, inner ℂ (G.evolutionMatrix a i j₁) (G.evolutionMatrix a i j₂) = (0 : ℂ)

/-- Leftmost-derivation variant of unitarity of `U_a`. -/
structure IsUnitaryLeftmostEvolution (G : QuantumCFG T N n) (a : T) : Prop where
  /-- Every row of leftmost `U_a` has unit norm. -/
  row_norm : ∀ i : RowIndex G,
    ∑' j : LeftmostColIndex G a,
      inner ℂ (G.leftmostEvolutionMatrix a i j) (G.leftmostEvolutionMatrix a i j) = (1 : ℂ)
  /-- Distinct rows of leftmost `U_a` are orthogonal. -/
  row_orth : ∀ i₁ i₂ : RowIndex G, i₁ ≠ i₂ →
    ∑' j : LeftmostColIndex G a,
      inner ℂ (G.leftmostEvolutionMatrix a i₂ j) (G.leftmostEvolutionMatrix a i₁ j) = (0 : ℂ)
  /-- Every column of leftmost `U_a` has unit norm. -/
  col_norm : ∀ j : LeftmostColIndex G a,
    ∑' i : RowIndex G,
      inner ℂ (G.leftmostEvolutionMatrix a i j) (G.leftmostEvolutionMatrix a i j) = (1 : ℂ)
  /-- Distinct columns of leftmost `U_a` are orthogonal. -/
  col_orth : ∀ j₁ j₂ : LeftmostColIndex G a, j₁ ≠ j₂ →
    ∑' i : RowIndex G,
      inner ℂ (G.leftmostEvolutionMatrix a i j₁) (G.leftmostEvolutionMatrix a i j₂) = (0 : ℂ)

/-- A quantum context-free grammar is unitary iff each evolution matrix `U_a` (`a ∈ T`) is unitary
(Definition 7, `main.tex:207-209`). -/
def IsUnitary (G : QuantumCFG T N n) : Prop :=
  ∀ a : T, G.IsUnitaryEvolution a

/-- Characterization of `QuantumCFG.IsUnitary`. -/
theorem isUnitary_iff (G : QuantumCFG T N n) :
    G.IsUnitary ↔ ∀ a : T, G.IsUnitaryEvolution a := by rfl

/-- Leftmost-derivation variant of Definition 7 (`main.tex:207-209`). -/
def IsUnitaryLeftmost (G : QuantumCFG T N n) : Prop :=
  ∀ a : T, G.IsUnitaryLeftmostEvolution a

/-- Characterization of `QuantumCFG.IsUnitaryLeftmost`. -/
theorem isUnitaryLeftmost_iff (G : QuantumCFG T N n) :
    G.IsUnitaryLeftmost ↔ ∀ a : T, G.IsUnitaryLeftmostEvolution a := by rfl

/-! ### Well-Formedness Conditions (1), (2a), and (2b) (`main.tex:218-234`) -/

/-- Well-formedness Condition (1) (`\label{C1}`, `main.tex:222-223`), Row vector norm condition:
for every nonterminal `A`, `∑_{β ∈ R(A)} |c(A, β)|² = 1`. -/
def SatisfiesRowNorm (G : QuantumCFG T N n) : Prop :=
  ∀ A : N,
    ∑' r : { r : ContextFreeRule T N // r ∈ G.rules ∧ r.input = A }, ‖G.amp r.1‖ ^ 2 = 1

/-- Finite-sum characterization of Condition (1) (`\label{C1}`, `main.tex:222-223`). -/
theorem satisfiesRowNorm_iff (G : QuantumCFG T N n) [DecidableEq N] :
    G.SatisfiesRowNorm ↔ ∀ A : N, ∑ r ∈ G.rules with r.input = A, ‖G.amp r‖ ^ 2 = 1 := by
  refine forall_congr' fun A ↦ ?_
  let s : Finset (ContextFreeRule T N) := G.rules.filter fun r ↦ r.input = A
  let e : { r : ContextFreeRule T N // r ∈ G.rules ∧ r.input = A } ≃ s :=
    { toFun := fun r ↦ ⟨r.1, Finset.mem_filter.mpr r.2⟩
      invFun := fun r ↦ ⟨r.1, Finset.mem_filter.mp r.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htsum :
      (∑' r : { r : ContextFreeRule T N // r ∈ G.rules ∧ r.input = A }, ‖G.amp r.1‖ ^ 2) =
        ∑ r ∈ s, ‖G.amp r‖ ^ 2 := by
    have h1 := Equiv.tsum_eq e (fun r : s ↦ ‖G.amp r.1‖ ^ 2)
    change (∑' r : { r : ContextFreeRule T N // r ∈ G.rules ∧ r.input = A }, ‖G.amp r.1‖ ^ 2) =
      ∑' r : s, ‖G.amp r.1‖ ^ 2 at h1
    rw [h1, tsum_fintype, Finset.sum_coe_sort s (fun r ↦ ‖G.amp r‖ ^ 2)]
  rw [htsum]

/-- `R(A)`-indexed characterization of Condition (1) matching `∑_{β ∈ R(A)} |c(A, β)|² = 1`
literally (`main.tex:223`). -/
theorem satisfiesRowNorm_iff_ruleOutputs (G : QuantumCFG T N n) [DecidableEq T] [DecidableEq N] :
    G.SatisfiesRowNorm ↔
      ∀ A : N, ∑ β ∈ G.ruleOutputs A, ‖G.amp ⟨A, β⟩‖ ^ 2 = 1 := by
  rw [satisfiesRowNorm_iff]
  refine forall_congr' fun A ↦ ?_
  have hinj :
      Set.InjOn ContextFreeRule.output
        ((G.rules.filter fun r ↦ r.input = A : Finset (ContextFreeRule T N)) :
          Set (ContextFreeRule T N)) := by
    intro r₁ hr₁ r₂ hr₂ h
    simp only [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
    exact ContextFreeRule.ext (hr₁.2.trans hr₂.2.symm) h
  have hsum :
      ∑ β ∈ G.ruleOutputs A, ‖G.amp ⟨A, β⟩‖ ^ 2 =
        ∑ r ∈ G.rules with r.input = A, ‖G.amp r‖ ^ 2 := by
    rw [ruleOutputs, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    rcases r with ⟨A', β'⟩
    rcases hr with ⟨_, hA'⟩
    simp only at hA'
    subst hA'
    rfl
  rw [hsum]

/-- Strongest (global pairwise) form of Separability Condition (2a) (`\label{C2}`,
`main.tex:227-228`): any two distinct rules `r₁ ≠ r₂` in `G.rules` have orthogonal amplitude
vectors. -/
def SatisfiesStrongSeparabilityA (G : QuantumCFG T N n) : Prop :=
  ∀ r₁ ∈ G.rules, ∀ r₂ ∈ G.rules, r₁ ≠ r₂ → AreOrthogonal (G.amp r₁) (G.amp r₂)

/-- Characterization of `QuantumCFG.SatisfiesStrongSeparabilityA`. -/
theorem satisfiesStrongSeparabilityA_iff (G : QuantumCFG T N n) :
    G.SatisfiesStrongSeparabilityA ↔
      ∀ r₁ ∈ G.rules, ∀ r₂ ∈ G.rules, r₁ ≠ r₂ → AreOrthogonal (G.amp r₁) (G.amp r₂) := by rfl

/-- Standard pairwise form of Separability Condition (2a) (`\label{C2}`, `main.tex:227-228, 240`):
whenever two distinct rules `r₁ ≠ r₂` in `G.rules` derive the same sentential form `w` in one step
from generated sentential forms `s₁, s₂`, their amplitude vectors are orthogonal. -/
def SatisfiesSeparabilityA (G : QuantumCFG T N n) : Prop :=
  ∀ (w s₁ s₂ : List (Symbol T N)) (r₁ r₂ : ContextFreeRule T N),
    G.Generates s₁ → G.Generates s₂ → r₁ ∈ G.rules → r₂ ∈ G.rules → r₁ ≠ r₂ →
    r₁.Rewrites s₁ w → r₂.Rewrites s₂ w → AreOrthogonal (G.amp r₁) (G.amp r₂)

/-- Characterization of `QuantumCFG.SatisfiesSeparabilityA`. -/
theorem satisfiesSeparabilityA_iff (G : QuantumCFG T N n) :
    G.SatisfiesSeparabilityA ↔
      ∀ (w s₁ s₂ : List (Symbol T N)) (r₁ r₂ : ContextFreeRule T N),
        G.Generates s₁ → G.Generates s₂ → r₁ ∈ G.rules → r₂ ∈ G.rules → r₁ ≠ r₂ →
        r₁.Rewrites s₁ w → r₂.Rewrites s₂ w → AreOrthogonal (G.amp r₁) (G.amp r₂) := by rfl

/-- Leftmost-derivation variant of Separability Condition (2a) (`\label{C2}`, `main.tex:227-228`):
whenever two distinct rules `r₁ ≠ r₂` leftmost-derive the same sentential form `w` from generated
sentential forms `s₁, s₂`, their amplitude vectors are orthogonal. -/
def SatisfiesLeftmostSeparabilityA (G : QuantumCFG T N n) : Prop :=
  ∀ (w s₁ s₂ : List (Symbol T N)) (r₁ r₂ : ContextFreeRule T N),
    G.Generates s₁ → G.Generates s₂ → r₁ ∈ G.rules → r₂ ∈ G.rules → r₁ ≠ r₂ →
    LeftmostRewrites r₁ s₁ w → LeftmostRewrites r₂ s₂ w → AreOrthogonal (G.amp r₁) (G.amp r₂)

/-- Characterization of `QuantumCFG.SatisfiesLeftmostSeparabilityA`. -/
theorem satisfiesLeftmostSeparabilityA_iff (G : QuantumCFG T N n) :
    G.SatisfiesLeftmostSeparabilityA ↔
      ∀ (w s₁ s₂ : List (Symbol T N)) (r₁ r₂ : ContextFreeRule T N),
        G.Generates s₁ → G.Generates s₂ → r₁ ∈ G.rules → r₂ ∈ G.rules → r₁ ≠ r₂ →
        LeftmostRewrites r₁ s₁ w → LeftmostRewrites r₂ s₂ w →
        AreOrthogonal (G.amp r₁) (G.amp r₂) := by rfl

/-- Weakest (sum-over-colliding-distinct-rules) form of Separability Condition (2a)
(`\label{C2}`, `main.tex:227-228`): for every generated sentential form `w`, the sum of
`⟨c(r₁), c(r₂)⟩` over all distinct pairs `(r₁, r₂)` of rules that leftmost-derive `w` from
generated sentential forms vanishes. -/
def SatisfiesSumSeparabilityA (G : QuantumCFG T N n) : Prop :=
  ∀ w : List (Symbol T N),
    ∑' p : { p : ContextFreeRule T N × ContextFreeRule T N //
        p.1 ∈ G.rules ∧ p.2 ∈ G.rules ∧ p.1 ≠ p.2 ∧
        (∃ s₁, G.Generates s₁ ∧ LeftmostRewrites p.1 s₁ w) ∧
        (∃ s₂, G.Generates s₂ ∧ LeftmostRewrites p.2 s₂ w) },
      inner ℂ (G.amp p.1.1) (G.amp p.1.2) = 0

/-- Characterization of `QuantumCFG.SatisfiesSumSeparabilityA`. -/
theorem satisfiesSumSeparabilityA_iff (G : QuantumCFG T N n) :
    G.SatisfiesSumSeparabilityA ↔
      ∀ w : List (Symbol T N),
        ∑' p : { p : ContextFreeRule T N × ContextFreeRule T N //
            p.1 ∈ G.rules ∧ p.2 ∈ G.rules ∧ p.1 ≠ p.2 ∧
            (∃ s₁, G.Generates s₁ ∧ LeftmostRewrites p.1 s₁ w) ∧
            (∃ s₂, G.Generates s₂ ∧ LeftmostRewrites p.2 s₂ w) },
          inner ℂ (G.amp p.1.1) (G.amp p.1.2) = 0 := by rfl

/-- Pairwise form of Separability Condition (2b) (`\label{C3}`, `main.tex:230-232`): for each
nonterminal `A`, any two productions `A → β₁` and `A → β₂` of distinct lengths `|β₁| ≠ |β₂|`
have orthogonal amplitude vectors. -/
def SatisfiesPairwiseSeparabilityB (G : QuantumCFG T N n) : Prop :=
  ∀ (A : N) (r₁ r₂ : ContextFreeRule T N),
    r₁ ∈ G.rules → r₂ ∈ G.rules → r₁.input = A → r₂.input = A →
    r₁.output.length ≠ r₂.output.length → AreOrthogonal (G.amp r₁) (G.amp r₂)

/-- Characterization of `QuantumCFG.SatisfiesPairwiseSeparabilityB`. -/
theorem satisfiesPairwiseSeparabilityB_iff (G : QuantumCFG T N n) :
    G.SatisfiesPairwiseSeparabilityB ↔
      ∀ (A : N) (r₁ r₂ : ContextFreeRule T N),
        r₁ ∈ G.rules → r₂ ∈ G.rules → r₁.input = A → r₂.input = A →
        r₁.output.length ≠ r₂.output.length → AreOrthogonal (G.amp r₁) (G.amp r₂) := by rfl

/-- Literal sum form of Separability Condition (2b) (`\label{C3}`, `main.tex:230-232`): for each
nonterminal `A`, `∑_{|β₁| ≠ |β₂|} ⟨c(A, β₁), c(A, β₂)⟩ = 0`. -/
def SatisfiesSumSeparabilityB (G : QuantumCFG T N n) : Prop :=
  ∀ A : N,
    ∑' p : { p : ContextFreeRule T N × ContextFreeRule T N //
        p.1 ∈ G.rules ∧ p.2 ∈ G.rules ∧ p.1.input = A ∧ p.2.input = A ∧
        p.1.output.length ≠ p.2.output.length },
      inner ℂ (G.amp p.1.1) (G.amp p.1.2) = 0

/-- Characterization of `QuantumCFG.SatisfiesSumSeparabilityB`. -/
theorem satisfiesSumSeparabilityB_iff (G : QuantumCFG T N n) :
    G.SatisfiesSumSeparabilityB ↔
      ∀ A : N,
        ∑' p : { p : ContextFreeRule T N × ContextFreeRule T N //
            p.1 ∈ G.rules ∧ p.2 ∈ G.rules ∧ p.1.input = A ∧ p.2.input = A ∧
            p.1.output.length ≠ p.2.output.length },
          inner ℂ (G.amp p.1.1) (G.amp p.1.2) = 0 := by rfl

/-- Combined well-formedness criteria (1), (2a), and (2b) (`main.tex:218-234`). -/
structure SatisfiesWellFormedness (G : QuantumCFG T N n) : Prop where
  /-- Condition (1). -/
  rowNorm : G.SatisfiesRowNorm
  /-- Condition (2a). -/
  sepA : G.SatisfiesSeparabilityA
  /-- Condition (2b). -/
  sepB : G.SatisfiesPairwiseSeparabilityB

/-- Strongest combined well-formedness criteria (implies every weaker variant). -/
structure SatisfiesStrongWellFormedness (G : QuantumCFG T N n) : Prop where
  /-- Condition (1). -/
  rowNorm : G.SatisfiesRowNorm
  /-- Strongest global pairwise Condition (2a). -/
  sepA : G.SatisfiesStrongSeparabilityA
  /-- Condition (2b). -/
  sepB : G.SatisfiesPairwiseSeparabilityB

/-- Weakest (sum-form) combined well-formedness criteria (implied by every stronger variant). -/
structure SatisfiesWeakWellFormedness (G : QuantumCFG T N n) : Prop where
  /-- Condition (1). -/
  rowNorm : G.SatisfiesRowNorm
  /-- Sum-form Condition (2a). -/
  sepA : G.SatisfiesSumSeparabilityA
  /-- Sum-form Condition (2b). -/
  sepB : G.SatisfiesSumSeparabilityB

/-- Implication: strong (2a) implies reachable pairwise (2a). -/
theorem SatisfiesStrongSeparabilityA.toSeparabilityA {G : QuantumCFG T N n}
    (h : G.SatisfiesStrongSeparabilityA) : G.SatisfiesSeparabilityA :=
  fun _ _ _ r₁ r₂ _ _ hr₁ hr₂ hne _ _ ↦ h r₁ hr₁ r₂ hr₂ hne

/-- Implication: reachable pairwise (2a) implies leftmost pairwise (2a). -/
theorem SatisfiesSeparabilityA.toLeftmostSeparabilityA {G : QuantumCFG T N n}
    (h : G.SatisfiesSeparabilityA) : G.SatisfiesLeftmostSeparabilityA :=
  fun w s₁ s₂ r₁ r₂ hs₁ hs₂ hr₁ hr₂ hne hw₁ hw₂ ↦
    h w s₁ s₂ r₁ r₂ hs₁ hs₂ hr₁ hr₂ hne hw₁.toRewrites hw₂.toRewrites

/-- Implication: leftmost pairwise (2a) implies sum-form (2a). -/
theorem SatisfiesLeftmostSeparabilityA.toSumSeparabilityA {G : QuantumCFG T N n}
    (h : G.SatisfiesLeftmostSeparabilityA) : G.SatisfiesSumSeparabilityA := by
  intro w
  have hz : (fun p : { p : ContextFreeRule T N × ContextFreeRule T N //
      p.1 ∈ G.rules ∧ p.2 ∈ G.rules ∧ p.1 ≠ p.2 ∧
      (∃ s₁, G.Generates s₁ ∧ LeftmostRewrites p.1 s₁ w) ∧
      (∃ s₂, G.Generates s₂ ∧ LeftmostRewrites p.2 s₂ w) } ↦
      inner ℂ (G.amp p.1.1) (G.amp p.1.2)) = fun _ ↦ 0 := by
    funext p
    rcases p.2 with ⟨hr₁, hr₂, hne, ⟨s₁, hs₁, hw₁⟩, ⟨s₂, hs₂, hw₂⟩⟩
    exact h w s₁ s₂ p.1.1 p.1.2 hs₁ hs₂ hr₁ hr₂ hne hw₁ hw₂
  rw [hz, tsum_zero]

/-- Implication: pairwise (2b) implies literal sum-form (2b). -/
theorem SatisfiesPairwiseSeparabilityB.toSumSeparabilityB {G : QuantumCFG T N n}
    (h : G.SatisfiesPairwiseSeparabilityB) : G.SatisfiesSumSeparabilityB := by
  intro A
  have hz : (fun p : { p : ContextFreeRule T N × ContextFreeRule T N //
      p.1 ∈ G.rules ∧ p.2 ∈ G.rules ∧ p.1.input = A ∧ p.2.input = A ∧
      p.1.output.length ≠ p.2.output.length } ↦
      inner ℂ (G.amp p.1.1) (G.amp p.1.2)) = fun _ ↦ 0 := by
    funext p
    rcases p.2 with ⟨hr₁, hr₂, hi₁, hi₂, hlen⟩
    exact h A p.1.1 p.1.2 hr₁ hr₂ hi₁ hi₂ hlen
  rw [hz, tsum_zero]

/-- Implication: strong well-formedness implies standard well-formedness. -/
theorem SatisfiesStrongWellFormedness.toWellFormedness {G : QuantumCFG T N n}
    (h : G.SatisfiesStrongWellFormedness) : G.SatisfiesWellFormedness :=
  ⟨h.rowNorm, h.sepA.toSeparabilityA, h.sepB⟩

/-- Implication: standard well-formedness implies weak (sum-form) well-formedness. -/
theorem SatisfiesWellFormedness.toWeakWellFormedness {G : QuantumCFG T N n}
    (h : G.SatisfiesWellFormedness) : G.SatisfiesWeakWellFormedness :=
  ⟨h.rowNorm, h.sepA.toLeftmostSeparabilityA.toSumSeparabilityA, h.sepB.toSumSeparabilityB⟩

/-- Standing non-degeneracy conditions for QCFGs: positive dimensionality, nonempty terminal
alphabet where every terminal appears in a generated word, every nonterminal is reachable from
`G.initial` and productive, no epsilon-productions, nonempty language, and finitely many
generated sentential forms. -/
structure IsNonDegenerate (G : QuantumCFG T N n) : Prop where
  /-- Positive amplitude dimensionality `n > 0`. -/
  dim_pos : 0 < n
  /-- Nonempty terminal alphabet `T`. -/
  nonempty_term : Nonempty T
  /-- Every terminal appears in at least one generated terminal word. -/
  term_used : ∀ a : T, ∃ w : List T, w ∈ G.language ∧ a ∈ w
  /-- Every nonterminal is reachable from the initial nonterminal. -/
  nt_reachable : ∀ A : N, ∃ s : List (Symbol T N), G.Generates s ∧ Symbol.nonterminal A ∈ s
  /-- Every nonterminal derives at least one terminal word. -/
  nt_productive : ∀ A : N, ∃ w : List T, G.Derives [Symbol.nonterminal A] (w.map Symbol.terminal)
  /-- No epsilon-productions (`β ≠ ε`). -/
  no_epsilon : ∀ r ∈ G.rules, r.output ≠ []
  /-- The generated language is nonempty. -/
  nonempty_lang : ∃ w : List T, w ∈ G.language
  /-- The set of generated sentential forms is finite. -/
  finite_sentential : { s : List (Symbol T N) | G.Generates s }.Finite

end QuantumCFG

end Papers.arxiv_2505_13937
