module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04233.Centipedes

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Tick Graphs and Path-Union Factorization

Formalizes Section 5.3 (`\label{tick}`) of `arXiv:2504.04233` under standard Lean axioms:

- **Tick graphs (`tickGraph`)**: for `3 ≤ n` and `α : Composition n`, starting from
  `SimpleGraph.cycleGraph n` (1-based spine $v_1, \dots, v_n$, 0-based `0, ..., n - 1`) and
  attaching four leaves to spine vertex $v_d$ (0-based `d - 1`) for each
  $d \in D(\alpha) \cup \{n\}$.
- **Leaf reduction to centipedes**: applying leaf reduction at $v_n$ (`n - 1`) yields
  $F_{\mathrm{TICK}_\alpha}(x) = F_{P_3}(x) \cdot F_{\mathrm{CEN}_\alpha}(x)$.
- **Theorem `\label{Tick Polynomial}`**: $F_{\mathrm{TICK}_\alpha}(x)$ equals the flood
  polynomial of a disjoint union of $2\ell(\alpha)$ path graphs
  $(F_{P_3}(x))^{\ell(\alpha)} \prod_{j=1}^{\ell(\alpha)} F_{P_{\alpha_j + 1}}(x)$.
- **Corollaries**: partition invariance ($\alpha, \beta \sim \lambda$), the Fibonacci-product
  cardinality formula
  $|\mathcal{F}(\mathrm{TICK}_\alpha)| = f_3^{\ell(\alpha)} \prod_j f_{\alpha_j + 1}$, and
  $F_{\mathrm{TICK}_\alpha}(x) = F_{P_3}(x) \cdot F_{\mathrm{CEN}_\beta}(x)$.

## Main declarations

- `Papers.«arxiv-2504.04233».tickLeafFinset`, `tickGraph`, `card_tickGraph`,
  `floodPolynomial_tickGraph_eq_pathGraph_three_mul_centipedeGraph_self`, `tickPathLen`,
  `floodPolynomial_tickGraph`, `floodPolynomial_tickGraph_eq_sigmaGraph`,
  `floodPolynomial_tickGraph_eq_of_compHasPartition`, `card_floodFinsets_tickGraph`,
  `floodPolynomial_tickGraph_eq_pathGraph_three_mul_centipedeGraph`.

## Source correspondence

Formalizes Section 5.3 (`\label{tick}`, `\label{Tick Polynomial}` and its three corollaries) of
`arXiv:2504.04233` (`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open SimpleGraph

section TickGraph

/-- The 1-based set $D(\alpha) \cup \{n\}$ of spine indices carrying four leaves in
`tickGraph α`. -/
def tickLeafFinset {n : ℕ} (α : Composition n) : Finset ℕ :=
  insert n (compDescentFinset α)

lemma tickLeafFinset_def {n : ℕ} (α : Composition n) :
    tickLeafFinset α = insert n (compDescentFinset α) := rfl

@[simp, grind =] lemma mem_tickLeafFinset {n : ℕ} {α : Composition n} {d : ℕ} :
    d ∈ tickLeafFinset α ↔ d = n ∨ d ∈ compDescentFinset α := Finset.mem_insert

lemma tickLeafFinset_subset_Icc {n : ℕ} (hn : 1 ≤ n) (α : Composition n) :
    tickLeafFinset α ⊆ Finset.Icc 1 n := by
  intro d hd
  rcases mem_tickLeafFinset.mp hd with rfl | hd'
  · exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  · have hb := Finset.mem_Icc.mp (compDescentFinset_subset_Icc α hd')
    exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩

theorem card_tickLeafFinset {n : ℕ} (hn : 1 ≤ n) (α : Composition n) :
    (tickLeafFinset α).card = α.length := by
  have hnot : n ∉ compDescentFinset α := fun h ↦ by
    have := Finset.mem_Icc.mp (compDescentFinset_subset_Icc α h)
    omega
  rw [tickLeafFinset_def, Finset.card_insert_of_notMem hnot, card_compDescentFinset hn α]

/-- The tick graph $\mathrm{TICK}_\alpha$ associated with `α : Composition n`: cycle vertices
`Fin n` (`cycleGraph n`, with $v_d$ at index `d - 1`) together with four leaves attached to
$v_d$ for each `d ∈ tickLeafFinset α`. -/
def tickGraph {n : ℕ} (α : Composition n) :
    SimpleGraph (Fin n ⊕ (tickLeafFinset α × Fin 4)) where
  Adj u v := match u, v with
    | .inl i, .inl j => (cycleGraph n).Adj i j
    | .inl i, .inr (d, _) => (i : ℕ) + 1 = d.1
    | .inr (d, _), .inl j => (j : ℕ) + 1 = d.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | ⟨d, r⟩) (j | ⟨d', r'⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | ⟨d, r⟩) h
    · exact (cycleGraph n).loopless.irrefl i h
    · exact h⟩

lemma tickGraph_def {n : ℕ} (α : Composition n) :
    (tickGraph α).Adj = fun u v ↦ match u, v with
      | .inl i, .inl j => (cycleGraph n).Adj i j
      | .inl i, .inr (d, _) => (i : ℕ) + 1 = d.1
      | .inr (d, _), .inl j => (j : ℕ) + 1 = d.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma tickGraph_adj_inl_inl {n : ℕ} {α : Composition n} {i j : Fin n} :
    (tickGraph α).Adj (.inl i) (.inl j) ↔ (cycleGraph n).Adj i j := Iff.rfl

@[simp, grind =] lemma tickGraph_adj_inl_inr {n : ℕ} {α : Composition n} {i : Fin n}
    {x : tickLeafFinset α × Fin 4} :
    (tickGraph α).Adj (.inl i) (.inr x) ↔ (i : ℕ) + 1 = x.1.1 := Iff.rfl

@[simp, grind =] lemma tickGraph_adj_inr_inl {n : ℕ} {α : Composition n}
    {x : tickLeafFinset α × Fin 4} {j : Fin n} :
    (tickGraph α).Adj (.inr x) (.inl j) ↔ (j : ℕ) + 1 = x.1.1 := Iff.rfl

@[simp] lemma tickGraph_adj_inr_inr {n : ℕ} {α : Composition n}
    {x y : tickLeafFinset α × Fin 4} :
    ¬ (tickGraph α).Adj (.inr x) (.inr y) := id

/- Global `DecidableRel` instance on `(tickGraph α).Adj` is safe because it is keyed on the
project constant `tickGraph`. -/
/-- Adjacency in `tickGraph α` is decidable. -/
instance instDecidableRelTickGraphAdj {n : ℕ} (α : Composition n) :
    DecidableRel (tickGraph α).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph n).Adj i j))
  | .inl i, .inr x => inferInstanceAs (Decidable ((i : ℕ) + 1 = x.1.1))
  | .inr x, .inl j => inferInstanceAs (Decidable ((j : ℕ) + 1 = x.1.1))
  | .inr _, .inr _ => instDecidableFalse

/-- Vertex count of `tickGraph α` (`1 ≤ n`): `n + 4 * α.length`. -/
theorem card_tickGraph {n : ℕ} (hn : 1 ≤ n) (α : Composition n) :
    Fintype.card (Fin n ⊕ (tickLeafFinset α × Fin 4)) = n + 4 * α.length := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    card_tickLeafFinset hn α, Nat.mul_comm]

lemma isLeaf_tickGraph_inr {n : ℕ} (hn : 1 ≤ n) (α : Composition n)
    (x : tickLeafFinset α × Fin 4) : (tickGraph α).IsLeaf (.inr x) := by
  have hd := Finset.mem_Icc.mp (tickLeafFinset_subset_Icc hn α x.1.2)
  refine ⟨.inl ⟨x.1.1 - 1, by omega⟩, by simp only [tickGraph_adj_inr_inl]; omega, fun w hw ↦ ?_⟩
  rcases w with j | y
  · simp only [tickGraph_adj_inr_inl] at hw
    exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  · exact False.elim (tickGraph_adj_inr_inr hw)

private lemma cycleGraph_adj_iff_of_lt_sub_one {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (hi : (i : ℕ) < n - 1) (hj : (j : ℕ) < n - 1) :
    (cycleGraph n).Adj i j ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
  have : NeZero n := ⟨by omega⟩
  have h1v : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · left; rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
    · right; rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
  · rintro (h | h)
    · have hj_eq : j = i + 1 := Fin.ext (by
        rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]; exact h.symm)
      rw [hj_eq]
      exact TauCeti.cycleGraph_adj_add_one hn i
    · have hi_eq : i = j + 1 := Fin.ext (by
        rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]; exact h.symm)
      rw [hi_eq]
      exact (TauCeti.cycleGraph_adj_add_one hn j).symm

private noncomputable def tickLeafReductionIso {n : ℕ} (hn : 3 ≤ n) (α : Composition n) :
    let dₙ : tickLeafFinset α := ⟨n, Finset.mem_insert_self _ _⟩
    let v : Fin n ⊕ (tickLeafFinset α × Fin 4) := .inl ⟨n - 1, by omega⟩
    let l : Fin 2 → Fin n ⊕ (tickLeafFinset α × Fin 4) := ![.inr (dₙ, 0), .inr (dₙ, 1)]
    let g : Fin 2 → Fin n ⊕ (tickLeafFinset α × Fin 4) :=
      ![.inl ⟨0, by omega⟩, .inl ⟨n - 2, by omega⟩]
    let lp : Fin 2 → Fin n ⊕ (tickLeafFinset α × Fin 4) := ![.inr (dₙ, 2), .inr (dₙ, 3)]
    leafReducedGraph (tickGraph α) v l g lp ≃g centipedeGraph α := by
  classical
  intro dₙ v l g lp
  let V := Fin n ⊕ (tickLeafFinset α × Fin 4)
  let V' := {x : V // x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1}
  let W := Fin (n + 1) ⊕ (compDescentFinset α × Fin 4)
  let toFun : V' → W := fun ⟨x, hx⟩ ↦
    match x with
    | .inl i => .inl ⟨i.1 + 1, by omega⟩
    | .inr (d, r) =>
      if hd : d.1 = n then
        if r = 0 then .inl ⟨0, Nat.succ_pos _⟩
        else .inl ⟨n, Nat.lt_succ_self n⟩
      else .inr (⟨d.1, (mem_tickLeafFinset.mp d.2).resolve_left hd⟩, r)
  let invFun : W → V' := fun y ↦
    match y with
    | .inl j =>
      if hj0 : (j : ℕ) = 0 then
        ⟨.inr (dₙ, 0), by
          refine ⟨by simp [v], fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
            have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => (p.2 : ℕ))
              heq <;>
            dsimp [lp] at hv <;> omega⟩
      else if hjn : (j : ℕ) = n then
        ⟨.inr (dₙ, 1), by
          refine ⟨by simp [v], fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
            have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => (p.2 : ℕ))
              heq <;>
            dsimp [lp] at hv <;> omega⟩
      else
        ⟨.inl ⟨j.1 - 1, by omega⟩, by
          refine ⟨fun heq ↦ ?_, by simp [lp], by simp [lp]⟩
          have hv := congrArg (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) heq
          dsimp [v] at hv; omega⟩
    | .inr (d, r) =>
      ⟨.inr (⟨d.1, Finset.mem_insert_of_mem d.2⟩, r), by
        have hd_lt := (Finset.mem_Icc.mp (compDescentFinset_subset_Icc α d.2)).2
        refine ⟨by simp [v], ?_, ?_⟩ <;> intro heq <;>
          have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) heq <;>
          dsimp [lp, dₙ] at hv <;> omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨x, hxv, hx0, hx1⟩
    rcases x with i | ⟨d, r⟩
    · have hine : (i : ℕ) ≠ n - 1 := fun hval ↦ hxv (congrArg Sum.inl (Fin.ext hval))
      dsimp only [toFun, invFun]
      have hne0 : i.1 + 1 ≠ 0 := by omega
      have hnen : i.1 + 1 ≠ n := by omega
      simp only [hne0, hnen, ↓reduceDIte]
      exact Subtype.ext (congrArg Sum.inl (Fin.ext rfl))
    · dsimp only [toFun]
      split_ifs with hd hr
      · subst hr
        simp only [invFun, ↓reduceDIte]
        exact Subtype.ext (congrArg Sum.inr (Prod.ext (Subtype.ext hd.symm) rfl))
      · have hd_eq : d = dₙ := Subtype.ext hd
        subst hd_eq
        have hr1 : r = 1 := by
          fin_cases r
          · exact absurd rfl hr
          · rfl
          · exact absurd rfl hx0
          · exact absurd rfl hx1
        subst hr1
        simp only [invFun, ↓reduceDIte]
        have hnz : n ≠ 0 := by omega
        simp only [hnz, ↓reduceDIte]
      · simp only [invFun]
  have hright : Function.RightInverse invFun toFun := by
    rintro (j | ⟨d, r⟩)
    · dsimp only [invFun]
      split_ifs with hj0 hjn
      · simp only [toFun, dₙ, ↓reduceDIte, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext hj0.symm)
      · simp only [toFun, dₙ, ↓reduceDIte, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext hjn.symm)
      · simp only [toFun]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hd_lt := (Finset.mem_Icc.mp (compDescentFinset_subset_Icc α d.2)).2
      have hne : d.1 ≠ n := by omega
      simp only [invFun, toFun, hne, ↓reduceDIte]
  let toAdj := fun a b : V' ↦ (centipedeGraph α).Adj (toFun a) (toFun b)
  have hto_inl : ∀ (i : Fin n) (hxi),
      toFun ⟨.inl i, hxi⟩ = .inl ⟨i.1 + 1, by omega⟩ := fun _ _ ↦ rfl
  have hto_inr_zero : ∀ hxi,
      toFun ⟨.inr (dₙ, 0), hxi⟩ = .inl ⟨0, Nat.succ_pos _⟩ := fun hxi ↦ by
    simp only [toFun, dₙ, ↓reduceDIte, ↓reduceIte]
  have hto_inr_one : ∀ hxi,
      toFun ⟨.inr (dₙ, 1), hxi⟩ = .inl ⟨n, Nat.lt_succ_self n⟩ := fun hxi ↦ by
    simp only [toFun, dₙ, ↓reduceDIte, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hto_inr_ne : ∀ (d : tickLeafFinset α) (r : Fin 4) (hxi) (hd : d.1 ≠ n),
      toFun ⟨.inr (d, r), hxi⟩ =
        .inr (⟨d.1, (mem_tickLeafFinset.mp d.2).resolve_left hd⟩, r) := fun d r hxi hd ↦ by
    simp only [toFun, hd, ↓reduceDIte]
  have hL : ∀ u v' : V,
      (∃ k : Fin 2, (u = l k ∧ v' = g k) ∨ (u = g k ∧ v' = l k)) ↔
        ((u = .inr (dₙ, 0) ∧ v' = .inl ⟨0, by omega⟩) ∨
         (u = .inl ⟨0, by omega⟩ ∧ v' = .inr (dₙ, 0))) ∨
        ((u = .inr (dₙ, 1) ∧ v' = .inl ⟨n - 2, by omega⟩) ∨
         (u = .inl ⟨n - 2, by omega⟩ ∧ v' = .inr (dₙ, 1))) := by
    intro u v'; simp only [Fin.exists_fin_two, l, g, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinl_inr : ∀ (ia : Fin n) (hxa : (.inl ia : V) ≠ v ∧ _ ∧ _)
      (db : tickLeafFinset α) (rb : Fin 4) (hxb : (.inr (db, rb) : V) ≠ v ∧ _ ∧ _),
      toAdj ⟨.inl ia, hxa⟩ ⟨.inr (db, rb), hxb⟩ ↔
        (leafReducedGraph (tickGraph α) v l g lp).Adj
          ⟨.inl ia, hxa⟩ ⟨.inr (db, rb), hxb⟩ := by
    intro ia hxa db rb hxb
    have hia_lt : (ia : ℕ) < n - 1 := by
      have hne : (ia : ℕ) ≠ n - 1 := fun heq ↦ hxa.1 (congrArg Sum.inl (Fin.ext heq))
      omega
    dsimp only [toAdj]
    by_cases hdb : db.1 = n
    · have hdbn : db = dₙ := Subtype.ext hdb
      subst hdbn
      have hrb : rb = 0 ∨ rb = 1 := by
        fin_cases rb
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hxb.2.1
        · exact absurd rfl hxb.2.2
      rcases hrb with rfl | rfl
      · rw [hto_inl ia hxa, hto_inr_zero hxb]
        simp only [centipedeGraph_adj_inl_inl, pathGraph_adj, leafReducedGraph_adj,
          tickGraph_adj_inl_inr, hL]
        constructor
        · intro hp; right; refine ⟨by simp, Or.inl (Or.inr ⟨?_, trivial⟩)⟩
          exact congrArg Sum.inl (Fin.ext (by dsimp at hp ⊢; omega))
        · rintro (had | ⟨_, (⟨h', _⟩ | ⟨hi_eq, _⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
          · dsimp [dₙ] at had; omega
          · cases h'
          · have hv := congrArg
              (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) hi_eq
            dsimp at hv ⊢; omega
          · cases h'
          · cases h'
      · rw [hto_inl ia hxa, hto_inr_one hxb]
        simp only [centipedeGraph_adj_inl_inl, pathGraph_adj, leafReducedGraph_adj,
          tickGraph_adj_inl_inr, hL]
        constructor
        · intro hp; right; refine ⟨by simp, Or.inr (Or.inr ⟨?_, trivial⟩)⟩
          exact congrArg Sum.inl (Fin.ext (by dsimp at hp ⊢; omega))
        · rintro (had | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨hi_eq, _⟩)⟩)
          · dsimp [dₙ] at had; omega
          · cases h'
          · cases h'
          · cases h'
          · have hv := congrArg
              (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) hi_eq
            dsimp at hv ⊢; omega
    · rw [hto_inl ia hxa, hto_inr_ne db rb hxb hdb]
      simp only [centipedeGraph_adj_inl_inr, leafReducedGraph_adj, tickGraph_adj_inl_inr, hL]
      constructor
      · intro heq; left; exact heq
      · rintro (heq | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
        · exact heq
        · cases h'
        · have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) h'
          dsimp [dₙ] at hv; exact absurd hv hdb
        · cases h'
        · have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) h'
          dsimp [dₙ] at hv; exact absurd hv hdb
  refine { toEquiv := { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
           map_rel_iff' := fun {a b} ↦ ?_ }
  rcases a with ⟨xa, hxa⟩; rcases b with ⟨xb, hxb⟩
  change toAdj ⟨xa, hxa⟩ ⟨xb, hxb⟩ ↔
    (leafReducedGraph (tickGraph α) v l g lp).Adj ⟨xa, hxa⟩ ⟨xb, hxb⟩
  rcases xa with ia | ⟨da, ra⟩ <;> rcases xb with ib | ⟨db, rb⟩
  · have hia_lt : (ia : ℕ) < n - 1 := by
      have hne : (ia : ℕ) ≠ n - 1 := fun heq ↦ hxa.1 (congrArg Sum.inl (Fin.ext heq))
      omega
    have hib_lt : (ib : ℕ) < n - 1 := by
      have hne : (ib : ℕ) ≠ n - 1 := fun heq ↦ hxb.1 (congrArg Sum.inl (Fin.ext heq))
      omega
    dsimp only [toAdj]
    rw [hto_inl ia hxa, hto_inl ib hxb]
    simp only [centipedeGraph_adj_inl_inl, pathGraph_adj, leafReducedGraph_adj,
      tickGraph_adj_inl_inl, cycleGraph_adj_iff_of_lt_sub_one hn hia_lt hib_lt, hL]
    constructor
    · intro hp; left; omega
    · rintro (hp | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
      · omega
      · cases h'
      · cases h'
      · cases h'
      · cases h'
  · exact hinl_inr ia hxa db rb hxb
  · rw [show toAdj ⟨.inr (da, ra), hxa⟩ ⟨.inl ib, hxb⟩ ↔
          toAdj ⟨.inl ib, hxb⟩ ⟨.inr (da, ra), hxa⟩ from SimpleGraph.adj_comm _ _ _,
      SimpleGraph.adj_comm (leafReducedGraph (tickGraph α) v l g lp)]
    exact hinl_inr ib hxb da ra hxa
  · have hleft_false : ¬ toAdj ⟨.inr (da, ra), hxa⟩ ⟨.inr (db, rb), hxb⟩ := by
      dsimp only [toAdj, toFun]
      by_cases hda : da.1 = n <;> by_cases hdb : db.1 = n
      · simp only [hda, hdb, ↓reduceDIte]
        split_ifs <;> simp [pathGraph_adj]; all_goals omega
      · have hdb_mem := (mem_tickLeafFinset.mp db.2).resolve_left hdb
        have hdb_bounds := Finset.mem_Icc.mp (compDescentFinset_subset_Icc α hdb_mem)
        simp only [hda, hdb, ↓reduceDIte]
        split_ifs <;> simp only [centipedeGraph_adj_inl_inr] <;> dsimp <;> omega
      · have hda_mem := (mem_tickLeafFinset.mp da.2).resolve_left hda
        have hda_bounds := Finset.mem_Icc.mp (compDescentFinset_subset_Icc α hda_mem)
        simp only [hda, hdb, ↓reduceDIte]
        split_ifs <;> simp only [centipedeGraph_adj_inr_inl] <;> dsimp <;> omega
      · simp only [hda, hdb, ↓reduceDIte, centipedeGraph_adj_inr_inr, not_false_eq_true]
    have hright_false : ¬ (leafReducedGraph (tickGraph α) v l g lp).Adj
        ⟨.inr (da, ra), hxa⟩ ⟨.inr (db, rb), hxb⟩ := by
      simp only [leafReducedGraph_adj, tickGraph_adj_inr_inr, hL, false_or, not_and]
      intro _ hadd
      rcases hadd with (⟨_, h'⟩ | ⟨h', _⟩) | (⟨_, h'⟩ | ⟨h', _⟩) <;> cases h'
    exact iff_of_false hleft_false hright_false

/-- Leaf-reduction identity connecting `tickGraph α` and `centipedeGraph α` (`3 ≤ n`):
$F_{\mathrm{TICK}_\alpha}(x) = F_{P_3}(x) \cdot F_{\mathrm{CEN}_\alpha}(x)$. -/
theorem floodPolynomial_tickGraph_eq_pathGraph_three_mul_centipedeGraph_self {n : ℕ} (hn : 3 ≤ n)
    (α : Composition n) :
    floodPolynomial (tickGraph α) =
      floodPolynomial (pathGraph 3) * floodPolynomial (centipedeGraph α) := by
  have : NeZero n := ⟨by omega⟩
  let dₙ : tickLeafFinset α := ⟨n, Finset.mem_insert_self _ _⟩
  let v : Fin n ⊕ (tickLeafFinset α × Fin 4) := .inl ⟨n - 1, by omega⟩
  let l : Fin 2 → Fin n ⊕ (tickLeafFinset α × Fin 4) := ![.inr (dₙ, 0), .inr (dₙ, 1)]
  let g : Fin 2 → Fin n ⊕ (tickLeafFinset α × Fin 4) :=
    ![.inl ⟨0, by omega⟩, .inl ⟨n - 2, by omega⟩]
  let lp : Fin 2 → Fin n ⊕ (tickLeafFinset α × Fin 4) := ![.inr (dₙ, 2), .inr (dₙ, 3)]
  have hred := floodPolynomial_leafReducedGraph (G := tickGraph α) (v := v) (l := l)
    (g := g) (lp := lp)
    (fun k ↦ by fin_cases k <;> simp [v, l, dₙ] <;> omega)
    (fun k ↦ by fin_cases k <;> exact isLeaf_tickGraph_inr (by omega) α _)
    (fun j ↦ by fin_cases j <;> simp [v, lp, dₙ] <;> omega)
    (fun j ↦ by fin_cases j <;> exact isLeaf_tickGraph_inr (by omega) α _)
    (fun k ↦ by
      have h1v : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      fin_cases k
      · change (cycleGraph n).Adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩
        have h0 : (⟨0, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) + 1 := Fin.ext <| by
          rw [Fin.val_add, h1v]; dsimp
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        rw [h0]; exact TauCeti.cycleGraph_adj_add_one hn _
      · change (cycleGraph n).Adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
        have hn1 : (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) + 1 := Fin.ext <| by
          rw [Fin.val_add, h1v]; dsimp
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hn1]; exact (TauCeti.cycleGraph_adj_add_one hn _).symm)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [l])
    (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd (congrArg (fun z : Fin n ⊕ (tickLeafFinset α × Fin 4) ↦
            match z with | .inl i => (i : ℕ) | .inr _ => 0) hab) (by dsimp [g]; omega))
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [lp])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [l, lp])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [l, g])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [lp, g])
    (fun w hw ↦ by
      have h1v : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rcases w with j | ⟨d, r⟩
      · simp only [mem_neighborSet, tickGraph_adj_inl_inl, v] at hw
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hw with rfl | hprev
        · refine Or.inr ⟨0, congrArg Sum.inl (Fin.ext ?_)⟩
          change (0 : ℕ) = ((⟨n - 1, by omega⟩ + (1 : Fin n) : Fin n) : ℕ)
          rw [Fin.val_add, h1v]; dsimp
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        · refine Or.inr ⟨1, congrArg Sum.inl (Fin.ext ?_)⟩
          have hv := congrArg Fin.val hprev
          rw [Fin.val_add, h1v] at hv
          change n - 1 = ((j : ℕ) + 1) % n at hv
          have hj_lt : (j : ℕ) + 1 < n := by
            by_contra hge
            have hjn : (j : ℕ) = n - 1 := by omega
            rw [hjn, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self] at hv
            omega
          rw [Nat.mod_eq_of_lt hj_lt] at hv
          change n - 2 = (j : ℕ)
          omega
      · simp only [mem_neighborSet, tickGraph_adj_inl_inr, v] at hw
        have hd : d = dₙ := Subtype.ext (by dsimp [dₙ]; omega)
        subst hd
        fin_cases r
        · exact Or.inl (Or.inl ⟨0, rfl⟩)
        · exact Or.inl (Or.inl ⟨1, rfl⟩)
        · exact Or.inl (Or.inr ⟨0, rfl⟩)
        · exact Or.inl (Or.inr ⟨1, rfl⟩))
  rw [hred, iso_floodPolynomial_eq (tickLeafReductionIso hn α)]

/-- Path lengths for the $2\ell(\alpha)$ disjoint path components of `tickGraph α`. -/
def tickPathLen {n : ℕ} (α : Composition n) (i : Fin (2 * α.length)) : ℕ :=
  if h : (i : ℕ) < α.length then α.blocksFun ⟨i.1, h⟩ + 1 else 3

private lemma prod_tickPathLen {n : ℕ} (α : Composition n) :
    (∏ i : Fin (2 * α.length), floodPolynomial (pathGraph (tickPathLen α i))) =
      floodPolynomial (pathGraph 3) ^ α.length *
        ∏ j : Fin α.length, floodPolynomial (pathGraph (α.blocksFun j + 1)) := by
  let e : Fin α.length ⊕ Fin α.length ≃ Fin (2 * α.length) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.prod_equiv e (fun x ↦ floodPolynomial (pathGraph (tickPathLen α (e x))))
    (fun i ↦ floodPolynomial (pathGraph (tickPathLen α i))) (fun _ ↦ rfl)]
  rw [Fintype.prod_sum_type]
  have hL : (∏ j : Fin α.length, floodPolynomial (pathGraph (tickPathLen α (e (.inl j))))) =
      ∏ j : Fin α.length, floodPolynomial (pathGraph (α.blocksFun j + 1)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (e (.inl j) : ℕ) = j.1 := rfl
    have hlen_eq : tickPathLen α (e (.inl j)) = α.blocksFun j + 1 := by
      dsimp only [tickPathLen]
      split_ifs with hjlt
      · exact congrArg (· + 1) (congrArg α.blocksFun (Fin.ext hj))
      · exact absurd (hj ▸ j.isLt) hjlt
    rw [hlen_eq]
  have hR : (∏ k : Fin α.length, floodPolynomial (pathGraph (tickPathLen α (e (.inr k))))) =
      floodPolynomial (pathGraph 3) ^ α.length := by
    have hconst : ∀ k : Fin α.length, tickPathLen α (e (.inr k)) = 3 := fun k ↦ by
      have hk : (e (.inr k) : ℕ) = α.length + k.1 := rfl
      have hnot : ¬ (e (.inr k) : ℕ) < α.length := by omega
      dsimp only [tickPathLen]
      split_ifs
      rfl
    rw [Finset.prod_congr rfl fun k _ ↦ by rw [hconst k], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hL, hR, mul_comm]

/-- Theorem `\label{Tick Polynomial}` (explicit product form): for `3 ≤ n` and
`α : Composition n`,
$F_{\mathrm{TICK}_\alpha}(x) = (F_{P_3}(x))^{\ell(\alpha)} \prod_{j=1}^{\ell(\alpha)}
F_{P_{\alpha_j + 1}}(x)$. -/
theorem floodPolynomial_tickGraph {n : ℕ} (hn : 3 ≤ n) (α : Composition n) :
    floodPolynomial (tickGraph α) =
      floodPolynomial (pathGraph 3) ^ α.length *
        ∏ j : Fin α.length, floodPolynomial (pathGraph (α.blocksFun j + 1)) := by
  have hlen : 1 ≤ α.length := by have := card_compDescentFinset (by omega : 1 ≤ n) α; omega
  rw [floodPolynomial_tickGraph_eq_pathGraph_three_mul_centipedeGraph_self hn α,
    floodPolynomial_centipedeGraph (by omega) α, ← mul_assoc, ← pow_succ']
  congr 2; omega

/-- Theorem `\label{Tick Polynomial}` (`sigmaGraph` path-union form): for `3 ≤ n` and
`α : Composition n`, `tickGraph α` has the same flood polynomial as the disjoint union of
`2 * α.length` path graphs. -/
theorem floodPolynomial_tickGraph_eq_sigmaGraph {n : ℕ} (hn : 3 ≤ n) (α : Composition n) :
    floodPolynomial (tickGraph α) =
      floodPolynomial (sigmaGraph fun i : Fin (2 * α.length) ↦
        pathGraph (tickPathLen α i)) := by
  rw [floodPolynomial_tickGraph hn α, floodPolynomial_sigmaGraph, prod_tickPathLen α]

/-- Corollary 1 (Section 5.3): if compositions `α, β : Composition n` (`3 ≤ n`) share the same
underlying partition `μ : Nat.Partition n`, then
$F_{\mathrm{TICK}_\alpha}(x) = F_{\mathrm{TICK}_\beta}(x)$. -/
theorem floodPolynomial_tickGraph_eq_of_compHasPartition {n : ℕ} (hn : 3 ≤ n)
    {α β : Composition n} {μ : Nat.Partition n}
    (hα : CompHasPartition α μ) (hβ : CompHasPartition β μ) :
    floodPolynomial (tickGraph α) = floodPolynomial (tickGraph β) := by
  have hprod :=
    prod_blocksFun_eq_of_compHasPartition hα hβ fun m ↦ floodPolynomial (pathGraph (m + 1))
  rw [floodPolynomial_tickGraph hn α, floodPolynomial_tickGraph hn β, hprod,
    length_eq_of_compHasPartition hα hβ]

/-- Corollary 2 (Section 5.3): for `3 ≤ n` and `α : Composition n`,
$|\mathcal{F}(\mathrm{TICK}_\alpha)| = f_3^{\ell(\alpha)} \prod_{j=1}^{\ell(\alpha)}
f_{\alpha_j + 1}$. -/
theorem card_floodFinsets_tickGraph {n : ℕ} (hn : 3 ≤ n) (α : Composition n) :
    (floodFinsets (tickGraph α)).card =
      Nat.fib 3 ^ α.length * ∏ j : Fin α.length, Nat.fib (α.blocksFun j + 1) := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (floodPolynomial_tickGraph hn α)
  rw [eval_one_floodPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
    eval_one_floodPolynomial, card_floodFinsets_pathGraph (by decide),
    Polynomial.eval_prod] at h
  have hprod : (∏ x : Fin α.length, (floodPolynomial (pathGraph (α.blocksFun x + 1))).eval 1) =
      ((∏ j : Fin α.length, Nat.fib (α.blocksFun j + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [eval_one_floodPolynomial, card_floodFinsets_pathGraph (by omega)]
  rw [hprod, ← Nat.cast_pow, ← Nat.cast_mul] at h
  exact Int.ofNat.inj h

/-- Corollary 3 (Section 5.3): if compositions `α, β : Composition n` (`3 ≤ n`) share the same
underlying partition `μ : Nat.Partition n`, then
$F_{\mathrm{TICK}_\alpha}(x) = F_{P_3}(x) \cdot F_{\mathrm{CEN}_\beta}(x)$. -/
theorem floodPolynomial_tickGraph_eq_pathGraph_three_mul_centipedeGraph {n : ℕ} (hn : 3 ≤ n)
    {α β : Composition n} {μ : Nat.Partition n}
    (hα : CompHasPartition α μ) (hβ : CompHasPartition β μ) :
    floodPolynomial (tickGraph α) =
      floodPolynomial (pathGraph 3) * floodPolynomial (centipedeGraph β) := by
  rw [floodPolynomial_tickGraph_eq_of_compHasPartition hn hα hβ,
    floodPolynomial_tickGraph_eq_pathGraph_three_mul_centipedeGraph_self hn β]

end TickGraph

end Papers.arxiv_2504_04233
