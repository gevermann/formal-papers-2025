module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15070.ZephyrTopology
public import PaperLib.Optimization.Qubo.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Zephyr Minor-Embedding of QUBO Interaction Graphs

Constructive polynomial-time (`Computability.ComputableInPolyTime`) embedding of $q$-variable QUBO
interaction graphs into the D-Wave Zephyr hardware topology $Z_g = Z_{g, 4}$ whenever $Z_g$ has at
least $\frac{(q + 8)^2}{8} + q + 8$ physical qubits, including explicit bit-table output of branch
sets and pruned physical coupler subgraphs under standard Lean axioms.

## Main declarations

- **QUBO interaction graph**:
  `Papers.arxiv_2512_15070.quboSupportGraph`,
  `Papers.arxiv_2512_15070.quboSupportGraph_adj_iff`,
  `Papers.arxiv_2512_15070.quboObj_eq_sum_of_quboSupportGraph_le`,
  `Papers.arxiv_2512_15070.IsMinorModel.exists_zephyrAdj_of_qubo_ne_zero`.
- **Edge-pruned Zephyr hardware subgraph**:
  `Papers.arxiv_2512_15070.zephyrPrunedSubgraph`,
  `Papers.arxiv_2512_15070.zephyrPrunedSubgraph_le`,
  `Papers.arxiv_2512_15070.isMinorModel_zephyrPrunedSubgraph`,
  `Papers.arxiv_2512_15070.not_adj_zephyrPrunedSubgraph_of_not_adj`.
- **Linearized qubit indexing and bit-table encodings**:
  `Papers.arxiv_2512_15070.zephyrVertexEquiv`,
  `Papers.arxiv_2512_15070.zephyrMinorBit`,
  `Papers.arxiv_2512_15070.zephyrMinorBit_eq_zephyrBranchPred`,
  `Papers.arxiv_2512_15070.zephyrMinorTable`,
  `Papers.arxiv_2512_15070.length_zephyrMinorTable`,
  `Papers.arxiv_2512_15070.getD_zephyrMinorTable`,
  `Papers.arxiv_2512_15070.encodeGraphAdj`,
  `Papers.arxiv_2512_15070.zephyrActiveCouplerTable`,
  `Papers.arxiv_2512_15070.getD_zephyrActiveCouplerTable_encodeGraphAdj`,
  `Papers.arxiv_2512_15070.zephyrEmbeddingOutput`,
  `Papers.arxiv_2512_15070.getD_zephyrEmbeddingOutput_minor`,
  `Papers.arxiv_2512_15070.getD_zephyrEmbeddingOutput_coupler`.
- **Polynomial-time `FinTM2` computability and Zephyr QUBO embedding theorem**:
  `Papers.arxiv_2512_15070.computableInPolyTime_zephyrMinorTable`,
  `Papers.arxiv_2512_15070.computableInPolyTime_zephyrEmbeddingOutput`,
  `Papers.arxiv_2512_15070.computableInPolyTime_zephyrMinimalEmbedding`,
  `Papers.arxiv_2512_15070.computableInPolyTime_zephyrMinimalFullOutput`,
  `Papers.arxiv_2512_15070.prop_qubits_zephyrEmbedding`,
  `Papers.arxiv_2512_15070.isMinorModel_quboSupportGraph_of_qubit_bound`.

## Source correspondence

Formalizes Proposition 2 (`\label{prop:qubits}`, Section 2.2.1, lines 213–226) of `00ipco.tex`
(`arXiv:2512.15070v1`), including the complete-graph reduction on $Z_g$ ($32 g^2 + 16 g$ physical
qubits, $q + 8 \le 16 g$), polynomial-time constructive table generation on `FinTM2`, and pruning
of unneeded inter-chain couplers.
-/

public section

namespace Papers.arxiv_2512_15070

open SimpleGraph Computability

/-! ### 1. QUBO interaction graph and minor-embedding coupler realization -/

/-- Off-diagonal quadratic interaction graph on `Fin q` associated with a QUBO matrix
`Q : Matrix (Fin q) (Fin q) ℝ`: distinct variables `u` and `v` are adjacent iff at least one of
`Q u v` or `Q v u` is nonzero. -/
def quboSupportGraph {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ) : SimpleGraph (Fin q) where
  Adj u v := u ≠ v ∧ (Q u v ≠ 0 ∨ Q v u ≠ 0)
  symm := ⟨fun _ _ ⟨hne, hQ⟩ ↦ ⟨hne.symm, hQ.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma quboSupportGraph_def {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ) :
    (quboSupportGraph Q).Adj = fun u v ↦ u ≠ v ∧ (Q u v ≠ 0 ∨ Q v u ≠ 0) := by rfl

@[simp, grind =]
lemma quboSupportGraph_adj_iff {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ} {u v : Fin q} :
    (quboSupportGraph Q).Adj u v ↔ u ≠ v ∧ (Q u v ≠ 0 ∨ Q v u ≠ 0) := by rfl

/-- Every supergraph `H` of `quboSupportGraph Q` captures all nonzero off-diagonal quadratic terms
of the QUBO objective `Optimization.Qubo.quboObj Q b c`. -/
theorem quboObj_eq_sum_of_quboSupportGraph_le {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ)
    (b : Fin q → ℝ) (c : ℝ) (H : SimpleGraph (Fin q)) [DecidableRel H.Adj]
    (hH : quboSupportGraph Q ≤ H) (x : Fin q → ℝ) :
    Optimization.Qubo.quboObj Q b c x =
      (∑ u : Fin q, (Q u u * x u * x u + b u * x u)) + c +
        ∑ u : Fin q, ∑ v : Fin q, if H.Adj u v then Q u v * x u * x v else 0 := by
  rw [Optimization.Qubo.quboObj_eq_sum]
  have hrow : ∀ u : Fin q, (∑ v : Fin q, Q u v * x u * x v) =
      Q u u * x u * x u +
        ∑ v : Fin q, if H.Adj u v then Q u v * x u * x v else 0 := fun u ↦ by
    have hsplit : ∀ v : Fin q, Q u v * x u * x v =
        (if v = u then Q u u * x u * x u else 0) +
          if H.Adj u v then Q u v * x u * x v else 0 := fun v ↦ by
      by_cases hvu : v = u
      · subst hvu; simp
      · simp only [hvu, ↓reduceIte, zero_add]
        by_cases hadj : H.Adj u v
        · simp [hadj]
        · simp only [hadj, ↓reduceIte]
          have hQ0 : Q u v = 0 := by
            by_contra hne
            exact hadj (hH ⟨Ne.symm hvu, Or.inl hne⟩)
          simp [hQ0]
    rw [Finset.sum_congr rfl fun v _ ↦ hsplit v, Finset.sum_add_distrib]
    simp
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_add_distrib]
  have hcomb : (∑ u : Fin q, Q u u * x u * x u) + (∑ u : Fin q, b u * x u) =
      ∑ u : Fin q, (Q u u * x u * x u + b u * x u) := (Finset.sum_add_distrib).symm
  linarith

/-- In any minor model of `quboSupportGraph Q` in `zephyrGraph g 4`, every nonzero off-diagonal
coupling `Q u v ≠ 0` (`u ≠ v`) is realized by a physical coupler edge of $Z_g$ between `B u` and
`B v`. -/
theorem IsMinorModel.exists_zephyrAdj_of_qubo_ne_zero {q g : ℕ}
    {Q : Matrix (Fin q) (Fin q) ℝ} {B : Fin q → Set (ZephyrVertex g 4)}
    (hB : SimpleGraph.IsMinorModel (quboSupportGraph Q) (zephyrGraph g 4) B)
    {u v : Fin q} (huv : u ≠ v) (hQ : Q u v ≠ 0) :
    ∃ x ∈ B u, ∃ y ∈ B v, (zephyrGraph g 4).Adj x y :=
  hB.exists_adj (quboSupportGraph_adj_iff.mpr ⟨huv, Or.inl hQ⟩)

/-! ### 2. Edge-pruned Zephyr hardware subgraph -/

/-- Edge-pruned subgraph of $Z_g$ obtained from the complete-graph minor model by retaining only
intra-chain couplers within each active `zephyrBranchSet g v.1` (`v : Fin q`) and inter-chain
couplers across pairs `(u, v)` adjacent in `H`. -/
def zephyrPrunedSubgraph {q : ℕ} (H : SimpleGraph (Fin q)) (g : ℕ) :
    SimpleGraph (ZephyrVertex g 4) where
  Adj x y := (zephyrGraph g 4).Adj x y ∧
    ((∃ v : Fin q, x ∈ zephyrBranchSet g v.1 ∧ y ∈ zephyrBranchSet g v.1) ∨
      ∃ u v : Fin q, H.Adj u v ∧ x ∈ zephyrBranchSet g u.1 ∧ y ∈ zephyrBranchSet g v.1)
  symm := ⟨fun _ _ ⟨hadj, hbr⟩ ↦ ⟨hadj.symm, hbr.elim
    (fun ⟨v, hx, hy⟩ ↦ Or.inl ⟨v, hy, hx⟩)
    (fun ⟨u, v, huv, hx, hy⟩ ↦ Or.inr ⟨v, u, huv.symm, hy, hx⟩)⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (zephyrGraph g 4).loopless.irrefl _ hadj⟩

@[simp, grind =]
lemma zephyrPrunedSubgraph_adj_iff {q : ℕ} {H : SimpleGraph (Fin q)} {g : ℕ}
    {x y : ZephyrVertex g 4} :
    (zephyrPrunedSubgraph H g).Adj x y ↔
      (zephyrGraph g 4).Adj x y ∧
        ((∃ v : Fin q, x ∈ zephyrBranchSet g v.1 ∧ y ∈ zephyrBranchSet g v.1) ∨
          ∃ u v : Fin q, H.Adj u v ∧
            x ∈ zephyrBranchSet g u.1 ∧ y ∈ zephyrBranchSet g v.1) := by rfl

/-- `zephyrPrunedSubgraph H g` is a subgraph of `zephyrGraph g 4`. -/
theorem zephyrPrunedSubgraph_le {q : ℕ} (H : SimpleGraph (Fin q)) (g : ℕ) :
    zephyrPrunedSubgraph H g ≤ zephyrGraph g 4 := by
  intro _ _ h
  exact h.1

private lemma eq_of_mem_zephyrBranchSet {g v₁ v₂ : ℕ} {x : ZephyrVertex g 4}
    (h₁ : x ∈ zephyrBranchSet g v₁) (h₂ : x ∈ zephyrBranchSet g v₂) : v₁ = v₂ := by
  rw [mem_zephyrBranchSet_iff] at h₁ h₂
  omega

/-- Deleting unneeded couplers preserves the minor model of `H` whenever `1 ≤ g` and
`q + 8 ≤ 16 * g`. -/
theorem isMinorModel_zephyrPrunedSubgraph {q g : ℕ} (H : SimpleGraph (Fin q))
    (hg : 1 ≤ g) (hq : q + 8 ≤ 16 * g) :
    SimpleGraph.IsMinorModel H (zephyrPrunedSubgraph H g) (fun v ↦ zephyrBranchSet g v.1) := by
  have hCap : (q + 8 : ℝ) ^ 2 / 8 + q + 8 ≤ (Fintype.card (ZephyrVertex g 4) : ℝ) := by
    rw [card_zephyrVertex_four]
    exact_mod_cast (zephyrQubitBound_iff q g).mpr ⟨hg, hq⟩
  have hFull := isMinorModel_of_qubit_bound H hCap
  rw [isMinorModel_iff]
  refine ⟨hFull.nonempty, fun v ↦ ?_, fun u v hne ↦ hFull.disjoint hne, fun {u v} hadj ↦ ?_⟩
  · have hIndEq : (zephyrPrunedSubgraph H g).induce (zephyrBranchSet g v.1) =
        (zephyrGraph g 4).induce (zephyrBranchSet g v.1) := by
      ext a b
      simp only [comap_adj, zephyrPrunedSubgraph_adj_iff, and_iff_left_iff_imp]
      exact fun _ ↦ Or.inl ⟨v, a.2, b.2⟩
    rw [hIndEq]
    exact hFull.connected v
  · obtain ⟨x, hx, y, hy, hxy⟩ := hFull.exists_adj hadj
    exact ⟨x, hx, y, hy, hxy, Or.inr ⟨u, v, hadj, hx, hy⟩⟩

/-- Non-adjacent distinct logical variables `¬ H.Adj u v` (`u ≠ v`) have zero active coupler edges
between their branch sets in `zephyrPrunedSubgraph H g`. -/
theorem not_adj_zephyrPrunedSubgraph_of_not_adj {q g : ℕ} {H : SimpleGraph (Fin q)}
    {u v : Fin q} (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    {x y : ZephyrVertex g 4} (hx : x ∈ zephyrBranchSet g u.1) (hy : y ∈ zephyrBranchSet g v.1) :
    ¬ (zephyrPrunedSubgraph H g).Adj x y := by
  rintro ⟨_, ⟨w, hxw, hyw⟩ | ⟨u', v', hadj', hxu', hyv'⟩⟩
  · have huw : u = w := Fin.ext (eq_of_mem_zephyrBranchSet hx hxw)
    have hvw : v = w := Fin.ext (eq_of_mem_zephyrBranchSet hy hyw)
    exact huv (huw.trans hvw.symm)
  · have huu' : u = u' := Fin.ext (eq_of_mem_zephyrBranchSet hx hxu')
    have hvv' : v = v' := Fin.ext (eq_of_mem_zephyrBranchSet hy hyv')
    subst huu'; subst hvv'
    exact hnadj hadj'

/-! ### 3. Linearized Zephyr qubit bijection and explicit bit-table encodings -/

/-- Canonical mixed-radix bijection between linear indices `Fin (32 * g * g + 16 * g)` and
physical Zephyr qubit coordinates `ZephyrVertex g 4`, extracting `(u, w, k, j, z)` purely via
natural-number divisions and remainders. -/
def zephyrVertexEquiv (g : ℕ) : Fin (32 * g * g + 16 * g) ≃ ZephyrVertex g 4 where
  toFun idx :=
    have hg : 0 < g := by
      by_contra h
      have hg0 : g = 0 := Nat.eq_zero_of_not_pos h
      have hlt := idx.2
      simp [hg0] at hlt
    have h8g : 0 < 8 * g * (2 * g + 1) := by positivity
    (⟨idx.1 / (8 * g * (2 * g + 1)),
        (Nat.div_lt_iff_lt_mul h8g).mpr (by have := idx.2; linarith)⟩,
      ⟨(idx.1 / (8 * g)) % (2 * g + 1), Nat.mod_lt _ (by omega)⟩,
      ⟨(idx.1 / (2 * g)) % 4, Nat.mod_lt _ (by omega)⟩,
      ⟨(idx.1 / g) % 2, Nat.mod_lt _ (by omega)⟩,
      ⟨idx.1 % g, Nat.mod_lt _ hg⟩)
  invFun x :=
    ⟨x.1.1 * (8 * g * (2 * g + 1)) + x.2.1.1 * (8 * g) +
        x.2.2.1.1 * (2 * g) + x.2.2.2.1.1 * g + x.2.2.2.2.1, by
      have h1 := Nat.mul_le_mul_right (8 * g * (2 * g + 1)) (by omega : x.1.1 ≤ 1)
      have h2 := Nat.mul_le_mul_right (8 * g) (by omega : x.2.1.1 ≤ 2 * g)
      have h3 := Nat.mul_le_mul_right (2 * g) (by omega : x.2.2.1.1 ≤ 3)
      have h4 := Nat.mul_le_mul_right g (by omega : x.2.2.2.1.1 ≤ 1)
      have hz : x.2.2.2.2.1 + 1 ≤ g := x.2.2.2.2.2
      linarith⟩
  left_inv idx := by
    ext
    dsimp only
    set q₁ := idx.1 / g
    have h₁ : g * q₁ + idx.1 % g = idx.1 := Nat.div_add_mod idx.1 g
    have hd₂ : idx.1 / (2 * g) = q₁ / 2 := by
      rw [show 2 * g = g * 2 by ring, ← Nat.div_div_eq_div_mul]
    set q₂ := q₁ / 2
    have h₂ : 2 * q₂ + q₁ % 2 = q₁ := Nat.div_add_mod q₁ 2
    have hd₄ : idx.1 / (8 * g) = q₂ / 4 := by
      rw [show 8 * g = 2 * g * 4 by ring, ← Nat.div_div_eq_div_mul, hd₂]
    set q₃ := q₂ / 4
    have h₃ : 4 * q₃ + q₂ % 4 = q₂ := Nat.div_add_mod q₂ 4
    have hd₈ : idx.1 / (8 * g * (2 * g + 1)) = q₃ / (2 * g + 1) := by
      rw [← Nat.div_div_eq_div_mul, hd₄]
    have h₄ : (2 * g + 1) * (q₃ / (2 * g + 1)) + q₃ % (2 * g + 1) = q₃ :=
      Nat.div_add_mod q₃ (2 * g + 1)
    rw [hd₂, hd₄, hd₈]
    nlinarith
  right_inv := by
    rintro ⟨u, w, k, j, z⟩
    have hg : 0 < g := Nat.zero_lt_of_lt z.2
    set I := u.1 * (8 * g * (2 * g + 1)) + w.1 * (8 * g) + k.1 * (2 * g) + j.1 * g + z.1
    set Q₁ := u.1 * (8 * (2 * g + 1)) + w.1 * 8 + k.1 * 2 + j.1
    set Q₂ := u.1 * (4 * (2 * g + 1)) + w.1 * 4 + k.1
    set Q₃ := u.1 * (2 * g + 1) + w.1
    have hI : I = z.1 + g * Q₁ := by dsimp [I, Q₁]; ring
    have hQ₁ : Q₁ = j.1 + 2 * Q₂ := by dsimp [Q₁, Q₂]; ring
    have hQ₂ : Q₂ = k.1 + 4 * Q₃ := by dsimp [Q₂, Q₃]; ring
    have hQ₃ : Q₃ = w.1 + (2 * g + 1) * u.1 := by dsimp [Q₃]; ring
    have hz_mod : I % g = z.1 := by
      rw [hI, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2]
    have hI_div : I / g = Q₁ := by
      rw [hI, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt z.2, zero_add]
    have hj_mod : (I / g) % 2 = j.1 := by
      rw [hI_div, hQ₁, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have hI_div2 : I / (2 * g) = Q₂ := by
      rw [show 2 * g = g * 2 by ring, ← Nat.div_div_eq_div_mul, hI_div, hQ₁,
        Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt j.2, zero_add]
    have hk_mod : (I / (2 * g)) % 4 = k.1 := by
      rw [hI_div2, hQ₂, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    have hI_div8 : I / (8 * g) = Q₃ := by
      rw [show 8 * g = 2 * g * 4 by ring, ← Nat.div_div_eq_div_mul, hI_div2, hQ₂,
        Nat.add_mul_div_left _ _ (by omega : 0 < 4), Nat.div_eq_of_lt k.2, zero_add]
    have hw_mod : (I / (8 * g)) % (2 * g + 1) = w.1 := by
      rw [hI_div8, hQ₃, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.2]
    have hu_div : I / (8 * g * (2 * g + 1)) = u.1 := by
      rw [← Nat.div_div_eq_div_mul, hI_div8, hQ₃,
        Nat.add_mul_div_left _ _ (by omega : 0 < 2 * g + 1), Nat.div_eq_of_lt w.2, zero_add]
    ext <;> dsimp only [I] <;> assumption

lemma zephyrVertexEquiv_coord (g : ℕ) (idx : Fin (32 * g * g + 16 * g)) :
    (zephyrVertexEquiv g idx).1.1 = idx.1 / (8 * g * (2 * g + 1)) ∧
      (zephyrVertexEquiv g idx).2.1.1 = (idx.1 / (8 * g)) % (2 * g + 1) ∧
      (zephyrVertexEquiv g idx).2.2.1.1 = (idx.1 / (2 * g)) % 4 ∧
      (zephyrVertexEquiv g idx).2.2.2.1.1 = (idx.1 / g) % 2 ∧
      (zephyrVertexEquiv g idx).2.2.2.2.1 = idx.1 % g := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =]
lemma zephyrVertexEquiv_symm_val (g : ℕ) (x : ZephyrVertex g 4) :
    ((zephyrVertexEquiv g).symm x).1 =
      x.1.1 * (8 * g * (2 * g + 1)) + x.2.1.1 * (8 * g) +
        x.2.2.1.1 * (2 * g) + x.2.2.2.1.1 * g + x.2.2.2.2.1 := by rfl

/-- Arithmetic bit predicate testing whether physical qubit index `idx` belongs to the Zephyr
branch set of logical variable `v` in $Z_g$ (returning `false` if `idx ≥ 32 * g * g + 16 * g`). -/
def zephyrMinorBit (g v idx : ℕ) : Bool :=
  let numQubits := 32 * g * g + 16 * g
  let z := idx % g
  let j := (idx / g) % 2
  let k := (idx / (2 * g)) % 4
  let w := (idx / (8 * g)) % (2 * g + 1)
  let u := idx / (8 * g * (2 * g + 1))
  let s := v / 8 + 1
  let z₀ := (s - v % 2) / 2
  decide (idx < numQubits) && decide (w = s) && decide (k = (v % 8) / 2) &&
    decide (j = v % 2) && if decide (u = 0) then decide (z ≤ z₀) else decide (z₀ ≤ z)

lemma zephyrMinorBit_def (g v idx : ℕ) :
    zephyrMinorBit g v idx =
      (decide (idx < 32 * g * g + 16 * g) &&
        decide ((idx / (8 * g)) % (2 * g + 1) = v / 8 + 1) &&
        decide ((idx / (2 * g)) % 4 = (v % 8) / 2) &&
        decide ((idx / g) % 2 = v % 2) &&
        if decide (idx / (8 * g * (2 * g + 1)) = 0) then
          decide (idx % g ≤ (v / 8 + 1 - v % 2) / 2)
        else decide ((v / 8 + 1 - v % 2) / 2 ≤ idx % g)) := by rfl

/-- Exact agreement between the arithmetic bit `zephyrMinorBit` and `zephyrBranchSet` membership
across `zephyrVertexEquiv`. -/
theorem zephyrMinorBit_eq_zephyrBranchPred {g v : ℕ} (idx : Fin (32 * g * g + 16 * g)) :
    zephyrMinorBit g v idx.1 = true ↔ zephyrVertexEquiv g idx ∈ zephyrBranchSet g v := by
  obtain ⟨hu, hw, hk, hj, hz⟩ := zephyrVertexEquiv_coord g idx
  rw [zephyrMinorBit_def, mem_zephyrBranchSet_iff, hu, hw, hk, hj, hz]
  simp only [idx.2, decide_true, Bool.true_and, Bool.and_eq_true]
  by_cases hu0 : idx.1 / (8 * g * (2 * g + 1)) = 0 <;> simp [hu0, and_assoc]

@[simp, grind =]
theorem zephyrMinorBit_eq_zephyrBranchPred_bool {g v : ℕ} (idx : Fin (32 * g * g + 16 * g)) :
    zephyrMinorBit g v idx.1 = zephyrBranchPred g v (zephyrVertexEquiv g idx) := by
  rw [Bool.eq_iff_iff, zephyrMinorBit_eq_zephyrBranchPred, zephyrBranchSet_def, Set.mem_ofPred_eq]

/-- Flattened `q × (32 * g * g + 16 * g)` Boolean membership table of `zephyrBranchSet g v` for
`0 ≤ v < q` and `0 ≤ idx < 32 * g * g + 16 * g`. -/
def zephyrMinorTable (q g : ℕ) : List Bool :=
  let numQubits := 32 * g * g + 16 * g
  (List.range (q * numQubits)).map fun t ↦
    zephyrMinorBit g (t / numQubits) (t % numQubits)

lemma zephyrMinorTable_def (q g : ℕ) :
    zephyrMinorTable q g =
      (List.range (q * (32 * g * g + 16 * g))).map fun t ↦
        zephyrMinorBit g (t / (32 * g * g + 16 * g)) (t % (32 * g * g + 16 * g)) := by rfl

/-- The flattened branch-set membership table `zephyrMinorTable q g` has length
`q * (32 * g * g + 16 * g)`. -/
@[simp, grind =]
theorem length_zephyrMinorTable (q g : ℕ) :
    (zephyrMinorTable q g).length = q * (32 * g * g + 16 * g) := by
  simp [zephyrMinorTable]

/-- Reading row `v` and column `idx` of `zephyrMinorTable q g` recovers exact membership of
`zephyrVertexEquiv g idx` in `zephyrBranchSet g v.1`. -/
theorem getD_zephyrMinorTable {q g : ℕ} (v : Fin q) (idx : Fin (32 * g * g + 16 * g)) :
    (zephyrMinorTable q g).getD (v.1 * (32 * g * g + 16 * g) + idx.1) false = true ↔
      zephyrVertexEquiv g idx ∈ zephyrBranchSet g v.1 := by
  let N := 32 * g * g + 16 * g
  have hN : 0 < N := Nat.zero_lt_of_lt idx.2
  have hlt : v.1 * N + idx.1 < q * N := by
    have hmul : (v.1 + 1) * N ≤ q * N := Nat.mul_le_mul_right N v.2
    rw [Nat.add_one_mul] at hmul
    have := idx.2
    omega
  have hlen : v.1 * N + idx.1 < (zephyrMinorTable q g).length := by
    simpa [N] using hlt
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [zephyrMinorTable, List.getElem_map, List.getElem_range]
  have hdiv : (v.1 * N + idx.1) / N = v.1 := by
    rw [Nat.add_comm, Nat.mul_comm v.1 N, Nat.add_mul_div_left _ _ hN,
      Nat.div_eq_of_lt idx.2, zero_add]
  have hmod : (v.1 * N + idx.1) % N = idx.1 := by
    rw [Nat.add_comm, Nat.mul_comm v.1 N, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt idx.2]
  change zephyrMinorBit g ((v.1 * N + idx.1) / N) ((v.1 * N + idx.1) % N) = true ↔ _
  rw [hdiv, hmod, zephyrMinorBit_eq_zephyrBranchPred]

/-- Flattened `q × q` Boolean adjacency matrix encoding a simple graph
`H : SimpleGraph (Fin q)`. -/
def encodeGraphAdj {q : ℕ} (H : SimpleGraph (Fin q)) [DecidableRel H.Adj] : List Bool :=
  (List.range (q * q)).map fun t ↦
    if ht : t < q * q then
      have hq : 0 < q := by nlinarith
      decide (H.Adj ⟨t / q, (Nat.div_lt_iff_lt_mul hq).mpr ht⟩ ⟨t % q, Nat.mod_lt t hq⟩)
    else false

lemma encodeGraphAdj_def {q : ℕ} (H : SimpleGraph (Fin q)) [DecidableRel H.Adj] :
    encodeGraphAdj H = (List.range (q * q)).map fun t ↦
      if ht : t < q * q then
        have hq : 0 < q := by nlinarith
        decide (H.Adj ⟨t / q, (Nat.div_lt_iff_lt_mul hq).mpr ht⟩ ⟨t % q, Nat.mod_lt t hq⟩)
      else false := by rfl

@[simp, grind =]
lemma length_encodeGraphAdj {q : ℕ} (H : SimpleGraph (Fin q)) [DecidableRel H.Adj] :
    (encodeGraphAdj H).length = q * q := by
  simp [encodeGraphAdj]

/-- Reading entry `u * q + v` of `encodeGraphAdj H` recovers `decide (H.Adj u v)`. -/
theorem getD_encodeGraphAdj {q : ℕ} (H : SimpleGraph (Fin q)) [DecidableRel H.Adj]
    (u v : Fin q) :
    (encodeGraphAdj H).getD (u.1 * q + v.1) false = decide (H.Adj u v) := by
  have hq : 0 < q := Nat.zero_lt_of_lt u.2
  have hlt : u.1 * q + v.1 < q * q := by
    have hu1 : (u.1 + 1) * q ≤ q * q := Nat.mul_le_mul_right q u.2
    linarith [v.2]
  have hlen : u.1 * q + v.1 < (encodeGraphAdj H).length := by simpa using hlt
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [encodeGraphAdj, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte]
  have hdiv : (u.1 * q + v.1) / q = u.1 := by
    rw [Nat.add_comm, Nat.mul_comm u.1 q, Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt v.2, zero_add]
  have hmod : (u.1 * q + v.1) % q = v.1 := by
    rw [Nat.add_comm, Nat.mul_comm u.1 q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
  congr 2 <;> ext <;> assumption

private def zephyrAdjBit (g idx₁ idx₂ : ℕ) : Bool :=
  let numQubits := 32 * g * g + 16 * g
  let z₁ := idx₁ % g
  let j₁ := (idx₁ / g) % 2
  let k₁ := (idx₁ / (2 * g)) % 4
  let w₁ := (idx₁ / (8 * g)) % (2 * g + 1)
  let u₁ := idx₁ / (8 * g * (2 * g + 1))
  let z₂ := idx₂ % g
  let j₂ := (idx₂ / g) % 2
  let k₂ := (idx₂ / (2 * g)) % 4
  let w₂ := (idx₂ / (8 * g)) % (2 * g + 1)
  let u₂ := idx₂ / (8 * g * (2 * g + 1))
  let cExt := decide (u₁ = u₂) && decide (w₁ = w₂) && decide (k₁ = k₂) && decide (j₁ = j₂) &&
    (decide (z₁ + 1 = z₂) || decide (z₂ + 1 = z₁))
  let cOdd := decide (u₁ = u₂) && decide (w₁ = w₂) && decide (k₁ = k₂) && !(decide (j₁ = j₂)) &&
    (decide (2 * z₁ + j₁ + 1 = 2 * z₂ + j₂) || decide (2 * z₂ + j₂ + 1 = 2 * z₁ + j₁))
  let cInt01 := decide (u₁ = 0) && decide (u₂ = 1) &&
    (decide (w₂ = 2 * z₁ + j₁) || decide (w₂ = 2 * z₁ + j₁ + 1)) &&
    (decide (w₁ = 2 * z₂ + j₂) || decide (w₁ = 2 * z₂ + j₂ + 1))
  let cInt10 := decide (u₂ = 0) && decide (u₁ = 1) &&
    (decide (w₁ = 2 * z₂ + j₂) || decide (w₁ = 2 * z₂ + j₂ + 1)) &&
    (decide (w₂ = 2 * z₁ + j₁) || decide (w₂ = 2 * z₁ + j₁ + 1))
  decide (idx₁ < numQubits) && decide (idx₂ < numQubits) && (cExt || cOdd || (cInt01 || cInt10))

private lemma zephyrAdjBit_eq_true_iff {g : ℕ} (idx₁ idx₂ : Fin (32 * g * g + 16 * g)) :
    zephyrAdjBit g idx₁.1 idx₂.1 = true ↔
      (zephyrGraph g 4).Adj (zephyrVertexEquiv g idx₁) (zephyrVertexEquiv g idx₂) := by
  obtain ⟨hu₁, hw₁, hk₁, hj₁, hz₁⟩ := zephyrVertexEquiv_coord g idx₁
  obtain ⟨hu₂, hw₂, hk₂, hj₂, hz₂⟩ := zephyrVertexEquiv_coord g idx₂
  have hfin0 : ∀ a : Fin 2, a = 0 ↔ a.1 = 0 :=
    fun a ↦ ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Fin.ext h⟩
  have hfin1 : ∀ a : Fin 2, a = 1 ↔ a.1 = 1 :=
    fun a ↦ ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Fin.ext h⟩
  rw [zephyrGraph_adj_iff, zephyrAdj_def]
  simp only [zephyrAdjBit, idx₁.2, idx₂.2, decide_true, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ne_eq,
    hfin0, hfin1, Fin.ext_iff, hu₁, hw₁, hk₁, hj₁, hz₁, hu₂, hw₂, hk₂, hj₂, hz₂, and_assoc,
    or_assoc]

private def zephyrPrunedCouplerBit (adjBits : List Bool) (q g idx₁ idx₂ : ℕ) : Bool :=
  let w₁ := (idx₁ / (8 * g)) % (2 * g + 1)
  let k₁ := (idx₁ / (2 * g)) % 4
  let j₁ := (idx₁ / g) % 2
  let v₁ := 8 * (w₁ - 1) + 2 * k₁ + j₁
  let w₂ := (idx₂ / (8 * g)) % (2 * g + 1)
  let k₂ := (idx₂ / (2 * g)) % 4
  let j₂ := (idx₂ / g) % 2
  let v₂ := 8 * (w₂ - 1) + 2 * k₂ + j₂
  zephyrAdjBit g idx₁ idx₂ &&
    decide (v₁ < q) && zephyrMinorBit g v₁ idx₁ &&
    decide (v₂ < q) && zephyrMinorBit g v₂ idx₂ &&
    (decide (v₁ = v₂) || (!(decide (v₁ = v₂)) && adjBits.getD (v₁ * q + v₂) false))

/-- Flattened `(32 * g * g + 16 * g)²` Boolean table of active physical couplers in the pruned
Zephyr subgraph for a `q`-variable interaction matrix `adjBits`. -/
def zephyrActiveCouplerTable (adjBits : List Bool) (q g : ℕ) : List Bool :=
  let numQubits := 32 * g * g + 16 * g
  (List.range (numQubits * numQubits)).map fun t ↦
    zephyrPrunedCouplerBit adjBits q g (t / numQubits) (t % numQubits)

@[simp, grind =]
theorem length_zephyrActiveCouplerTable (adjBits : List Bool) (q g : ℕ) :
    (zephyrActiveCouplerTable adjBits q g).length =
      (32 * g * g + 16 * g) * (32 * g * g + 16 * g) := by
  simp [zephyrActiveCouplerTable]

/-- On `encodeGraphAdj H`, `zephyrActiveCouplerTable` computes the exact adjacency matrix of
`zephyrPrunedSubgraph H g` across all physical qubit pairs. -/
theorem getD_zephyrActiveCouplerTable_encodeGraphAdj {q g : ℕ}
    (H : SimpleGraph (Fin q)) [DecidableRel H.Adj] (idx₁ idx₂ : Fin (32 * g * g + 16 * g)) :
    (zephyrActiveCouplerTable (encodeGraphAdj H) q g).getD
        (idx₁.1 * (32 * g * g + 16 * g) + idx₂.1) false = true ↔
      (zephyrPrunedSubgraph H g).Adj
        (zephyrVertexEquiv g idx₁) (zephyrVertexEquiv g idx₂) := by
  let N := 32 * g * g + 16 * g
  have hN : 0 < N := Nat.zero_lt_of_lt idx₁.2
  have hlt : idx₁.1 * N + idx₂.1 < N * N := by
    have hmul : (idx₁.1 + 1) * N ≤ N * N := Nat.mul_le_mul_right N idx₁.2
    rw [Nat.add_one_mul] at hmul
    have := idx₂.2
    omega
  have hlen : idx₁.1 * N + idx₂.1 < (zephyrActiveCouplerTable (encodeGraphAdj H) q g).length := by
    simpa [N] using hlt
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [zephyrActiveCouplerTable, List.getElem_map, List.getElem_range]
  have hdiv : (idx₁.1 * N + idx₂.1) / N = idx₁.1 := by
    rw [Nat.add_comm, Nat.mul_comm idx₁.1 N, Nat.add_mul_div_left _ _ hN,
      Nat.div_eq_of_lt idx₂.2, zero_add]
  have hmod : (idx₁.1 * N + idx₂.1) % N = idx₂.1 := by
    rw [Nat.add_comm, Nat.mul_comm idx₁.1 N, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt idx₂.2]
  change zephyrPrunedCouplerBit (encodeGraphAdj H) q g
    ((idx₁.1 * N + idx₂.1) / N) ((idx₁.1 * N + idx₂.1) % N) = true ↔ _
  rw [hdiv, hmod]
  dsimp only [zephyrPrunedCouplerBit]
  set v₁ := 8 * ((idx₁.1 / (8 * g)) % (2 * g + 1) - 1) +
    2 * ((idx₁.1 / (2 * g)) % 4) + (idx₁.1 / g) % 2
  set v₂ := 8 * ((idx₂.1 / (8 * g)) % (2 * g + 1) - 1) +
    2 * ((idx₂.1 / (2 * g)) % 4) + (idx₂.1 / g) % 2
  obtain ⟨_, hw₁, hk₁, hj₁, _⟩ := zephyrVertexEquiv_coord g idx₁
  obtain ⟨_, hw₂, hk₂, hj₂, _⟩ := zephyrVertexEquiv_coord g idx₂
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, zephyrAdjBit_eq_true_iff,
    zephyrMinorBit_eq_zephyrBranchPred, zephyrPrunedSubgraph_adj_iff, and_assoc]
  constructor
  · rintro ⟨hadj, hv₁, hx₁, hv₂, hx₂, hsame | ⟨hne, hbit⟩⟩
    · rw [← hsame] at hx₂
      exact ⟨hadj, Or.inl ⟨⟨v₁, hv₁⟩, hx₁, hx₂⟩⟩
    · rw [getD_encodeGraphAdj H ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩, decide_eq_true_eq] at hbit
      exact ⟨hadj, Or.inr ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, hbit, hx₁, hx₂⟩⟩
  · rintro ⟨hadj, ⟨v, hx₁, hx₂⟩ | ⟨u, v, huv, hx₁, hx₂⟩⟩
    · have hv₁_eq : v₁ = v.1 := by
        have h := (mem_zephyrBranchSet_iff.mp hx₁); rw [hw₁, hk₁, hj₁] at h; omega
      have hv₂_eq : v₂ = v.1 := by
        have h := (mem_zephyrBranchSet_iff.mp hx₂); rw [hw₂, hk₂, hj₂] at h; omega
      rw [hv₁_eq, hv₂_eq]
      exact ⟨hadj, v.2, hx₁, v.2, hx₂, Or.inl rfl⟩
    · have hv₁_eq : v₁ = u.1 := by
        have h := (mem_zephyrBranchSet_iff.mp hx₁); rw [hw₁, hk₁, hj₁] at h; omega
      have hv₂_eq : v₂ = v.1 := by
        have h := (mem_zephyrBranchSet_iff.mp hx₂); rw [hw₂, hk₂, hj₂] at h; omega
      have hne : u.1 ≠ v.1 := fun h ↦ huv.ne (Fin.ext h)
      rw [hv₁_eq, hv₂_eq]
      refine ⟨hadj, u.2, hx₁, v.2, hx₂, Or.inr ⟨hne, ?_⟩⟩
      rw [getD_encodeGraphAdj H u v, decide_eq_true_eq]
      exact huv

/-- Full bitstring output of the constructive Zephyr embedding algorithm on a `q²`-bit adjacency
matrix `adjBits` (`q = adjBits.length.sqrt`) and target grid `g`: concatenates
`zephyrMinorTable q g` and `zephyrActiveCouplerTable adjBits q g`. -/
def zephyrEmbeddingOutput (adjBits : List Bool) (g : ℕ) : List Bool :=
  let q := adjBits.length.sqrt
  zephyrMinorTable q g ++ zephyrActiveCouplerTable adjBits q g

lemma zephyrEmbeddingOutput_def (adjBits : List Bool) (g : ℕ) :
    zephyrEmbeddingOutput adjBits g =
      zephyrMinorTable adjBits.length.sqrt g ++
        zephyrActiveCouplerTable adjBits adjBits.length.sqrt g := by rfl

@[simp, grind =]
theorem length_zephyrEmbeddingOutput (adjBits : List Bool) (g : ℕ) :
    (zephyrEmbeddingOutput adjBits g).length =
      adjBits.length.sqrt * (32 * g * g + 16 * g) +
        (32 * g * g + 16 * g) * (32 * g * g + 16 * g) := by
  simp [zephyrEmbeddingOutput]

/-- Reading the minor-table prefix `(v, idx)` of `zephyrEmbeddingOutput (encodeGraphAdj H) g`
recovers exact membership of `zephyrVertexEquiv g idx` in `zephyrBranchSet g v.1`. -/
theorem getD_zephyrEmbeddingOutput_minor {q g : ℕ} (H : SimpleGraph (Fin q)) [DecidableRel H.Adj]
    (v : Fin q) (idx : Fin (32 * g * g + 16 * g)) :
    (zephyrEmbeddingOutput (encodeGraphAdj H) g).getD
        (v.1 * (32 * g * g + 16 * g) + idx.1) false = true ↔
      zephyrVertexEquiv g idx ∈ zephyrBranchSet g v.1 := by
  have hsqrt : (encodeGraphAdj H).length.sqrt = q := by
    rw [length_encodeGraphAdj, Nat.sqrt_eq]
  rw [zephyrEmbeddingOutput_def, hsqrt]
  have hlt : v.1 * (32 * g * g + 16 * g) + idx.1 < (zephyrMinorTable q g).length := by
    rw [length_zephyrMinorTable]
    have hmul : (v.1 + 1) * (32 * g * g + 16 * g) ≤ q * (32 * g * g + 16 * g) :=
      Nat.mul_le_mul_right _ v.2
    rw [Nat.add_one_mul] at hmul
    have := idx.2
    omega
  rw [List.getD_append _ _ _ _ hlt]
  exact getD_zephyrMinorTable v idx

/-- Reading the pruned coupler suffix `(idx₁, idx₂)` of
`zephyrEmbeddingOutput (encodeGraphAdj H) g` recovers exact adjacency in
`zephyrPrunedSubgraph H g`. -/
theorem getD_zephyrEmbeddingOutput_coupler {q g : ℕ} (H : SimpleGraph (Fin q))
    [DecidableRel H.Adj] (idx₁ idx₂ : Fin (32 * g * g + 16 * g)) :
    (zephyrEmbeddingOutput (encodeGraphAdj H) g).getD
        (q * (32 * g * g + 16 * g) + (idx₁.1 * (32 * g * g + 16 * g) + idx₂.1)) false = true ↔
      (zephyrPrunedSubgraph H g).Adj
        (zephyrVertexEquiv g idx₁) (zephyrVertexEquiv g idx₂) := by
  have hsqrt : (encodeGraphAdj H).length.sqrt = q := by
    rw [length_encodeGraphAdj, Nat.sqrt_eq]
  rw [zephyrEmbeddingOutput_def, hsqrt]
  have hle : (zephyrMinorTable q g).length ≤
      q * (32 * g * g + 16 * g) + (idx₁.1 * (32 * g * g + 16 * g) + idx₂.1) := by
    rw [length_zephyrMinorTable]
    exact Nat.le_add_right _ _
  rw [List.getD_append_right _ _ _ _ hle, length_zephyrMinorTable, Nat.add_sub_cancel_left]
  exact getD_zephyrActiveCouplerTable_encodeGraphAdj H idx₁ idx₂

/-! ### 4. Polynomial-time `FinTM2` computability -/

section PolyTimeHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma uconst [Finite αΓ] (c : ℕ) : ComputableInPolyTime ea unaryUnit (fun _ ↦ c) :=
  computableInPolyTime_const ea unaryUnit c

private lemma uadd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma usub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma umul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma udiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma umod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ueq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ule {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma ult {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma unumQubits [Finite αΓ] {fg : α → ℕ} (hg : ComputableInPolyTime ea unaryUnit fg) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ 32 * fg x * fg x + 16 * fg x) :=
  uadd (umul (umul (uconst 32) hg) hg) (umul (uconst 16) hg)

private lemma computableInPolyTime_zephyrMinorBit_aux [Finite αΓ] {fg fv fidx : α → ℕ}
    (hg : ComputableInPolyTime ea unaryUnit fg)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea encodeBool (fun x ↦ zephyrMinorBit (fg x) (fv x) (fidx x)) := by
  have h2g1 := uadd (umul (uconst 2) hg) (uconst 1)
  have hz := umod hidx hg
  have hj := umod (udiv hidx hg) (uconst 2)
  have hk := umod (udiv hidx (umul (uconst 2) hg)) (uconst 4)
  have hw := umod (udiv hidx (umul (uconst 8) hg)) h2g1
  have hu := udiv hidx (umul (umul (uconst 8) hg) h2g1)
  have hs := uadd (udiv hv (uconst 8)) (uconst 1)
  have hjv := umod hv (uconst 2)
  have hz0 := udiv (usub hs hjv) (uconst 2)
  exact ((((ult hidx (unumQubits hg)).and (ueq hw hs)).and
    (ueq hk (udiv (umod hv (uconst 8)) (uconst 2)))).and (ueq hj hjv)).and
    (ComputableInPolyTime.ite (ueq hu (uconst 0)) (ule hz hz0) (ule hz0 hz))

private lemma computableInPolyTime_zephyrAdjBit_aux [Finite αΓ] {fg fi₁ fi₂ : α → ℕ}
    (hg : ComputableInPolyTime ea unaryUnit fg)
    (hi₁ : ComputableInPolyTime ea unaryUnit fi₁)
    (hi₂ : ComputableInPolyTime ea unaryUnit fi₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ zephyrAdjBit (fg x) (fi₁ x) (fi₂ x)) := by
  have h2g1 := uadd (umul (uconst 2) hg) (uconst 1)
  have hz₁ := umod hi₁ hg; have hz₂ := umod hi₂ hg
  have hj₁ := umod (udiv hi₁ hg) (uconst 2); have hj₂ := umod (udiv hi₂ hg) (uconst 2)
  have hk₁ := umod (udiv hi₁ (umul (uconst 2) hg)) (uconst 4)
  have hk₂ := umod (udiv hi₂ (umul (uconst 2) hg)) (uconst 4)
  have hw₁ := umod (udiv hi₁ (umul (uconst 8) hg)) h2g1
  have hw₂ := umod (udiv hi₂ (umul (uconst 8) hg)) h2g1
  have hu₁ := udiv hi₁ (umul (umul (uconst 8) hg) h2g1)
  have hu₂ := udiv hi₂ (umul (umul (uconst 8) hg) h2g1)
  have hp₁ := uadd (umul (uconst 2) hz₁) hj₁
  have hp₂ := uadd (umul (uconst 2) hz₂) hj₂
  have hsame3 := ((ueq hu₁ hu₂).and (ueq hw₁ hw₂)).and (ueq hk₁ hk₂)
  have hcExt := (hsame3.and (ueq hj₁ hj₂)).and
    ((ueq (uadd hz₁ (uconst 1)) hz₂).or (ueq (uadd hz₂ (uconst 1)) hz₁))
  have hcOdd := (hsame3.and (ueq hj₁ hj₂).not).and
    ((ueq (uadd hp₁ (uconst 1)) hp₂).or (ueq (uadd hp₂ (uconst 1)) hp₁))
  have hcr₁₂ := (ueq hw₂ hp₁).or (ueq hw₂ (uadd hp₁ (uconst 1)))
  have hcr₂₁ := (ueq hw₁ hp₂).or (ueq hw₁ (uadd hp₂ (uconst 1)))
  have hcInt01 := (((ueq hu₁ (uconst 0)).and (ueq hu₂ (uconst 1))).and hcr₁₂).and hcr₂₁
  have hcInt10 := (((ueq hu₂ (uconst 0)).and (ueq hu₁ (uconst 1))).and hcr₂₁).and hcr₁₂
  exact ((ult hi₁ (unumQubits hg)).and (ult hi₂ (unumQubits hg))).and
    ((hcExt.or hcOdd).or (hcInt01.or hcInt10))

private lemma computableInPolyTime_zephyrPrunedCouplerBit_aux [Finite αΓ]
    {fL : α → List Bool} {fq fg fi₁ fi₂ : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hq : ComputableInPolyTime ea unaryUnit fq)
    (hg : ComputableInPolyTime ea unaryUnit fg)
    (hi₁ : ComputableInPolyTime ea unaryUnit fi₁)
    (hi₂ : ComputableInPolyTime ea unaryUnit fi₂) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ zephyrPrunedCouplerBit (fL x) (fq x) (fg x) (fi₁ x) (fi₂ x)) := by
  have h2g1 := uadd (umul (uconst 2) hg) (uconst 1)
  have hw₁ := umod (udiv hi₁ (umul (uconst 8) hg)) h2g1
  have hk₁ := umod (udiv hi₁ (umul (uconst 2) hg)) (uconst 4)
  have hj₁ := umod (udiv hi₁ hg) (uconst 2)
  have hv₁ := uadd (uadd (umul (uconst 8) (usub hw₁ (uconst 1))) (umul (uconst 2) hk₁)) hj₁
  have hw₂ := umod (udiv hi₂ (umul (uconst 8) hg)) h2g1
  have hk₂ := umod (udiv hi₂ (umul (uconst 2) hg)) (uconst 4)
  have hj₂ := umod (udiv hi₂ hg) (uconst 2)
  have hv₂ := uadd (uadd (umul (uconst 8) (usub hw₂ (uconst 1))) (umul (uconst 2) hk₂)) hj₂
  have hadj := computableInPolyTime_zephyrAdjBit_aux hg hi₁ hi₂
  have hm₁ := computableInPolyTime_zephyrMinorBit_aux hg hv₁ hi₁
  have hm₂ := computableInPolyTime_zephyrMinorBit_aux hg hv₂ hi₂
  have hget := (hL.prodMk (uadd (umul hv₁ hq) hv₂)).comp computableInPolyTime_list_getD
  exact (((((hadj.and (ult hv₁ hq)).and hm₁).and (ult hv₂ hq)).and hm₂).and
    ((ueq hv₁ hv₂).or ((ueq hv₁ hv₂).not.and hget)))

end PolyTimeHelpers

/-- Constructive generation of `zephyrMinorTable q g` is computable in polynomial time on a
finite-alphabet `FinTM2` machine from unary `(q, g)`. -/
theorem computableInPolyTime_zephyrMinorTable :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ zephyrMinorTable p.1 p.2) := by
  let ea := encodeProdList unaryUnit unaryUnit
  have hq0 := computableInPolyTime_fst unaryUnit unaryUnit
  have hg0 := computableInPolyTime_snd unaryUnit unaryUnit
  have hbound : ComputableInPolyTime ea unaryUnit
      (fun p : ℕ × ℕ ↦ p.1 * (32 * p.2 * p.2 + 16 * p.2)) := umul hq0 (unumQubits hg0)
  have hp := computableInPolyTime_fst ea unaryUnit
  have ht := computableInPolyTime_snd ea unaryUnit
  have hg := hp.comp hg0
  have hN := unumQubits hg
  exact hbound.build_bool_list
    (computableInPolyTime_zephyrMinorBit_aux hg (udiv ht hN) (umod ht hN))

/-- From a `q²`-bit QUBO interaction adjacency matrix `adjBits : List Bool` and target grid `g`,
computing the complete branch-set and edge-pruned coupler output `zephyrEmbeddingOutput adjBits g`
is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_zephyrEmbeddingOutput :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
      (fun p : List Bool × ℕ ↦ zephyrEmbeddingOutput p.1 p.2) := by
  let ea := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hL0 := computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
  have hg0 := computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
  have hq0 : ComputableInPolyTime ea unaryUnit (fun p : List Bool × ℕ ↦ p.1.length.sqrt) :=
    (hL0.comp (computableInPolyTime_length (id : List Bool → List Bool))).comp
      computableInPolyTime_isqrt_unary
  have hMinor := (hq0.prodMk hg0).comp computableInPolyTime_zephyrMinorTable
  have hN0 := unumQubits hg0
  have hbound := umul hN0 hN0
  have hp := computableInPolyTime_fst ea unaryUnit
  have ht := computableInPolyTime_snd ea unaryUnit
  have hN := unumQubits (hp.comp hg0)
  have hCoupler := hbound.build_bool_list (computableInPolyTime_zephyrPrunedCouplerBit_aux
    (hp.comp hL0) (hp.comp hq0) (hp.comp hg0) (udiv ht hN) (umod ht hN))
  exact (hMinor.prodMk hCoupler).comp computableInPolyTime_list_append

/-- Selecting the minimal sufficient Zephyr grid `gMin = (q + 23) / 16 = ⌈(q + 8) / 16⌉` directly
from the `q²`-bit QUBO interaction matrix `adjBits : List Bool` alone (with zero unary input
parameters) computes `zephyrMinorTable q gMin` in polynomial time. -/
theorem computableInPolyTime_zephyrMinimalEmbedding :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun adjBits : List Bool ↦
        zephyrMinorTable adjBits.length.sqrt ((adjBits.length.sqrt + 23) / 16)) := by
  have hq : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun adjBits : List Bool ↦ adjBits.length.sqrt) :=
    (computableInPolyTime_length (id : List Bool → List Bool)).comp
      computableInPolyTime_isqrt_unary
  have hgMin := udiv (uadd hq (uconst 23)) (uconst 16)
  exact (hq.prodMk hgMin).comp computableInPolyTime_zephyrMinorTable

/-- Selecting the minimal sufficient Zephyr grid `gMin = (q + 23) / 16 = ⌈(q + 8) / 16⌉` directly
from the `q²`-bit QUBO interaction matrix `adjBits : List Bool` alone (with zero unary input
parameters) computes the full branch-set and edge-pruned coupler output `zephyrEmbeddingOutput` in
polynomial time on `FinTM2`. -/
theorem computableInPolyTime_zephyrMinimalFullOutput :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun adjBits : List Bool ↦
        zephyrEmbeddingOutput adjBits ((adjBits.length.sqrt + 23) / 16)) := by
  have hId := computableInPolyTime_id (id : List Bool → List Bool)
  have hq : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun adjBits : List Bool ↦ adjBits.length.sqrt) :=
    (computableInPolyTime_length (id : List Bool → List Bool)).comp
      computableInPolyTime_isqrt_unary
  have hgMin := udiv (uadd hq (uconst 23)) (uconst 16)
  exact (hId.prodMk hgMin).comp computableInPolyTime_zephyrEmbeddingOutput

/-! ### 5. Zephyr QUBO minor-embedding theorem and non-vacuity witness -/

/-- Any $q$-variable QUBO matrix `Q` embeds into a $Z_g$ Zephyr topology having at least
`(q + 8)^2 / 8 + q + 8` physical qubits: $1 \le g$, $q + 8 \le 16 g$, `zephyrBranchSet g` yields a
minor model of `quboSupportGraph Q` both in the edge-pruned hardware subgraph
`zephyrPrunedSubgraph (quboSupportGraph Q) g` and in `zephyrGraph g 4` with chains of cardinality
`g + 1`, and the constructive embedding output `zephyrEmbeddingOutput` is computable in polynomial
time on `FinTM2`. -/
theorem prop_qubits_zephyrEmbedding {q g : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ)
    (hQubits : (q + 8 : ℝ) ^ 2 / 8 + q + 8 ≤ (Fintype.card (ZephyrVertex g 4) : ℝ)) :
    1 ≤ g ∧ q + 8 ≤ 16 * g ∧
    SimpleGraph.IsMinorModel (quboSupportGraph Q) (zephyrPrunedSubgraph (quboSupportGraph Q) g)
      (fun v ↦ zephyrBranchSet g v.1) ∧
    SimpleGraph.IsMinorModel (quboSupportGraph Q) (zephyrGraph g 4)
      (fun v ↦ zephyrBranchSet g v.1) ∧
    (∀ v : Fin q, (zephyrBranchSet g v.1).ncard = g + 1) ∧
    Computability.ComputableInPolyTime
      (Computability.encodeProdList (id : List Bool → List Bool) Computability.unaryUnit)
      (id : List Bool → List Bool)
      (fun p : List Bool × ℕ ↦ zephyrEmbeddingOutput p.1 p.2) := by
  have hCard : (q + 8 : ℝ) ^ 2 / 8 + q + 8 ≤ (32 * g ^ 2 + 16 * g : ℝ) := by
    rw [card_zephyrVertex_four] at hQubits
    exact_mod_cast hQubits
  obtain ⟨hg, hq⟩ := (zephyrQubitBound_iff q g).mp hCard
  refine ⟨hg, hq, isMinorModel_zephyrPrunedSubgraph (quboSupportGraph Q) hg hq,
    isMinorModel_of_qubit_bound (quboSupportGraph Q) hQubits,
    fun v ↦ card_zephyrBranchSet hg (by omega), computableInPolyTime_zephyrEmbeddingOutput⟩

/-- Universe-polymorphic QUBO-matrix minor-embedding bridge for arbitrary finite variable index
types `ι`: reindexing `Q : Matrix ι ι ℝ` along `Fintype.equivFin ι` embeds `quboSupportGraph`
into both `zephyrPrunedSubgraph` and `zephyrGraph g 4` whenever `Z_g` has at least
`((Fintype.card ι : ℝ) + 8)^2 / 8 + Fintype.card ι + 8` physical qubits. -/
theorem isMinorModel_quboSupportGraph_of_qubit_bound {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (g : ℕ)
    (hQubits : ((Fintype.card ι : ℝ) + 8) ^ 2 / 8 + Fintype.card ι + 8 ≤
      (Fintype.card (ZephyrVertex g 4) : ℝ)) :
    1 ≤ g ∧ Fintype.card ι + 8 ≤ 16 * g ∧
      SimpleGraph.IsMinorModel
        (quboSupportGraph (Q.reindex (Fintype.equivFin ι) (Fintype.equivFin ι)))
        (zephyrPrunedSubgraph
          (quboSupportGraph (Q.reindex (Fintype.equivFin ι) (Fintype.equivFin ι))) g)
        (fun v ↦ zephyrBranchSet g v.1) ∧
      SimpleGraph.IsMinorModel
        (quboSupportGraph (Q.reindex (Fintype.equivFin ι) (Fintype.equivFin ι)))
        (zephyrGraph g 4)
        (fun v ↦ zephyrBranchSet g v.1) := by
  obtain ⟨hg, hq, hPruned, hFull, _⟩ :=
    prop_qubits_zephyrEmbedding (Q.reindex (Fintype.equivFin ι) (Fintype.equivFin ι)) hQubits
  exact ⟨hg, hq, hPruned, hFull⟩

/-- Concrete non-vacuity and strict edge-pruning witness on $Z_1$ (`48` physical qubits): a sparse
$4$-variable QUBO matrix `Q` satisfies the qubit bound `(4 + 8)^2 / 8 + 4 + 8 = 30 ≤ 48`, has an
active coupler between branch sets `0` and `1` in `zephyrPrunedSubgraph (quboSupportGraph Q) 1`,
and strictly deletes the unneeded inter-chain coupler between branch sets `0` and `2` present in
`zephyrGraph 1 4`. -/
theorem exists_qubo_zephyrPrunedSubgraph_strict_witness :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ,
      ((4 + 8 : ℝ) ^ 2 / 8 + 4 + 8 ≤ (Fintype.card (ZephyrVertex 1 4) : ℝ)) ∧
      SimpleGraph.IsMinorModel (quboSupportGraph Q)
        (zephyrPrunedSubgraph (quboSupportGraph Q) 1) (fun v ↦ zephyrBranchSet 1 v.1) ∧
      (∃ x ∈ zephyrBranchSet 1 0, ∃ y ∈ zephyrBranchSet 1 1,
        (zephyrPrunedSubgraph (quboSupportGraph Q) 1).Adj x y) ∧
      (∃ x ∈ zephyrBranchSet 1 0, ∃ y ∈ zephyrBranchSet 1 2,
        (zephyrGraph 1 4).Adj x y ∧
          ¬ (zephyrPrunedSubgraph (quboSupportGraph Q) 1).Adj x y) := by
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else 0
  have hQubits : (4 + 8 : ℝ) ^ 2 / 8 + 4 + 8 ≤ (Fintype.card (ZephyrVertex 1 4) : ℝ) := by
    rw [card_zephyrVertex_four]; norm_num
  have hProp := prop_qubits_zephyrEmbedding Q hQubits
  have hadj01 : (quboSupportGraph Q).Adj 0 1 := by
    rw [quboSupportGraph_adj_iff]
    exact ⟨by decide, Or.inl (by simp [Q])⟩
  have hnadj02 : ¬ (quboSupportGraph Q).Adj 0 2 := by
    rw [quboSupportGraph_adj_iff]
    rintro ⟨_, h | h⟩ <;> simp [Q] at h
  have hK8 := isMinorModel_completeGraph_zephyrGraph (g := 1) le_rfl
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    hK8.exists_adj ((top_adj (0 : Fin 8) (2 : Fin 8)).mpr (by decide))
  exact ⟨Q, hQubits, hProp.2.2.1, hProp.2.2.1.exists_adj hadj01,
    x, hx, y, hy, hxy,
    not_adj_zephyrPrunedSubgraph_of_not_adj (u := 0) (v := 2) (by decide) hnadj02 hx hy⟩

end Papers.arxiv_2512_15070
end
